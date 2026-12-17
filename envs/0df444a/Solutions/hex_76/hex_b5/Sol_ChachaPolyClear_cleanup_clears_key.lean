-- Prove2me | solution 1 for ChachaPolyClear.cleanup_clears_key
-- status  : ACCEPTED   (disprove)
-- author  : @dbenbenn
-- created : 2026-12-17T15:58:50.595793+00:00
-- url     : https://prove2.me/submissions/7b679a23-d1e8-408c-9c28-a0f9d715786f

import Definitions.hex_a3.hex_b7.Def_ChachaPolyClear_Call

/-! Disproof of `ChachaPolyClear.cleanup_clears_key`: two contexts differing only in their keys,
cleaned up by `EVP_AEAD_CTX_cleanup`, still differ in their keys afterwards. -/

open Arm64 ChachaPolyCt ChachaPolyClear Arm64Ct

set_option maxRecDepth 100000

namespace ClearDisproof

def segRO : Perm := { r := true, w := false, x := false }
def segRX : Perm := { r := true, w := false, x := true }
def permAt (n : Nat) : Option Perm :=
  if 0x1000000 ≤ n ∧ n < 0x1001000 then some segRO
  else if 0x1001000 ≤ n ∧ n < 0x100f000 then some segRX
  else if 0x100f000 ≤ n ∧ n < 0x1012000 then some Perm.rw
  else if 0x600000000000 ≤ n ∧ n < 0x600000000240 then some Perm.rw
  else if 0x7fffffefe000 ≤ n ∧ n < 0x7ffffff00000 then some Perm.rw
  else none

def fixByte (n : Nat) : BitVec 8 :=
  if 0x1000000 ≤ n ∧ n < 0x1001000 then scriptElfAt (n - 0x1000000)
  else if 0x1001000 ≤ n ∧ n < 0x100f000 then scriptElfAt (n - 0x1001000)
  else if 0x100f000 ≤ n ∧ n < 0x100fe78 then scriptElfAt (n - 0x1002000)
  else if 0x1010000 ≤ n ∧ n < 0x1010f78 then scriptElfAt (n - 0x1003000)
  else if 0x600000000000 ≤ n ∧ n < 0x600000000008 then
    BitVec.ofNat 8 (0x1000320 >>> (8 * (n - 0x600000000000)))
  else 0#8

def byteAt (key : Nat → BitVec 8) (n : Nat) : BitVec 8 :=
  if 0x600000000008 ≤ n ∧ n < 0x600000000028 then key (n - 0x600000000008) else fixByte n

def cellAt (key : Nat → BitVec 8) (n : Nat) : Option (Option (Perm × LinuxVmMeta) × BitVec 8) :=
  (permAt n).map fun p => (some (p, {}), byteAt key n)

def mem0 (key : Nat → BitVec 8) : Memory := ⟨fun a => cellAt key a.toNat⟩

def st (key : Nat → BitVec 8) : State :=
  { regs := (RegFile.empty.write 0 (0x600000000000#64)).write 30 0x10023d4#64,
    sp := 0x7ffffff00000#64, pc := cleanupAddr, mem := mem0 key, dit := true,
    tpidrEl0 := tpAddr, os := default }

def run : Nat → State → State
  | 0, s => s
  | n + 1, s => match Program.linux.fetchMem s.mem s.pc with
    | some i => run n (execInstPure i s)
    | none => s

def isTerm (s : State) : Bool :=
  match s.status with
  | .Exited _ => true
  | .Signaled _ => true
  | _ => false

def stopB (s₀ s : State) : Bool :=
  (decide (s.status = .Running) && decide (s.pc = s₀.regs.read 30) && decide (s.sp = s₀.sp))
    || isTerm s

theorem stopB_iff (s₀ s : State) : stopB s₀ s = true ↔ CallStop s₀ s := by
  unfold stopB CallStop Terminated isTerm
  cases h : s.status <;> simp

def goodB (s₀ : State) : Nat → State → Bool
  | 0, s => stopB s₀ s
  | n + 1, s => !stopB s₀ s && decide (s.status = .Running) &&
      match Program.linux.fetchMem s.mem s.pc with
      | some i => decide (i ≠ .system false 0#16) && goodB s₀ n (execInstPure i s)
      | none => false

theorem runTo_of_goodB (s₀ : State) :
    ∀ n s, goodB s₀ n s = true → ∃ tr, RunTo Program.linux (CallStop s₀) s (run n s) tr := by
  intro n
  induction n with
  | zero =>
    intro s h
    exact ⟨[], RunTo.here ((stopB_iff s₀ s).1 h)⟩
  | succ n ih =>
    intro s h
    simp only [goodB, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨hns, hrun⟩, hm⟩ := h
    unfold run
    split at hm
    · rename_i i hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      obtain ⟨hsvc, hg⟩ := hm
      obtain ⟨tr, htr⟩ := ih _ hg
      refine ⟨_, RunTo.step ?_ (Step.exec (by simpa using hrun) hf hsvc) htr⟩
      intro hc
      rw [(stopB_iff s₀ s).2 hc] at hns
      exact Bool.noConfusion hns
    · exact absurd hm (by simp)

def k1 : Nat → BitVec 8 := fun i => BitVec.ofNat 8 (i + 1)
def k2 : Nat → BitVec 8 := fun i => BitVec.ofNat 8 (i + 101)
def keyL (k : Nat → BitVec 8) : List (BitVec 8) := (List.range 32).map k

/-! ### The runs, by kernel evaluation -/

theorem good1 : goodB (st k1) 13 (st k1) = true := by decide +kernel
theorem good2 : goodB (st k2) 13 (st k2) = true := by decide +kernel

theorem differ :
    (run 13 (st k1)).mem.read8 (0x600000000008#64) ≠
      (run 13 (st k2)).mem.read8 (0x600000000008#64) := by decide +kernel

/-! ### The entry conditions -/

theorem cells_eq (key) (a : BitVec 64) : (st key).mem.cells a = cellAt key a.toNat := rfl

theorem perm_eq (key) (a : BitVec 64) : (st key).mem.perm a = permAt a.toNat := by
  unfold Mem.perm; rw [cells_eq]; unfold cellAt; cases permAt a.toNat <;> rfl

theorem vmMeta_eq (key) (a : BitVec 64) :
    (st key).mem.vmMeta a = (permAt a.toNat).map (fun _ => ({} : LinuxVmMeta)) := by
  unfold Mem.vmMeta; rw [cells_eq]; unfold cellAt; cases permAt a.toNat <;> rfl

theorem metaReadable_eq (key) (a : BitVec 64) : (st key).mem.metaReadable a = true := by
  unfold Mem.metaReadable; rw [cells_eq]; unfold cellAt; cases permAt a.toNat <;> rfl

theorem read8_eq (key) (a : BitVec 64) :
    (st key).mem.read8 a = ((permAt a.toNat).map (fun _ => byteAt key a.toNat)).getD 0#8 := by
  unfold Mem.read8; rw [cells_eq]; unfold cellAt; cases permAt a.toNat <;> rfl

theorem read8_of_perm (key) (a : BitVec 64) {p : Perm} (h : permAt a.toNat = some p) :
    (st key).mem.read8 a = byteAt key a.toNat := by
  rw [read8_eq, h]; rfl

theorem isRw_of (key) (a : BitVec 64) (h : permAt a.toNat = some Perm.rw) : IsRw (st key).mem a :=
  ⟨by rw [perm_eq, h], metaReadable_eq _ _⟩

theorem toNat_add_ofNat (b : BitVec 64) (i : Nat) (h : b.toNat + i < 2 ^ 64) :
    (b + BitVec.ofNat 64 i).toNat = b.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have : i < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt h]

theorem fileBytes_getD {off n i : Nat} (h : i < n) :
    (fileBytes off n).getD i 0#8 = scriptElfAt (off + i) := by
  simp [fileBytes, List.getD_eq_getElem?_getD, h]

theorem scriptElf_getD {i : Nat} (h : i < scriptElfLen) :
    scriptElf.getD i 0#8 = scriptElfAt i := by
  simp [scriptElf, List.getD_eq_getElem?_getD, h]

theorem imageLoaded (key) : ImageLoaded (st key) := by
  refine ⟨?_, ?_⟩
  · intro r hr hf i hi
    simp only [scriptImg, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simp only [fileBytes, List.length_map, List.length_range] at hi
      have ha : (0x1000000#64 + BitVec.ofNat 64 i).toNat = 0x1000000 + i :=
        toNat_add_ofNat _ _ (by rw [show (0x1000000#64).toNat = 0x1000000 from rfl]; omega)
      have hp : permAt (0x1000000#64 + BitVec.ofNat 64 i).toNat = some segRO := by
        rw [ha]; unfold permAt; rw [if_pos (by omega)]
      refine ⟨by rw [perm_eq, hp]; rfl, metaReadable_eq _ _, ?_⟩
      rw [read8_of_perm _ _ hp, ha, fileBytes_getD hi]
      unfold byteAt fixByte
      rw [if_neg (by omega), if_pos (by omega)]
      exact congrArg scriptElfAt (by omega)
    · simp only [fileBytes, List.length_map, List.length_range] at hi
      have ha : (0x1001000#64 + BitVec.ofNat 64 i).toNat = 0x1001000 + i :=
        toNat_add_ofNat _ _ (by rw [show (0x1001000#64).toNat = 0x1001000 from rfl]; omega)
      have hp : permAt (0x1001000#64 + BitVec.ofNat 64 i).toNat = some segRX := by
        rw [ha]; unfold permAt; rw [if_neg (by omega), if_pos (by omega)]
      refine ⟨by rw [perm_eq, hp]; rfl, metaReadable_eq _ _, ?_⟩
      rw [read8_of_perm _ _ hp, ha, fileBytes_getD hi]
      unfold byteAt fixByte
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      exact congrArg scriptElfAt (by omega)
    · exact absurd hf (by decide)
    · exact absurd hf (by decide)
  · intro i hi
    simp only [gotLen] at hi
    have ha : (gotAddr + BitVec.ofNat 64 i).toNat = 0x100fe10 + i :=
      toNat_add_ofNat _ _ (by rw [show gotAddr.toNat = 0x100fe10 from rfl]; omega)
    have hp : permAt (gotAddr + BitVec.ofNat 64 i).toNat = some Perm.rw := by
      rw [ha]; unfold permAt; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    refine ⟨by rw [perm_eq, hp], metaReadable_eq _ _, ?_⟩
    rw [read8_of_perm _ _ hp, ha,
      scriptElf_getD (by simp only [gotOff, scriptElfLen]; omega)]
    unfold byteAt fixByte
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    exact congrArg scriptElfAt (by simp only [gotOff]; omega)

theorem envOk (key) : EnvOk (st key) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro a ha
    unfold InWritableImage InRange at ha
    rw [show (0x100fe10#64).toNat = 0x100fe10 from rfl,
      show (0x1010e78#64).toNat = 0x1010e78 from rfl] at ha
    apply isRw_of
    unfold permAt; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · intro a ha
    unfold InVmlock InRange vmlockAddr at ha
    rw [show (0x1011e20#64).toNat = 0x1011e20 from rfl] at ha
    rw [read8_of_perm key a (p := Perm.rw)
      (by unfold permAt; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)])]
    unfold byteAt fixByte
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]

theorem x0_eq (key) : (st key).regs.read 0 = 0x600000000000#64 := rfl
theorem x30_eq (key) : (st key).regs.read 30 = 0x10023d4#64 := rfl

theorem hlo : (0x7ffffff00000#64 - BitVec.ofNat 64 4096).toNat = 0x7fffffeff000 := rfl
theorem hsp : (0x7ffffff00000#64).toNat = 0x7ffffff00000 := rfl

theorem callEntry (key) : CallEntry cleanupAddr 4096 (st key) := by
  refine ⟨rfl, rfl, imageLoaded key, envOk key, rfl, ?_, ?_, ?_⟩
  · show (0x7ffffff00000#64).toNat % 16 = 0
    rw [hsp]
  · rw [x30_eq]; decide +kernel
  · show StackOk (0x7ffffff00000#64 - BitVec.ofNat 64 4096) 4096 (st key)
    refine ⟨?_, ?_, ?_⟩
    · show _ ≤ (0x7ffffff00000#64).toNat
      rw [hlo, hsp]; omega
    · show (0x7ffffff00000#64).toNat ≤ _
      rw [hsp]; decide
    · intro a ha
      unfold stackBelow at ha
      change (0x7ffffff00000#64 - BitVec.ofNat 64 4096).toNat ≤ a.toNat ∧
        a.toNat < (0x7ffffff00000#64).toNat at ha
      rw [hlo, hsp] at ha
      refine ⟨isRw_of key a ?_, ?_⟩
      · unfold permAt
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_pos (by omega)]
      · unfold InImage InRange
        rw [show (0x1000000#64).toNat = 0x1000000 from rfl]; omega

theorem objOk (key) : ObjOk ((st key).regs.read 0) 576 4096 (st key) := by
  rw [x0_eq]
  refine ⟨by rw [show (0x600000000000#64).toNat = 0x600000000000 from rfl]; decide, ?_⟩
  intro a ha
  unfold InRange at ha
  rw [show (0x600000000000#64).toNat = 0x600000000000 from rfl] at ha
  refine ⟨isRw_of key a ?_, ?_, ?_⟩
  · unfold permAt
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · unfold InImage InRange
    rw [show (0x1000000#64).toNat = 0x1000000 from rfl]; omega
  · unfold stackBelow
    change ¬ ((0x7ffffff00000#64 - BitVec.ofNat 64 4096).toNat ≤ a.toNat ∧
      a.toNat < (0x7ffffff00000#64).toNat)
    rw [hlo, hsp]; omega

theorem ctxAt1 : ChachaCtxAt ((st k1).regs.read 0) (keyL k1) (st k1) := by
  rw [x0_eq]; unfold ChachaCtxAt; decide +kernel
theorem ctxAt2 : ChachaCtxAt ((st k2).regs.read 0) (keyL k2) (st k2) := by
  rw [x0_eq]; unfold ChachaCtxAt; decide +kernel

theorem lowEq_entry :
    LowEq (Secrets.memOnly (CtxKey ((st k1).regs.read 0))) (st k1) (st k2) := by
  rw [x0_eq]
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, ?_, ?_, ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · intro a; rw [perm_eq, perm_eq]
  · intro a; rw [vmMeta_eq, vmMeta_eq]
  · intro a ha
    change ¬ InRange (0x600000000000#64 + 8#64) 32 a at ha
    unfold InRange at ha
    rw [show (0x600000000000#64 + 8#64).toNat = 0x600000000008 from rfl] at ha
    rw [read8_eq, read8_eq]
    have : byteAt k1 a.toNat = byteAt k2 a.toNat := by
      unfold byteAt; rw [if_neg (by omega), if_neg (by omega)]
    rw [this]
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ClearDisproof

open ClearDisproof in
theorem solution :
    ¬ ∀ (s₁ s₂ : State) (k₁ k₂ : List (BitVec 8)),
      CallEntry cleanupAddr 4096 s₁ → CallEntry cleanupAddr 4096 s₂ →
      ObjOk (s₁.regs.read 0) 576 4096 s₁ → ObjOk (s₂.regs.read 0) 576 4096 s₂ →
      ChachaCtxAt (s₁.regs.read 0) k₁ s₁ → ChachaCtxAt (s₂.regs.read 0) k₂ s₂ →
      Arm64Ct.LowEq (Secrets.memOnly (CtxKey (s₁.regs.read 0))) s₁ s₂ →
      ∀ s₁' s₂' tr₁ tr₂,
        Arm64Ct.RunTo Program.linux (Arm64Ct.CallStop s₁) s₁ s₁' tr₁ →
        Arm64Ct.RunTo Program.linux (Arm64Ct.CallStop s₂) s₂ s₂' tr₂ →
        Cleared s₁' s₂' := by
  intro h
  obtain ⟨tr₁, hr₁⟩ := runTo_of_goodB _ _ _ good1
  obtain ⟨tr₂, hr₂⟩ := runTo_of_goodB _ _ _ good2
  have hc := h (st k1) (st k2) (keyL k1) (keyL k2) (callEntry k1) (callEntry k2) (objOk k1)
    (objOk k2) ctxAt1 ctxAt2 lowEq_entry _ _ _ _ hr₁ hr₂
  exact differ (hc.2.2.2.2.2.2.1 _ (by simp [Secrets.afterCall, Secrets.none]))
