-- Prove2me | solution 1 for Arm64Ct.treach_step
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:52:44.730575+00:00
-- url     : https://prove2.me/submissions/9b3c468a-6d72-4e8a-a06a-f31f85643ff3

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Theorems.hex_dd.hex_31.Thm_Arm64Ct_ctTraceEquiv_append
import Theorems.hex_aa.hex_71.Thm_Arm64Ct_ctTraceEquiv_of_clean
section
section
/-! # Part B of the Arm64Ct proof library: code in memory, lockstep execution. -/

namespace Arm64Ct.PartB

open Arm64 Arm64Ct

/-! ## 3. Code in memory -/

theorem fetch_of_codeAt (prog : Program) {m : Memory} {base : BitVec 64} {code : Nat → BitVec 8}
    {len : Nat} (hc : CodeAt m base code len) (a : BitVec 64) (o : Nat)
    (ha : a = base + BitVec.ofNat 64 o) (ho : o + 4 ≤ len) (h4 : o % 4 = 0)
    (hal : base.toNat % 4 = 0) (hlen : base.toNat + len ≤ 2 ^ 64) :
    prog.fetchMem m a = decode (codeWord code o) := by
  have e : a.toNat = base.toNat + o := by
    rw [ha, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have key : ∀ j, j < 4 → m.perm (a + BitVec.ofNat 64 j) = some ⟨true, false, true⟩ ∧
      m.read8 (a + BitVec.ofNat 64 j) = code (o + j) := by
    intro j hj
    have := hc (o + j) (by omega)
    have e' : a + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (o + j) := by
      rw [ha, BitVec.ofNat_add, BitVec.add_assoc]
    rw [e']; exact this
  have k0 := key 0 (by omega)
  have k1 := key 1 (by omega)
  have k2 := key 2 (by omega)
  have k3 := key 3 (by omega)
  have e0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero _
  rw [e0, Nat.add_zero] at k0
  have a1 : a + 1#64 = a + BitVec.ofNat 64 1 := rfl
  have a2 : a + 1#64 + 1#64 = a + BitVec.ofNat 64 2 := by rw [BitVec.add_assoc]; rfl
  have a3 : a + BitVec.ofNat 64 2 + 1#64 = a + BitVec.ofNat 64 3 := by rw [BitVec.add_assoc]; rfl
  have hexec : m.canExec a 4 = true := by
    unfold Mem.canExec
    simp only [Mem.allPerm, a2, a3]
    rw [a1, k0.1, k1.1, k2.1, k3.1]
    rfl
  have hread : m.read32 a = codeWord code o := by
    unfold Mem.read32 codeWord
    simp only []
    rw [e0]
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
      show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, k0.2, k1.2, k2.2, k3.2]
  unfold CpuProgram.fetchMem
  rw [e, if_neg (by omega), hexec, hread]
  rfl

/-! ## 4. Lockstep execution -/

/-- One instruction, the same in both runs, with the same clean effects. -/
theorem treach_step {prog : Program} {St : Bool → State → Prop} {S : Bool → State}
    {Q : (Bool → State) → Prop} {base : BitVec 64} {code : Nat → BitVec 8} {len : Nat}
    (hal : base.toNat % 4 = 0) (hlen : base.toNat + len ≤ 2 ^ 64)
    (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect) (f : Bool → State → State)
    (hdec : decode (codeWord code o) = some i) (ha : pcv = base + BitVec.ofNat 64 o)
    (ho : o + 4 ≤ len) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hg : GoodAt base code len S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (he : ∀ b, instEffects (S b) (f b (S b)) i = eff) (hc : Clean eff)
    (h : TReach prog St (fun b => f b (S b)) Q) : TReach prog St S Q := by
  obtain ⟨tr, S', hr, hcl, hq⟩ := h
  have hf : ∀ b, prog.fetchMem (S b).mem (S b).pc = some i := by
    intro b
    rw [hpc b, fetch_of_codeAt prog (hg b).1 pcv o ha ho h4 hal hlen, hdec]
  have hcl' : Clean (.pc pcv :: eff) := by
    intro e he'
    rw [List.mem_cons] at he'
    rcases he' with rfl | h
    · rfl
    · exact hc e h
  refine ⟨fun b => (.pc pcv :: eff) ++ tr b, S', fun b => ?_,
    Arm64Ct.ctTraceEquiv_append (Arm64Ct.ctTraceEquiv_of_clean hcl') hcl, hq⟩
  have hstep : Step prog (S b) (f b (S b)) := by
    rw [← hx b]; exact Step.exec (hg b).2.1 (hf b) hi
  have e : stepEffects prog (S b) (f b (S b)) = .pc pcv :: eff := by
    unfold stepEffects
    rw [hf b]
    simp only [he b, hpc b]
  rw [← e]
  exact .step (hns b) hstep (hr b)

end Arm64Ct.PartB

end
end

section
section
namespace Arm64Ct.DevB

theorem treach_step_dev : type_of% @Arm64Ct.PartB.treach_step := @Arm64Ct.PartB.treach_step

end Arm64Ct.DevB

end
end

section
open Arm64Ct

open Arm64 Arm64Ct

theorem solution {prog : Program} {St : Bool → State → Prop} {S : Bool → State}
    {Q : (Bool → State) → Prop} {base : BitVec 64} {code : Nat → BitVec 8} {len : Nat}
    (hal : base.toNat % 4 = 0) (hlen : base.toNat + len ≤ 2 ^ 64)
    (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect) (f : Bool → State → State)
    (hdec : decode (codeWord code o) = some i) (ha : pcv = base + BitVec.ofNat 64 o)
    (ho : o + 4 ≤ len) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hg : GoodAt base code len S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (he : ∀ b, instEffects (S b) (f b (S b)) i = eff) (hc : Clean eff)
    (h : TReach prog St (fun b => f b (S b)) Q) : TReach prog St S Q := by
  apply Arm64Ct.DevB.treach_step_dev <;> assumption

end
