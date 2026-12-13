-- Prove2me | solution 1 for Q794N.setup512_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:41:02.794897+00:00
-- url     : https://prove2.me/submissions/d3dabf36-16c7-45b9-b357-ff919c06a5ca

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_10.hex_e8.Thm_Q772_Poly_code_wrote_q809l
import Theorems.hex_bb.hex_56.Thm_Q772_Poly_kpure_q809l
import Theorems.hex_e8.hex_f7.Thm_Q772_Poly_r64_q809l
import Theorems.hex_ea.hex_e7.Thm_Q772_Wrote_refl_q809l
import Theorems.hex_15.hex_73.Thm_Q772_Wrote_rwN_q809l
import Theorems.hex_cc.hex_d9.Thm_Q772_Wrote_trans_q809l
import Theorems.hex_b0.hex_1a.Thm_Q772_Wrote_w64_q809l
import Theorems.hex_90.hex_97.Thm_Q772_canWrite_rw_q809l
import Theorems.hex_7d.hex_ea.Thm_Q772_clean_read2_q809l
import Theorems.hex_69.hex_bd.Thm_Q772_clean_read_q809l
import Theorems.hex_26.hex_ec.Thm_Q772_clean_write2_q809l
import Theorems.hex_b0.hex_2d.Thm_Q772_clean_write_q809l
import Theorems.hex_93.hex_b1.Thm_Q772_read64_congr_q809l
import Theorems.hex_7a.hex_02.Thm_Q772_read64_write64_apart_q809l
import Theorems.hex_fc.hex_6b.Thm_Q772_read64_write64_same_q809l
import Theorems.hex_13.hex_00.Thm_Q772_read8_write64_off_q809l
import Theorems.hex_bd.hex_28.Thm_Q772_toNat_add_of_q809l
import Theorems.hex_3b.hex_1a.Thm_Q783_ChN_Cx_fadd_q809l
import Theorems.hex_2a.hex_29.Thm_Q783_ChN_Cx_frw_q809l
import Theorems.hex_04.hex_c4.Thm_Q794N_RaOutN_at_q809l
import Theorems.hex_1a.hex_a1.Thm_Q794N_RaOutN_seg_q809l
import Theorems.hex_9c.hex_76.Thm_Q794N_dec_mi_q809l
import Theorems.hex_4d.hex_6a.Thm_Q794N_foldl_mi_q809l
import Theorems.hex_61.hex_40.Thm_Q794N_gadd_q809l
import Theorems.hex_2b.hex_12.Thm_Q794N_gal_q809l
import Theorems.hex_19.hex_93.Thm_Q794N_grw_q809l
import Theorems.hex_25.hex_91.Thm_Q794N_kmi_q809l
import Theorems.hex_4f.hex_c6.Thm_Q794N_kstpQ_q809l
import Theorems.hex_a6.hex_f4.Thm_Q794N_rd_d8_q809l
import Theorems.hex_00.hex_01.Thm_Q794N_sh_of_q809l

section
-- module Solutions.Q809L.Q772.Common
/-!
# q771: determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

/-! ## Instruction fetch from `ImageLoaded` -/

theorem len_fileBytes (o n : Nat) : (fileBytes o n).length = n := by
  simp [fileBytes]

theorem getD_fileBytes (o n i : Nat) (h : i < n) :
    (fileBytes o n).getD i 0#8 = scriptElfAt (o + i) := by
  unfold fileBytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

theorem fetch (prog : Program) {m : Memory} (hc : Code m) (a : BitVec 64) (o : Nat)
    (ha : a = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) :
    prog.fetchMem m a = decode (word o) := by
  have e : a.toNat = 0x1001000 + o := by rw [ha, BitVec.toNat_ofNat]; omega
  have key : ∀ j, j < 4 → m.perm (a + BitVec.ofNat 64 j) = some ⟨true, false, true⟩ ∧
      m.read8 (a + BitVec.ofNat 64 j) = scriptElfAt (o + j) := by
    intro j hj
    have := hc (o + j) (by omega)
    have e' : a + BitVec.ofNat 64 j = 0x1001000#64 + BitVec.ofNat 64 (o + j) := by
      rw [ha, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc]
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
  have hread : m.read32 a = word o := by
    unfold Mem.read32 word
    simp only []
    rw [e0]
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
      show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, k0.2, k1.2, k2.2, k3.2]
  unfold CpuProgram.fetchMem
  rw [e, if_neg (by omega), hexec, hread]
  rfl

end Q772
end

section
-- module Solutions.Q809L.Q772.Exec
/-!
# q771: lockstep symbolic execution of two runs

`Reach k s₀ S Q`: the two states `S false`, `S true` run, with the same effect trace `tr` (free of
`.varTime`), to states satisfying `Q`, passing through no stop state of the calls entered at `s₀`.
Both relational and functional clauses of a `CtRun` follow (`ctTraceEquiv_of_clean`).
-/

open Arm64 ChachaPolyCt

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem not_inMain_of (o : Nat) (pcv : BitVec 64) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) : ¬ InMain pcv := by
  subst ha
  unfold InMain
  rw [BitVec.toNat_ofNat]
  omega

/-- One instruction, the same in both runs, with the same effects. -/
theorem step (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect) (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (he : ∀ b, instEffects (S b) (f b (S b)) i = eff) (hc : Clean eff)
    (h : Reach k s₀ (fun b => f b (S b)) Q)
    (hspf : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (f b (S b)).sp.toNat ≤ (s₀ b).sp.toNat := by
      intro b h; exact h) : Reach k s₀ S Q := by
  intro hS
  obtain ⟨tr, S', hr, hcl, hq⟩ := h (fun b => hspf b (hS b))
  have hf : ∀ b, (kernelProgram k).fetchMem (S b).mem (S b).pc = some i := by
    intro b
    rw [hpc b, fetch _ (hg b).1 pcv o ha ho.1 h4, hdec]
  refine ⟨(.pc pcv :: eff) ++ tr, S', fun b => ?_, ?_, hq⟩
  · have hstep : Step (kernelProgram k) (S b) (f b (S b)) := by
      rw [← hx b]; exact Step.exec (hg b).2.1 (hf b) hi
    have e : stepEffects (kernelProgram k) (S b) (f b (S b)) = .pc pcv :: eff := by
      unfold stepEffects
      rw [hf b]
      simp only [he b, hpc b]
    rw [← e]
    have ncs : ¬ CallStop (s₀ b) (S b) := by
      rintro (⟨-, h1, -⟩ | ⟨c, h1⟩ | ⟨c, h1⟩)
      · rw [hpc b] at h1; exact hra b h1
      · rw [(hg b).2.1] at h1; cases h1
      · rw [(hg b).2.1] at h1; cases h1
    refine ⟨.step ncs hstep (hr b).1, .step ?_ hstep (hr b).2⟩
    rintro (h1 | h1 | h1)
    · exact ncs h1
    · exact absurd (hS b) (Nat.not_le.mpr h1)
    · rw [hpc b] at h1; exact not_inMain_of o pcv ha ho h1
  · intro e he'
    rw [List.cons_append, List.mem_cons, List.mem_append] at he'
    rcases he' with rfl | h | h
    · rfl
    · exact hc e h
    · exact hcl e h

/-! ## Register-only and control-flow instructions -/

/-! ## Loads and stores -/

end Q772
end

section
-- module Solutions.Q809L.Q772.Wrote
open Arm64 ChachaPolyCt

namespace Q772

theorem isRw_congr {m m' : Memory} {a : BitVec 64}
    (h : m'.perm a = m.perm a ∧ m'.vmMeta a = m.vmMeta a) (hm : IsRw m a) : IsRw m' a := by
  refine ⟨h.1.trans hm.1, ?_⟩
  obtain ⟨hp, hv⟩ := h
  obtain ⟨hp0, h2⟩ := hm
  unfold Mem.perm at hp hp0
  unfold Mem.vmMeta at hv
  unfold Mem.metaReadable at h2 ⊢
  rcases hc : m.cells a with _ | ⟨_ | ⟨p0, v0⟩, b0⟩ <;> rw [hc] at hp hp0 hv h2 <;> simp at hp0
  rcases hc' : m'.cells a with _ | ⟨_ | ⟨p1, v1⟩, b1⟩ <;> rw [hc'] at hp hv <;> simp at hp hv
  simp only [] at h2 ⊢
  rw [hv]; exact h2


theorem Wrote.mono {A B : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m')
    (s : ∀ x, A x → B x) : Wrote B m m' :=
  ⟨h.perm, h.vm, fun x hx => h.rd x (fun a => hx (s x a))⟩

theorem Wrote.isRw {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    (hx : IsRw m x) : IsRw m' x := isRw_congr ⟨h.perm x, h.vm x⟩ hx


end Q772
end

section
-- module Solutions.Q809L.Q772.HChacha
/-!
# q772: `CRYPTO_hchacha20` (M10)
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Blocks that never touch `x8` -/

/-! ## The carry of `cmp x8, #18` -/

/-! ## Reading a word of bytes -/

theorem rb_get (m : Memory) (a : BitVec 64) (n j : Nat) (h : j < n) :
    (readBytes m a n)[j]! = m.read8 (a + BitVec.ofNat 64 j) := by
  unfold readBytes
  rw [getElem!_pos _ j (by simpa using h)]
  simp

theorem leWord_rb (m : Memory) (a : BitVec 64) (n i : Nat) (h : 4 * i + 3 < n) :
    leWord (readBytes m a n) i = m.read32 (a + BitVec.ofNat 64 (4 * i)) := by
  unfold leWord Mem.read32
  rw [rb_get _ _ _ _ h, rb_get _ _ _ _ (by omega), rb_get _ _ _ _ (by omega),
    rb_get _ _ _ _ (by omega)]
  have e : ∀ c : Nat, a + BitVec.ofNat 64 (4 * i + c) = a + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 c :=
    fun c => by rw [BitVec.ofNat_add, BitVec.add_assoc]
  rw [e 3, e 2, e 1]
  simp only [BitVec.add_zero]
  generalize m.read8 (a + BitVec.ofNat 64 (4 * i) + 3#64) = b3
  generalize m.read8 (a + BitVec.ofNat 64 (4 * i) + 2#64) = b2
  generalize m.read8 (a + BitVec.ofNat 64 (4 * i) + 1#64) = b1
  generalize m.read8 (a + BitVec.ofNat 64 (4 * i)) = b0
  show b3 ++ (b2 ++ (b1 ++ b0)) = b3 ++ b2 ++ b1 ++ b0
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_append]
  repeat' split
  all_goals first
    | rfl
    | omega
    | congr 1; omega

theorem readable_congr {m m' : Memory} {a : BitVec 64}
    (hp : m'.perm a = m.perm a) (hv : m'.vmMeta a = m.vmMeta a) (h : IsReadable m a) :
    IsReadable m' a := by
  obtain ⟨⟨q, hq, hr⟩, hx⟩ := h
  refine ⟨⟨q, hp.trans hq, hr⟩, ?_⟩
  unfold Mem.metaReadable at hx ⊢
  unfold Mem.perm at hp hq
  unfold Mem.vmMeta at hv
  rcases h1 : m.cells a with _ | ⟨_ | ⟨p1, v1⟩, b1⟩ <;>
    rcases h2 : m'.cells a with _ | ⟨_ | ⟨p2, v2⟩, b2⟩ <;>
    rw [h1] at hx hp hv hq <;> rw [h2] at hp hv <;> simp at hp hv hq ⊢
  all_goals simp_all

end Q772
end

section
-- module Solutions.Q809L.Q772.PolyStep
/-!
# q772 Poly1305: symbolic execution in a canonical state form
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem good_mk {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw} (hc : ∀ b, Code (V b).m)
    (pc : BitVec 64) : Good (fun b => mk (E b) (V b) pc) :=
  fun b => ⟨hc b, hR.status b, hR.dit b⟩

theorem kstep {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw} (W : Bool → Vw)
    (pcv pc' : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect)
    (hdec : decode (word o) = some i) (hc : ∀ b, Code (V b).m)
    (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (mk (E b) (V b) pcv) = mk (E b) (W b) pc')
    (he : ∀ b, instEffects (mk (E b) (V b) pcv) (mk (E b) (W b) pc') i = eff)
    (hcl : Clean eff)
    (h : Reach k s₀ (fun b => mk (E b) (W b) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16)
    (hspf : ∀ b, (V b).sp.toNat ≤ (s₀ b).sp.toNat → (W b).sp.toNat ≤ (s₀ b).sp.toNat := by
      intro b h; first | exact h | (subst_vars; exact h)) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q :=
  step (S := fun b => mk (E b) (V b) pcv) pcv o i eff (fun b _ => mk (E b) (W b) pc') hdec ha ho
    h4 hi (good_mk hR hc pcv) (fun _ => rfl) hra hx he hcl h hspf

/-! ## Register instructions

Each is stated as a new value of one register. -/

theorem subc64 (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp only [if_true, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_not, BitVec.toNat_sub]
  have := a.isLt; have := b.isLt
  omega

/-! ## Memory instructions with a general-purpose base register (not `sp`) -/

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyRep
/-!
# q772 Poly1305: the representation predicate

The layout of BoringSSL's `poly1305_state_st` at the first 64-byte-aligned address of the 512-byte
buffer: limbs `r` (bytes 0–19), `s = 5r` (20–35), `h` (36–55), `buf` (56–71), `buf_used` (72–79)
and the last 16 key bytes (80–95). (The same predicate as the earlier `Poly1305BoringsslV2.Rep`.)
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

namespace Q772.Poly

/-! ## Slices of memory -/

theorem len_rb (m : Memory) (a : BitVec 64) (n : Nat) : (readBytes m a n).length = n := by
  simp [readBytes]

theorem toNat_append' {n k : Nat} (x : BitVec n) (y : BitVec k) :
    (x ++ y).toNat = 2 ^ k * x.toNat + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  rw [Nat.mul_comm]

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyInit
/-!
# q772: `CRYPTO_poly1305_init` meets its contract with the representation `Q772.Poly.Rep`
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

set_option maxRecDepth 100000

namespace Q772.Poly

theorem canRead_of {m : Memory} : ∀ (n : Nat) (a : BitVec 64),
    (∀ i, i < n → IsReadable m (a + BitVec.ofNat 64 i)) → m.canRead a n = true := by
  have key : ∀ (n : Nat) (a : BitVec 64), (∀ i, i < n → IsReadable m (a + BitVec.ofNat 64 i)) →
      m.allPerm (·.r) a n = true ∧ m.allMetaReadable a n = true := by
    intro n
    induction n with
    | zero => intro a _; exact ⟨rfl, rfl⟩
    | succ n ih =>
      intro a h
      have h0 : IsReadable m a := by simpa using h 0 (by omega)
      have ih' := ih (a + 1#64) (fun i hi => by
        have := h (i + 1) (by omega)
        rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
          ← BitVec.ofNat_add, Nat.add_comm 1 i])
      obtain ⟨⟨p, hp, hr⟩, hm⟩ := h0
      refine ⟨?_, ?_⟩
      · unfold Mem.allPerm
        rw [hp, ih'.1]
        simp only [Bool.and_true]
        exact hr
      · unfold Mem.allMetaReadable
        rw [hm, ih'.2]
        rfl
  intro n a h
  unfold Mem.canRead
  rw [(key n a h).1, (key n a h).2]
  rfl

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyBlkCall
/-!
# q772 Poly1305: a call of the internal `poly1305_update` (`0x1006390`) on whole blocks
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem alSp (E : State) (V : Vw) (pc off : BitVec 64) (h : (V.sp &&& 0b1111#64) = 0#64) :
    checkAddrSPAligned (mk E V pc) (.Offset .sp off) = true := by
  show ((V.sp &&& 0b1111#64) == 0#64) = true
  rw [h]; rfl

end Q772.Poly
end

section
-- module Solutions.Q809L.Q783.ChNohwBase
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q783 `ChaCha20_ctr32_nohw`: instruction steps in the `Vw`/`mk` style
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Register-only instructions as data -/

/-! ## Memory instructions -/

theorem kldpX {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (d1 d2 n : BitVec 5) (off ea : BitVec 64)
    (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset (.gpr n) off)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false) (hn : (n == 31#5) = false)
    (hea : ∀ b, (V b).r n + off = ea)
    (hr1 : ∀ b, (V b).m.canRead ea 8 = true) (hr2 : ∀ b, (V b).m.canRead (ea + 8#64) 8 = true)
    (hv1 : ∀ b, (V b).m.read64 ea = v1 b) (hv2 : ∀ b, (V b).m.read64 (ea + 8#64) = v2 b)
    (h : Reach k s₀ (fun b => mk (E b) (setR (setR (V b) d1 (v1 b)) d2 (v2 b)) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have hev : ∀ b, evalAddrMode (mk (E b) (V b) pcv) (.Offset (.gpr n) off) = (ea, none) := by
    intro b
    have hr : (mk (E b) (V b) pcv).readReg64 (.gpr n) = (V b).r n := r64_q809l _ _ _ n hn
    simp only [evalAddrMode, hr, hea b]
  have hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) (.Offset (.gpr n) off) = true :=
    fun _ => rfl
  have c1 : ∀ b, (mk (E b) (V b) pcv).mem.canRead ea 8 = true := hr1
  have c2 : ∀ b, (mk (E b) (V b) pcv).mem.canRead (ea + 8#64) 8 = true := hr2
  have rs : ∀ b (a : BitVec 64), (mk (E b) (V b) pcv).mem.readSized .X64 false a
      = (V b).m.read64 a := fun _ _ => rfl
  refine kstep hR _ pcv pc' o _ [.memRead ea 8, .memRead (ea + 8#64) 8] hdec hc hra
    (fun b => ?_) (fun b => ?_) (clean_read2_q809l _ _ _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, execLdp, hal b, hev b, MemWidth.bytes, c1 b, c2 b, Bool.not_true,
      Bool.false_eq_true, if_false, Bool.and_self, rs b, hv1 b, hv2 b, CpuState.writeReg,
      CpuState.writeReg64, CpuState.advancePC, h1, h2, hpc]
    rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, hev b, pairMemWidth, MemWidth.bytes, c1 b,
      c2 b, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

/-! ## Other register and control instructions -/

theorem ex_subsp (E : State) (V : Vw) (pc : BitVec 64) (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .SUB .sp .sp imm false) (mk E V pc)
      = mk E (setSp V (V.sp - imm.zeroExtend 64)) (pc + 4#64) := by
  have r : (mk E V pc).readReg .W64 .sp = V.sp := rfl
  simp only [execInstPure, execAddSubImm, r, evalAddSub, Bool.false_eq_true, if_false, if_true,
    subc64]
  rfl

end Q783.ChN
end

section
-- module Solutions.Q809L.Q783.ChNohwSpec
/-!
# q783 `ChaCha20_ctr32_nohw`: words, bytes and the RFC 8439 encryption
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

theorem toNat_pk (a b : BitVec 32) : (pk a b).toNat = a.toNat + 2 ^ 32 * b.toNat := by
  unfold pk
  rw [toNat_append']
  omega

theorem read64_pk (m : Memory) (a : BitVec 64) : m.read64 a = pk (m.read32 a) (m.read32 (a + 4#64)) := by
  unfold Mem.read64 Mem.read32 pk
  simp only [BitVec.add_zero]
  rw [show a + 4#64 + 1#64 = a + 5#64 by rw [BitVec.add_assoc]; rfl,
    show a + 4#64 + 2#64 = a + 6#64 by rw [BitVec.add_assoc]; rfl,
    show a + 4#64 + 3#64 = a + 7#64 by rw [BitVec.add_assoc]; rfl]
  generalize m.read8 a = b0
  generalize m.read8 (a + 1#64) = b1
  generalize m.read8 (a + 2#64) = b2
  generalize m.read8 (a + 3#64) = b3
  generalize m.read8 (a + 4#64) = b4
  generalize m.read8 (a + 5#64) = b5
  generalize m.read8 (a + 6#64) = b6
  generalize m.read8 (a + 7#64) = b7
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append]
  repeat' split
  all_goals first
    | rfl
    | omega
    | congr 1; omega

/-! ## The encryption, one block at a time -/

end Q783.ChN
end

section
-- module Solutions.Q809L.Q783.ChNohwEpi
/-!
# q783 `ChaCha20_ctr32_nohw`: the context, the frame and the two epilogues
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem Cx.code' (X : Cx E F lo out inp n) {b : Bool} {m : Memory}
    (w : Wrote (Ar F lo out n) (E b).mem m) : Code m :=
  code_wrote_q809l (X.code b) w (fun x hx => by
    rcases hx with h | h
    · exact X.rwo b x h
    · exact X.srw b x h)

end

end Q783.ChN
end

section
-- module Solutions.Q809L.Q783.ChNohwTail
/-!
# q783 `ChaCha20_ctr32_nohw`: the loop invariants and the tail (`0x10092c4`)

Both are stated on register and stack contents only (`LH`, `TL`), so the NEON function, which
branches to `0x1009018` (at `0x100ab34`) and to `0x10092c4` (at `0x10098d0`), can reuse them.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem initState_eq (K N : List (BitVec 8)) (c : BitVec 32) : initState K c N =
    [0x61707865#32, 0x3320646e#32, 0x79622d32#32, 0x6b206574#32, leWord K 0, leWord K 1, leWord K 2,
      leWord K 3, leWord K 4, leWord K 5, leWord K 6, leWord K 7, c, leWord N 0, leWord N 1,
      leWord N 2] := rfl

end Q783.ChN
end

section
-- module Solutions.Q809L.Q783.ChNohwPro
/-!
# q783 `ChaCha20_ctr32_nohw`: the prologue (`0x1008fe0 .. 0x1009014`)
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q783.ChN

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-- A doubleword of a byte buffer as two little-endian words. -/
theorem pkw (m : Memory) (a : BitVec 64) (len j : Nat) (h : 8 * j + 8 ≤ len) :
    m.read64 (a + BitVec.ofNat 64 (8 * j)) =
      pk (leWord (readBytes m a len) (2 * j)) (leWord (readBytes m a len) (2 * j + 1)) := by
  rw [read64_pk, leWord_rb _ _ _ _ (by omega), leWord_rb _ _ _ _ (by omega), Cx.fadd_q809l,
    show 4 * (2 * j) = 8 * j by omega, show 4 * (2 * j + 1) = 8 * j + 4 by omega]

theorem rod_perm : (scriptImg.segments[0]'(by decide +kernel)).perm ≠ Perm.rw ∧
    (scriptImg.segments[0]'(by decide +kernel)).perm.r = true := by decide +kernel

end Q783.ChN
end

section
-- module Solutions.Q809L.Q794N.Vec
/-!
# q794n: 128-bit vector registers as four 32-bit lanes

`ln x j` is lane `j` of `x`, `P4 a b c d` the vector with lanes `a b c d`. The vector operations of
`ChaCha20_ctr32_neon` / `ChaCha20_512_neon` in lane form, and their `execInstPure` equations on the
`Vw`/`mk` view.
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

theorem toNat_P4 (a b c d : BitVec 32) :
    (P4 a b c d).toNat = a.toNat + 2 ^ 32 * b.toNat + 2 ^ 64 * c.toNat + 2 ^ 96 * d.toNat := by
  simp only [P4, toNat_append']; omega

theorem toNat_ln (x : BitVec 128) (j : Nat) : (ln x j).toNat = x.toNat / 2 ^ (32 * j) % 2 ^ 32 := by
  simp [ln, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

@[simp] theorem ln_P4_0 (a b c d : BitVec 32) : ln (P4 a b c d) 0 = a := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_ln, toNat_P4]
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  norm_num; omega
@[simp] theorem ln_P4_1 (a b c d : BitVec 32) : ln (P4 a b c d) 1 = b := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_ln, toNat_P4]
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  norm_num; omega
@[simp] theorem ln_P4_2 (a b c d : BitVec 32) : ln (P4 a b c d) 2 = c := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_ln, toNat_P4]
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  norm_num; omega
@[simp] theorem ln_P4_3 (a b c d : BitVec 32) : ln (P4 a b c d) 3 = d := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_ln, toNat_P4]
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  norm_num; omega

/-! ## Lane extraction from the semantics' masks and shifts -/

/-! ## The lane-wise operations -/

/-! ## `execInstPure` in lane form -/

end Q794N
end

section
-- module Solutions.Q809L.Q794N.VMem
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: `ld1`/`st1` (multiple structures, `.4s`/`.16b`, 128-bit registers) on the `Vw` view
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem loadRegs_mk (m : Memory) (k : Nat) : ∀ (vt : BitVec 5) (ea : BitVec 64) (E : State) (V : Vw)
    (pc : BitVec 64), simdLoadRegs .Q128 m k vt ea (mk E V pc) = mk E ⟨V.r, V.sp, V.ps, V.m, ldv m k vt ea V.v⟩ pc := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro vt ea E V pc
    show simdLoadRegs .Q128 m k (vt + 1#5) (ea + BitVec.ofNat 64 16) ((mk E V pc).writeVReg128 vt (m.read128 ea)) = _
    exact ih (vt + 1#5) (ea + BitVec.ofNat 64 16) E ⟨V.r, V.sp, V.ps, V.m, vupd V.v vt (m.read128 ea)⟩ pc

/-- `ld1 {vt..}, [xn]` / `ld1 {vt..}, [xn], #16k`. -/
theorem kld1 {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (size : BitVec 2) (nr : Nat) (n vt : BitVec 5) (post : Bool) (ea : BitVec 64)
    (hdec : decode (word o) = some (.simdLdSt1Multi true true size nr (.gpr n) post 31#5 vt))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hn : (n == 31#5) = false) (hea : ∀ b, (V b).r n = ea)
    (hr : ∀ b, (V b).m.canRead ea (nr * 16) = true)
    (h : Reach k s₀ (fun b => mk (E b) ⟨if post then Poly.set (V b).r n (ea + BitVec.ofNat 64 (nr * 16)) else (V b).r,
      (V b).sp, (V b).ps, (V b).m, ldv (V b).m nr vt ea (V b).v⟩ pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have rr : ∀ b, (mk (E b) (V b) pcv).readReg64 (.gpr n) = ea := fun b => by
    rw [← hea b]; exact r64_q809l _ _ _ n hn
  refine kstep hR _ pcv pc' o _ [.memRead ea (nr * 16)] hdec hc hra (fun b => ?_) (fun b => ?_)
    (clean_read_q809l _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, checkRegSPAligned, Bool.not_true, Bool.false_eq_true, if_false, rr b,
      SimdMemSize.ofQ, if_true, SimdMemSize.bytes]
    rw [show (mk (E b) (V b) pcv).mem = (V b).m from rfl, hr b]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    rw [loadRegs_mk]
    cases post
    · simp only [Bool.false_eq_true, if_false]; subst hpc; rfl
    · simp only [if_true, beq_self_eq_true, CpuState.writeReg64, hn, Bool.false_eq_true, if_false]
      subst hpc; rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, checkRegSPAligned, Bool.not_true, Bool.false_eq_true,
      if_false, rr b, SimdMemSize.ofQ, SimdMemSize.bytes]
    rw [show (mk (E b) (V b) pcv).mem = (V b).m from rfl, hr b]
    rfl

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Setup
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: the 256-byte path's setup (`0x100938c .. 0x10093bc`), into the loop head `0x10093c0`
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-- `ld1 {vt..}, [xn]` (no write-back; any `Rm` field). -/
theorem kld1n {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (size : BitVec 2) (nr : Nat) (n vt rm : BitVec 5) (ea : BitVec 64)
    (hdec : decode (word o) = some (.simdLdSt1Multi true true size nr (.gpr n) false rm vt))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hn : (n == 31#5) = false) (hea : ∀ b, (V b).r n = ea)
    (hr : ∀ b, (V b).m.canRead ea (nr * 16) = true)
    (h : Reach k s₀ (fun b => mk (E b) ⟨(V b).r, (V b).sp, (V b).ps, (V b).m, ldv (V b).m nr vt ea (V b).v⟩ pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have rr : ∀ b, (mk (E b) (V b) pcv).readReg64 (.gpr n) = ea := fun b => by
    rw [← hea b]; exact r64_q809l _ _ _ n hn
  refine kstep hR _ pcv pc' o _ [.memRead ea (nr * 16)] hdec hc hra (fun b => ?_) (fun b => ?_)
    (clean_read_q809l _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, checkRegSPAligned, Bool.not_true, Bool.false_eq_true, if_false, rr b,
      SimdMemSize.ofQ, if_true, SimdMemSize.bytes]
    rw [show (mk (E b) (V b) pcv).mem = (V b).m from rfl, hr b]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    rw [loadRegs_mk]
    subst hpc; rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, checkRegSPAligned, Bool.not_true, Bool.false_eq_true,
      if_false, rr b, SimdMemSize.ofQ, SimdMemSize.bytes]
    rw [show (mk (E b) (V b) pcv).mem = (V b).m from rfl, hr b]
    rfl

theorem rd128_P4 (m : Memory) (a : BitVec 64) : m.read128 a =
    P4 (m.read32 a) (m.read32 (a + 4#64)) (m.read32 (a + 8#64)) (m.read32 (a + 8#64 + 4#64)) := by
  apply BitVec.eq_of_toNat_eq
  unfold Mem.read128
  rw [toNat_append', read64_pk m (a + 8#64), read64_pk m a, toNat_pk, toNat_pk, toNat_P4]
  omega

/-- A 16-byte load from a byte buffer as four little-endian words. -/
theorem rd128_lw (m : Memory) (a : BitVec 64) (len c : Nat) (h : c + 16 ≤ len) (hc : c % 4 = 0) :
    m.read128 (a + BitVec.ofNat 64 c) = P4 (leWord (readBytes m a len) (c / 4))
      (leWord (readBytes m a len) (c / 4 + 1)) (leWord (readBytes m a len) (c / 4 + 2))
      (leWord (readBytes m a len) (c / 4 + 3)) := by
  rw [rd128_P4, leWord_rb _ _ _ _ (by omega), leWord_rb _ _ _ _ (by omega),
    leWord_rb _ _ _ _ (by omega), leWord_rb _ _ _ _ (by omega)]
  have g : ∀ x y : Nat, x = y → m.read32 (a + BitVec.ofNat 64 x) = m.read32 (a + BitVec.ofNat 64 y) :=
    fun x y h => by rw [h]
  simp only [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    Cx.fadd_q809l]
  rw [g c (4 * (c / 4)) (by omega), g (c + 4) (4 * (c / 4 + 1)) (by omega), g (c + 8) (4 * (c / 4 + 2)) (by omega),
    g (c + 8 + 4) (4 * (c / 4 + 3)) (by omega)]

theorem rd128_lw0 (m : Memory) (a : BitVec 64) (len : Nat) (h : 16 ≤ len) :
    m.read128 a = P4 (leWord (readBytes m a len) 0)
      (leWord (readBytes m a len) 1) (leWord (readBytes m a len) 2)
      (leWord (readBytes m a len) 3) := by
  have := rd128_lw m a len 0 h rfl
  rwa [show a + BitVec.ofNat 64 0 = a by simp] at this

theorem rd128_congr {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a)
    (x : BitVec 64) (hx : ∀ i, i < 16 → P (x + BitVec.ofNat 64 i)) : m'.read128 x = m.read128 x := by
  unfold Mem.read128
  rw [Q772.read64_congr_q809l h x (fun i hi => hx i (by omega)),
    Q772.read64_congr_q809l h (x + 8#64) (fun i hi => by rw [Cx.fadd_q809l 8 i x]; exact hx _ (by omega))]

/-- The rodata bytes from `0x1000440`: the ChaCha constants and the NEON `one`. -/
theorem rod32 (s : State) (h : ImageLoaded s) (i : Nat) (hi : i < 32) :
    s.mem.read8 (0x1000440#64 + BitVec.ofNat 64 i) = scriptElfAt (0x440 + i) ∧
      s.mem.perm (0x1000440#64 + BitVec.ofNat 64 i) = some (scriptImg.segments[0]'(by decide +kernel)).perm ∧
      s.mem.metaReadable (0x1000440#64 + BitVec.ofNat 64 i) = true := by
  have hr : (scriptImg.segments[0]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[0]'(by decide +kernel)).bytes = fileBytes 0 0x1000 := rfl
  have := h.1 _ hr rfl (0x440 + i) (by rw [hb, len_fileBytes]; omega)
  have e : (scriptImg.segments[0]'(by decide +kernel)).start + BitVec.ofNat 64 (0x440 + i)
      = 0x1000440#64 + BitVec.ofNat 64 i := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
  rw [e, hb, getD_fileBytes _ _ _ (by omega), Nat.zero_add] at this
  exact ⟨this.2.2, this.1, this.2.1⟩

theorem rod_rb32 (s : State) (h : ImageLoaded s) : readBytes s.mem 0x1000440#64 32 = rodL := by
  unfold readBytes rodL
  exact List.map_congr_left fun i hi => (rod32 s h i (List.mem_range.mp hi)).1

theorem rod_w : leWord rodL 0 = 0x61707865#32 ∧ leWord rodL 1 = 0x3320646e#32 ∧
    leWord rodL 2 = 0x79622d32#32 ∧ leWord rodL 3 = 0x6b206574#32 ∧
    leWord rodL 4 = 1#32 ∧ leWord rodL 5 = 0#32 ∧ leWord rodL 6 = 0#32 ∧ leWord rodL 7 = 0#32 := by
  decide +kernel

theorem rows_P4 (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 : BitVec 32) :
    rows (P4 a0 a1 a2 a3) (P4 b0 b1 b2 b3) (P4 c0 c1 c2 c3) (P4 d0 d1 d2 d3) =
      [a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3, d0, d1, d2, d3] := by
  simp [rows]

theorem vadd_P4 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 32) :
    vadd (P4 a0 a1 a2 a3) (P4 b0 b1 b2 b3) = P4 (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) := by
  simp [vadd]

theorem vshl_one : vshl (P4 1#32 0#32 0#32 0#32) 2 = P4 4#32 0#32 0#32 0#32 := by
  simp only [vshl, ln_P4_0, ln_P4_1, ln_P4_2, ln_P4_3]; rfl

end Q794N
end

section
-- module Solutions.Q809L.Q794N.SMem
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: `stp`/`str`/`ldp` of SIMD registers at `[sp, #off]`
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem evSp (E : State) (V : Vw) (pc off ea : BitVec 64) (h : V.sp + off = ea) :
    evalAddrMode (mk E V pc) (.Offset .sp off) = (ea, none) := by
  have hr : (mk E V pc).readReg64 .sp = V.sp := rfl
  simp only [evalAddrMode, hr, h]

/-- `str q_t, [sp, #off]`. -/
theorem kstrQ {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (t : BitVec 5) (off ea : BitVec 64) (m' : Bool → Memory)
    (hdec : decode (word o) = some (.strSimd .Q128 t (.Offset .sp off)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hsp : ∀ b, ((V b).sp &&& 0b1111#64) = 0#64) (hea : ∀ b, (V b).sp + off = ea)
    (hw1 : ∀ b, RwN (V b).m ea 16)
    (hm : ∀ b, m' b = (V b).m.write128 ea ((V b).v t))
    (h : Reach k s₀ (fun b => mk (E b) (setM (V b) (m' b)) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) (.Offset .sp off) = true :=
    fun b => alSp _ _ _ _ (hsp b)
  have c1 : ∀ b, (mk (E b) (V b) pcv).mem.canWrite ea 16 = true := fun b => canWrite_rw_q809l (hw1 b)
  refine kstep hR _ pcv pc' o _ [.memWrite ea 16] hdec hc hra
    (fun b => ?_) (fun b => ?_) (clean_write_q809l _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, hal b, evSp _ _ _ _ _ (hea b), SimdMemSize.bytes, c1 b, Bool.not_true,
      Bool.false_eq_true, if_false, hm b, hpc]
    rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, evSp _ _ _ _ _ (hea b), SimdMemSize.bytes, c1 b,
      Bool.not_true, Bool.false_eq_true, if_false]

/-- `stp d_t1, d_t2, [sp, #off]`. -/
theorem kstpD {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (t1 t2 : BitVec 5) (off ea : BitVec 64) (m' : Bool → Memory)
    (hdec : decode (word o) = some (.stpSimd .D64 t1 t2 (.Offset .sp off)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hsp : ∀ b, ((V b).sp &&& 0b1111#64) = 0#64) (hea : ∀ b, (V b).sp + off = ea)
    (hw1 : ∀ b, RwN (V b).m ea 8) (hw2 : ∀ b, RwN (V b).m (ea + 8#64) 8)
    (hm : ∀ b, m' b = ((V b).m.write64 ea (((V b).v t1).truncate 64)).write64 (ea + 8#64)
      (((V b).v t2).truncate 64))
    (h : Reach k s₀ (fun b => mk (E b) (setM (V b) (m' b)) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) (.Offset .sp off) = true :=
    fun b => alSp _ _ _ _ (hsp b)
  have c1 : ∀ b, (mk (E b) (V b) pcv).mem.canWrite ea 8 = true := fun b => canWrite_rw_q809l (hw1 b)
  have c2 : ∀ b, (mk (E b) (V b) pcv).mem.canWrite (ea + 8#64) 8 = true := fun b => canWrite_rw_q809l (hw2 b)
  refine kstep hR _ pcv pc' o _ [.memWrite ea 8, .memWrite (ea + 8#64) 8] hdec hc hra
    (fun b => ?_) (fun b => ?_) (clean_write2_q809l _ _ _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, hal b, evSp _ _ _ _ _ (hea b), SimdMemSize.bytes, c1 b, c2 b, Bool.not_true,
      Bool.false_eq_true, if_false, Bool.and_self, hm b, hpc]
    rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, evSp _ _ _ _ _ (hea b), SimdMemSize.bytes, c1 b,
      Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]
    rw [show (BitVec.ofNat 64 8 : BitVec 64) = 8#64 from rfl, c2 b]
    rfl

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Inv512
/-!
# q794n: invariants of the 512-byte loop

The loop keeps `sp = F - 128`: `G = F - 128` holds the rows `A, B, C` (and, during a pass, the
counter rows `D` of the first three NEON blocks); `F .. F + 64` the saved `d8 .. d15`.

The shared shape `Sh` is kept at a virtual view `shv out inp (rv E F) j m` (the frame as the
256-byte path keeps it) with only the memory real.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem inb' (a : BitVec 64) (len j : Nat) (h : a.toNat + len ≤ 2 ^ 64) (hj : j < len) :
    InBuf (a, len) (a + BitVec.ofNat 64 j) := by
  show a.toNat ≤ (a + BitVec.ofNat 64 j).toNat ∧ (a + BitVec.ofNat 64 j).toNat < a.toNat + len
  have := a.isLt
  rw [toNat_add_of_q809l a j (by omega)]
  omega

/-- `Sh` survives writes below the saved registers. -/
theorem sh_stk (X : Cx E F lo out inp n) (b : Bool) {key nonce P : List (BitVec 8)} {ctr : BitVec 32}
    {j : Nat} {R : Vw} {M M' : Memory}
    (h : Sh (E b) F lo out inp n key nonce P ctr j (shv out inp R j M)) (w : Wrote (Lo5 lo F) M M') :
    Sh (E b) F lo out inp n key nonce P ctr j (shv out inp R j M') := by
  have hon := X.on
  have hin := X.inn
  have fs := X.fsz
  refine ⟨⟨h.frm.x29, h.frm.sp, fun q hq => ?_, h.frm.r31, h.frm.v, h.frm.w.trans_q809l (w.mono fun a h => Or.inr h.1)⟩,
    h.x0, h.x1, h.lt, h.plen, h.nw, ?_, ?_⟩
  · rw [← h.frm.sv q hq]
    show M'.read64 _ = M.read64 _
    refine Q772.read64_congr_q809l (P := fun a => ¬ Lo5 lo F a) (fun a ha => w.rd a ha) _ (fun t ht => ?_)
    rintro ⟨-, h2⟩
    rw [Cx.fadd_q809l, toNat_add_of_q809l F _ (by omega)] at h2
    omega
  · rw [← h.outm]
    show readBytes M' _ _ = readBytes M _ _
    unfold readBytes
    refine List.map_congr_left fun t ht => w.rd _ fun hl => X.nso _ (inb' out n t hon ?_) hl.1
    have := h.lt; have := List.mem_range.mp ht; omega
  · rw [← h.inm]
    show readBytes M' _ _ = readBytes M _ _
    unfold readBytes
    refine List.map_congr_left fun t ht => w.rd _ fun hl => X.nsi _ ?_ hl.1
    have := h.lt
    have := List.mem_range.mp ht
    have e := toNat_add_of_q809l inp (64 * j) (by omega)
    rw [Cx.fadd_q809l]
    exact inb' inp n _ hin (by omega)

/-- Stack addresses of the 512-byte frame. -/
theorem gtn (hlo : 128 ≤ F.toNat) (c : Nat) (hc : c < 288) (fs : F.toNat + 160 < 2 ^ 64) :
    (F - 128#64 + BitVec.ofNat 64 c).toNat = F.toNat - 128 + c := by
  have e : (F - 128#64).toNat = F.toNat - 128 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  rw [toNat_add_of_q809l _ _ (by omega), e]

theorem gstk (X : Cx E F lo out inp n) (hlo : lo.toNat + 128 ≤ F.toNat) (c : Nat) (hc : c < 288) :
    stackBelow lo (F + 160#64) (F - 128#64 + BitVec.ofNat 64 c) := by
  have fs := X.fsz
  show lo.toNat ≤ _ ∧ _ < (F + BitVec.ofNat 64 160).toNat
  rw [gtn (by omega) c hc fs, toNat_add_of_q809l _ _ (by omega)]; omega

theorem gF (c : Nat) (hc : 128 ≤ c) : F - 128#64 + BitVec.ofNat 64 c = F + BitVec.ofNat 64 (c - 128) := by
  rw [show c = 128 + (c - 128) by omega, ← Cx.fadd_q809l, BitVec.sub_add_cancel, Nat.add_sub_cancel_left]

end

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Stk5
/-!
# q794n: 128-bit stack stores and loads of the 512-byte frame
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

theorem r8w128 (m : Memory) (a y : BitVec 64) (v : BitVec 128) (h : Off y a 16) :
    (m.write128 a v).read8 y = m.read8 y := by
  unfold Mem.write128
  have h1 : Off y a 8 := by unfold Off at h ⊢; omega
  have h2 : Off y (a + 8#64) 8 := by
    unfold Off at h ⊢
    rw [BitVec.toNat_sub] at h ⊢
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    have := a.isLt; have := y.isLt
    omega
  simp only []
  rw [read8_write64_off_q809l _ _ _ _ h2, read8_write64_off_q809l _ _ _ _ h1]

theorem rd128_w128 (m : Memory) (a : BitVec 64) (v : BitVec 128) : (m.write128 a v).read128 a = v := by
  unfold Mem.read128 Mem.write128
  simp only []
  have ap : Apart a 8 (a + 8#64) 8 := by
    intro i hi
    unfold Off
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    have := a.isLt
    rw [Nat.mod_eq_of_lt (a := i) (by omega)]
    omega
  rw [read64_write64_same_q809l, read64_write64_apart_q809l _ _ _ _ ap, read64_write64_same_q809l]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_append', BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have := v.isLt
  simp only [Nat.shiftRight_zero]
  omega

theorem wrote_w128 {A : BitVec 64 → Prop} {m : Memory} {a : BitVec 64} (v : BitVec 128)
    (ha : InSet A a 16) (h : RwN m a 16) : Wrote A m (m.write128 a v) := by
  unfold Mem.write128
  have w1 := Wrote.w64_q809l (A := A) (v.extractLsb' 0 64) (fun i hi => ha i (by omega)) (fun i hi => h i (by omega))
  refine w1.trans_q809l (Wrote.w64_q809l _ (fun i hi => ?_) (fun i hi => ?_))
  · rw [Cx.fadd_q809l 8 i]; exact ha _ (by omega)
  · rw [Cx.fadd_q809l 8 i]; exact w1.isRw (h _ (by omega))

theorem lb_lo5 {lo F a : BitVec 64} (h : Lb lo F a) : Lo5 lo F a := ⟨h.1, by have := h.2; omega⟩

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem glb (X : Cx E F lo out inp n) (hlo : lo.toNat + 128 ≤ F.toNat) (c : Nat) (hc : c < 128) :
    Lb lo F (F - 128#64 + BitVec.ofNat 64 c) :=
  ⟨gstk X hlo c (by omega), by rw [gtn (by omega) c (by omega) X.fsz]; omega⟩

theorem goff (X : Cx E F lo out inp n) (hlo : lo.toNat + 128 ≤ F.toNat) (x c : Nat) (hx : x < 288)
    (hc : c < 288) (h : c + 16 ≤ x ∨ x < c) :
    Off (F - 128#64 + BitVec.ofNat 64 x) (F - 128#64 + BitVec.ofNat 64 c) 16 := by
  unfold Off
  have fs := X.fsz
  rw [BitVec.toNat_sub, gtn (by omega) x hx fs, gtn (by omega) c hc fs]
  rcases h with h | h
  · rw [show 2 ^ 64 - (F.toNat - 128 + c) + (F.toNat - 128 + x) = 2 ^ 64 + (x - c) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- A stack quadword after a store to another stack quadword. -/
theorem g128 (X : Cx E F lo out inp n) (hlo : lo.toNat + 128 ≤ F.toNat) (m : Memory) (c x : Nat)
    (v : BitVec 128) (hx : x + 16 ≤ 288) (hc : c < 288) (h : c + 16 ≤ x ∨ x + 16 ≤ c) :
    (m.write128 (F - 128#64 + BitVec.ofNat 64 c) v).read128 (F - 128#64 + BitVec.ofNat 64 x) =
      m.read128 (F - 128#64 + BitVec.ofNat 64 x) :=
  rd128_congr (P := fun y => Off y (F - 128#64 + BitVec.ofNat 64 c) 16) (fun y hy => r8w128 m _ y v hy) _
    (fun t ht => by rw [gadd_q809l]; exact goff X hlo _ c (by omega) hc (by omega))

end

end Q794N
end

section
-- module Solutions.Q809L.Q794N.Set512
attribute [-simp] _root_.Q772.Poly.setR_ps
/-!
# q794n: the 512-byte path's setup (`0x1009a44 .. 0x1009a98`)

The frame `sub sp, sp, #0xc0`, the state loads, the rows `A, B, C` stored at `sp`, the counters
`D 2 .. D 5`, the step `4`, `d8..d15` saved at `F`, and `x2 - 512`: `O5` at block 0.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {Q : (Bool → State) → Prop}

theorem add27_ok : add27.all MI.ok = true := by decide +kernel
theorem setM5_ok : setM5.all MI.ok = true := by decide +kernel
theorem add27_s : MI.sops add27 = [] := rfl
theorem setM5_s : MI.sops setM5 = [] := rfl
theorem add27_v : MI.vops add27 = [.add 27 27 31] := by decide +kernel
theorem setM5_v : MI.vops setM5 = [.add 28 27 31, .add 29 28 31, .add 30 29 31, .shl 31 31 2] := by
  decide +kernel

theorem trunc_ex (x : BitVec 128) : x.truncate 64 = x.extractLsb' 0 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]


theorem addz0 (x : BitVec 64) : x + BitVec.ofNat 64 0 = x := by simp

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

theorem l5_ar {E0 m0 m : Memory} (w0 : Wrote (Ar F lo out n) E0 m0) (w : Wrote (Lo5 lo F) m0 m) :
    Wrote (Ar F lo out n) E0 m :=
  w0.trans_q809l (w.mono fun _ h => Or.inr h.1)

theorem l5q (X : Cx E F lo out inp n) (hlo : lo.toNat + 128 ≤ F.toNat) (b : Bool) {m0 m : Memory}
    (w0 : Wrote (Ar F lo out n) (E b).mem m0) (w : Wrote (Lo5 lo F) m0 m) (c : Nat) (hc : c + 16 ≤ 128)
    (v : BitVec 128) :
    Wrote (Lo5 lo F) m0 (m.write128 (F - 128#64 + BitVec.ofNat 64 c) v) :=
  w.trans_q809l (wrote_w128 v (fun t ht => by rw [gadd_q809l]; exact lb_lo5 (glb X hlo _ (by omega)))
    (w.rwN_q809l (grw_q809l X hlo b w0 c 16 (by omega))))

theorem l5qa (X : Cx E F lo out inp n) (hlo : lo.toNat + 128 ≤ F.toNat) (b : Bool) {m0 m : Memory}
    (w0 : Wrote (Ar F lo out n) (E b).mem m0) (w : Wrote (Lo5 lo F) m0 m) (v v' : BitVec 128) :
    Wrote (Lo5 lo F) m0 ((m.write128 (F - 128#64) v).write128 (F - 128#64 + 16#64) v') := by
  have := l5q X hlo b w0 (l5q X hlo b w0 w 0 (by omega) v) 16 (by omega) v'
  rwa [addz0] at this

theorem l5d (X : Cx E F lo out inp n) (b : Bool) {m0 m : Memory}
    (w0 : Wrote (Ar F lo out n) (E b).mem m0) (w : Wrote (Lo5 lo F) m0 m) (c : Nat) (hc : c + 8 ≤ 64)
    (v : BitVec 64) :
    Wrote (Lo5 lo F) m0 (m.write64 (F + BitVec.ofNat 64 c) v) := by
  have fs := X.fsz
  refine w.trans_q809l (Wrote.w64_q809l v (fun t ht => ?_) (w.rwN_q809l (X.frw_q809l w0 c 8 (by omega))))
  rw [Cx.fadd_q809l]
  refine ⟨X.stk _ (by omega), ?_⟩
  rw [toNat_add_of_q809l F _ (by omega)]; omega

theorem l5d2 (X : Cx E F lo out inp n) (b : Bool) {m0 m : Memory}
    (w0 : Wrote (Ar F lo out n) (E b).mem m0) (w : Wrote (Lo5 lo F) m0 m) (c : Nat) (hc : c + 16 ≤ 64)
    (v v' : BitVec 64) :
    Wrote (Lo5 lo F) m0 ((m.write64 (F + BitVec.ofNat 64 c) v).write64 (F + BitVec.ofNat 64 c + 8#64) v') := by
  rw [show F + BitVec.ofNat 64 c + 8#64 = F + BitVec.ofNat 64 (c + 8) from Cx.fadd_q809l c 8 F]
  exact l5d X b w0 (l5d X b w0 w c (by omega) v) (c + 8) (by omega) v'

theorem l5rd (X : Cx E F lo out inp n) (b : Bool) {m0 m : Memory}
    (w0 : Wrote (Ar F lo out n) (E b).mem m0) (w : Wrote (Lo5 lo F) m0 m) (c : Nat) (hc : c + 16 ≤ 64) :
    RwN m (F + BitVec.ofNat 64 c + 8#64) 8 := by
  rw [show F + BitVec.ofNat 64 c + 8#64 = F + BitVec.ofNat 64 (c + 8) from Cx.fadd_q809l c 8 F]
  exact w.rwN_q809l (X.frw_q809l w0 (c + 8) 8 (by omega))

/-- A low stack quadword after a store to the saved `d` registers. -/
theorem rq_w64 (X : Cx E F lo out inp n) (hlo : lo.toNat + 128 ≤ F.toNat) (m : Memory) (d : BitVec 64)
    (c x : Nat) (v : BitVec 64) (hd : d = F + BitVec.ofNat 64 c) (hc : c + 8 ≤ 64) (hx : x + 16 ≤ 128) :
    (m.write64 d v).read128 (F - 128#64 + BitVec.ofNat 64 x) =
      m.read128 (F - 128#64 + BitVec.ofNat 64 x) := by
  subst hd
  have fs := X.fsz
  refine rd128_congr (P := fun y => Off y (F + BitVec.ofNat 64 c) 8)
    (fun y hy => read8_write64_off_q809l m _ y v hy) _ (fun t ht => ?_)
  unfold Off
  rw [gadd_q809l, BitVec.toNat_sub, gtn (by omega) _ (by omega) fs, toNat_add_of_q809l F c (by omega),
    show 2 ^ 64 - (F.toNat + c) + (F.toNat - 128 + (x + t)) = 2 ^ 64 - (128 + c - (x + t)) by omega,
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem sub512 {n : Nat} (h : 512 ≤ n) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n - (0x200#12).zeroExtend 64 = BitVec.ofNat 64 (n - 64 * 0 - 512) := by
  apply BitVec.eq_of_toNat_eq
  have e : ((0x200#12).zeroExtend 64 : BitVec 64).toNat = 512 := rfl
  rw [BitVec.toNat_sub, e, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (show n - 64 * 0 - 512 < 2 ^ 64 by omega)]
  omega

/-- A low stack quadword after the eight `d` stores. -/
theorem rq_d8 (X : Cx E F lo out inp n) (hlo : lo.toNat + 128 ≤ F.toNat) (m : Memory)
    (u0 u1 u2 u3 u4 u5 u6 u7 : BitVec 64) (a : BitVec 64) (x : Nat) (hx : x + 16 ≤ 128)
    (ha : a = F - 128#64 + BitVec.ofNat 64 x) :
    ((((((((m.write64 (F + BitVec.ofNat 64 0) u0).write64 (F + BitVec.ofNat 64 0 + 8#64) u1).write64
      (F + BitVec.ofNat 64 16) u2).write64 (F + BitVec.ofNat 64 16 + 8#64) u3).write64
      (F + BitVec.ofNat 64 32) u4).write64 (F + BitVec.ofNat 64 32 + 8#64) u5).write64
      (F + BitVec.ofNat 64 48) u6).write64 (F + BitVec.ofNat 64 48 + 8#64) u7).read128 a = m.read128 a := by
  subst ha
  rw [rq_w64 X hlo _ _ (48 + 8) x _ (Cx.fadd_q809l 48 8 F) (by omega) hx, rq_w64 X hlo _ _ 48 x _ rfl (by omega) hx,
    rq_w64 X hlo _ _ (32 + 8) x _ (Cx.fadd_q809l 32 8 F) (by omega) hx, rq_w64 X hlo _ _ 32 x _ rfl (by omega) hx,
    rq_w64 X hlo _ _ (16 + 8) x _ (Cx.fadd_q809l 16 8 F) (by omega) hx, rq_w64 X hlo _ _ 16 x _ rfl (by omega) hx,
    rq_w64 X hlo _ _ (0 + 8) x _ (Cx.fadd_q809l 0 8 F) (by omega) hx, rq_w64 X hlo _ _ 0 x _ rfl (by omega) hx]

/-- The three rows stored below `F`. -/
theorem rq3 (X : Cx E F lo out inp n) (hlo : lo.toNat + 128 ≤ F.toNat) (m : Memory) (a b c : BitVec 128) :
    (((m.write128 (F - 128#64) a).write128 (F - 128#64 + 16#64) b).write128 (F - 128#64 + 32#64) c).read128
      (F - 128#64) = a ∧
    (((m.write128 (F - 128#64) a).write128 (F - 128#64 + 16#64) b).write128 (F - 128#64 + 32#64) c).read128
      (F - 128#64 + 16#64) = b ∧
    (((m.write128 (F - 128#64) a).write128 (F - 128#64 + 16#64) b).write128 (F - 128#64 + 32#64) c).read128
      (F - 128#64 + 32#64) = c := by
  have h1 := g128 X hlo ((m.write128 (F - 128#64 + BitVec.ofNat 64 0) a).write128 (F - 128#64 + BitVec.ofNat 64 16) b)
    32 0 c (by omega) (by omega) (by omega)
  have h2 := g128 X hlo (m.write128 (F - 128#64 + BitVec.ofNat 64 0) a) 16 0 b (by omega) (by omega) (by omega)
  have h3 := g128 X hlo ((m.write128 (F - 128#64 + BitVec.ofNat 64 0) a).write128 (F - 128#64 + BitVec.ofNat 64 16) b)
    32 16 c (by omega) (by omega) (by omega)
  simp only [addz0] at h1 h2 h3
  refine ⟨?_, ?_, rd128_w128 _ _ _⟩
  · rw [h1, h2, rd128_w128]
  · rw [h3, rd128_w128]

end

/-- Make the current state an opaque variable (with its defining equation), so the following steps
work on a small term. -/
theorem reach_gen {k : State → State} {s₀ E : Bool → State} {Q : (Bool → State) → Prop} {pc : BitVec 64}
    (V0 : Bool → Vw) (h : ∀ V : Bool → Vw, V = V0 → Reach k s₀ (fun b => mk (E b) (V b) pc) Q) :
    Reach k s₀ (fun b => mk (E b) (V0 b) pc) Q := h V0 rfl

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

set_option maxHeartbeats 8000000 in
theorem setup512_q809l_oai (X : Cx E F lo out inp n) (raN : RaOutN E) (key nce : BitVec 64) (ctr : BitVec 32)
    (himg : ∀ b, ImageLoaded (E b))
    (h512 : 512 ≤ n) (nw : ctr.toNat + (n + 63) / 64 ≤ 2 ^ 32)
    (hct : ∀ b, (E b).mem.read32 nce = ctr)
    (kb : key.toNat + 32 ≤ 2 ^ 64) (nb : nce.toNat + 16 ≤ 2 ^ 64)
    (krd : ∀ b a, InBuf (key, 32) a → IsReadable (E b).mem a)
    (nrd : ∀ b a, InBuf (nce, 16) a → IsReadable (E b).mem a)
    (kns : ∀ a, InBuf (key, 32) a → ¬ stackBelow lo (F + 160#64) a)
    (nns : ∀ a, InBuf (nce, 16) a → ¬ stackBelow lo (F + 160#64) a)
    (hlo : lo.toNat + 128 ≤ F.toNat)
    (V : Bool → Vw) (hV : ∀ b, PS (E b) F lo out inp n key nce (V b))
    (cont : ∀ W : Bool → Vw, (∀ b, O5 (E b) F lo out inp n (readBytes (E b).mem key 32)
      (readBytes (E b).mem (nce + 4#64) 12) (readBytes (E b).mem inp n) ctr 0 (W b)) →
      Reach k E (fun b => mk (E b) (W b) 0x1009a9c#64) Q) :
    Reach k E (fun b => mk (E b) (V b) 0x1009a44#64) Q := by
  have hR := X.hR
  have fs := X.fsz
  obtain ⟨S, hS⟩ : ∃ S : BitVec 64 → Prop, S = stackBelow lo (F + 160#64) := ⟨_, rfl⟩
  have w : ∀ b, Wrote S (E b).mem (V b).m := fun b => hS ▸ (hV b).w
  have w0 : ∀ b, Wrote (Ar F lo out n) (E b).mem (V b).m := fun b => (w b).mono fun a h => Or.inr (hS ▸ h)
  have cd : ∀ b, Code (V b).m := fun b => X.code' (w0 b)
  have inb : ∀ (a : BitVec 64) (len j : Nat), a.toNat + len ≤ 2 ^ 64 → j < len →
      InBuf (a, len) (a + BitVec.ofNat 64 j) := by
    intro a len j h hj
    show a.toNat ≤ (a + BitVec.ofNat 64 j).toNat ∧ (a + BitVec.ofNat 64 j).toNat < a.toNat + len
    have := a.isLt
    rw [toNat_add_of_q809l a j (by omega)]
    omega
  have Rk : ∀ b j, j < 32 → IsReadable (E b).mem (key + BitVec.ofNat 64 j) ∧ ¬ S (key + BitVec.ofNat 64 j) :=
    fun b j hj => ⟨krd b _ (inb key 32 j kb hj), by rw [hS]; exact kns _ (inb key 32 j kb hj)⟩
  have Rn : ∀ b j, j < 16 → IsReadable (E b).mem (nce + BitVec.ofNat 64 j) ∧ ¬ S (nce + BitVec.ofNat 64 j) :=
    fun b j hj => ⟨nrd b _ (inb nce 16 j nb hj), by rw [hS]; exact nns _ (inb nce 16 j nb hj)⟩
  have Rc : ∀ b j, j < 32 → IsReadable (E b).mem (0x1000440#64 + BitVec.ofNat 64 j) ∧
      ¬ S (0x1000440#64 + BitVec.ofNat 64 j) := fun b j hj => by
    obtain ⟨-, hp, hm⟩ := rod32 (E b) (himg b) j hj
    refine ⟨⟨⟨_, hp, rod_perm.2⟩, hm⟩, fun hs => ?_⟩
    have := (X.srw b _ (hS ▸ hs)).1
    rw [hp] at this
    exact rod_perm.1 (Option.some.inj this)
  have CR : ∀ b (a : BitVec 64) (c len : Nat), (∀ j, j < c + len → IsReadable (E b).mem (a + BitVec.ofNat 64 j) ∧
      ¬ S (a + BitVec.ofNat 64 j)) → (V b).m.canRead (a + BitVec.ofNat 64 c) len = true := fun b a c len h =>
    canRead_of len _ (fun i hi => by
      rw [Cx.fadd_q809l]; exact readable_congr ((w b).perm _) ((w b).vm _) (h (c + i) (by omega)).1)
  have R64 : ∀ b (a : BitVec 64) (c : Nat), (∀ j, j < c + 8 → IsReadable (E b).mem (a + BitVec.ofNat 64 j) ∧
      ¬ S (a + BitVec.ofNat 64 j)) → (V b).m.read64 (a + BitVec.ofNat 64 c) = (E b).mem.read64 (a + BitVec.ofNat 64 c) :=
    fun b a c h => Q772.read64_congr_q809l (P := fun a => ¬ S a) (fun a ha => (w b).rd a ha) _
      (fun i hi => by rw [Cx.fadd_q809l]; exact (h (c + i) (by omega)).2)
  have R128 : ∀ b (a : BitVec 64) (c : Nat), (∀ j, j < c + 16 → IsReadable (E b).mem (a + BitVec.ofNat 64 j) ∧
      ¬ S (a + BitVec.ofNat 64 j)) → (V b).m.read128 (a + BitVec.ofNat 64 c) = (E b).mem.read128 (a + BitVec.ofNat 64 c) :=
    fun b a c h => rd128_congr (P := fun a => ¬ S a) (fun a ha => (w b).rd a ha) _
      (fun i hi => by rw [Cx.fadd_q809l]; exact (h (c + i) (by omega)).2)
  have e0 : ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x := fun x => by simp
  have Gt : (F - 128#64).toNat = F.toNat - 128 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  -- sub sp, sp, #0xc0
  refine kpure_q809l hR (fun b => setSp (V b) (F - 128#64)) 0x1009a44#64 0x1009a48#64 0x8a44
    (.addSubImm .W64 .SUB .sp .sp 0x0c0#12 false) (by decide +kernel) cd (raN.at_q809l _)
    (fun b => by
      rw [Q783.ChN.ex_subsp, (hV b).sp]
      congr 2
      rw [show ((0x0c0#12).zeroExtend 64 : BitVec 64) = 192#64 from rfl]
      bv_omega) ?_
    (hspf := fun b h => by
      show (F - 128#64).toNat ≤ _
      rw [Gt, X.sp b, toNat_add_of_q809l F 160 (by omega)]
      omega)
  -- ldp x22, x23, [x5]
  refine kldpX hR 0x1009a48#64 0x1009a4c#64 0x8a48 22#5 23#5 5#5 0#64 (0x1000440#64 + BitVec.ofNat 64 0)
    (fun b => (E b).mem.read64 (0x1000440#64 + BitVec.ofNat 64 0))
    (fun b => (E b).mem.read64 (0x1000440#64 + BitVec.ofNat 64 8)) (by decide +kernel)
    cd (raN.at_q809l _) rfl rfl rfl (fun b => by simp only [setSp]; rw [(hV b).x5])
    (fun b => CR b _ 0 8 (fun j hj => Rc b j (by omega)))
    (fun b => by rw [Cx.fadd_q809l 0 8 0x1000440#64]; exact CR b _ 8 8 (fun j hj => Rc b j (by omega)))
    (fun b => R64 b _ 0 (fun j hj => Rc b j (by omega)))
    (fun b => by rw [Cx.fadd_q809l 0 8 0x1000440#64]; exact R64 b _ 8 (fun j hj => Rc b j (by omega))) ?_
  -- ld1 {v24.4s}, [x5], #16
  refine kld1 hR 0x1009a4c#64 0x1009a50#64 0x8a4c 2#2 1 5#5 24#5 true 0x1000440#64 (by decide +kernel)
    cd (raN.at_q809l _) rfl (fun b => by simp (config := { decide := true }) only [setR, setSp, if_false]; exact (hV b).x5)
    (fun b => by have := CR b 0x1000440#64 0 16 (fun j hj => Rc b j (by omega)); rwa [e0] at this) ?_
  -- ldp x24, x25, [x3]
  refine kldpX hR 0x1009a50#64 0x1009a54#64 0x8a50 24#5 25#5 3#5 0#64 (key + BitVec.ofNat 64 0)
    (fun b => (E b).mem.read64 (key + BitVec.ofNat 64 0))
    (fun b => (E b).mem.read64 (key + BitVec.ofNat 64 8)) (by decide +kernel)
    cd (raN.at_q809l _) rfl rfl rfl
    (fun b => by simp (config := { decide := true }) only [setR, setSp, Poly.set, if_true, if_false]; exact congrArg (· + _) (hV b).x3)
    (fun b => CR b _ 0 8 (fun j hj => Rk b j (by omega)))
    (fun b => by rw [Cx.fadd_q809l 0 8 key]; exact CR b _ 8 8 (fun j hj => Rk b j (by omega)))
    (fun b => R64 b _ 0 (fun j hj => Rk b j (by omega)))
    (fun b => by rw [Cx.fadd_q809l 0 8 key]; exact R64 b _ 8 (fun j hj => Rk b j (by omega))) ?_
  -- ldp x26, x27, [x3, #16]
  refine kldpX hR 0x1009a54#64 0x1009a58#64 0x8a54 26#5 27#5 3#5 0x10#64 (key + BitVec.ofNat 64 16)
    (fun b => (E b).mem.read64 (key + BitVec.ofNat 64 16))
    (fun b => (E b).mem.read64 (key + BitVec.ofNat 64 24)) (by decide +kernel)
    cd (raN.at_q809l _) rfl rfl rfl
    (fun b => by simp (config := { decide := true }) only [setR, setSp, Poly.set, if_true, if_false]; exact congrArg (· + _) (hV b).x3)
    (fun b => CR b _ 16 8 (fun j hj => Rk b j (by omega)))
    (fun b => by rw [Cx.fadd_q809l 16 8 key]; exact CR b _ 24 8 (fun j hj => Rk b j (by omega)))
    (fun b => R64 b _ 16 (fun j hj => Rk b j (by omega)))
    (fun b => by rw [Cx.fadd_q809l 16 8 key]; exact R64 b _ 24 (fun j hj => Rk b j (by omega))) ?_
  -- ld1 {v25.4s, v26.4s}, [x3]
  refine kld1n hR 0x1009a58#64 0x1009a5c#64 0x8a58 2#2 2 3#5 25#5 0#5 key (by decide +kernel)
    cd (raN.at_q809l _) rfl (fun b => by simp (config := { decide := true }) only [setR, setSp, Poly.set, if_false]; exact (hV b).x3)
    (fun b => by have := CR b key 0 32 (fun j hj => Rk b j (by omega)); rwa [e0] at this) ?_
  -- ldp x28, x30, [x4]
  refine kldpX hR 0x1009a5c#64 0x1009a60#64 0x8a5c 28#5 30#5 4#5 0#64 (nce + BitVec.ofNat 64 0)
    (fun b => (E b).mem.read64 (nce + BitVec.ofNat 64 0))
    (fun b => (E b).mem.read64 (nce + BitVec.ofNat 64 8)) (by decide +kernel)
    cd (raN.at_q809l _) rfl rfl rfl
    (fun b => by simp (config := { decide := true }) only [setR, setSp, Poly.set, if_true, if_false]; exact congrArg (· + _) (hV b).x4)
    (fun b => CR b _ 0 8 (fun j hj => Rn b j (by omega)))
    (fun b => by rw [Cx.fadd_q809l 0 8 nce]; exact CR b _ 8 8 (fun j hj => Rn b j (by omega)))
    (fun b => R64 b _ 0 (fun j hj => Rn b j (by omega)))
    (fun b => by rw [Cx.fadd_q809l 0 8 nce]; exact R64 b _ 8 (fun j hj => Rn b j (by omega))) ?_
  -- ld1 {v27.4s}, [x4]
  refine kld1n hR 0x1009a60#64 0x1009a64#64 0x8a60 2#2 1 4#5 27#5 0#5 nce (by decide +kernel)
    cd (raN.at_q809l _) rfl (fun b => by simp (config := { decide := true }) only [setR, setSp, Poly.set, if_false]; exact (hV b).x4)
    (fun b => by have := CR b nce 0 16 (fun j hj => Rn b j (by omega)); rwa [e0] at this) ?_
  -- ld1 {v31.4s}, [x5]
  refine kld1n hR 0x1009a64#64 0x1009a68#64 0x8a64 2#2 1 5#5 31#5 0#5 (0x1000440#64 + BitVec.ofNat 64 (1 * 16))
    (by decide +kernel) cd (raN.at_q809l _) rfl
    (fun b => by simp (config := { decide := true }) only [setR, setSp, Poly.set, if_true, if_false])
    (fun b => CR b _ 16 16 (fun j hj => Rc b j (by omega))) ?_
  -- add v27, v27, v31
  refine kmi_q809l hR add27 add27_ok 0x8a68 0x1009a68#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl (by decide)
    (by decide) cd (raN.seg_q809l _ 1 (by decide) (by decide)) ?_
  rw [show 0x1009a68#64 + BitVec.ofNat 64 (4 * add27.length) = 0x1009a6c#64 from rfl]
  simp only [foldl_mi_q809l, add27_s, add27_v, List.foldl_nil]
  -- stp q24, q25, [sp]
  refine kstpQ_q809l hR 0x1009a6c#64 0x1009a70#64 0x8a6c 24#5 25#5 0#64 (F - 128#64) _
    (by decide +kernel) cd (raN.at_q809l _)
    (fun b => by show (F - 128#64 &&& _) = _; exact gal_q809l X hlo)
    (fun b => BitVec.add_zero _)
    (fun b => by have := grw_q809l X hlo b (w0 b) 0 16 (by omega); rwa [addz0] at this)
    (fun b => grw_q809l X hlo b (w0 b) 16 16 (by omega))
    (fun b => rfl) ?_
  -- add v27, v27, v31
  refine kmi_q809l hR add27 add27_ok 0x8a70 0x1009a70#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl (by decide)
    (by decide) (fun b => X.code' (l5_ar (w0 b) (l5qa X hlo b (w0 b) (Wrote.refl_q809l _ _) _ _)))
    (raN.seg_q809l _ 1 (by decide) (by decide)) ?_
  rw [show 0x1009a70#64 + BitVec.ofNat 64 (4 * add27.length) = 0x1009a74#64 from rfl]
  simp only [foldl_mi_q809l, add27_s, add27_v, List.foldl_nil]
  -- str q26, [sp, #0x20]
  refine kstrQ hR 0x1009a74#64 0x1009a78#64 0x8a74 26#5 0x20#64 (F - 128#64 + 32#64) _
    (by decide +kernel) (fun b => X.code' (l5_ar (w0 b) (l5qa X hlo b (w0 b) (Wrote.refl_q809l _ _) _ _))) (raN.at_q809l _)
    (fun b => by show (F - 128#64 &&& _) = _; exact gal_q809l X hlo)
    (fun b => rfl)
    (fun b => (l5qa X hlo b (w0 b) (Wrote.refl_q809l _ _) _ _).rwN_q809l (grw_q809l X hlo b (w0 b) 32 16 (by omega)))
    (fun b => rfl) ?_
  -- the counters and the step
  refine kmi_q809l hR setM5 setM5_ok 0x8a78 0x1009a78#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl (by decide)
    (by decide) (fun b => X.code' (l5_ar (w0 b) (l5q X hlo b (w0 b)
      (l5qa X hlo b (w0 b) (Wrote.refl_q809l _ _) _ _) 32 (by omega) _)))
    (raN.seg_q809l _ 4 (by decide) (by decide)) ?_
  rw [show 0x1009a78#64 + BitVec.ofNat 64 (4 * setM5.length) = 0x1009a88#64 from rfl]
  simp only [foldl_mi_q809l, setM5_s, setM5_v, List.foldl_nil]
  -- stp d8..d15, [sp, #0x80 ..]
  have spF : ∀ c : Nat, F - 128#64 + BitVec.ofNat 64 (128 + c) = F + BitVec.ofNat 64 c := fun c => by
    rw [gF _ (by omega), Nat.add_sub_cancel_left]
  refine reach_gen _ (fun V3 hV3 => ?_)
  have h3 : ∀ b, Wrote (Lo5 lo F) (V b).m (V3 b).m := fun b => by
    subst hV3
    exact l5q X hlo b (w0 b) (l5qa X hlo b (w0 b) (Wrote.refl_q809l _ _) _ _) 32 (by omega) _
  have s3 : ∀ b, (V3 b).sp = F - 128#64 := fun b => by subst hV3; rfl
  refine kstpD hR 0x1009a88#64 0x1009a8c#64 0x8a88 8#5 9#5 0x80#64 (F + BitVec.ofNat 64 0) _ (by decide +kernel)
    (fun b => X.code' (l5_ar (w0 b) (h3 b))) (raN.at_q809l _)
    (fun b => by rw [s3 b]; exact gal_q809l X hlo)
    (fun b => by rw [s3 b]; exact spF 0)
    (fun b => (h3 b).rwN_q809l (X.frw_q809l (w0 b) 0 8 (by omega)))
    (fun b => l5rd X b (w0 b) (h3 b) 0 (by omega))
    (fun b => rfl) ?_
  refine reach_gen _ (fun V4 hV4 => ?_)
  have h4 : ∀ b, Wrote (Lo5 lo F) (V b).m (V4 b).m := fun b => by
    subst hV4; exact l5d2 X b (w0 b) (h3 b) 0 (by omega) _ _
  have s4 : ∀ b, (V4 b).sp = F - 128#64 := fun b => by subst hV4; exact s3 b
  refine kstpD hR 0x1009a8c#64 0x1009a90#64 0x8a8c 10#5 11#5 0x90#64 (F + BitVec.ofNat 64 16) _ (by decide +kernel)
    (fun b => X.code' (l5_ar (w0 b) (h4 b))) (raN.at_q809l _)
    (fun b => by rw [s4 b]; exact gal_q809l X hlo)
    (fun b => by rw [s4 b]; exact spF 16)
    (fun b => (h4 b).rwN_q809l (X.frw_q809l (w0 b) 16 8 (by omega)))
    (fun b => l5rd X b (w0 b) (h4 b) 16 (by omega))
    (fun b => rfl) ?_
  refine reach_gen _ (fun V5 hV5 => ?_)
  have h5 : ∀ b, Wrote (Lo5 lo F) (V b).m (V5 b).m := fun b => by
    subst hV5; exact l5d2 X b (w0 b) (h4 b) 16 (by omega) _ _
  have s5 : ∀ b, (V5 b).sp = F - 128#64 := fun b => by subst hV5; exact s4 b
  refine kstpD hR 0x1009a90#64 0x1009a94#64 0x8a90 12#5 13#5 0xa0#64 (F + BitVec.ofNat 64 32) _ (by decide +kernel)
    (fun b => X.code' (l5_ar (w0 b) (h5 b))) (raN.at_q809l _)
    (fun b => by rw [s5 b]; exact gal_q809l X hlo)
    (fun b => by rw [s5 b]; exact spF 32)
    (fun b => (h5 b).rwN_q809l (X.frw_q809l (w0 b) 32 8 (by omega)))
    (fun b => l5rd X b (w0 b) (h5 b) 32 (by omega))
    (fun b => rfl) ?_
  refine reach_gen _ (fun V6 hV6 => ?_)
  have h6 : ∀ b, Wrote (Lo5 lo F) (V b).m (V6 b).m := fun b => by
    subst hV6; exact l5d2 X b (w0 b) (h5 b) 32 (by omega) _ _
  have s6 : ∀ b, (V6 b).sp = F - 128#64 := fun b => by subst hV6; exact s5 b
  refine kstpD hR 0x1009a94#64 0x1009a98#64 0x8a94 14#5 15#5 0xb0#64 (F + BitVec.ofNat 64 48) _ (by decide +kernel)
    (fun b => X.code' (l5_ar (w0 b) (h6 b))) (raN.at_q809l _)
    (fun b => by rw [s6 b]; exact gal_q809l X hlo)
    (fun b => by rw [s6 b]; exact spF 48)
    (fun b => (h6 b).rwN_q809l (X.frw_q809l (w0 b) 48 8 (by omega)))
    (fun b => l5rd X b (w0 b) (h6 b) 48 (by omega))
    (fun b => rfl) ?_
  have W8 : ∀ b (a0 a1 a2 : BitVec 128) (u0 u1 u2 u3 u4 u5 u6 u7 : BitVec 64), Wrote (Lo5 lo F) (V b).m
      ((((((((((((V b).m.write128 (F - 128#64) a0).write128 (F - 128#64 + 16#64) a1).write128 (F - 128#64 + 32#64) a2).write64
      (F + BitVec.ofNat 64 0) u0).write64 (F + BitVec.ofNat 64 0 + 8#64) u1).write64
      (F + BitVec.ofNat 64 16) u2).write64 (F + BitVec.ofNat 64 16 + 8#64) u3).write64
      (F + BitVec.ofNat 64 32) u4).write64 (F + BitVec.ofNat 64 32 + 8#64) u5).write64
      (F + BitVec.ofNat 64 48) u6).write64 (F + BitVec.ofNat 64 48 + 8#64) u7) := fun b a0 a1 a2 u0 u1 u2 u3 u4 u5 u6 u7 =>
    l5d2 X b (w0 b) (l5d2 X b (w0 b) (l5d2 X b (w0 b) (l5d2 X b (w0 b) (l5q X hlo b (w0 b)
      (l5qa X hlo b (w0 b) (Wrote.refl_q809l _ _) _ _) 32 (by omega) _) 0 (by omega) _ _) 16 (by omega) _ _)
      32 (by omega) _ _) 48 (by omega) _ _
  -- sub x2, x2, #0x200
  refine kmi_q809l hR [.s (.subi 2#5 2#5 0x200#12)] rfl 0x8a98 0x1009a98#64 (dec_mi_q809l _ _ (by decide +kernel)) rfl
    (by decide) (by decide) (fun b => X.code' (l5_ar (w0 b) (l5d2 X b (w0 b) (h6 b) 48 (by omega) _ _)))
    (raN.seg_q809l _ 1 (by decide) (by decide)) ?_
  simp only [List.foldl, MI.f, Op.f]
  refine cont _ (fun b => ?_)
  subst hV6 hV5 hV4 hV3
  -- the loop-head invariant
  have hv := hV b
  have vk : (V b).m.read128 key = P4 (leWord (readBytes (E b).mem key 32) 0)
      (leWord (readBytes (E b).mem key 32) 1) (leWord (readBytes (E b).mem key 32) 2)
      (leWord (readBytes (E b).mem key 32) 3) := by
    have := R128 b key 0 (fun j hj => Rk b j (by omega))
    rw [e0] at this
    rw [this, rd128_lw0 _ _ 32 (by omega)]
  have vk2 : (V b).m.read128 (key + BitVec.ofNat 64 16) = P4 (leWord (readBytes (E b).mem key 32) 4)
      (leWord (readBytes (E b).mem key 32) 5) (leWord (readBytes (E b).mem key 32) 6)
      (leWord (readBytes (E b).mem key 32) 7) := by
    rw [R128 b key 16 (fun j hj => Rk b j (by omega)), rd128_lw _ _ 32 16 (by omega) rfl]
  have rdN : ∀ i, i < 3 → leWord (readBytes (E b).mem (nce + 4#64) 12) i
      = (E b).mem.read32 (nce + BitVec.ofNat 64 (4 + 4 * i)) := fun i hi => by
    rw [leWord_rb _ _ _ _ (by omega), Cx.fadd_q809l]
  have vn : (V b).m.read128 nce = P4 ctr (leWord (readBytes (E b).mem (nce + 4#64) 12) 0)
      (leWord (readBytes (E b).mem (nce + 4#64) 12) 1) (leWord (readBytes (E b).mem (nce + 4#64) 12) 2) := by
    have := R128 b nce 0 (fun j hj => Rn b j (by omega))
    rw [e0] at this
    rw [this, rd128_P4, rdN 0 (by omega), rdN 1 (by omega), rdN 2 (by omega), hct b, Cx.fadd_q809l 8 4 nce]
  have vc : (V b).m.read128 0x1000440#64 = P4 0x61707865#32 0x3320646e#32 0x79622d32#32 0x6b206574#32 := by
    have := R128 b 0x1000440#64 0 (fun j hj => Rc b j (by omega))
    rw [e0] at this
    rw [this, rd128_lw0 _ _ 32 (by omega), rod_rb32 _ (himg b)]
    simp only [rod_w]
  have v1 : (V b).m.read128 (0x1000440#64 + BitVec.ofNat 64 (1 * 16)) = P4 1#32 0#32 0#32 0#32 := by
    rw [R128 b _ 16 (fun j hj => Rc b j (by omega)), rd128_lw _ _ 32 16 (by omega) rfl, rod_rb32 _ (himg b)]
    simp only [Nat.reduceDiv, Nat.reduceAdd, rod_w]
  have hlt : 64 * 0 < n := by omega
  have inm : readBytes (V b).m (inp + BitVec.ofNat 64 (64 * 0)) (n - 64 * 0) =
      (readBytes (E b).mem inp n).drop (64 * 0) := by
    simp only [Nat.mul_zero, Nat.sub_zero, List.drop_zero, BitVec.add_zero]
    unfold readBytes
    refine List.map_congr_left fun j hj => (w b).rd _ ?_
    rw [hS]; exact X.nsi _ (inb inp n j X.inn (List.mem_range.mp hj))
  refine ⟨sh_stk X b (sh_of_q809l (w0 b) hv.sv hlt (len_rb _ _ _) nw (by simp [readBytes]) inm) (W8 b _ _ _ _ _ _ _ _ _ _ _),
    ?_, ?_, by omega, ?_, ?_, ?_, rfl, fun q hq => ?_, fun t ht => ?_, ?_, ?_, ?_, ?_, fun q hq => ?_⟩
  all_goals simp (config := { decide := true }) only [setR, setSp, setM, Poly.set, if_true, if_false, ldv, vrun, VOp.f,
    List.foldl, vupd]
  · rw [hv.x0]; simp
  · rw [hv.x1]; simp
  · rw [hv.x2]; exact sub512 h512 X.hn
  · exact hv.x29
  · exact hv.r31
  · rw [initState_eq]
    obtain _|_|_|_|_|_|_|_|q := q
    · simp (config := { decide := true }) only [sreg, List.getElem_cons_zero, List.getElem_cons_succ, if_true, if_false]
      show (E b).mem.read64 (0x1000440#64 + BitVec.ofNat 64 (8 * 0)) = _
      rw [pkw _ _ 32 0 (by omega), rod_rb32 _ (himg b), rod_w.1, rod_w.2.1]; rfl
    · simp (config := { decide := true }) only [sreg, List.getElem_cons_zero, List.getElem_cons_succ, if_true, if_false]
      show (E b).mem.read64 (0x1000440#64 + BitVec.ofNat 64 (8 * 1)) = _
      rw [pkw _ _ 32 1 (by omega), rod_rb32 _ (himg b), rod_w.2.2.1, rod_w.2.2.2.1]; rfl
    · simp (config := { decide := true }) only [sreg, List.getElem_cons_zero, List.getElem_cons_succ, if_true, if_false]
      show (E b).mem.read64 (key + BitVec.ofNat 64 (8 * 0)) = _
      rw [pkw _ _ 32 0 (by omega)]; rfl
    · simp (config := { decide := true }) only [sreg, List.getElem_cons_zero, List.getElem_cons_succ, if_true, if_false]
      show (E b).mem.read64 (key + BitVec.ofNat 64 (8 * 1)) = _
      rw [pkw _ _ 32 1 (by omega)]; rfl
    · simp (config := { decide := true }) only [sreg, List.getElem_cons_zero, List.getElem_cons_succ, if_true, if_false]
      show (E b).mem.read64 (key + BitVec.ofNat 64 (8 * 2)) = _
      rw [pkw _ _ 32 2 (by omega)]; rfl
    · simp (config := { decide := true }) only [sreg, List.getElem_cons_zero, List.getElem_cons_succ, if_true, if_false]
      show (E b).mem.read64 (key + BitVec.ofNat 64 (8 * 3)) = _
      rw [pkw _ _ 32 3 (by omega)]; rfl
    · simp (config := { decide := true }) only [sreg, List.getElem_cons_zero, List.getElem_cons_succ, if_true, if_false]
      show (E b).mem.read64 (nce + BitVec.ofNat 64 0) = pk (ctr + BitVec.ofNat 32 0)
        (leWord (readBytes (E b).mem (nce + 4#64) 12) 0)
      rw [read64_pk, Cx.fadd_q809l 0 4 nce, rdN 0 (by omega), BitVec.add_zero, BitVec.add_zero, hct b]
    · simp (config := { decide := true }) only [sreg, List.getElem_cons_zero, List.getElem_cons_succ, if_true, if_false]
      show (E b).mem.read64 (nce + BitVec.ofNat 64 8) = pk (leWord (readBytes (E b).mem (nce + 4#64) 12) 1)
        (leWord (readBytes (E b).mem (nce + 4#64) 12) 2)
      rw [read64_pk, Cx.fadd_q809l 8 4 nce, rdN 1 (by omega), rdN 2 (by omega)]
    · omega
  · obtain _|_|_|_|t := t
    · simp (config := { decide := true }) only [Nat.add_zero, BitVec.ofNat_eq_ofNat, if_true, if_false]
      rw [vc, vk, vk2, vn, v1, vadd_P4, vadd_P4, rows_P4, initState_eq]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, Nat.reduceAdd]
    · simp (config := { decide := true }) only [Nat.add_zero, BitVec.ofNat_eq_ofNat, if_true, if_false]
      rw [vc, vk, vk2, vn, v1, vadd_P4, vadd_P4, vadd_P4, rows_P4, initState_eq]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, Nat.reduceAdd]
    · simp (config := { decide := true }) only [Nat.add_zero, BitVec.ofNat_eq_ofNat, if_true, if_false]
      rw [vc, vk, vk2, vn, v1, vadd_P4, vadd_P4, vadd_P4, vadd_P4, rows_P4, initState_eq]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, Nat.reduceAdd]
    · simp (config := { decide := true }) only [Nat.add_zero, BitVec.ofNat_eq_ofNat, if_true, if_false]
      rw [vc, vk, vk2, vn, v1, vadd_P4, vadd_P4, vadd_P4, vadd_P4, vadd_P4, rows_P4, initState_eq]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, Nat.reduceAdd]
    · omega
  · rw [v1, vshl_one]
  · rw [rq_d8 X hlo _ _ _ _ _ _ _ _ _ _ 0 (by omega) (addz0 _).symm]
    exact (rq3 X hlo _ _ _ _).1
  · rw [rq_d8 X hlo _ _ _ _ _ _ _ _ _ _ 16 (by omega) rfl]
    exact (rq3 X hlo _ _ _ _).2.1
  · rw [rq_d8 X hlo _ _ _ _ _ _ _ _ _ _ 32 (by omega) rfl]
    exact (rq3 X hlo _ _ _ _).2.2
  · refine (rd_d8_q809l _ (by omega) (fun q => ((V b).v (BitVec.ofNat 5 (8 + q))).truncate 64) q hq).trans ?_
    rw [trunc_ex, hv.v]

end

end Q794N
end

theorem solution : type_of% @Q794N.setup512_q809l_oai := @Q794N.setup512_q809l_oai
