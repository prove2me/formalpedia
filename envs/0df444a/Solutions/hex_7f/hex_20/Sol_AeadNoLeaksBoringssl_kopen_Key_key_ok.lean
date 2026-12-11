-- Prove2me | solution 1 for AeadNoLeaksBoringssl.kopen_Key_key_ok
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-11T03:17:33.975228+00:00
-- url     : https://prove2.me/submissions/19b60100-4a88-4412-80b4-f02e00898c8e

import Mathlib.Data.List.Induction
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec
import Definitions.hex_39.hex_2e.Def_ChachaPolyBoringssl_Rfc8439
import Definitions.hex_dd.hex_7c.Def_AeadNoLeaksBoringssl_KopenCarve
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Theorems.hex_03.hex_77.Thm_AeadNoLeaksBoringssl_codeOk_poly_hash_ad_internal

section
-- module Solutions.ChachaPoly2KopenC.Err.Fw.SepCore
attribute [-simp] _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
/-! # Separation-logic heap algebra

Ported from google-deepmind/code-verification @ 8c8d371f (Apache-2.0),
`arm64-semantics/ProofLib/CoreLemmas.lean` and `ProofLib/SepLogic/Model.lean`: the plain lemmas
about `Heap.Disjoint`, `Heap.union`, `Heap.Matches` and `sepConj`, with ProofLib's custom simp
attributes removed. -/

set_option autoImplicit false

namespace Arm64

namespace SepProp
theorem satisfies_iff {P : SepProp} {m : Memory} :
    (m ⊨ P) ↔ ∃ h : Heap, P.holds h ∧ h.Matches m := Iff.rfl
theorem entails_iff {P Q : SepProp} : (P ⊢ Q) ↔ ∀ h : Heap, P.holds h → Q.holds h := Iff.rfl
theorem holds_sepConj_iff {P Q : SepProp} {h : Heap} :
    (P ∗ Q).holds h ↔
      ∃ h₁ h₂ : Heap, h₁.Disjoint h₂ ∧ h = h₁.union h₂ ∧ P.holds h₁ ∧ Q.holds h₂ := Iff.rfl
end SepProp

namespace Heap

theorem Disjoint.symm {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) : h₂.Disjoint h₁ := by
  refine ⟨fun a => ?_, fun γ k => (hd.2.1 γ k).symm, fun γ k => (hd.2.2.1 γ k).symm,
    fun γ k oa v h => hd.2.2.2.1 γ k oa v h.symm, fun a => (hd.2.2.2.2 a).symm⟩
  rcases hd.1 a with h1 | h2 | ⟨b, h1, h2⟩
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h2
  · exact Or.inr (Or.inr ⟨b, h2, h1⟩)

theorem Disjoint.of_phys_left {h₁ h₂ : Heap}
    (ha : h₁.auth = fun _ _ => none := by rfl)
    (hf : h₁.frag = fun _ _ => none := by rfl)
    (hp : ∀ a, h₁.phys a = none ∨ h₂.phys a = none ∨
      ∃ b, h₁.phys a = some (.ro b) ∧ h₂.phys a = some (.ro b))
    (hm : h₁.mapped = fun _ => false := by rfl) :
    h₁.Disjoint h₂ := by
  refine ⟨hp, fun γ k => Or.inl (congrFun (congrFun ha γ) k),
    fun γ k => Or.inl (congrFun (congrFun hf γ) k), fun γ k oa v h => ?_,
    fun a => Or.inl (congrFun hm a)⟩
  rcases h with ⟨h1, _⟩ | ⟨_, h1⟩
  · rw [congrFun (congrFun ha γ) k] at h1; contradiction
  · rw [congrFun (congrFun hf γ) k] at h1; contradiction

@[simp]
theorem disjoint_empty_left (h : Heap) : Heap.empty.Disjoint h :=
  Disjoint.of_phys_left rfl rfl (fun _ => Or.inl rfl)

@[simp]
theorem disjoint_empty_right (h : Heap) : h.Disjoint Heap.empty :=
  (disjoint_empty_left h).symm

theorem union_comm_of_disjoint {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) :
    h₁.union h₂ = h₂.union h₁ := by
  apply Heap.ext
  · funext a; dsimp [union]
    rcases hd.1 a with h1 | h2 | ⟨b, h1, h2⟩
    · rw [h1]; cases h₂.phys a <;> rfl
    · rw [h2]; cases h₁.phys a <;> rfl
    · rw [h1, h2]
  · funext γ k; dsimp [union]
    rcases hd.2.1 γ k with h1 | h2
    · rw [h1]; cases h₂.auth γ k <;> rfl
    · rw [h2]; cases h₁.auth γ k <;> rfl
  · funext γ k; dsimp [union]
    rcases hd.2.2.1 γ k with h1 | h2
    · rw [h1]; cases h₂.frag γ k <;> rfl
    · rw [h2]; cases h₁.frag γ k <;> rfl
  · funext a; dsimp [union]
    rcases hd.2.2.2.2 a with h1 | h2
    · rw [h1]; cases h₂.mapped a <;> rfl
    · rw [h2]; cases h₁.mapped a <;> rfl

theorem union_assoc (h₁ h₂ h₃ : Heap) :
    (h₁.union h₂).union h₃ = h₁.union (h₂.union h₃) := by
  apply Heap.ext
  · funext a; dsimp [union]; cases h₁.phys a <;> rfl
  · funext γ k; dsimp [union]; cases h₁.auth γ k <;> rfl
  · funext γ k; dsimp [union]; cases h₁.frag γ k <;> rfl
  · funext a; dsimp [union]; cases h₁.mapped a <;> rfl

theorem disjoint_union_left {h₁ h₂ h₃ : Heap} (hd12 : h₁.Disjoint h₂) :
    (h₁.union h₂).Disjoint h₃ ↔ h₁.Disjoint h₃ ∧ h₂.Disjoint h₃ := by
  constructor
  · intro hd
    have hphys1 : ∀ a, h₁.phys a = none ∨ h₃.phys a = none ∨
        ∃ b, h₁.phys a = some (.ro b) ∧ h₃.phys a = some (.ro b) := by
      intro a
      rcases hd.1 a with hu | h3 | ⟨b, hu, h3⟩
      · dsimp [union] at hu; cases h : h₁.phys a <;> simp_all
      · exact Or.inr (Or.inl h3)
      · dsimp [union] at hu
        cases h : h₁.phys a with
        | none => exact Or.inl rfl
        | some c => rw [h] at hu; exact Or.inr (Or.inr ⟨b, hu, h3⟩)
    have hphys2 : ∀ a, h₂.phys a = none ∨ h₃.phys a = none ∨
        ∃ b, h₂.phys a = some (.ro b) ∧ h₃.phys a = some (.ro b) := by
      intro a
      rcases hd.1 a with hu | h3 | ⟨b, hu, h3⟩
      · dsimp [union] at hu; cases h : h₁.phys a <;> simp_all
      · exact Or.inr (Or.inl h3)
      · dsimp [union] at hu
        cases h : h₁.phys a with
        | none => rw [h] at hu; exact Or.inr (Or.inr ⟨b, hu, h3⟩)
        | some c =>
          rw [h] at hu
          rcases hd12.1 a with h1 | h2 | ⟨b', h1, h2⟩
          · rw [h] at h1; contradiction
          · exact Or.inl h2
          · rw [h1] at h; cases h; cases hu; exact Or.inr (Or.inr ⟨b, h2, h3⟩)
    have hauth1 : ∀ γ k, h₁.auth γ k = none ∨ h₃.auth γ k = none := by
      intro γ k
      rcases hd.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.auth γ k <;> simp_all
      · exact Or.inr h3
    have hauth2 : ∀ γ k, h₂.auth γ k = none ∨ h₃.auth γ k = none := by
      intro γ k
      rcases hd.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.auth γ k <;> simp_all
      · exact Or.inr h3
    have hfrag1 : ∀ γ k, h₁.frag γ k = none ∨ h₃.frag γ k = none := by
      intro γ k
      rcases hd.2.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.frag γ k <;> simp_all
      · exact Or.inr h3
    have hfrag2 : ∀ γ k, h₂.frag γ k = none ∨ h₃.frag γ k = none := by
      intro γ k
      rcases hd.2.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.frag γ k <;> simp_all
      · exact Or.inr h3
    have hcompat1 : ∀ γ k oa v,
        ((h₁.auth γ k = some oa ∧ h₃.frag γ k = some v) ∨
         (h₃.auth γ k = some oa ∧ h₁.frag γ k = some v)) → oa = some v := by
      intro γ k oa v h
      apply hd.2.2.2.1 γ k oa v
      rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      ·exact Or.inl ⟨by dsimp [union]; rw [ha], hf⟩
      · exact Or.inr ⟨ha, by dsimp [union]; rw [hf]⟩
    have hcompat2 : ∀ γ k oa v,
        ((h₂.auth γ k = some oa ∧ h₃.frag γ k = some v) ∨
         (h₃.auth γ k = some oa ∧ h₂.frag γ k = some v)) → oa = some v := by
      intro γ k oa v h
      apply hd.2.2.2.1 γ k oa v
      rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      · rcases hd12.2.1 γ k with h1 | h2
        · exact Or.inl ⟨by dsimp [union]; rw [h1, ha], hf⟩
        · rw [ha] at h2; contradiction
      · rcases hd12.2.2.1 γ k with h1 | h2
        · exact Or.inr ⟨ha, by dsimp [union]; rw [h1, hf]⟩
        · rw [hf] at h2; contradiction
    have hmapped1 : ∀ a, h₁.mapped a = false ∨ h₃.mapped a = false := by
      intro a
      rcases hd.2.2.2.2 a with hu | h3
      · dsimp [union] at hu; cases h : h₁.mapped a <;> simp_all
      · exact Or.inr h3
    have hmapped2 : ∀ a, h₂.mapped a = false ∨ h₃.mapped a = false := by
      intro a
      rcases hd.2.2.2.2 a with hu | h3
      · dsimp [union] at hu; cases h : h₁.mapped a <;> simp_all
      · exact Or.inr h3
    exact ⟨⟨hphys1, hauth1, hfrag1, hcompat1, hmapped1⟩, ⟨hphys2, hauth2, hfrag2, hcompat2, hmapped2⟩⟩
  · rintro ⟨hd1, hd2⟩
    refine ⟨fun a => ?_, fun γ k => ?_, fun γ k => ?_, fun γ k oa v h => ?_, fun a => ?_⟩
    · dsimp [union]
      cases h : h₁.phys a with
      | none => exact hd2.1 a
      | some c =>
        rcases hd1.1 a with h1 | h3 | ⟨b, h1, h3⟩
        · rw [h] at h1; contradiction
        · exact Or.inr (Or.inl h3)
        · rw [h] at h1; exact Or.inr (Or.inr ⟨b, h1, h3⟩)
    · dsimp [union]
      cases h : h₁.auth γ k with
      | none => exact hd2.2.1 γ k
      | some oa =>
        rcases hd1.2.1 γ k with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3
    · dsimp [union]
      cases h : h₁.frag γ k with
      | none => exact hd2.2.2.1 γ k
      | some v =>
        rcases hd1.2.2.1 γ k with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3
    · rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      · dsimp [union] at ha
        cases h1 : h₁.auth γ k with
        | none =>
          rw [h1] at ha
          exact hd2.2.2.2.1 γ k oa v (Or.inl ⟨ha, hf⟩)
        | some oa' =>
          rw [h1] at ha; cases ha
          exact hd1.2.2.2.1 γ k oa v (Or.inl ⟨h1, hf⟩)
      · dsimp [union] at hf
        cases h1 : h₁.frag γ k with
        | none =>
          rw [h1] at hf
          exact hd2.2.2.2.1 γ k oa v (Or.inr ⟨ha, hf⟩)
        | some v' =>
          rw [h1] at hf; cases hf
          exact hd1.2.2.2.1 γ k oa v (Or.inr ⟨ha, h1⟩)
    · dsimp [union]
      cases h : h₁.mapped a with
      | false => exact hd2.2.2.2.2 a
      | true =>
        rcases hd1.2.2.2.2 a with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3

theorem disjoint_union_right {h₁ h₂ h₃ : Heap} (hd23 : h₂.Disjoint h₃) :
    h₁.Disjoint (h₂.union h₃) ↔ h₁.Disjoint h₂ ∧ h₁.Disjoint h₃ := by
  constructor
  · intro hd
    have hd' := (disjoint_union_left hd23).mp hd.symm
    exact ⟨hd'.1.symm, hd'.2.symm⟩
  · rintro ⟨hd1, hd2⟩
    exact ((disjoint_union_left hd23).mpr ⟨hd1.symm, hd2.symm⟩).symm

end Heap

theorem Entails.refl (P : SepProp) : P ⊢ P := SepProp.entails_iff.mpr fun _ h => h

theorem Satisfies.mono {P Q : SepProp} (h : P ⊢ Q) {m : Memory} (hm : m ⊨ P) : m ⊨ Q := by
  rcases SepProp.satisfies_iff.mp hm with ⟨hp, hP, hM⟩
  exact SepProp.satisfies_iff.mpr ⟨hp, SepProp.entails_iff.mp h hp hP, hM⟩











theorem sepConj_comm (P Q : SepProp) : (P ∗ Q) = (Q ∗ P) := by
  ext h
  simp only [SepProp.holds_sepConj_iff]
  constructor
  · rintro ⟨h₁, h₂, hd, rfl, hp, hq⟩
    exact ⟨h₂, h₁, hd.symm, Heap.union_comm_of_disjoint hd, hq, hp⟩
  · rintro ⟨h₁, h₂, hd, rfl, hq, hp⟩
    exact ⟨h₂, h₁, hd.symm, Heap.union_comm_of_disjoint hd, hp, hq⟩



@[simp]
theorem sepConj_assoc (P Q R : SepProp) : ((P ∗ Q) ∗ R) = (P ∗ (Q ∗ R)) := by
  ext h
  simp only [SepProp.holds_sepConj_iff]
  constructor
  · rintro ⟨h₁₂, h₃, hd12_3, rfl, ⟨h₁, h₂, hd1_2, rfl, hp, hq⟩, hr⟩
    have ⟨hd1_3, hd2_3⟩ := (Heap.disjoint_union_left hd1_2).mp hd12_3
    exact ⟨h₁, h₂.union h₃, (Heap.disjoint_union_right hd2_3).mpr ⟨hd1_2, hd1_3⟩,
      Heap.union_assoc h₁ h₂ h₃, hp, ⟨h₂, h₃, hd2_3, rfl, hq, hr⟩⟩
  · rintro ⟨h₁, h₂₃, hd1_23, rfl, hp, ⟨h₂, h₃, hd2_3, rfl, hq, hr⟩⟩
    have ⟨hd1_2, hd1_3⟩ := (Heap.disjoint_union_right hd2_3).mp hd1_23
    exact ⟨h₁.union h₂, h₃, (Heap.disjoint_union_left hd1_2).mpr ⟨hd1_3, hd2_3⟩,
      (Heap.union_assoc h₁ h₂ h₃).symm, ⟨h₁, h₂, hd1_2, rfl, hp, hq⟩, hr⟩

noncomputable instance instAssociativeSepConj : Std.Associative SepProp.sepConj where
  assoc := sepConj_assoc

noncomputable instance instCommutativeSepConj : Std.Commutative SepProp.sepConj where
  comm := sepConj_comm

theorem Satisfies.of_eq {P Q : SepProp} {m : Memory}
    (h : m ⊨ P) (heq : P = Q := by ac_rfl) : m ⊨ Q :=
  heq ▸ h


end Arm64
end

section
-- module Solutions.ChachaPoly2KopenC.Err.Fw.Region
/-! # Regions, existentials and pure facts

`memRegion a n` (a stack frame) is a byte slice of length `n` with unknown contents; pure
assertions and separating existentials move in and out of `⊨`. -/

set_option autoImplicit false

namespace Arm64

theorem sepConj_mono {P P' Q Q' : SepProp} (h1 : P ⊢ P') (h2 : Q ⊢ Q') : (P ∗ Q) ⊢ (P' ∗ Q') := by
  intro h hh
  obtain ⟨h₁, h₂, hd, rfl, hp, hq⟩ := SepProp.holds_sepConj_iff.mp hh
  exact SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, h1 _ hp, h2 _ hq⟩

theorem sat_sep_mono {m : Memory} {P P' Q : SepProp} (hs : m ⊨ P ∗ Q) (h1 : P ⊢ P') :
    m ⊨ P' ∗ Q :=
  Satisfies.mono (sepConj_mono h1 (Entails.refl Q)) hs

theorem pure_sepConj_holds {φ : Prop} {P : SepProp} {h : Heap} :
    (⌜φ⌝ ∗ P).holds h ↔ φ ∧ P.holds h := by
  constructor
  · intro hh
    obtain ⟨h₁, h₂, _, rfl, ⟨rfl, hφ⟩, hp⟩ := SepProp.holds_sepConj_iff.mp hh
    exact ⟨hφ, by rw [Heap.union_empty_left]; exact hp⟩
  · rintro ⟨hφ, hp⟩
    exact SepProp.holds_sepConj_iff.mpr ⟨Heap.empty, h, Heap.disjoint_empty_left h,
      (Heap.union_empty_left h).symm, ⟨rfl, hφ⟩, hp⟩

theorem sat_pure_sep {m : Memory} {φ : Prop} {P : SepProp} : (m ⊨ ⌜φ⌝ ∗ P) ↔ φ ∧ (m ⊨ P) := by
  constructor
  · intro hs
    obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
    have := pure_sepConj_holds.mp hh
    exact ⟨this.1, SepProp.satisfies_iff.mpr ⟨h, this.2, hm⟩⟩
  · rintro ⟨hφ, hs⟩
    obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
    exact SepProp.satisfies_iff.mpr ⟨h, pure_sepConj_holds.mpr ⟨hφ, hh⟩, hm⟩

/-! ## Byte-slice heaps carry no ghost state and nothing outside the slice -/

end Arm64
end

section
-- module Solutions.ChachaPoly2KopenC.Err.Fw.MkS
attribute [-simp] _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AeadNoLeaksK10Fw


open Arm64

theorem upd_ne {α : Type} (r : BitVec 5 → α) {i j : BitVec 5} (v : α) (h : j ≠ i) :
    upd r i v j = r j := by
  simp [upd, h]

theorem mkS_self (s : State) : mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs = s := rfl

/-- Register reads of the entry state, as `mkS` sees them. -/
theorem readGpr_eq (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.regs i := by
  simp [State.readReg64, RegFile.read, h]

end AeadNoLeaksK10Fw
end

section
-- module Solutions.ChachaPoly2KopenC.Err.Fw.Int
attribute [-simp] _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Fw

open Arm64 Arm64.Obj

theorem awc_false_fst (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_setWidth]
  omega

theorem awc_sub (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp only [AddWithCarry64, if_true]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hx := x.isLt; have hy := y.isLt
  omega

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_bcond (c : CondCode) (off : BitVec 64) :
    execInstWithSvc svc (.bCond c off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if ConditionHolds c ps then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : ConditionHolds c ps <;> simp [execInstWithSvc, h]

theorem ex_bl (off : BitVec 64) :
    execInstWithSvc svc (.bl off) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + off) (upd r 30#5 (pc + 4#64)) sp ps m v := by
  simp [execInstWithSvc]

end exec

/-! ## Flags of `cmp` -/

theorem res_eq (x y : BitVec 64) : ((AddWithCarry64 x (~~~y) true).2.z) = decide (x = y) := by
  simp only [AddWithCarry64, if_true]
  have hx := x.isLt; have hy := y.isLt
  by_cases h : x = y
  · subst h; simp; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not]; omega
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro e; apply h; apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat e
    simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not] at this
    omega
theorem c_eq (x y : BitVec 64) : ((AddWithCarry64 x (~~~y) true).2.c) = decide (y.toNat ≤ x.toNat) := by
  simp only [AddWithCarry64, if_true]
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.msb_eq_decide]
  simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not]
  omega
theorem hi_cmp (x y : BitVec 64) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat < x.toNat) := by
  simp only [ConditionHolds, c_eq, res_eq]
  by_cases h : x = y
  · subst h; simp
  · have : x.toNat ≠ y.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    simp [h]; omega

theorem sat_false {m : Memory} {F : SepProp} (h : m ⊨ ⌜False⌝ ∗ F) : False :=
  (sat_pure_sep.mp h).1

end AeadNoLeaksK10Fw
end

section
-- module Solutions.ChachaPoly2KopenC.Err.Fw.Exec
attribute [-simp] _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
/-! # Execution by backward chaining, and the loop rules

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` on `cpu`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AeadNoLeaksK10Fw

open Arm64 Arm64.Obj

/-! ## The CPU and the gate of an instruction

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` by a v2 run
(`Arm64.V2.Steps Arm64.V2.isa cpu`). Every
instruction executed through `Reach.mk` carries a `Gate`: the CPU has every capability bit
`V2.baseReqs` demands and the instruction is not the `MIDR_EL1` read; then the v2 step is the v1
step. The gate of a concrete instruction is discharged by `decide +kernel` against the list of bits
`CpuHas bits cpu` the proof assumes (once per proof, not per instruction). -/

theorem fetchMem_of_v1' {prog : Program} {m : Memory} {pc : BitVec 64} {i : Instr}
    (h : prog.fetchMem m pc = some i) : V2.fetchMem V2.isa prog m pc = some (.base i) := by
  unfold Program.fetchMem at h
  unfold V2.fetchMem V2.decode
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i h1 h2 h3
        simp [h1, h2, h3, h]

theorem v2_step_of_gate {cpu : V2.Cpu} {p : Program} {s : State} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i) (hg : Gate cpu i) :
    V2.Step V2.isa cpu p s (p.evalInst i s) := by
  have hx : V2.execDecoded cpu p (V2.Decoded.base (E := V2.isa) i) s = p.evalInst i s := by
    have hall : cpu.hasAll (V2.Decoded.base (E := V2.isa) i).reqs = true := hg.1
    simp only [V2.execDecoded, hall, if_true, V2.execBase]
    split
    · rename_i sysreg rt
      split
      · rename_i hm
        subst hm
        exact absurd rfl (hg.2.1 rt)
      · rfl
    · rfl
  rw [← hx]
  exact V2.Step.exec hrun (fetchMem_of_v1' hf)

theorem V2steps_trans' {cpu : V2.Cpu} {p : Program} {a b c : State}
    (h1 : V2.Steps V2.isa cpu p a b) (h2 : V2.Steps V2.isa cpu p b c) : V2.Steps V2.isa cpu p a c := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact V2.Steps.step h (ih h2)

theorem Reach.exec {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i) (hg : Gate cpu i)
    (h : Reach cpu p (execInstWithSvc (evalSvc p.svc) i s) Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, htr, hq⟩ := h
  exact ⟨sf, V2.Steps.step (v2_step_of_gate hrun hf hg) hst2,
    htr.trans (AeadNoLeaksK10Tr.trace_exec _ _ _ hg.2.2), hq⟩

theorem Reach.steps {cpu : V2.Cpu} {p : Program} {s s' : State} {Q : State → Prop}
    (h2 : V2.Steps V2.isa cpu p s s')
    (h : Reach cpu p s' Q) (htr' : s'.trace = s.trace) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, htr, hq⟩ := h
  exact ⟨sf, V2steps_trans' h2 hst2, htr.trans htr', hq⟩

/-- Rewrite the current state (`mkS …`) into an equal one. -/
theorem Reach.congr {cpu : V2.Cpu} {p : Program} {s s' : State} {Q : State → Prop} (h : s' = s)
    (hr : Reach cpu p s' Q) : Reach cpu p s Q := h ▸ hr

/-- One instruction on an abstract state: fetch `i`, compute `execInstWithSvc` (rewrite it with
the `ex_*` lemmas). The gate is discharged from the proof's `CpuHas` hypothesis (or, for an
instruction that needs no capability, from `cpuHas_nil`). -/
theorem Reach.mk {cpu : V2.Cpu} {p : Program} {s0 : State} {pc : BitVec 64}
    {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} (hrun : s0.status = .Running)
    (hf : p.fetchMem m pc = some i)
    (h : Reach cpu p (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)) Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu p (mkS s0 pc r sp ps m v) Q :=
  Reach.exec hrun hf hg h

/-- One instruction whose result is already stated as an equation. -/
theorem Reach.step {cpu : V2.Cpu} {p : Program} {s0 : State} {pc : BitVec 64}
    {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} {s' : State} (hrun : s0.status = .Running)
    (hf : p.fetchMem m pc = some i)
    (he : execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v) = s')
    (h : Reach cpu p s' Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu p (mkS s0 pc r sp ps m v) Q :=
  Reach.exec hrun hf hg (he ▸ h)

/-- Code loaded before stays loaded after any run. -/
theorem codeLoaded_steps {p : Program} {s s' : State} (h : Steps p s s') (hL : p.CodeLoaded s.mem) :
    p.CodeLoaded s'.mem := Arm64Facts.steps_codeLoaded_v2 h hL

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-! ## Loops -/

end AeadNoLeaksK10Fw
end

section
-- module Solutions.ChachaPoly2KopenC.Err.Fw.Program
attribute [-simp] _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
/-! # The placed program: environment, hooks, and instruction fetch through code slices

`P pl ex` is `bsslAeadLib.program pl ex`. No hook has its entry point inside the text
block (`hook_none_in`); at an external function's address the hook is that function's
(`hook_extern`).

Instructions are fetched **through a code slice**, so that the 66,656-byte code list is traversed
once per function and never evaluated again:

```
theorem sl_foo : Slice 0x2a0 [0xd503245f#32, 0xb940f043#32, …] := by
  unfold Slice; decide +kernel
theorem f_2a4 (hP : …Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x2a4) = some (…) :=
  fetch_slice hP hCL sl_foo 1 0x2a4 (by rfl) (by decide) (by decide +kernel) (by rfl)
```
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Fw

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem lib_text : bsslAeadLib.text = bsslAeadText := by
  unfold bsslAeadLib; rfl

theorem text_code : bsslAeadText.code = bsslAeadPlacedCode := by
  unfold bsslAeadText; rfl

theorem code_length : bsslAeadPlacedCode.length = 28888 := by decide +kernel

theorem text_length : bsslAeadLib.text.code.length = 28888 := by
  rw [lib_text, text_code, code_length]

theorem text_align : bsslAeadText.align = 64 := by unfold bsslAeadText; rfl

theorem patched_length_gen (blk : CodeBlock) (pl : Placement) :
    (blk.patched pl).length = 4 * (blk.code.length / 4) := by
  unfold CodeBlock.patched
  rw [List.length_flatMap]
  have : ∀ n, (List.map (fun j => (bytesOfWordLE (blk.patchedWord pl (4 * j))).length)
      (List.range n)).sum = 4 * n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp [bytesOfWordLE, bytesLE]; omega
  exact this _

theorem patched_length (pl : Placement) :
    (bsslAeadLib.text.patched pl).length = 28888 := by
  rw [patched_length_gen, text_length]

theorem prog_code (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).code = bsslAeadLib.text.patched pl := by
  rw [P, PlacedLib.program]

theorem prog_base (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).base = pl.base := by
  rw [P, PlacedLib.program]

/-! ## The environment -/

section
variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

theorem cpuOk (h : EnvOk cpu env ex) : CpuOk cpu := h.1
theorem placeable (h : EnvOk cpu env ex) : bsslAeadLib.Placeable env.pl := h.2.1

end

theorem textPlaceable {pl : Placement} (hP : bsslAeadLib.Placeable pl) :
    bsslAeadText.Placeable pl := lib_text ▸ hP.text

theorem base_mod4 {pl : Placement} (hP : bsslAeadLib.Placeable pl) :
    pl.base.toNat % 4 = 0 := by
  have := (textPlaceable hP).base_aligned
  rw [text_align] at this; omega

theorem base_nowrap {pl : Placement} (hP : bsslAeadLib.Placeable pl) :
    pl.base.toNat + 28888 ≤ 2 ^ 64 := by
  have := (textPlaceable hP).no_wrap
  rwa [text_code, code_length] at this

/-! ## Hooks -/

theorem stub_far {pl : Placement} (hP : bsslAeadLib.Placeable pl) (e : String)
    (he : e ∈ bsslAeadText.externs) : 28888 ≤ (pl.ρ e - pl.base).toNat := by
  have := ((textPlaceable hP).externs_ok e he).2
  rwa [text_code, code_length] at this

theorem prog_externAt (pl : Placement) (ex : String → Option (State → State)) (a : BitVec 64) :
    (P pl ex).externAt? a =
      ((bsslAeadText.externs.map fun e' => (e', (pl.ρ e' - pl.base).toNat)).findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then ex n else none)).or
      (bsslAeadText.symbols.findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then (none : Option (State → State)) else none)) := by
  simp only [Program.externAt?, Program.hookAtOff?, P, PlacedLib.program, lib_text]

theorem findSome_none {α β : Type} (L : List α) (f : α → Option β) (h : ∀ x ∈ L, f x = none) :
    L.findSome? f = none := by
  rw [List.findSome?_eq_none_iff]; exact h

/-- No hook has its entry point inside the text block. -/
theorem hook_none_in {pl : Placement} (hP : bsslAeadLib.Placeable pl)
    (ex : String → Option (State → State)) {off : Nat} (hoff : off < 28888) :
    (P pl ex).externAt? (pl.base + BitVec.ofNat 64 off) = none := by
  have e : (pl.base + BitVec.ofNat 64 off - pl.base).toNat = off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  rw [prog_externAt, e]
  rw [findSome_none, findSome_none]
  · rfl
  · intro x _; exact ite_self _
  · intro x hx
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
    have := stub_far hP e' he'
    have hne : ((pl.ρ e' - pl.base).toNat == off) = false := by
      simp only [beq_eq_false_iff_ne]; omega
    simp only [hne, Bool.false_eq_true, ite_false]

/-! ## Fetch -/

theorem length_bytesOfWordLE (w : BitVec 32) : (bytesOfWordLE w).length = 4 := by
  simp [bytesOfWordLE, bytesLE]

theorem drop_take_flatMap_bytesOfWordLE {α : Type} (g : α → BitVec 32) :
    ∀ (L : List α) (j : Nat) (hj : j < L.length),
      ((L.flatMap fun a => bytesOfWordLE (g a)).drop (4 * j)).take 4 =
        bytesOfWordLE (g (L[j]'hj))
  | [], _, hj => by simp at hj
  | a :: L, 0, _ => by
    simp only [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
    rw [List.take_append_of_le_length (by simp [length_bytesOfWordLE])]
    exact List.take_of_length_le (by simp [length_bytesOfWordLE])
  | a :: L, j + 1, hj => by
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    rw [show 4 * (j + 1) = (bytesOfWordLE (g a)).length + 4 * j by
          simp [length_bytesOfWordLE]; omega,
      ← List.drop_drop, List.drop_left]
    exact drop_take_flatMap_bytesOfWordLE g L j (by simp at hj; omega)

theorem take4_drop_patched {blk : CodeBlock} {pl : Placement} {off : Nat}
    (hal : off % 4 = 0) (hlen : off + 4 ≤ blk.code.length) :
    ((blk.patched pl).drop off).take 4 = bytesOfWordLE (blk.patchedWord pl off) := by
  have hj : off / 4 < (List.range (blk.code.length / 4)).length := by
    simp only [List.length_range]; omega
  have h := drop_take_flatMap_bytesOfWordLE (fun j => blk.patchedWord pl (4 * j))
    (List.range (blk.code.length / 4)) (off / 4) hj
  rw [List.getElem_range, show 4 * (off / 4) = off by omega] at h
  exact h

theorem codeLoaded_cell {p : Program} {m : Memory} (h : p.CodeLoaded m) (i : Nat)
    (hi : i < p.code.length) :
    m.read8 (p.base + BitVec.ofNat 64 i) = p.code[i] ∧
    m.perm (p.base + BitVec.ofNat 64 i) = some Perm.rx := by
  unfold Program.CodeLoaded at h
  exact ⟨(h.2.2 i hi).1, (h.2.2 i hi).2.1⟩

/-- Byte `k < 4` of the word at aligned offset `off` of the placed code. -/
theorem read8_code {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) {off k : Nat}
    (hal : off % 4 = 0) (hlen : off + 4 ≤ 28888) (hk : k < 4) :
    m.read8 (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
      (bsslAeadLib.text.patchedWord pl off).extractLsb' (8 * k) 8 ∧
    m.perm (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = some Perm.rx := by
  have hl : (P pl ex).code.length = 28888 := by rw [prog_code]; exact patched_length pl
  have h := codeLoaded_cell hCL (off + k) (by omega)
  have ha : pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
      (P pl ex).base + BitVec.ofNat 64 (off + k) := by
    rw [prog_base, pc_add]
  rw [ha]
  refine ⟨?_, h.2⟩
  rw [h.1]
  have ht := take4_drop_patched (blk := bsslAeadLib.text) (pl := pl) hal
    (by rw [text_length]; exact hlen)
  have e1 : (P pl ex).code[off + k]'(by omega) =
      (((bsslAeadLib.text.patched pl).drop off).take 4)[k]'(by
        simp [List.length_take, List.length_drop, patched_length]; omega) := by
    simp only [List.getElem_take, List.getElem_drop, prog_code]
  rw [e1]
  simp only [ht, bytesOfWordLE, bytesLE, List.getElem_map, List.getElem_range]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  have : 8 * k + i < 32 := by omega
  simp [hi, this]; omega

/-- Fetch at an aligned offset of the block: decode of the relocated word. -/
theorem fetch_word {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : bsslAeadLib.Placeable pl)
    (hCL : (P pl ex).CodeLoaded m) {off : Nat} (hal : off % 4 = 0) (hlen : off + 4 ≤ 28888) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      decode (bsslAeadText.patchedWord pl off) := by
  rw [← lib_text]
  have hb4 := base_mod4 hP
  have hnw := base_nowrap hP
  have hpc : (pl.base + BitVec.ofNat 64 off).toNat % 4 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
    have h2 : (pl.base.toNat + off) % 2 ^ 64 = pl.base.toNat + off := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; omega
  have r0 := read8_code hCL hal hlen (k := 0) (by omega)
  have r1 := read8_code hCL hal hlen (k := 1) (by omega)
  have r2 := read8_code hCL hal hlen (k := 2) (by omega)
  have r3 := read8_code hCL hal hlen (k := 3) (by omega)
  simp only [Program.fetchMem, hook_none_in hP ex (show off < 28888 by omega), Option.isSome_none,
    Bool.false_eq_true, if_false, hpc, ne_eq, not_true_eq_false]
  generalize ha : pl.base + BitVec.ofNat 64 off = a at *
  simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul] at r0 r1 r2 r3
  have hx : m.canExec a 4 = true := by
    simp only [Memory.canExec, Memory.allPerm, BitVec.add_assoc, BitVec.reduceAdd]
    simp only [BitVec.add_zero] at r0
    simp [r0.2, r1.2, r2.2, r3.2, Perm.rx]
  simp only [hx, Bool.not_true, Bool.false_eq_true, if_false]
  congr 1
  simp only [Memory.read32]
  rw [r0.1, r1.1, r2.1, r3.1]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem patchedWord_plain (pl : Placement) {off : Nat}
    (h : bsslAeadText.relocAt? off = none) :
    bsslAeadText.patchedWord pl off = bsslAeadText.wordAt off := by
  simp [CodeBlock.patchedWord, h]

/-! ## Code slices -/

theorem wordOfBytesLE_flatMap (W : List (BitVec 32)) (i : Nat) (hi : i < W.length)
    (code : List (BitVec 8)) (F : Nat)
    (h : (code.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE) :
    wordOfBytesLE code (F + 4 * i) = W[i] := by
  have h4 := drop_take_flatMap_bytesOfWordLE (fun w => w) W i hi
  rw [← h] at h4
  have hbyte : ∀ k, k < 4 → code.getD (F + 4 * i + k) 0#8 = (W[i]).extractLsb' (8 * k) 8 := by
    intro k hk
    have := congrArg (fun l : List (BitVec 8) => l[k]?) h4
    simp only [List.getElem?_take, List.getElem?_drop, if_pos hk,
      if_pos (show 4 * i + k < 4 * W.length by omega)] at this
    rw [List.getD_eq_getElem?_getD, Nat.add_assoc, this]
    have e : (bytesOfWordLE W[i])[k]? = some ((W[i]).extractLsb' (8 * k) 8) := by
      rw [List.getElem?_eq_getElem (by rw [length_bytesOfWordLE]; exact hk)]
      simp only [bytesOfWordLE, bytesLE, List.getElem_map, List.getElem_range, Option.some.injEq]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
      have : 8 * k + j < 32 := by omega
      simp [hj, this]; omega
    rw [e]; rfl
  have b0 := hbyte 0 (by omega)
  have b1 := hbyte 1 (by omega)
  have b2 := hbyte 2 (by omega)
  have b3 := hbyte 3 (by omega)
  rw [Nat.add_zero] at b0
  unfold wordOfBytesLE
  rw [b0, b1, b2, b3]
  generalize W[i] = w
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  interval_cases j <;> simp

theorem wordAt_of_slice {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i : Nat)
    (hi : i < W.length) : bsslAeadText.wordAt (F + 4 * i) = W[i] := by
  unfold CodeBlock.wordAt
  rw [text_code]
  exact wordOfBytesLE_flatMap W i hi _ F S

/-- Fetch of the unrelocated instruction `i` of a slice, at offset `off = F + 4 i`. -/
theorem fetch_slice {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : bsslAeadLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32} {ins : Instr}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 28888)
    (hr : bsslAeadText.relocAt? off = none) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [fetch_word hP hCL hoff.2.1 hoff.2.2, patchedWord_plain pl hr, hoff.1,
    wordAt_of_slice S i hi, hw', hd]

/-- No relocation lies in `[F, F + len)`: then `relocAt?` is `none` there. -/
theorem relocAt_none_of_range {F len off : Nat}
    (h : (bsslAeadText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off)) = true)
    (h1 : F ≤ off) (h2 : off < F + len) : bsslAeadText.relocAt? off = none := by
  unfold CodeBlock.relocAt?
  rw [List.find?_eq_none]
  intro r hr
  have := of_decide_eq_true (List.all_eq_true.mp h r hr)
  simp only [beq_iff_eq]; omega

/-! ## Function addresses -/

theorem fnAddr_of {pl : Placement} {name : String} {off : Nat}
    (h : lookup name bsslAeadText.symbols = some off) :
    bsslAeadLib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := by
  simp only [PlacedLib.fnAddr, lib_text, h, Option.getD_some]

end AeadNoLeaksK10Fw
end

section
-- module Solutions.ChachaPoly2KopenC.Err.Fw.Call
attribute [-simp] _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
/-! # Entering a contract, calls, and returning

* `internalOk_of` / `publicOk_of`: reduce a judgment to a run from an entry state, with `EnvOk`
  unpacked and the library's read-only data objects (`roData`) held beside the frame.
* `done_of_mkS`: the final state of a run satisfies the judgment.
* `call_entry` / `call_internal`: a call (`bl`, `blr`, or a tail `b`) to a function through its
  contract is one step of the caller.
* `hook_entry`, `call_memcpy`/`call_memset`/`call_memcmp` specs: the same for a hooked external
  function. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Fw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj ChachaPolyBoringssl VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## Judgments -/

/-! ## Calls -/

theorem kept_of_cs {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {sf : State}
    (h : CalleeSavedPreserved (mkS s0 pc r sp ps m v) sf) : KeptRegs sf r := by
  intro k hk1 hk2
  obtain ⟨a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, -⟩ := h
  have g : ∀ j : BitVec 5, j ≠ 31#5 → sf.readReg64 (.gpr j) =
      (mkS s0 pc r sp ps m v).readReg64 (.gpr j) → sf.regs.regs j = r j := by
    intro j hj e
    rw [readGpr_eq sf j hj, mkS_readGpr, if_neg hj] at e
    exact e
  have hk : k = BitVec.ofNat 5 k.toNat := by simp
  generalize hj : k.toNat = j at hk hk1 hk2
  subst hk
  interval_cases j
  · exact g _ (by decide) a19
  · exact g _ (by decide) a20
  · exact g _ (by decide) a21
  · exact g _ (by decide) a22
  · exact g _ (by decide) a23
  · exact g _ (by decide) a24
  · exact g _ (by decide) a25
  · exact g _ (by decide) a26
  · exact g _ (by decide) a27
  · exact g _ (by decide) a28
  · exact g 29#5 (by decide) a29

theorem ret_of_outcome {p : Program} {α : Type} {spec : Spec α} {x : α} {F : SepProp}
    {sb : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {sf : State}
    (hpan : ∀ x s s', spec.onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', spec.onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', spec.onOom x s s' = ⌜False⌝)
    (hout : SubroutineOutcome spec x F (mkS sb pc r sp ps m v) sf)
    (hCL : p.CodeLoaded sf.mem) :
    Ret p r sp v sf ∧ (sf.mem ⊨ spec.post x (mkS sb pc r sp ps m v) sf ∗ F) := by
  rcases hout with ⟨⟨hpcf, hspf, hrunf⟩, ⟨_, hcs⟩, hpost⟩ | ⟨_, hpanc⟩ | ⟨code, _, hex⟩ | ⟨_, hoomc⟩
  rotate_left
  · rw [hpan] at hpanc; exact (sat_false hpanc).elim
  · rw [hexit] at hex; exact (sat_false hex).elim
  · rw [hoom] at hoomc; exact (sat_false hoomc).elim
  refine ⟨⟨hrunf, ?_, hspf, kept_of_cs hcs, ?_, hCL⟩, hpost⟩
  · rw [hpcf]
    show (mkS sb pc r sp ps m v).readReg64 (.gpr 30#5) = r 30#5
    rw [mkS_readGpr, if_neg (by decide)]
  · intro k h1 h2
    have hv := hcs.2.2.2.2.2.2.2.2.2.2.2
    simp only [calleeSavedVRegs, VRegFile.calleeSaved, Prod.mk.injEq] at hv
    obtain ⟨a8, a9, a10, a11, a12, a13, a14, a15⟩ := hv
    have hk : k = BitVec.ofNat 5 k.toNat := by simp
    generalize hj : k.toNat = j at hk h1 h2
    subst hk
    interval_cases j
    · exact a8
    · exact a9
    · exact a10
    · exact a11
    · exact a12
    · exact a13
    · exact a14
    · exact a15

/-- At the entry `tgt` of a function with contract `spec`, with the return address in `r 30` and
caller frame `F`: the callee runs and returns. `hpres` says the callee's run keeps the code loaded
(known for a run of base instructions, v1's `Arm64Facts.steps_codeLoaded_v2`; not proved here for the
v2 extension's instructions). -/
theorem call_entry {α : Type} {cpu : V2.Cpu} {p : Program} (spec : Spec α) {tgt : BitVec 64} (x : α)
    (hOk : V2.subroutine_ok V2.isa cpu p tgt spec)
    (hpan : ∀ x s s', spec.onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', spec.onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', spec.onOom x s s' = ⌜False⌝)
    {sb : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64) (hCL : p.CodeLoaded m)
    (hpres : ∀ sf, V2.Steps V2.isa cpu p (mkS sb tgt r sp ps m v) sf → p.CodeLoaded sf.mem)
    (hpre : m ⊨ spec.pre x (mkS sb tgt r sp ps m v) ∗ F)
    (htrace : ∀ sf : State, (sf.mem ⊨ spec.post x (mkS sb tgt r sp ps m v) sf ∗ F) →
      sf.trace = (mkS sb tgt r sp ps m v).trace)
    (hcont : ∀ sf : State, Ret p r sp v sf →
      (sf.mem ⊨ spec.post x (mkS sb tgt r sp ps m v) sf ∗ F) → Reach cpu p sf Q) :
    Reach cpu p (mkS sb tgt r sp ps m v) Q := by
  unfold V2.subroutine_ok at hOk
  have h := hOk x F (mkS sb tgt r sp ps m v) rfl hrun hpre
    (by simpa [State.spAligned] using hal)
  unfold V2.reaches_outcome at h
  obtain ⟨sf, hsteps, hout⟩ := h hCL
  obtain ⟨h1, h2⟩ := ret_of_outcome hpan hexit hoom hout (hpres sf hsteps)
  exact Reach.steps hsteps (hcont sf h1 h2) (htrace sf h2)

/-- A call to a function of the library through its `codeOk` judgment (bytes below `2^48`), at its
entry: the callee's precondition with the lent data under `UserSpace.within`, and caller frame `F`.
The callee's contract must forbid every outcome but a normal return (else `call_entry_gen`). -/
theorem call_codeOk {α : Type} {cpu : V2.Cpu} {entry : Placement → BitVec 64}
    {spec : V2.Cpu → LibEnv → Spec α} (x : α)
    (hI : codeOk entry spec) {env : LibEnv} {ex : String → Option (State → State)}
    (hE : EnvOk cpu env ex)
    (hpan : ∀ x s s', (spec cpu env).onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', (spec cpu env).onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', (spec cpu env).onOom x s s' = ⌜False⌝)
    {sb : State} {tgt : BitVec 64} (htgt : tgt = entry env.pl)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hCL : (P env.pl ex).CodeLoaded m)
    (hpres : ∀ sf, V2.Steps V2.isa cpu (P env.pl ex) (mkS sb tgt r sp ps m v) sf →
      (P env.pl ex).CodeLoaded sf.mem)
    (hpre : m ⊨ UserSpace.within ((spec cpu env).pre x (mkS sb tgt r sp ps m v) ∗ Lent env.pl) ∗ F)
    (htrace : ∀ sf : State, (sf.mem ⊨ (spec cpu env).post x (mkS sb tgt r sp ps m v) sf ∗
        Lent env.pl ∗ F) → sf.trace = (mkS sb tgt r sp ps m v).trace)
    (hcont : ∀ sf : State, Ret (P env.pl ex) r sp v sf →
      (sf.mem ⊨ (spec cpu env).post x (mkS sb tgt r sp ps m v) sf ∗
        Lent env.pl ∗ F) → Reach cpu (P env.pl ex) sf Q) :
    Reach cpu (P env.pl ex) (mkS sb tgt r sp ps m v) Q := by
  have hOk := hI cpu env ex hE
  rw [← htgt] at hOk
  refine call_entry (UserSpace.Spec.within (withData env.pl (spec cpu env))) x hOk hpan hexit hoom F
    hrun hal hCL hpres (by simpa only [UserSpace.Spec.within, withData, Lent] using hpre)
    (fun sf h2 => htrace sf (Satisfies.of_eq h2
      (by simp only [UserSpace.Spec.within, withData, Lent, sepConj_assoc])))
    fun sf h1 h2 => ?_
  exact hcont sf h1 (Satisfies.of_eq h2 (by simp only [UserSpace.Spec.within, withData, Lent, sepConj_assoc]))

/-! ## Hooks -/

end AeadNoLeaksK10Fw
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.Run
attribute [-simp] _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AeadNoLeaksK10Kern

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem gate_of_ok {cpu : V2.Cpu} (hcpu : CpuHas kbits cpu) {is : List Instr}
    (h : gateOk is = true) : ∀ i ∈ is, Gate cpu i := by
  intro i hi
  simp only [gateOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h i hi
  refine Gate.of_has hcpu (fun b hb => ?_) (fun rt hrt => ?_)
  · simpa using h1 b hb
  · subst hrt; simp [noMidr] at h2

/-! ## `Good` per instruction shape -/

theorem good_pure {i : Instr}
    (h : ∀ (svc : State → State) (s : State),
      execInstWithSvc svc i s = eff i s ∧ (eff i s).status = s.status ∧ (eff i s).pc = s.pc + 4#64) :
    Good i := fun svc s _ => h svc s

theorem good_nil : ∀ i ∈ ([] : List Instr), Good i := fun _ h => absurd h (List.not_mem_nil)

theorem good_cons {a : Instr} {l : List Instr} (h : Good a) (t : ∀ i ∈ l, Good i) :
    ∀ i ∈ a :: l, Good i := List.forall_mem_cons.mpr ⟨h, t⟩

/-- A block: the words `W` at offset `F` of the text decode to `is`, and none is relocated. -/
theorem fetch_block {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    {is : List Instr} (hd : W.map decode = is.map some) (hF : F % 4 = 0)
    (hlen : F + 4 * W.length ≤ 28888)
    (hrel : (bsslAeadText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true) :
    ∀ (m : Memory) (k : Nat) (h : k < is.length), (P pl ex).CodeLoaded m →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 F + BitVec.ofNat 64 (4 * k)) = some is[k] := by
  intro m k hk hCL
  have hl : W.length = is.length := by simpa using congrArg List.length hd
  have hkW : k < W.length := by omega
  have hdk : decode W[k] = some is[k] := by
    have := congrArg (fun l => l[k]?) hd
    simpa [List.getElem?_map, hkW, hk] using this
  have hb : F + 4 * k + 4 ≤ 28888 := by omega
  have h1 : F ≤ F + 4 * k := by omega
  have h2 : F + 4 * k < F + 4 * W.length := by omega
  have hn : bsslAeadText.relocAt? (F + 4 * k) = none :=
    relocAt_none_of_range (len := 4 * W.length) hrel h1 h2
  rw [pc_add]
  exact fetch_slice hP hCL S k (F + 4 * k) (List.getElem?_eq_getElem hkW) ⟨rfl, by omega, hb⟩ hn hdk


/-! ## Permissions survive stores -/

theorem Mono.refl (m : Memory) : Mono m m := fun _ _ => ⟨id, id⟩

/-! ## Blocks with base registers

A block's memory accesses are addressed from base registers (or `sp`) that change only by the
post-increments of the accesses themselves. `Sim` collects the accesses relative to the entry
state. -/

theorem Sim.nil (B : List (BitVec 5)) (d : BitVec 5 → Nat) : Sim B [] d d [] := ⟨rfl, rfl⟩

theorem Sim.cons {B : List (BitVec 5)} {i : Instr} {is : List Instr} {d d1 d' : BitVec 5 → Nat}
    {a1 a2 : List Acc} (h : One B i d d1 a1) (t : Sim B is d1 d' a2) :
    Sim B (i :: is) d d' (a1 ++ a2) := ⟨d1, a1, a2, h, t, rfl⟩

theorem sim_chain {B : List (BitVec 5)} {Q : State → Prop} {s0 : State} :
    ∀ (is : List Instr) (d d' : BitVec 5 → Nat) (acc : List Acc) (s : State),
      Sim B is d d' acc → (∀ a ∈ acc, Perm0 s0 a) → Rel B s0 d s →
      (Rel B s0 d' (runI is s) → Q (runI is s)) → chain Q is s
  | [], d, d', acc, s, h, _, hr, hq => by
    obtain ⟨rfl, -⟩ := h; exact hq hr
  | i :: is, d, d', acc, s, h, hp, hr, hq => by
    obtain ⟨d1, a1, a2, h1, h2, rfl⟩ := h
    obtain ⟨hok, hr1⟩ := h1 s0 s hr (fun a ha => hp a (List.mem_append_left _ ha))
    exact ⟨hok, sim_chain is d1 d' a2 (eff i s) h2 (fun a ha => hp a (List.mem_append_right _ ha))
      hr1 hq⟩

/-- A pure instruction keeps memory, `sp` and the base registers. -/
theorem one_pure {B : List (BitVec 5)} {i : Instr} {d : BitVec 5 → Nat}
    (hok : ∀ s : State, Ok i s)
    (h : ∀ s : State, (eff i s).sp = s.sp ∧ (eff i s).mem = s.mem)
    (hr : ∀ s : State, ∀ n ∈ B, (eff i s).regs.regs n = s.regs.regs n) : One B i d d [] := by
  intro s0 s r _
  refine ⟨hok s, ⟨fun n hn => by rw [hr s n hn]; exact r.regs n hn, ?_, ?_, ?_⟩⟩
  · rw [(h s).1]; exact r.sp
  · have := r.al; unfold State.spAligned at this ⊢; rw [(h s).1]; exact this
  · rw [(h s).2]; exact r.mono

theorem rel_self (B : List (BitVec 5)) (s : State) (h : s.spAligned = true) :
    Rel B s (fun _ => 0) s :=
  ⟨fun _ _ => by simp, rfl, h, Mono.refl _⟩

/-! ## The plain kernels' extra shapes -/

/-! ## The ChaCha20-Poly1305 kernels' extra shapes

Base-register offsets are natural numbers read modulo `2^64` (`BitVec.ofNat 64`): a decrement
(`sub xn, xn, #imm`, `ldrb wt, [xn, #-1]!`) adds `2^64 - imm` and reduces modulo `2^64`. -/

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.Run2
attribute [-simp] _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
/-! # Running segments up to a continuation, and the branches -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Kern

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- `reach_chain`, handing the continuation the status, `pc` and the loaded code. -/
theorem reach_chain' {cpu : V2.Cpu} {p : Program} {Q : State → Prop} :
    ∀ (is : List Instr) (s : State), (∀ i ∈ is, Good i) → (∀ i ∈ is, Gate cpu i) →
      s.status = .Running →
      p.CodeLoaded s.mem →
      (∀ (m : Memory) (k : Nat) (h : k < is.length), p.CodeLoaded m →
        p.fetchMem m (s.pc + BitVec.ofNat 64 (4 * k)) = some is[k]) →
      chain (fun s' => s'.status = .Running → s'.pc = s.pc + BitVec.ofNat 64 (4 * is.length) →
        p.CodeLoaded s'.mem → Reach cpu p s' Q) is s → Reach cpu p s Q
  | [], s, _, _, hrun, hCL, _, hc => hc hrun (by simp) hCL
  | i :: is, s, hg, hgt, hrun, hCL, hf, hc => by
    obtain ⟨hok, hc⟩ := hc
    obtain ⟨he, hst, hpc⟩ := hg i (List.mem_cons_self ..) (evalSvc p.svc) s hok
    have h0 : p.fetchMem s.mem s.pc = some i := by
      have := hf s.mem 0 (by simp) hCL
      simpa using this
    have hstep : Step p s (eff i s) := he ▸ Step.exec hrun h0
    have hCL' : p.CodeLoaded (eff i s).mem :=
      codeLoaded_steps (Steps.step hstep (Steps.refl _)) hCL
    refine Reach.exec hrun h0 (hgt i (List.mem_cons_self ..)) ?_
    rw [he]
    have e : ∀ k, s.pc + 4#64 + BitVec.ofNat 64 (4 * k) = s.pc + BitVec.ofNat 64 (4 * (k + 1)) := by
      intro k
      rw [BitVec.add_assoc, show 4 * (k + 1) = 4 + 4 * k by omega, BitVec.ofNat_add]
    refine reach_chain' is (eff i s) (fun j hj => hg j (List.mem_cons_of_mem _ hj))
      (fun j hj => hgt j (List.mem_cons_of_mem _ hj))
      (by rw [hst]; exact hrun) hCL' (fun m k hk hm => ?_) ?_
    · have := hf m (k + 1) (by simpa using hk) hm
      rw [hpc, e]
      simpa using this
    · rw [hpc, e]
      exact hc

/-- Run the block at offset `F` and continue. -/
theorem reach_block' {cpu : V2.Cpu} (hcpu : CpuHas kbits cpu) {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    {is : List Instr} (hd : W.map decode = is.map some) (hg : ∀ i ∈ is, Good i) (hF : F % 4 = 0)
    (hlen : F + 4 * W.length ≤ 28888)
    (hrel : (bsslAeadText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true)
    {s : State} {Q : State → Prop} (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 F)
    (hc : chain (fun s' => s'.status = .Running →
      s'.pc = pl.base + BitVec.ofNat 64 (F + 4 * is.length) →
      (P pl ex).CodeLoaded s'.mem → Reach cpu (P pl ex) s' Q) is s)
    (hgk : gateOk is = true := by decide +kernel) : Reach cpu (P pl ex) s Q := by
  refine reach_chain' is s hg (gate_of_ok hcpu hgk) hrun hCL
    (fun m k h hm => hpc ▸ fetch_block hP S hd hF hlen hrel m k h hm) ?_
  have e : s.pc + BitVec.ofNat 64 (4 * is.length) =
      pl.base + BitVec.ofNat 64 (F + 4 * is.length) := by rw [hpc, pc_add]
  rw [e]
  exact hc

/-- One instruction fetched from the text at offset `F`. -/
theorem fetch1 {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {F : Nat} {w : BitVec 32} (S : Slice F [w])
    {i : Instr} (hd : decode w = some i) (hF : F % 4 = 0) (hlen : F + 4 ≤ 28888)
    (hrel : (bsslAeadText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 ≤ r.off)) = true) {m : Memory} (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 F) = some i := by
  have := fetch_block (ex := ex) hP S (is := [i]) (by simp [hd]) hF hlen hrel m 0 (by simp) hCL
  simpa using this

/-- A conditional branch. -/
theorem reach_bcond {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {c : CondCode} {off : BitVec 64}
    (hrun : s.status = .Running) (f : p.fetchMem s.mem s.pc = some (.bCond c off))
    (k : Reach cpu p { s with pc := if ConditionHolds c s.pstate then s.pc + off else s.pc + 4#64 } Q) :
    Reach cpu p s Q := by
  rw [← mkS_self s]
  refine Reach.mk hrun f ?_
  rw [ex_bcond]
  exact k

/-! ## The signed conditions after `cmp a, b` -/

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.KFChain
/-! Generated by `gen.py`: segment `KF`, function offsets 0xf0 to 0x108 of
`chacha20_poly1305_open` (text offsets 0x4230 to 0x4248). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sKF : Slice 16944 wKF := by unfold Slice wKF; decide +kernel
theorem dKF : wKF.map decode = iKF.map some := by decide +kernel
theorem gKF : ∀ i ∈ iKF, Good i := by
  unfold iKF
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainKF (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (h : ∀ d : BitVec 5 → Nat, Rel [] s d (runI iKF s) → Q (runI iKF s)) :
    chain Q iKF s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [] iKF (fun _ => 0) d acc ∧ (True) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iKF
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      Sim.nil _ _))))))), ?val, ?perm⟩
    case val => exact trivial
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | skip
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r )

theorem reachKF {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 16944) (hal : s.spAligned = true)
    (h : (runI iKF s).status = .Running →
      (runI iKF s).pc = pl.base + BitVec.ofNat 64 16968 →
      (P pl ex).CodeLoaded (runI iKF s).mem → (runI iKF s).sp = s.sp →
      Mono s.mem (runI iKF s).mem → Reach cpu (P pl ex) (runI iKF s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sKF dKF gKF (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainKF s _ hal  (fun _ r  => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.Sym
/-! # The symbolic executor of the ChaCha20-Poly1305 kernels

`T.run is T.init` executes the instruction list `is` symbolically (by evaluation, `decide +kernel`):
the result `σ` holds, for each register, an expression (`T.E` for vector, `T.A` for general
registers) over the entry state, the memory as a chain of stores (`T.M`), and the flags.
`T.run_agree` (soundness): `T.Agree s (runI is s) σ`, i.e. every register of the state after the
block (`runI`, the success branch of every memory access) is the denotation of its expression.

The denotations use the named operations of `Ops.lean` (`add4s`, `rev32h`, `sli4s`, `tbl1`,
`mulLo`, `umulh`, `adcV`, `adcC`, ...) and BitVec `^^^ &&& ||| ~~~ + - >>>`, plus the few
operations below that `Ops.lean` lacks (`extr64`, `cselF`, `ldb`, `umovW`, `insE`).

**Flags and carries.** `σ.f = some (x, y, c)` means the flags are those of
`AddWithCarry64 x y c` (`ADDS x, y`: `(x, y, false)`; `SUBS x, y`: `(x, ~~~y, true)`;
`ADCS x, y`: `(x, y, carry-in)`; `SBCS x, y`: `(x, ~~~y, carry-in)`); `none`: the entry flags.
A carry-in is a `T.C`: a literal, the entry carry, or `carry x y c` (the carry out of
`AddWithCarry64 x y c`, denoted `adcC`). -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Kern

open Arm64 AeadNoLeaksK10Fw

/-! ## Operations not in `Ops.lean` -/

namespace T

theorem agree_init (s : State) : Agree s s init :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩

section
variable {s0 s : State} {σ : SSt}

theorem cin_ok (h : Agree s0 s σ) : s.pstate.c = σ.cin.den s0 := by
  rw [h.f]
  unfold SSt.cin flagsDen
  rcases σ.f with _ | ⟨x, y, c⟩ <;> rfl

theorem rdX_ok (h : Agree s0 s σ) {r : Reg} {a : A} (e : rdX σ r = some a) : s.readReg64 r = a.den s0 := by
  cases r with
  | gpr n =>
    simp only [rdX] at e
    split at e
    · cases e
    · rename_i hn
      cases e
      rw [AeadNoLeaksK10Fw.readGpr_eq s n hn]; exact h.x n
  | xzr => cases e; rfl
  | sp => cases e; exact h.sp

theorem ag_adv (h : Agree s0 s σ) : Agree s0 s.advancePC σ := ⟨h.v, h.x, h.m, h.f, h.sp⟩

theorem ag_wv (h : Agree s0 s σ) (d : BitVec 5) (e : E) {x : BitVec 128} (hx : x = e.den s0) :
    Agree s0 (s.writeVReg128 d x) (σ.setV d e) := by
  refine ⟨fun j => ?_, h.x, h.m, h.f, h.sp⟩
  show (if j = d then x else s.vregs.regs j) = (upd σ.v d e j).den s0
  unfold upd
  split
  · exact hx
  · exact h.v j

theorem ag_wx (h : Agree s0 s σ) {r : Reg} {a : A} {σ' : SSt} (e : wrX σ r a = some σ') {x : BitVec 64}
    (hx : x = a.den s0) : Agree s0 (s.writeReg64 r x) σ' := by
  cases r with
  | gpr n =>
    simp only [wrX] at e
    split at e
    · cases e
    · rename_i hn
      cases e
      have hw : s.writeReg64 (.gpr n) x = { s with regs := ⟨upd s.regs.regs n x⟩ } := by
        have := AeadNoLeaksK10Fw.mkS_writeGpr s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs n x
        rw [AeadNoLeaksK10Fw.mkS_self, if_neg hn] at this
        exact this
      rw [hw]
      refine ⟨h.v, fun k => ?_, h.m, h.f, h.sp⟩
      show upd s.regs.regs n x k = (upd σ.x n a k).den s0
      unfold upd
      split
      · exact hx
      · exact h.x k
  | xzr => cases e; exact ⟨h.v, h.x, h.m, h.f, h.sp⟩
  | sp => cases e

theorem ag_ps (h : Agree s0 s σ) (t : A × A × C) {ps : PState} (hp : ps = flagsDen s0 (some t)) :
    Agree s0 (s.setPState ps) (σ.setF t) := ⟨h.v, h.x, h.m, hp, h.sp⟩

theorem ag_mem (h : Agree s0 s σ) (me : M) {mm : Memory} (hm : mm = me.den s0) :
    Agree s0 (s.setMem mm) (σ.setM me) := ⟨h.v, h.x, hm, h.f, h.sp⟩

theorem addOff_den (b : A) (off : BitVec 64) : (addOff b off).den s0 = b.den s0 + off := by
  unfold addOff
  split
  · rename_i h; subst h; simp
  · rfl

/-- A vector instruction writing `d`. -/
theorem ag_v1 (h : Agree s0 s σ) {i : Instr} {d : BitVec 5} {e : E} (x : BitVec 128)
    (he : eff i s = (s.writeVReg128 d x).advancePC) (hx : x = e.den s0) : Agree s0 (eff i s) (σ.setV d e) := by
  rw [he]; exact ag_adv (ag_wv h d e hx)

/-- An integer instruction writing `r`. -/
theorem ag_x1 (h : Agree s0 s σ) {i : Instr} {r : Reg} {a : A} {σ' : SSt} (e : wrX σ r a = some σ')
    (x : BitVec 64) (he : eff i s = (s.writeReg64 r x).advancePC) (hx : x = a.den s0) :
    Agree s0 (eff i s) σ' := by
  rw [he]; exact ag_adv (ag_wx h e hx)

/-- An integer instruction writing `r` and the flags. -/
theorem ag_xf (h : Agree s0 s σ) {i : Instr} {r : Reg} {a : A} {σ' : SSt} (e : wrX σ r a = some σ')
    (t : A × A × C) (x : BitVec 64) (ps : PState)
    (he : eff i s = ((s.writeReg64 r x).setPState ps).advancePC) (hx : x = a.den s0)
    (hp : ps = flagsDen s0 (some t)) : Agree s0 (eff i s) (σ'.setF t) := by
  rw [he]; exact ag_adv (ag_ps (ag_wx h e hx) t hp)

end

/-! ## Vector instructions -/

theorem snd_three {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q u : Bool} {size : BitVec 2}
    {rm opc rn rd : BitVec 5} (hs : sThree q u size rm opc rn rd σ = some σ') :
    Agree s0 (eff (.simdThreeSame q u size rm opc rn rd) s) σ' := by
  unfold sThree at hs
  split at hs
  all_goals (first | (cases hs; done) | (simp only [Option.some.injEq] at hs; subst hs))
  · refine ag_v1 h (s.readVReg128 rn ^^^ s.readVReg128 rm) rfl ?_
    split
    · rename_i he; subst he; simp only [BitVec.xor_self]; rfl
    · simp only [E.den, ← h.v]; rfl
  · exact ag_v1 h (s.readVReg128 rn &&& s.readVReg128 rm) rfl (by simp only [E.den, ← h.v]; rfl)
  · refine ag_v1 h (s.readVReg128 rn ||| s.readVReg128 rm) rfl ?_
    split
    · rename_i he; subst he; rw [BitVec.or_self]; exact h.v rn
    · simp only [E.den, ← h.v]; rfl
  · exact ag_v1 h (add4s (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (sub4s (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)

theorem snd_two {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q u : Bool} {size : BitVec 2}
    {opc rn rd : BitVec 5} (hs : sTwo q u size opc rn rd σ = some σ') :
    Agree s0 (eff (.simdTwoRegMisc q u size opc rn rd) s) σ' := by
  unfold sTwo at hs
  split at hs
  all_goals (first | (cases hs; done) | (simp only [Option.some.injEq] at hs; subst hs))
  · exact ag_v1 h (~~~(s.readVReg128 rn)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (rev32h (s.readVReg128 rn)) rfl (by simp only [E.den, ← h.v]; rfl)

theorem snd_shift {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q op : Bool} {immh : BitVec 4}
    {immb : BitVec 3} {opc rn rd : BitVec 5} (hs : sShift q op immh immb opc rn rd σ = some σ') :
    Agree s0 (eff (.simdImmShift q op immh immb opc rn rd) s) σ' := by
  unfold sShift at hs
  split at hs
  all_goals (first | (cases hs; done) | (simp only [Option.some.injEq] at hs; subst hs))
  · exact ag_v1 h (ushr4s 20 (s.readVReg128 rn)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (ushr4s 25 (s.readVReg128 rn)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (sli4s 12 (s.readVReg128 rn) (s.readVReg128 rd)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (sli4s 7 (s.readVReg128 rn) (s.readVReg128 rd)) rfl (by simp only [E.den, ← h.v]; rfl)

theorem snd_ext {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q : Bool} {rm : BitVec 5}
    {imm4 : BitVec 4} {rn rd : BitVec 5} (hs : sExt q rm imm4 rn rd σ = some σ') :
    Agree s0 (eff (.simdExt q rm imm4 rn rd) s) σ' := by
  unfold sExt at hs
  cases q
  · cases hs
  · simp only [if_true, Option.some.injEq] at hs; subst hs
    exact ag_v1 h (ext16 (s.readVReg128 rn) (s.readVReg128 rm) imm4.toNat) rfl
      (by simp only [E.den, ← h.v]; rfl)

theorem snd_perm {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q : Bool} {size : BitVec 2}
    {rm : BitVec 5} {opc : BitVec 3} {rn rd : BitVec 5} (hs : sPerm q size rm opc rn rd σ = some σ') :
    Agree s0 (eff (.simdPermute q size rm opc rn rd) s) σ' := by
  unfold sPerm at hs
  split at hs
  all_goals (first | (cases hs; done) | (simp only [Option.some.injEq] at hs; subst hs))
  · exact ag_v1 h (zipE 32 false (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (zipE 32 true (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (zipE 64 false (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (zipE 64 true (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)

theorem tbl_eq (s : State) (rm rn rd : BitVec 5) :
    eff (.simdTbl true rm 0#2 false rn rd) s =
      (s.writeVReg128 rd (tbl1 (s.readVReg128 rn) (s.readVReg128 rm))).advancePC := by
  show (s.writeVReg128 rd _).advancePC = _
  congr 2
  have key : ∀ (i ix : Nat), (if ix < 16 * ((0#2).toNat + 1) then
      s.readVReg128 (rn + BitVec.ofNat 5 (ix / 16)) >>> (ix % 16 * 8) &&& 255#128
      else if false = true then s.readVReg128 rd >>> (i * 8) &&& 255#128 else 0#128) =
      (if ix < 16 * 1 then (s.readVReg128 rn >>> ((ix % 16) * 8)) &&& 0xff#128 else 0#128) := by
    intro i ix
    by_cases hlt : ix < 16
    · rw [if_pos (by simpa using hlt), if_pos (by simpa using hlt), Nat.div_eq_of_lt hlt]
      simp
    · have h1 : ¬ ix < 16 * ((0#2).toNat + 1) := by simpa using hlt
      have h2 : ¬ ix < 16 * 1 := by simpa using hlt
      simp only [h1, h2, if_false, Bool.false_eq_true]
  simp only [key]
  rfl

theorem snd_tbl {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q : Bool} {rm : BitVec 5} {len : BitVec 2}
    {isTbx : Bool} {rn rd : BitVec 5} (hs : sTbl q rm len isTbx rn rd σ = some σ') :
    Agree s0 (eff (.simdTbl q rm len isTbx rn rd) s) σ' := by
  unfold sTbl at hs
  split at hs
  all_goals (first | (cases hs; done) | (simp only [Option.some.injEq] at hs; subst hs))
  exact ag_v1 h _ (tbl_eq s rm rn rd) (by simp only [E.den, ← h.v]; rfl)

theorem snd_ins {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q op : Bool} {imm5 : BitVec 5}
    {imm4 : BitVec 4} {rn rd : BitVec 5} (hs : sIns q op imm5 imm4 rn rd σ = some σ') :
    Agree s0 (eff (.simdInsDup q op imm5 imm4 rn rd) s) σ' := by
  unfold sIns at hs
  split at hs
  · exact ag_x1 h hs (umovW 8 0 (s.readVReg128 rn)) rfl (by simp only [A.den, E.den, ← h.v]; rfl)
  · exact ag_x1 h hs (umovL 64 0 (s.readVReg128 rn)) rfl (by simp only [A.den, E.den, ← h.v]; rfl)
  · exact ag_x1 h hs (umovL 64 1 (s.readVReg128 rn)) rfl (by simp only [A.den, E.den, ← h.v]; rfl)
  all_goals first
    | (obtain ⟨a, ha, hs⟩ := Option.map_eq_some_iff.mp hs
       subst hs
       have hx := rdX_ok h ha
       first
         | exact ag_v1 h (insX 8 0 (s.readReg64 (Reg.fromZRBits rn)) (s.readVReg128 rd)) rfl
             (by simp only [E.den, ← h.v, ← hx]; rfl)
         | exact ag_v1 h (insX 32 0 (s.readReg64 (Reg.fromZRBits rn)) (s.readVReg128 rd)) rfl
             (by simp only [E.den, ← h.v, ← hx]; rfl)
         | exact ag_v1 h (insX 64 0 (s.readReg64 (Reg.fromZRBits rn)) (s.readVReg128 rd)) rfl
             (by simp only [E.den, ← h.v, ← hx]; rfl)
         | exact ag_v1 h (insX 64 1 (s.readReg64 (Reg.fromZRBits rn)) (s.readVReg128 rd)) rfl
             (by simp only [E.den, ← h.v, ← hx]; rfl)
         | skip)
    | (simp only [Option.some.injEq] at hs; subst hs
       exact ag_v1 h (insE 32 0 0 (s.readVReg128 rn) (s.readVReg128 rd)) rfl
         (by simp only [E.den, ← h.v]; rfl))
    | cases hs
  · refine ag_v1 h (dup4s (s.readReg64 (Reg.fromZRBits rn))) rfl ?_
    simp only [E.den, ← hx]

/-! ## Integer instructions -/

theorem snd_carry {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : AddSubOp}
    {rd rn rm : Reg} (hs : sCarry w op rd rn rm σ = some σ') :
    Agree s0 (eff (.addSubCarry w op rd rn rm) s) σ' := by
  cases w
  · cases hs
  obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
  have hx := rdX_ok h ha
  have hy := rdX_ok h hb
  have hc := cin_ok h
  cases op
  · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm) s.pstate.c).1 rfl
      (by rw [hx, hy, hc]; rfl)
  · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm) s.pstate.c).1
      (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm) s.pstate.c).2 rfl
      (by rw [hx, hy, hc]; rfl) (by rw [hx, hy, hc]; rfl)
  · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm)) s.pstate.c).1 rfl
      (by rw [hx, hy, hc]; rfl)
  · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm)) s.pstate.c).1
      (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm)) s.pstate.c).2 rfl
      (by rw [hx, hy, hc]; rfl) (by rw [hx, hy, hc]; rfl)

theorem snd_addShift {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : AddSubOp}
    {rd rn rm : Reg} {sh : ShiftType} {amt : Nat} (hs : sAddShift w op rd rn rm sh amt σ = some σ') :
    Agree s0 (eff (.addSubShift w op rd rn rm sh amt) s) σ' := by
  unfold sAddShift at hs
  split at hs
  · obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    have hy := rdX_ok h hb
    cases op
    · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm <<< 0) false).1 rfl
        (by rw [BitVec.shiftLeft_zero, awc_false_fst, hx, hy]; rfl)
    · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm <<< 0) false).1
        (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm <<< 0) false).2 rfl
        (by rw [BitVec.shiftLeft_zero, hx, hy]; rfl) (by rw [BitVec.shiftLeft_zero, hx, hy]; rfl)
    · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm <<< 0)) true).1 rfl
        (by rw [BitVec.shiftLeft_zero, awc_sub, hx, hy]; rfl)
    · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm <<< 0)) true).1
        (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm <<< 0)) true).2 rfl
        (by rw [BitVec.shiftLeft_zero, awc_sub, hx, hy]; rfl) (by rw [BitVec.shiftLeft_zero, hx, hy]; rfl)
  · cases hs

theorem snd_imm {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : AddSubOp}
    {rd rn : Reg} {imm : BitVec 12} {sh : Bool} (hs : sImm w op rd rn imm sh σ = some σ') :
    Agree s0 (eff (.addSubImm w op rd rn imm sh) s) σ' := by
  unfold sImm at hs
  split at hs
  · obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    cases op
    · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (imm.zeroExtend 64) false).1 rfl
        (by rw [awc_false_fst, hx]; rfl)
    · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (imm.zeroExtend 64) false).1
        (AddWithCarry64 (s.readReg64 rn) (imm.zeroExtend 64) false).2 rfl
        (by rw [hx]; rfl) (by rw [hx]; rfl)
    · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (~~~(imm.zeroExtend 64)) true).1 rfl
        (by rw [awc_sub, hx]; rfl)
    · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (~~~(imm.zeroExtend 64)) true).1
        (AddWithCarry64 (s.readReg64 rn) (~~~(imm.zeroExtend 64)) true).2 rfl
        (by rw [awc_sub, hx]; rfl) (by rw [hx]; rfl)
  · cases hs

theorem snd_logImm {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : LogicalOp}
    {rd rn : Reg} {mask : BitVec 64} (hs : sLogImm w op rd rn mask σ = some σ') :
    Agree s0 (eff (.logicalImm w op rd rn mask) s) σ' := by
  unfold sLogImm at hs
  split at hs
  · obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    exact ag_x1 h hs (s.readReg64 rn &&& mask) rfl (by rw [hx]; rfl)
  · exact ag_x1 h hs (0#64 ||| mask) rfl (by rw [BitVec.zero_or]; rfl)
  · cases hs

theorem snd_logShift {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : LogicalOp}
    {rd rn rm : Reg} {sh : ShiftType} {amt : Nat} (hs : sLogShift w op rd rn rm sh amt σ = some σ') :
    Agree s0 (eff (.logicalShift w op rd rn rm sh amt) s) σ' := by
  unfold sLogShift at hs
  split at hs
  · obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hy := rdX_ok h hb
    exact ag_x1 h hs (0#64 ||| (s.readReg64 rm <<< 0)) rfl
      (by rw [BitVec.shiftLeft_zero, BitVec.zero_or, hy])
  · cases hs

theorem snd_movz {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : MoveWideOp}
    {rd : Reg} {imm : BitVec 16} {hw : Nat} (hs : sMovz w op rd imm hw σ = some σ') :
    Agree s0 (eff (.moveWide w op rd imm hw) s) σ' := by
  unfold sMovz at hs
  split at hs
  · exact ag_x1 h hs ((imm.zeroExtend 64) <<< hw) rfl rfl
  · cases hs

theorem ubfm_lsr (dst src : BitVec 64) (r : Nat) (hr : r < 64) :
    evalBitfield .W64 .UBFM dst src r 63 = src >>> r := by
  simp +decide [evalBitfield, Nat.mod_eq_of_lt hr]

theorem snd_bf {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : BitfieldOp}
    {rd rn : Reg} {immr imms : Nat} (hs : sBf w op rd rn immr imms σ = some σ') :
    Agree s0 (eff (.bitfield w op rd rn immr imms) s) σ' := by
  unfold sBf at hs
  split at hs
  · split at hs
    · rename_i hr
      obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
      have hx := rdX_ok h ha
      exact ag_x1 h hs (evalBitfield .W64 .UBFM (s.readReg64 rd) (s.readReg64 rn) immr 63) rfl
        (by rw [ubfm_lsr _ _ _ hr, hx]; rfl)
    · cases hs
  · cases hs

theorem snd_extr {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {rd rn rm : Reg} {lsb : Nat}
    (hs : sExtr w rd rn rm lsb σ = some σ') : Agree s0 (eff (.extr w rd rn rm lsb) s) σ' := by
  cases w
  · cases hs
  obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
  have hx := rdX_ok h ha
  have hy := rdX_ok h hb
  exact ag_x1 h hs (extr64 (s.readReg64 rn) (s.readReg64 rm) lsb) rfl (by rw [hx, hy]; rfl)

theorem snd_dp3 {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : DataProc3Op}
    {rd rn rm ra : Reg} (hs : sDp3 w op rd rn rm ra σ = some σ') :
    Agree s0 (eff (.dataProc3 w op rd rn rm ra) s) σ' := by
  unfold sDp3 at hs
  split at hs
  · obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    have hy := rdX_ok h hb
    exact ag_x1 h hs (mulLo (s.readReg64 rn) (s.readReg64 rm)) rfl (by rw [hx, hy]; rfl)
  · obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    have hy := rdX_ok h hb
    exact ag_x1 h hs (umulh (s.readReg64 rn) (s.readReg64 rm)) rfl (by rw [hx, hy]; rfl)
  · cases hs

theorem snd_csel {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : CondSelectOp}
    {rd rn rm : Reg} {cc : CondCode} (hs : sCsel w op rd rn rm cc σ = some σ') :
    Agree s0 (eff (.condSelect w op rd rn rm cc) s) σ' := by
  unfold sCsel at hs
  split at hs
  · rename_i x y c hf
    obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    have hy := rdX_ok h hb
    have hp : s.pstate = (AddWithCarry64 (x.den s0) (y.den s0) (c.den s0)).2 := by rw [h.f, hf]; rfl
    exact ag_x1 h hs (if ConditionHolds cc s.pstate = true then s.readReg64 rn else s.readReg64 rm) rfl
      (by rw [hx, hy, hp]; rfl)
  · cases hs

/-! ## Memory instructions -/

theorem snd_ldp {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {signed : Bool}
    {rt1 rt2 : Reg} {addr : AddrMode} (hs : sLdp w signed rt1 rt2 addr σ = some σ') :
    Agree s0 (eff (.ldp w signed rt1 rt2 addr) s) σ' := by
  unfold sLdp at hs
  split at hs
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨σ1, h1, hs⟩ := Option.bind_eq_some_iff.mp hs
    have e : eff (.ldp .W64 false rt1 rt2 (.Offset (.gpr n) off)) s =
        ((s.writeReg64 rt1 (s.mem.read64 (s.readReg64 (.gpr n) + off))).writeReg64 rt2
          (s.mem.read64 (s.readReg64 (.gpr n) + off + 8#64))).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx (ag_wx h h1 (by simp only [A.den, M.den, addOff_den, ← h.m, hb])) hs
      (by simp only [A.den, M.den, addOff_den, ← h.m, hb]))
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨σ0, h0, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨σ1, h1, hs⟩ := Option.bind_eq_some_iff.mp hs
    have e : eff (.ldp .W64 false rt1 rt2 (.PostIndex (.gpr n) off)) s =
        (((s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + off)).writeReg64 rt1
          (s.mem.read64 (s.readReg64 (.gpr n)))).writeReg64 rt2
          (s.mem.read64 (s.readReg64 (.gpr n) + 8#64))).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx (ag_wx (ag_wx h h0 (by simp only [A.den, hb])) h1
      (by simp only [A.den, M.den, ← h.m, hb])) hs (by simp only [A.den, M.den, ← h.m, hb]))
  · cases hs

theorem snd_stp {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth}
    {rt1 rt2 : Reg} {addr : AddrMode} (hs : sStp w rt1 rt2 addr σ = some σ') :
    Agree s0 (eff (.stp w rt1 rt2 addr) s) σ' := by
  unfold sStp at hs
  split at hs
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb', hs⟩ := Option.bind_eq_some_iff.mp hs
    cases hs
    have e : eff (.stp .W64 rt1 rt2 (.Offset (.gpr n) off)) s =
        (s.setMem ((s.mem.write64 (s.readReg64 (.gpr n) + off) (s.readReg64 rt1)).write64
          (s.readReg64 (.gpr n) + off + 8#64) (s.readReg64 rt2))).advancePC := rfl
    rw [e]
    exact ag_adv (ag_mem h _ (by simp only [A.den, M.den, addOff_den, ← h.m, hb, rdX_ok h ha, rdX_ok h hb']))
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb', hs⟩ := Option.bind_eq_some_iff.mp hs
    have e : eff (.stp .W64 rt1 rt2 (.PostIndex (.gpr n) off)) s =
        ((s.setMem ((s.mem.write64 (s.readReg64 (.gpr n)) (s.readReg64 rt1)).write64
          (s.readReg64 (.gpr n) + 8#64) (s.readReg64 rt2))).writeReg64 (.gpr n)
          (s.readReg64 (.gpr n) + off)).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx (ag_mem h _ (by simp only [A.den, M.den, ← h.m, hb, rdX_ok h ha, rdX_ok h hb']))
      hs (by simp only [A.den, hb]))
  · cases hs

theorem snd_ldr {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {sz : MemWidth}
    {signed : Bool} {rt : Reg} {addr : AddrMode} (hs : sLdr w sz signed rt addr σ = some σ') :
    Agree s0 (eff (.ldr w sz signed rt addr) s) σ' := by
  unfold sLdr at hs
  split at hs
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    have e : eff (.ldr .W64 .X64 false rt (.Offset (.gpr n) off)) s =
        (s.writeReg64 rt (s.mem.read64 (s.readReg64 (.gpr n) + off))).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx h hs (by simp only [A.den, M.den, addOff_den, ← h.m, hb]))
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨σ0, h0, hs⟩ := Option.bind_eq_some_iff.mp hs
    have e : eff (.ldr .W32 .B8 false rt (.PreIndex (.gpr n) off)) s =
        ((s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + off)).writeReg64 rt
          (ldb s.mem (s.readReg64 (.gpr n) + off))).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx (ag_wx h h0 (by simp only [A.den, hb])) hs (by simp only [A.den, M.den, ← h.m, hb]))
  · cases hs

theorem snd_str {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {sz : MemWidth} {rt : Reg} {addr : AddrMode}
    (hs : sStr sz rt addr σ = some σ') : Agree s0 (eff (.str sz rt addr) s) σ' := by
  unfold sStr at hs
  split at hs
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    have e : eff (.str .B8 rt (.PostIndex (.gpr n) off)) s =
        ((s.setMem (s.mem.writeSized .B8 (s.readReg64 (.gpr n)) (s.readReg64 rt))).writeReg64 (.gpr n)
          (s.readReg64 (.gpr n) + off)).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx (ag_mem h _ (by simp only [A.den, M.den, ← h.m, hb, rdX_ok h ha])) hs
      (by simp only [A.den, hb]))
  · cases hs

theorem ldRegs_ok {s0 : State} (m : M) (mem : Memory) (hm : mem = m.den s0) (b : A) :
    ∀ (k : Nat) (vt : BitVec 5) (off : BitVec 64) (s : State) (σ : SSt) (ea : BitVec 64),
      Agree s0 s σ → ea = b.den s0 + off →
      Agree s0 (simdLoadRegs .Q128 mem k vt ea s) (ldRegs m k vt b off σ)
  | 0, _, _, _, _, _, h, _ => h
  | k + 1, vt, off, s, σ, ea, h, he => by
    rw [simdLoadRegs, ldRegs]
    refine ldRegs_ok m mem hm b k (vt + 1#5) (off + 16#64) _ _ _ (ag_wv h vt _ ?_) ?_
    · simp only [E.den, addOff_den, ← hm, ← he]; rfl
    · rw [he, BitVec.add_assoc]

theorem stRegs_ok {s0 : State} (rd : BitVec 5 → BitVec 128) (vals : BitVec 5 → E)
    (hv : ∀ j, rd j = (vals j).den s0) (b : A) :
    ∀ (k : Nat) (vt : BitVec 5) (off : BitVec 64) (mem : Memory) (me : M) (ea : BitVec 64),
      mem = me.den s0 → ea = b.den s0 + off →
      simdStoreRegs .Q128 rd k vt ea mem = (stRegs vals k vt b off me).den s0
  | 0, _, _, _, _, _, hm, _ => hm
  | k + 1, vt, off, mem, me, ea, hm, he => by
    rw [simdStoreRegs, stRegs]
    refine stRegs_ok rd vals hv b k (vt + 1#5) (off + 16#64) _ _ _ ?_ ?_
    · simp only [M.den, addOff_den, ← hm, ← he, ← hv]; rfl
    · rw [he, BitVec.add_assoc]

theorem snd_multi {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {isLoad q : Bool} {size : BitVec 2}
    {nregs : Nat} {rn : Reg} {postIdx : Bool} {rm vt : BitVec 5}
    (hs : sMulti isLoad q nregs rn postIdx rm vt σ = some σ') :
    Agree s0 (eff (.simdLdSt1Multi isLoad q size nregs rn postIdx rm vt) s) σ' := by
  unfold sMulti at hs
  split at hs
  · rename_i n
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    cases hs
    have e : eff (.simdLdSt1Multi true true size nregs (.gpr n) false rm vt) s =
        (simdLoadRegs .Q128 s.mem nregs vt (s.readReg64 (.gpr n)) s).advancePC := rfl
    rw [e]
    exact ag_adv (ldRegs_ok _ _ h.m _ _ _ _ _ _ _ h (by rw [hb, BitVec.add_zero]))
  · rename_i n
    split at hs
    · cases hs
    rename_i hn
    simp only [not_or, not_not] at hn
    obtain ⟨hn, hrm⟩ := hn
    subst hrm
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    have e : eff (.simdLdSt1Multi true true size nregs (.gpr n) true 31#5 vt) s =
        ((simdLoadRegs .Q128 s.mem nregs vt (s.readReg64 (.gpr n)) s).writeReg64 (.gpr n)
          (s.readReg64 (.gpr n) + BitVec.ofNat 64 (nregs * 16))).advancePC := rfl
    rw [e]
    refine ag_adv (ag_wx (ldRegs_ok _ _ h.m _ _ _ _ _ _ _ h (by rw [hb, BitVec.add_zero])) hs ?_)
    simp only [A.den, hb]
  · rename_i n
    split at hs
    · cases hs
    rename_i hn
    simp only [not_or, not_not] at hn
    obtain ⟨hn, hrm⟩ := hn
    subst hrm
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    have e : eff (.simdLdSt1Multi false true size nregs (.gpr n) true 31#5 vt) s =
        ((s.setMem (simdStoreRegs .Q128 s.readVReg128 nregs vt (s.readReg64 (.gpr n)) s.mem)).writeReg64
          (.gpr n) (s.readReg64 (.gpr n) + BitVec.ofNat 64 (nregs * 16))).advancePC := rfl
    rw [e]
    refine ag_adv (ag_wx (ag_mem h _ ?_) hs ?_)
    · exact stRegs_ok _ _ h.v _ _ _ _ _ _ _ h.m (by rw [hb, BitVec.add_zero])
    · simp only [A.den, hb]
  · cases hs

/-! ## One instruction, a block -/

theorem sound1 {i : Instr} {s0 s : State} {σ σ' : SSt} (hs : sstep i σ = some σ')
    (h : Agree s0 s σ) : Agree s0 (eff i s) σ' := by
  cases i
  case simdThreeSame => exact snd_three h hs
  case simdTwoRegMisc => exact snd_two h hs
  case simdImmShift => exact snd_shift h hs
  case simdExt => exact snd_ext h hs
  case simdPermute => exact snd_perm h hs
  case simdTbl => exact snd_tbl h hs
  case simdInsDup => exact snd_ins h hs
  case simdLdSt1Multi => exact snd_multi h hs
  case addSubCarry => exact snd_carry h hs
  case addSubShift => exact snd_addShift h hs
  case addSubImm => exact snd_imm h hs
  case logicalImm => exact snd_logImm h hs
  case logicalShift => exact snd_logShift h hs
  case moveWide => exact snd_movz h hs
  case bitfield => exact snd_bf h hs
  case extr => exact snd_extr h hs
  case dataProc3 => exact snd_dp3 h hs
  case condSelect => exact snd_csel h hs
  case nop => cases hs; exact ag_adv h
  case ldp => exact snd_ldp h hs
  case stp => exact snd_stp h hs
  case ldr => exact snd_ldr h hs
  case str => exact snd_str h hs
  all_goals cases hs

theorem run_sound {s0 : State} : ∀ (is : List Instr) (s : State) (σ σ' : SSt),
    run is σ = some σ' → Agree s0 s σ → Agree s0 (runI is s) σ'
  | [], s, σ, σ', hr, h => by cases hr; exact h
  | i :: is, s, σ, σ', hr, h => by
    obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.mp hr
    exact run_sound is (eff i s) σ1 σ' h2 (sound1 h1 h)

theorem run_agree {is : List Instr} {σ : SSt} (hr : run is init = some σ) (s : State) :
    Agree s (runI is s) σ := run_sound is s init σ hr (agree_init s)

/-! ## Snapshots (for the generated files)

`snap σ` lists the 32 vector expressions, the 32 general-register expressions, the memory and the
flags; one `decide +kernel` evaluates `run` once and compares the whole snapshot. -/

theorem snap_v {σ : SSt} {V : List E} {X : List A} {m : M} {f : Option (A × A × C)}
    (h : snap σ = (V, X, m, f)) (j : Nat) (hj : j < 32) : σ.v (BitVec.ofNat 5 j) = V.getD j (.lit 0#128) := by
  have := congrArg (fun t => t.1.getD j (.lit 0#128)) h
  simp only [snap] at this
  rw [← this, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

theorem snap_x {σ : SSt} {V : List E} {X : List A} {m : M} {f : Option (A × A × C)}
    (h : snap σ = (V, X, m, f)) (j : Nat) (hj : j < 32) : σ.x (BitVec.ofNat 5 j) = X.getD j (.lit 0#64) := by
  have := congrArg (fun t => t.2.1.getD j (.lit 0#64)) h
  simp only [snap] at this
  rw [← this, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

theorem snap_m {σ : SSt} {V : List E} {X : List A} {m : M} {f : Option (A × A × C)}
    (h : snap σ = (V, X, m, f)) : σ.m = m := congrArg (fun t => t.2.2.1) h

theorem snap_f {σ : SSt} {V : List E} {X : List A} {m : M} {f : Option (A × A × C)}
    (h : snap σ = (V, X, m, f)) : σ.f = f := congrArg (fun t => t.2.2.2) h

/-- From one evaluation: the block runs symbolically, with snapshot `t`. -/
theorem of_snap {is : List Instr} {t : List E × List A × M × Option (A × A × C)}
    (h : (run is init).map snap = some t) :
    ∃ σ, run is init = some σ ∧ snap σ = t := by
  cases e : run is init with
  | none => rw [e] at h; cases h
  | some σ => rw [e] at h; exact ⟨σ, rfl, Option.some.inj h⟩

end T
end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.KFRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `KF`
(function offsets 0xf0 to 0x108 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.KFSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

theorem run_eq : T.run iKF T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iKF) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iKF s) sym := T.run_agree run_eq.1 s

theorem out_v0 (s : State) : (runI iKF s).vregs.regs 0#5 =
    ((add4s (s.vregs.regs 0#5) (s.vregs.regs 24#5)) &&& (s.vregs.regs 27#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 0 (by decide)]
  show T.E.den s (.and (.add4s (.v 0#5) (.v 24#5)) (.v 27#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v27 (s : State) : (runI iKF s).vregs.regs 27#5 =
    (add4s (s.vregs.regs 5#5) (s.vregs.regs 28#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 27 (by decide)]
  show T.E.den s (.add4s (.v 5#5) (.v 28#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x16 (s : State) : (runI iKF s).regs.regs 16#5 =
    (umovL 64 0 ((add4s (s.vregs.regs 0#5) (s.vregs.regs 24#5)) &&& (s.vregs.regs 27#5))) := by
  rw [(agree s).x, T.snap_x run_eq.2 16 (by decide)]
  show T.A.den s (.lane 64 0 (.and (.add4s (.v 0#5) (.v 24#5)) (.v 27#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x17 (s : State) : (runI iKF s).regs.regs 17#5 =
    (umovL 64 1 ((add4s (s.vregs.regs 0#5) (s.vregs.regs 24#5)) &&& (s.vregs.regs 27#5))) := by
  rw [(agree s).x, T.snap_x run_eq.2 17 (by decide)]
  show T.A.den s (.lane 64 1 (.and (.add4s (.v 0#5) (.v 24#5)) (.v 27#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[16#5, 17#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([16#5, 17#5] : List (BitVec 5))) :
    (runI iKF s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([16#5, 17#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[0#5, 5#5, 27#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 5#5, 27#5] : List (BitVec 5))) :
    (runI iKF s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([0#5, 5#5, 27#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iKF s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK10Kern.KFSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.KMChain
/-! Generated by `gen.py`: segment `KM`, function offsets 0x10c to 0x110 of
`chacha20_poly1305_open` (text offsets 0x424c to 0x4250). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sKM : Slice 16972 wKM := by unfold Slice wKM; decide +kernel
theorem dKM : wKM.map decode = iKM.map some := by decide +kernel
theorem gKM : ∀ i ∈ iKM, Good i := by
  unfold iKM
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainKM (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (h : ∀ d : BitVec 5 → Nat, Rel [] s d (runI iKM s) → Q (runI iKM s)) :
    chain Q iKM s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [] iKM (fun _ => 0) d acc ∧ (True) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iKM
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      Sim.nil _ _)), ?val, ?perm⟩
    case val => exact trivial
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | skip
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r )

theorem reachKM {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 16972) (hal : s.spAligned = true)
    (h : (runI iKM s).status = .Running →
      (runI iKM s).pc = pl.base + BitVec.ofNat 64 16976 →
      (P pl ex).CodeLoaded (runI iKM s).mem → (runI iKM s).sp = s.sp →
      Mono s.mem (runI iKM s).mem → Reach cpu (P pl ex) (runI iKM s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sKM dKM gKM (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainKM s _ hal  (fun _ r  => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.KMRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `KM`
(function offsets 0x10c to 0x110 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.KMSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

theorem run_eq : T.run iKM T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iKM) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iKM s) sym := T.run_agree run_eq.1 s

theorem out_x3 (s : State) : (runI iKM s).regs.regs 3#5 =
    (s.regs.regs 1#5) := by
  rw [(agree s).x, T.snap_x run_eq.2 3 (by decide)]
  show T.A.den s (.reg 1#5) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[3#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([3#5] : List (BitVec 5))) :
    (runI iKM s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([3#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iKM s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iKM s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK10Kern.KMSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.KSChain
/-! Generated by `gen.py`: segment `KS`, function offsets 0x48 to 0x60 of
`chacha20_poly1305_open` (text offsets 0x4188 to 0x41a0). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sKS : Slice 16776 wKS := by unfold Slice wKS; decide +kernel
theorem dKS : wKS.map decode = iKS.map some := by decide +kernel
theorem gKS : ∀ i ∈ iKS, Good i := by
  unfold iKS
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainKS (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (h : ∀ d : BitVec 5 → Nat, Rel [] s d (runI iKS s) → Q (runI iKS s)) :
    chain Q iKS s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [] iKS (fun _ => 0) d acc ∧ (True) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iKS
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      Sim.nil _ _))))))), ?val, ?perm⟩
    case val => exact trivial
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | skip
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r )

theorem reachKS {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 16776) (hal : s.spAligned = true)
    (h : (runI iKS s).status = .Running →
      (runI iKS s).pc = pl.base + BitVec.ofNat 64 16800 →
      (P pl ex).CodeLoaded (runI iKS s).mem → (runI iKS s).sp = s.sp →
      Mono s.mem (runI iKS s).mem → Reach cpu (P pl ex) (runI iKS s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sKS dKS gKS (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainKS s _ hal  (fun _ r  => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.KSRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `KS`
(function offsets 0x48 to 0x60 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.KSSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

theorem run_eq : T.run iKS T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iKS) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iKS s) sym := T.run_agree run_eq.1 s

theorem out_v0 (s : State) : (runI iKS s).vregs.regs 0#5 =
    (s.vregs.regs 24#5) := by
  rw [(agree s).v, T.snap_v run_eq.2 0 (by decide)]
  show T.E.den s (.v 24#5) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v5 (s : State) : (runI iKS s).vregs.regs 5#5 =
    (s.vregs.regs 28#5) := by
  rw [(agree s).v, T.snap_v run_eq.2 5 (by decide)]
  show T.E.den s (.v 28#5) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v10 (s : State) : (runI iKS s).vregs.regs 10#5 =
    (s.vregs.regs 29#5) := by
  rw [(agree s).v, T.snap_v run_eq.2 10 (by decide)]
  show T.E.den s (.v 29#5) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v15 (s : State) : (runI iKS s).vregs.regs 15#5 =
    (s.vregs.regs 30#5) := by
  rw [(agree s).v, T.snap_v run_eq.2 15 (by decide)]
  show T.E.den s (.v 30#5) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x6 (s : State) : (runI iKS s).regs.regs 6#5 =
    (((0x000a#16).zeroExtend 64) <<< 0) := by
  rw [(agree s).x, T.snap_x run_eq.2 6 (by decide)]
  show T.A.den s (.lit (((0x000a#16).zeroExtend 64) <<< 0)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[6#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([6#5] : List (BitVec 5))) :
    (runI iKS s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([6#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[0#5, 5#5, 10#5, 15#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 5#5, 10#5, 15#5] : List (BitVec 5))) :
    (runI iKS s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([0#5, 5#5, 10#5, 15#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iKS s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK10Kern.KSSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.KeyRoundChain
/-! Generated by `gen.py`: segment `KeyRound`, function offsets 0x60 to 0xec of
`chacha20_poly1305_open` (text offsets 0x41a0 to 0x422c). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sKeyRound : Slice 16800 wKeyRound := by unfold Slice wKeyRound; decide +kernel
theorem dKeyRound : wKeyRound.map decode = iKeyRound.map some := by decide +kernel
theorem gKeyRound : ∀ i ∈ iKeyRound, Good i := by
  unfold iKeyRound
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainKeyRound (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (h : ∀ d : BitVec 5 → Nat, Rel [] s d (runI iKeyRound s) → Q (runI iKeyRound s)) :
    chain Q iKeyRound s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [] iKeyRound (fun _ => 0) d acc ∧ (True) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iKeyRound
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      Sim.nil _ _)))))))))))))))))))))))))))))))))))), ?val, ?perm⟩
    case val => exact trivial
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | skip
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r )

theorem reachKeyRound {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 16800) (hal : s.spAligned = true)
    (h : (runI iKeyRound s).status = .Running →
      (runI iKeyRound s).pc = pl.base + BitVec.ofNat 64 16940 →
      (P pl ex).CodeLoaded (runI iKeyRound s).mem → (runI iKeyRound s).sp = s.sp →
      Mono s.mem (runI iKeyRound s).mem → Reach cpu (P pl ex) (runI iKeyRound s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sKeyRound dKeyRound gKeyRound (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainKeyRound s _ hal  (fun _ r  => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.KeyRoundRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `KeyRound`
(function offsets 0x60 to 0xec of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
The segment is cut into 3 parts `KeyRoundSeg.P<k>` (`iKeyRoundP<k>`, function offsets 0x60, 0x98, 0xdc); `KeyRoundSeg.runI_parts` composes them.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw

theorem iKeyRound_parts : iKeyRound = iKeyRoundP1 ++ iKeyRoundP2 ++ iKeyRoundP3 := by decide +kernel

theorem KeyRoundSeg.runI_parts (s : State) : runI iKeyRound s = runI iKeyRoundP3 (runI iKeyRoundP2 (runI iKeyRoundP1 s)) := by
  rw [iKeyRound_parts]
  simp only [runI, List.foldl_append]

end AeadNoLeaksK10Kern

namespace AeadNoLeaksK10Kern.KeyRoundSeg.P1
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

theorem run_eq : T.run iKeyRoundP1 T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iKeyRoundP1) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iKeyRoundP1 s) sym := T.run_agree run_eq.1 s

theorem out_v0 (s : State) : (runI iKeyRoundP1 s).vregs.regs 0#5 =
    (add4s (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)) (sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5))))))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 0 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v5 (s : State) : (runI iKeyRoundP1 s).vregs.regs 5#5 =
    (sli4s 7 ((sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5))))) (tbl1 ((rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))) ^^^ (add4s (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)) (sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))))))) (s.vregs.regs 26#5)))) (ushr4s 25 ((sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))))) ^^^ (add4s (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5))))) (tbl1 ((rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))) ^^^ (add4s (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)) (sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))))))) (s.vregs.regs 26#5)))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 5 (by decide)]
  show T.E.den s (.sli4s 7 (.xor (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))) (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))) (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v10 (s : State) : (runI iKeyRoundP1 s).vregs.regs 10#5 =
    (add4s (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5))))) (tbl1 ((rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))) ^^^ (add4s (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)) (sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))))))) (s.vregs.regs 26#5))) := by
  rw [(agree s).v, T.snap_v run_eq.2 10 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5))))) (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v15 (s : State) : (runI iKeyRoundP1 s).vregs.regs 15#5 =
    (tbl1 ((rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))) ^^^ (add4s (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)) (sli4s 12 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))) (ushr4s 20 ((s.vregs.regs 5#5) ^^^ (add4s (s.vregs.regs 10#5) (rev32h ((s.vregs.regs 15#5) ^^^ (add4s (s.vregs.regs 0#5) (s.vregs.regs 5#5)))))))))) (s.vregs.regs 26#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 15 (by decide)]
  show T.E.den s (.tbl1 (.xor (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))) (.add4s (.add4s (.v 0#5) (.v 5#5)) (.sli4s 12 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))) (.ushr4s 20 (.xor (.v 5#5) (.add4s (.v 10#5) (.rev32h (.xor (.v 15#5) (.add4s (.v 0#5) (.v 5#5)))))))))) (.v 26#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iKeyRoundP1 s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[0#5, 5#5, 10#5, 15#5, 20#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 5#5, 10#5, 15#5, 20#5] : List (BitVec 5))) :
    (runI iKeyRoundP1 s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([0#5, 5#5, 10#5, 15#5, 20#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iKeyRoundP1 s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK10Kern.KeyRoundSeg.P1

namespace AeadNoLeaksK10Kern.KeyRoundSeg.P2
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

theorem run_eq : T.run iKeyRoundP2 T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iKeyRoundP2) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iKeyRoundP2 s) sym := T.run_agree run_eq.1 s

theorem out_v0 (s : State) : (runI iKeyRoundP2 s).vregs.regs 0#5 =
    (add4s (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)) (sli4s 12 ((ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) (rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)))))) (ushr4s 20 ((ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) (rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4))))))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 0 (by decide)]
  show T.E.den s (.add4s (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4))))))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v5 (s : State) : (runI iKeyRoundP2 s).vregs.regs 5#5 =
    (sli4s 7 ((sli4s 12 ((ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) (rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)))))) (ushr4s 20 ((ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) (rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)))))))) ^^^ (add4s (add4s (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) (rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4))))) (tbl1 ((rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)))) ^^^ (add4s (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)) (sli4s 12 ((ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) (rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)))))) (ushr4s 20 ((ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) (rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)))))))))) (s.vregs.regs 26#5)))) (ushr4s 25 ((sli4s 12 ((ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) (rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)))))) (ushr4s 20 ((ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) (rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)))))))) ^^^ (add4s (add4s (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) (rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4))))) (tbl1 ((rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)))) ^^^ (add4s (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)) (sli4s 12 ((ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) (rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)))))) (ushr4s 20 ((ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) (rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)))))))))) (s.vregs.regs 26#5)))))) := by
  rw [(agree s).v, T.snap_v run_eq.2 5 (by decide)]
  show T.E.den s (.sli4s 7 (.xor (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))) (.add4s (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))) (.add4s (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))))) (.v 26#5)))) (.ushr4s 25 (.xor (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))) (.add4s (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))) (.add4s (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))))) (.v 26#5)))))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v10 (s : State) : (runI iKeyRoundP2 s).vregs.regs 10#5 =
    (add4s (add4s (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) (rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4))))) (tbl1 ((rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)))) ^^^ (add4s (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)) (sli4s 12 ((ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) (rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)))))) (ushr4s 20 ((ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) (rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)))))))))) (s.vregs.regs 26#5))) := by
  rw [(agree s).v, T.snap_v run_eq.2 10 (by decide)]
  show T.E.den s (.add4s (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4))))) (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))) (.add4s (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))))) (.v 26#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v15 (s : State) : (runI iKeyRoundP2 s).vregs.regs 15#5 =
    (tbl1 ((rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)))) ^^^ (add4s (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)) (sli4s 12 ((ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) (rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)))))) (ushr4s 20 ((ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4) ^^^ (add4s (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) (rev32h ((ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 12) ^^^ (add4s (s.vregs.regs 0#5) (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 4)))))))))) (s.vregs.regs 26#5)) := by
  rw [(agree s).v, T.snap_v run_eq.2 15 (by decide)]
  show T.E.den s (.tbl1 (.xor (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))) (.add4s (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)) (.sli4s 12 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))) (.ushr4s 20 (.xor (.ext16 (.v 5#5) (.v 5#5) 4) (.add4s (.ext16 (.v 10#5) (.v 10#5) 8) (.rev32h (.xor (.ext16 (.v 15#5) (.v 15#5) 12) (.add4s (.v 0#5) (.ext16 (.v 5#5) (.v 5#5) 4)))))))))) (.v 26#5)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iKeyRoundP2 s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[0#5, 5#5, 10#5, 15#5, 20#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 5#5, 10#5, 15#5, 20#5] : List (BitVec 5))) :
    (runI iKeyRoundP2 s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([0#5, 5#5, 10#5, 15#5, 20#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iKeyRoundP2 s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK10Kern.KeyRoundSeg.P2

namespace AeadNoLeaksK10Kern.KeyRoundSeg.P3
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

theorem run_eq : T.run iKeyRoundP3 T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iKeyRoundP3) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iKeyRoundP3 s) sym := T.run_agree run_eq.1 s

theorem out_v5 (s : State) : (runI iKeyRoundP3 s).vregs.regs 5#5 =
    (ext16 (s.vregs.regs 5#5) (s.vregs.regs 5#5) 12) := by
  rw [(agree s).v, T.snap_v run_eq.2 5 (by decide)]
  show T.E.den s (.ext16 (.v 5#5) (.v 5#5) 12) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v10 (s : State) : (runI iKeyRoundP3 s).vregs.regs 10#5 =
    (ext16 (s.vregs.regs 10#5) (s.vregs.regs 10#5) 8) := by
  rw [(agree s).v, T.snap_v run_eq.2 10 (by decide)]
  show T.E.den s (.ext16 (.v 10#5) (.v 10#5) 8) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v15 (s : State) : (runI iKeyRoundP3 s).vregs.regs 15#5 =
    (ext16 (s.vregs.regs 15#5) (s.vregs.regs 15#5) 4) := by
  rw [(agree s).v, T.snap_v run_eq.2 15 (by decide)]
  show T.E.den s (.ext16 (.v 15#5) (.v 15#5) 4) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x6 (s : State) : (runI iKeyRoundP3 s).regs.regs 6#5 =
    ((s.regs.regs 6#5) - ((0x001#12).zeroExtend 64)) := by
  rw [(agree s).x, T.snap_x run_eq.2 6 (by decide)]
  show T.A.den s (.sub (.reg 6#5) (.lit ((0x001#12).zeroExtend 64))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[6#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([6#5] : List (BitVec 5))) :
    (runI iKeyRoundP3 s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([6#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[5#5, 10#5, 15#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([5#5, 10#5, 15#5] : List (BitVec 5))) :
    (runI iKeyRoundP3 s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([5#5, 10#5, 15#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iKeyRoundP3 s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_flags (s : State) : (runI iKeyRoundP3 s).pstate =
    (AddWithCarry64 (s.regs.regs 6#5) (~~~((0x001#12).zeroExtend 64)) true).2 := by
  rw [(agree s).f, T.snap_f run_eq.2]
  show T.flagsDen s (some ((.reg 6#5), (.not (.lit ((0x001#12).zeroExtend 64))), (.lit true))) = _
  simp only [T.flagsDen, T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK10Kern.KeyRoundSeg.P3
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.Lanes
/-! # Four 32-bit lanes of a 128-bit vector register

`v4 a b c d` is the vector whose lane 0 (bits 0-31) is `a`, lane 1 `b`, lane 2 `c`, lane 3 `d`.
Each lemma below computes one of the semantics' AdvSIMD expressions (as written in
`Arm64.execInstWithSvc`) on `v4` arguments, lane by lane. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AeadNoLeaksK10Kern

open Arm64

theorem gl32 (x : BitVec 32) (n : Nat) (h : 32 ≤ n) : x.getLsbD n = false :=
  BitVec.getLsbD_of_ge x n h

theorem getLsbD_v4 (a b c d : BitVec 32) (i : Nat) :
    (v4 a b c d).getLsbD i =
      if i < 32 then a.getLsbD i else if i < 64 then b.getLsbD (i - 32)
      else if i < 96 then c.getLsbD (i - 64) else d.getLsbD (i - 96) := by
  unfold v4
  simp only [BitVec.getLsbD_append, Nat.sub_sub]
  by_cases h1 : i < 32
  · simp [h1]
  by_cases h2 : i < 64
  · simp [h1, h2, show i - 32 < 32 by omega]
  by_cases h3 : i < 96
  · simp [h1, h2, h3, show ¬ i - 32 < 32 by omega, show i - (32+32) < 32 by omega]
  · simp [h1, h2, h3, show ¬ i - 32 < 32 by omega, show ¬ i - (32+32) < 32 by omega]

@[simp] theorem lane32_v4_0 (a b c d : BitVec 32) : lane32 0 (v4 a b c d) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lane32, getLsbD_v4, hi, -BitVec.getLsbD_eq_getElem]
@[simp] theorem lane32_v4_1 (a b c d : BitVec 32) : lane32 1 (v4 a b c d) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lane32, getLsbD_v4, hi, show ¬ 32 + i < 32 by omega, show 32 + i < 64 by omega,
    -BitVec.getLsbD_eq_getElem]
@[simp] theorem lane32_v4_2 (a b c d : BitVec 32) : lane32 2 (v4 a b c d) = c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lane32, getLsbD_v4, hi, show ¬ 64 + i < 32 by omega, show ¬ 64 + i < 64 by omega,
    show 64 + i < 96 by omega, -BitVec.getLsbD_eq_getElem]
@[simp] theorem lane32_v4_3 (a b c d : BitVec 32) : lane32 3 (v4 a b c d) = d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lane32, getLsbD_v4, hi, show ¬ 96 + i < 32 by omega, show ¬ 96 + i < 64 by omega,
    show ¬ 96 + i < 96 by omega, -BitVec.getLsbD_eq_getElem]

/-! ## Bitwise operations -/

theorem v4_xor (a b c d e f g h : BitVec 32) :
    v4 a b c d ^^^ v4 e f g h = v4 (a ^^^ e) (b ^^^ f) (c ^^^ g) (d ^^^ h) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, getLsbD_v4]
  split <;> (try split) <;> (try split) <;> (try split) <;> simp

/-! ## Lane-wise maps (`zipSimdLanes`, `mapSimdLanes` at 32 bits) -/

theorem M32_eq : M32 = 4294967295#128 := by decide

theorem lane_low (x : BitVec 128) (s : Nat) :
    ((x >>> s) &&& 4294967295#128) = (x.extractLsb' s 32).setWidth 128 := by
  rw [show 4294967295#128 = BitVec.ofNat 128 (2 ^ 32 - 1) by decide]
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  by_cases h : i < 32 <;> simp [h, hi', -BitVec.getLsbD_eq_getElem]

/-- Four masked lanes `y j` (each below `2^32`) shifted into place form `v4`. -/
theorem or4_eq (y0 y1 y2 y3 : BitVec 32) :
    0#128 ||| (y0.setWidth 128 <<< 0) ||| (y1.setWidth 128 <<< 32) ||| (y2.setWidth 128 <<< 64) |||
      (y3.setWidth 128 <<< 96) = v4 y0 y1 y2 y3 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, getLsbD_v4,
    BitVec.getLsbD_zero, hi, decide_true, Bool.true_and, Bool.false_or]
  by_cases h1 : i < 32
  · simp [h1, gl32, show i < 64 by omega, show i < 96 by omega, show i < 128 by omega]
  by_cases h2 : i < 64
  · simp [h1, h2, gl32, show i < 96 by omega, show ¬ i - 32 ≥ 32 by omega]
    rw [gl32 _ _ (by omega)]; simp; omega
  by_cases h3 : i < 96
  · simp [h1, h2, h3, show ¬ i < 32 by omega]
    rw [gl32 y0 _ (by omega), gl32 y1 _ (by omega)]; simp; omega
  · simp [h1, h2, h3]
    rw [gl32 y0 _ (by omega), gl32 y1 _ (by omega), gl32 y2 _ (by omega)]; simp; omega

theorem setWidth_and_M (z : BitVec 128) :
    z &&& 4294967295#128 = (z.setWidth 32).setWidth 128 := by
  have := lane_low z 0
  simp only [BitVec.ushiftRight_zero] at this
  rw [this]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']

/-- `zipSimdLanes` at 32-bit lanes on `Q = 1`, lane by lane. -/
theorem zip32_eq (x y : BitVec 128) (f : BitVec 128 → BitVec 128 → BitVec 128) :
    zipSimdLanes true 32 x y f =
      v4 ((f ((lane32 0 x).setWidth 128) ((lane32 0 y).setWidth 128)).setWidth 32)
        ((f ((lane32 1 x).setWidth 128) ((lane32 1 y).setWidth 128)).setWidth 32)
        ((f ((lane32 2 x).setWidth 128) ((lane32 2 y).setWidth 128)).setWidth 32)
        ((f ((lane32 3 x).setWidth 128) ((lane32 3 y).setWidth 128)).setWidth 32) := by
  have r : zipSimdLanes true 32 x y f = 0#128 |||
      ((f ((x >>> (0 * 32)) &&& M32) ((y >>> (0 * 32)) &&& M32) &&& M32) <<< (0 * 32)) |||
      ((f ((x >>> (1 * 32)) &&& M32) ((y >>> (1 * 32)) &&& M32) &&& M32) <<< (1 * 32)) |||
      ((f ((x >>> (2 * 32)) &&& M32) ((y >>> (2 * 32)) &&& M32) &&& M32) <<< (2 * 32)) |||
      ((f ((x >>> (3 * 32)) &&& M32) ((y >>> (3 * 32)) &&& M32) &&& M32) <<< (3 * 32)) := by
    simp [zipSimdLanes, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range', M32_eq]
  rw [r]
  simp only [M32_eq, Nat.zero_mul, Nat.one_mul, Nat.reduceMul, lane_low, setWidth_and_M]
  rw [← or4_eq]
  rfl

/-- `mapSimdLanes` at 32-bit lanes on `Q = 1`, lane by lane. -/
theorem map32_eq (x : BitVec 128) (f : BitVec 128 → BitVec 128) :
    mapSimdLanes true 32 x f =
      v4 ((f ((lane32 0 x).setWidth 128)).setWidth 32) ((f ((lane32 1 x).setWidth 128)).setWidth 32)
        ((f ((lane32 2 x).setWidth 128)).setWidth 32) ((f ((lane32 3 x).setWidth 128)).setWidth 32) := by
  have r : mapSimdLanes true 32 x f = 0#128 |||
      ((f ((x >>> (0 * 32)) &&& M32) &&& M32) <<< (0 * 32)) |||
      ((f ((x >>> (1 * 32)) &&& M32) &&& M32) <<< (1 * 32)) |||
      ((f ((x >>> (2 * 32)) &&& M32) &&& M32) <<< (2 * 32)) |||
      ((f ((x >>> (3 * 32)) &&& M32) &&& M32) <<< (3 * 32)) := by
    simp [mapSimdLanes, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range', M32_eq]
  rw [r]
  simp only [M32_eq, Nat.zero_mul, Nat.one_mul, Nat.reduceMul, lane_low, setWidth_and_M]
  rw [← or4_eq]
  rfl

theorem sw_add (a b : BitVec 32) : (a.setWidth 128 + b.setWidth 128).setWidth 32 = a + b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
  have := a.isLt; have := b.isLt
  rw [Nat.mod_eq_of_lt (a := a.toNat) (by omega), Nat.mod_eq_of_lt (a := b.toNat) (by omega),
    Nat.mod_eq_of_lt (a := a.toNat + b.toNat) (by omega)]

/-- `ADD Vd.4S, Vn.4S, Vm.4S`. -/
theorem add4s_v4 (a b c d e f g h : BitVec 32) :
    add4s (v4 a b c d) (v4 e f g h) = v4 (a + e) (b + f) (c + g) (d + h) := by
  unfold add4s; rw [zip32_eq]; simp [sw_add]

/-! ## Rotations: `REV32 .8H`, `USHR`+`SLI`, `TBL` with `.Lrol8` -/

theorem rotl16_eq (w : BitVec 32) :
    ((w &&& 65535#32) <<< 16 ||| w >>> 16 &&& 65535#32) = w.rotateLeft 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [show (65535#32) = BitVec.ofNat 32 (2^16-1) by decide]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one,
    BitVec.getLsbD_rotateLeft, hi]
  by_cases h : i < 16
  · simp [h, show (16 % 32) = 16 by rfl]
  · simp [h, show (16 % 32) = 16 by rfl, show i - 16 < 16 by omega]
    intro _; omega

theorem rev32h_eq (v : BitVec 128) :
    rev32h v = v4 ((lane32 0 v).rotateLeft 16) ((lane32 1 v).rotateLeft 16)
      ((lane32 2 v).rotateLeft 16) ((lane32 3 v).rotateLeft 16) := by
  simp [rev32h, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
    rotl16_eq]
  rfl

theorem rev32h_v4 (a b c d : BitVec 32) :
    rev32h (v4 a b c d) = v4 (a.rotateLeft 16) (b.rotateLeft 16) (c.rotateLeft 16) (d.rotateLeft 16) := by
  rw [rev32h_eq]; simp

theorem tbl_rol8 (v : BitVec 128) :
    tbl1 v rol8C = v4 ((lane32 0 v).rotateLeft 8) ((lane32 1 v).rotateLeft 8)
      ((lane32 2 v).rotateLeft 8) ((lane32 3 v).rotateLeft 8) := by
  simp [tbl1, rol8C, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range']
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, getLsbD_v4, lane32, BitVec.getLsbD_rotateLeft,
    BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem tbl_rol8_v4 (a b c d : BitVec 32) :
    tbl1 (v4 a b c d) rol8C = v4 (a.rotateLeft 8) (b.rotateLeft 8) (c.rotateLeft 8) (d.rotateLeft 8) := by
  rw [tbl_rol8]; simp

theorem sw_ushr (a : BitVec 32) (k : Nat) : (a.setWidth 128 >>> k).setWidth 32 = a >>> k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  by_cases h : k + i < 32
  · simp [h, show k + i < 128 by omega]
  · rw [BitVec.getLsbD_of_ge a _ (by omega)]; simp

theorem ushr4s_v4 (k : Nat) (a b c d : BitVec 32) :
    ushr4s k (v4 a b c d) = v4 (a >>> k) (b >>> k) (c >>> k) (d >>> k) := by
  unfold ushr4s; rw [map32_eq]; simp [sw_ushr]

/-- The lane function of `SLI #k` at 32 bits. -/
theorem sw_sli (a e : BitVec 32) (k : Nat) (hk : k < 32) :
    ((e.setWidth 128 &&& ~~~((((1#128 <<< 32) - 1#128) <<< k) &&& ((1#128 <<< 32) - 1#128))) |||
      ((a.setWidth 128 <<< k &&& ((1#128 <<< 32) - 1#128)) &&&
        ((((1#128 <<< 32) - 1#128) <<< k) &&& ((1#128 <<< 32) - 1#128)))).setWidth 32 =
      (e &&& ~~~(BitVec.allOnes 32 <<< k)) ||| (a <<< k) := by
  rw [show ((1#128 <<< 32) - 1#128 : BitVec 128) = 4294967295#128 by decide]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [show (4294967295#128) = BitVec.ofNat 128 (2^32-1) by decide]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one,
    BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and, show i < 128 by omega]
  by_cases h : i < k
  · simp [h]
  · simp [h, show i - k < 32 by omega, show i - k < 128 by omega]

theorem sli4s_v4 (k : Nat) (hk : k < 32) (a b c d e f g h : BitVec 32) :
    sli4s k (v4 a b c d) (v4 e f g h) =
      v4 ((e &&& ~~~(BitVec.allOnes 32 <<< k)) ||| (a <<< k))
        ((f &&& ~~~(BitVec.allOnes 32 <<< k)) ||| (b <<< k))
        ((g &&& ~~~(BitVec.allOnes 32 <<< k)) ||| (c <<< k))
        ((h &&& ~~~(BitVec.allOnes 32 <<< k)) ||| (d <<< k)) := by
  unfold sli4s; rw [zip32_eq]; simp only [lane32_v4_0, lane32_v4_1, lane32_v4_2, lane32_v4_3]
  rw [sw_sli _ _ _ hk, sw_sli _ _ _ hk, sw_sli _ _ _ hk, sw_sli _ _ _ hk]

/-- `USHR t, x, #(32-k)` then `SLI t, x, #k` rotates each lane left by `k`. -/
theorem rot_of_sli (a : BitVec 32) (k : Nat) (hk : 0 < k ∧ k < 32) :
    ((a >>> (32 - k)) &&& ~~~(BitVec.allOnes 32 <<< k)) ||| (a <<< k) = a.rotateLeft k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes, BitVec.getLsbD_rotateLeft, hi,
    decide_true, Bool.true_and, Nat.mod_eq_of_lt hk.2]
  by_cases h : i < k
  · simp [h]
  · simp [h, show i - k < 32 by omega]

theorem rot12_v4 (a b c d : BitVec 32) :
    sli4s 12 (v4 a b c d) (ushr4s 20 (v4 a b c d)) =
      v4 (a.rotateLeft 12) (b.rotateLeft 12) (c.rotateLeft 12) (d.rotateLeft 12) := by
  rw [ushr4s_v4, sli4s_v4 12 (by omega)]
  simp only [show (20 : Nat) = 32 - 12 from rfl, rot_of_sli _ 12 ⟨by omega, by omega⟩]

theorem rot7_v4 (a b c d : BitVec 32) :
    sli4s 7 (v4 a b c d) (ushr4s 25 (v4 a b c d)) =
      v4 (a.rotateLeft 7) (b.rotateLeft 7) (c.rotateLeft 7) (d.rotateLeft 7) := by
  rw [ushr4s_v4, sli4s_v4 7 (by omega)]
  simp only [show (25 : Nat) = 32 - 7 from rfl, rot_of_sli _ 7 ⟨by omega, by omega⟩]

/-! ## `EXT` of a register with itself: lane rotations -/

theorem ext16_4 (a b c d : BitVec 32) : ext16 (v4 a b c d) (v4 a b c d) 4 = v4 b c d a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ext16, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, getLsbD_v4, hi, decide_true, Bool.true_and]
  interval_cases i <;> simp

theorem ext16_8 (a b c d : BitVec 32) : ext16 (v4 a b c d) (v4 a b c d) 8 = v4 c d a b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ext16, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, getLsbD_v4, hi, decide_true, Bool.true_and]
  interval_cases i <;> simp

theorem ext16_12 (a b c d : BitVec 32) : ext16 (v4 a b c d) (v4 a b c d) 12 = v4 d a b c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ext16, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, getLsbD_v4, hi, decide_true, Bool.true_and]
  interval_cases i <;> simp

/-! ## `ZIP1`/`ZIP2`, `DUP`, `INS` -/

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.ChachaMath
/-! # ChaCha20 (RFC 8439) facts for the AArch64 AEAD kernels

The double round on sixteen named words, the block function as rows of four lanes, the bytes of a
vector register, and how `chacha20_encrypt` splits into 64-byte blocks and 16-byte rows. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AeadNoLeaksK10Kern

open Arm64 ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## The double round -/

/-- A list of sixteen words, by its entries. -/
theorem list16_eta (l : List (BitVec 32)) (h : l.length = 16) :
    l = [l[0]!, l[1]!, l[2]!, l[3]!, l[4]!, l[5]!, l[6]!, l[7]!, l[8]!, l[9]!, l[10]!, l[11]!,
      l[12]!, l[13]!, l[14]!, l[15]!] := by
  match l, h with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _ => rfl

theorem qround_length (st : List (BitVec 32)) (x y z w : Nat) : (qround st x y z w).length = st.length := by
  unfold qround; simp

theorem innerBlock_length (st : List (BitVec 32)) : (innerBlock st).length = st.length := by
  simp [innerBlock, qround_length]

theorem rounds_length (k : Nat) (st : List (BitVec 32)) : (rounds k st).length = st.length := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih => simp only [rounds, Function.iterate_succ_apply] at *; rw [ih, innerBlock_length]

theorem rounds_succ (k : Nat) (st : List (BitVec 32)) : rounds (k + 1) st = innerBlock (rounds k st) := by
  simp only [rounds]; exact Function.iterate_succ_apply' innerBlock k st

theorem foldl_range_eq_rounds (st : List (BitVec 32)) :
    ∀ k, (List.range k).foldl (fun st _ => innerBlock st) st = rounds k st
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.foldl_append, foldl_range_eq_rounds st k, rounds_succ]
    simp only [List.foldl_cons, List.foldl_nil]

theorem chacha20Block_eq (key : List (BitVec 8)) (c : BitVec 32) (n : List (BitVec 8)) :
    chacha20Block key c n =
      serialize (List.zipWith (· + ·) (rounds 10 (initState key c n)) (initState key c n)) := by
  simp only [chacha20Block, foldl_range_eq_rounds]

/-! ## Bytes of a vector register (little-endian, as `ST1`/`STR Q` store it) -/

theorem serialize_cons (w : BitVec 32) (l : List (BitVec 32)) :
    serialize (w :: l) = [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8] ++
      serialize l := by
  simp [serialize, List.range, List.range.loop]

theorem vbytes_v4 (a b c d : BitVec 32) : vbytes (v4 a b c d) = serialize [a, b, c, d] := by
  simp only [vbytes, serialize, List.range, List.range.loop, List.map, List.flatMap_cons,
    List.flatMap_nil]
  simp only [List.append_nil, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', getLsbD_v4, hi, decide_true, Bool.true_and]
    interval_cases i <;> simp

/-! ## `chacha20_encrypt` by blocks -/

/-! ## The NEON rounds

`qrH`: one quarter round on rows `A B C D` of one block held horizontally (one row per register),
then the `ext` rotations of the source (`sb`, `sd`: 4/12 for the column half, 12/4 for the diagonal
half). `qr4`: one quarter round on four blocks held vertically (lane `j` of every register is block
`j`); `vdbl`: a double round on sixteen such registers. -/

theorem qrH_v4 (sb sd : Nat) (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 : BitVec 32) :
    qrH sb sd (v4 a0 a1 a2 a3) (v4 b0 b1 b2 b3) (v4 c0 c1 c2 c3) (v4 d0 d1 d2 d3) =
      (let q0 := quarterRound a0 b0 c0 d0
       let q1 := quarterRound a1 b1 c1 d1
       let q2 := quarterRound a2 b2 c2 d2
       let q3 := quarterRound a3 b3 c3 d3
       let B := v4 q0.2.1 q1.2.1 q2.2.1 q3.2.1
       let C := v4 q0.2.2.1 q1.2.2.1 q2.2.2.1 q3.2.2.1
       let D := v4 q0.2.2.2 q1.2.2.2 q2.2.2.2 q3.2.2.2
       (v4 q0.1 q1.1 q2.1 q3.1, ext16 B B sb, ext16 C C 8, ext16 D D sd)) := by
  simp only [qrH, quarterRound, add4s_v4, v4_xor, rev32h_v4, rot12_v4, rot7_v4, tbl_rol8_v4]

theorem dbl_h (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : BitVec 32) :
    (let r := qrH 4 12 (v4 x0 x1 x2 x3) (v4 x4 x5 x6 x7) (v4 x8 x9 x10 x11) (v4 x12 x13 x14 x15)
     qrH 12 4 r.1 r.2.1 r.2.2.1 r.2.2.2) =
    (let y := innerBlock [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15]
     (v4 y[0]! y[1]! y[2]! y[3]!, v4 y[4]! y[5]! y[6]! y[7]!, v4 y[8]! y[9]! y[10]! y[11]!,
      v4 y[12]! y[13]! y[14]! y[15]!)) := by
  simp only [qrH_v4, ext16_4, ext16_8, ext16_12]
  simp only [innerBlock, qround, List.getElem!_cons_succ, List.getElem!_cons_zero, List.set_cons_succ,
    List.set_cons_zero]

theorem dblH_rows (st : List (BitVec 32)) (h : st.length = 16) : dblH (rows st) = rows (innerBlock st) := by
  rw [list16_eta st h]
  exact dbl_h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.KeyRound
/-! # The key block's double round (`.Lopen_init_rounds` body, offsets 0x60–0xec) -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AeadNoLeaksK10O

open Arm64 AeadNoLeaksK10Kern ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem keyRound_dblH (s : State) (h26 : s.vregs.regs 26#5 = rol8C) :
    rowsOf (runI iKeyRound s) = dblH (rowsOf s) := by
  have k1 : ∀ s : State, (runI iKeyRoundP1 s).vregs.regs 26#5 = s.vregs.regs 26#5 :=
    fun s => KeyRoundSeg.P1.v_keep s _ (by decide)
  have k2 : ∀ s : State, (runI iKeyRoundP2 s).vregs.regs 26#5 = s.vregs.regs 26#5 :=
    fun s => KeyRoundSeg.P2.v_keep s _ (by decide)
  have k3 : ∀ s : State, (runI iKeyRoundP3 s).vregs.regs 0#5 = s.vregs.regs 0#5 :=
    fun s => KeyRoundSeg.P3.v_keep s _ (by decide)
  simp only [rowsOf, KeyRoundSeg.runI_parts, KeyRoundSeg.P3.out_v5, KeyRoundSeg.P3.out_v10,
    KeyRoundSeg.P3.out_v15, k3, KeyRoundSeg.P2.out_v0, KeyRoundSeg.P2.out_v5, KeyRoundSeg.P2.out_v10,
    KeyRoundSeg.P2.out_v15, k1, KeyRoundSeg.P1.out_v0, KeyRoundSeg.P1.out_v5, KeyRoundSeg.P1.out_v10,
    KeyRoundSeg.P1.out_v15, h26]
  simp only [dblH, qrH]

theorem keyRound_rows (s : State) (h26 : s.vregs.regs 26#5 = rol8C) (st : List (BitVec 32))
    (hst : st.length = 16) (h : rowsOf s = rows st) :
    rowsOf (runI iKeyRound s) = rows (innerBlock st) := by
  rw [keyRound_dblH s h26, h, dblH_rows st hst]

end AeadNoLeaksK10O
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.Frame
/-! # The kernels' shared frame: constants, prologue, epilogue

`kconst`: the 64 bytes of `.rodata` the kernels load first (`CONSTS`, `INC`, `ROL8`, `CLAMP`), readable
from the lent data; the `adrp`/`add` pairs that address it. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Kern

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## One instruction, carrying `CodeLoaded` -/

theorem reach_stepCL {cpu : V2.Cpu} {p : Program} {s0 : State} {pc : BitVec 64}
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} {s' : State} (hrun : s0.status = .Running) (hCL : p.CodeLoaded m)
    (hf : p.fetchMem m pc = some i)
    (he : execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v) = s')
    (h : p.CodeLoaded s'.mem → Reach cpu p s' Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu p (mkS s0 pc r sp ps m v) Q := by
  have hst : Step p (mkS s0 pc r sp ps m v) s' := he ▸ Step.exec (by simpa using hrun) (by simpa using hf)
  exact Reach.step hrun hf he (h (codeLoaded_steps (Steps.step hst (Steps.refl _)) hCL)) hg

/-! ## Prologue: `stp x29, x30, [sp, #-80]!; mov x29, sp; stp d8, d9, [sp, #16]; …; stp d14, d15, [sp, #64]` -/

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.PolyMath
/-! # Poly1305 message accounting for the AEAD kernels

`accumulate` (RFC 8439's loop) over a message cut into 16-byte blocks, the AEAD's padded message,
and the final reduction modulo `2^130 - 5`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Kern

open ChachaPolyBoringssl Poly1305Boringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem leBytesToNum_lt (x : List (BitVec 8)) : leBytesToNum x < 256 ^ x.length := by
  induction x with
  | nil => simp [leBytesToNum]
  | cons b x ih =>
    simp only [leBytesToNum, List.foldr_cons, List.length_cons] at *
    have := b.isLt
    rw [Nat.pow_succ]
    have h2 : (List.foldr (fun b acc => b.toNat + 256 * acc) 0 x + 1) * 256 ≤ 256 ^ x.length * 256 :=
      Nat.mul_le_mul_right _ ih
    simp only [Nat.add_mul] at h2
    simp at this
    omega

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.Within
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Kern.W

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksK10Fw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem within_elim (P : SepProp) : UserSpace.within P ⊢ P := fun _ h => h.1


theorem within_pre {P F : SepProp} {m : Memory} (hb : Bnd P) (h : m ⊨ P ∗ F) :
    m ⊨ UserSpace.within P ∗ F := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, hp, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  exact ⟨_, SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, ⟨hp, hb _ hp⟩, hf⟩, hm⟩

theorem unwithin {X R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within X ∗ R) : m ⊨ X ∗ R :=
  sat_sep_mono h (within_elim X)

theorem Bnd_pure_sep {p : Prop} {Q : SepProp} (h : p → Bnd Q) : Bnd (⌜p⌝ ∗ Q) := by
  intro x hx
  obtain ⟨h₁, h₂, hd, rfl, hp, hq⟩ := SepProp.holds_sepConj_iff.mp hx
  have e1 : h₁ = Heap.empty := hp.1
  rw [e1, Heap.union_empty_left]
  exact h hp.2 _ hq

end AeadNoLeaksK10Kern.W
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.Frozen
attribute [-instance] _root_.Arm64.instAssociativeSepConj _root_.Arm64.instCommutativeSepConj
attribute [-simp] _root_.Arm64.Heap.disjoint_empty_left _root_.Arm64.Heap.disjoint_empty_right _root_.Arm64.Heap.union_empty_left _root_.Arm64.Heap.union_empty_right _root_.Arm64.sepConj_assoc _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
set_option autoImplicit false
namespace AeadNoLeaksK10Kern.Frozen
open Arm64

theorem write8_cells_ne (m : Memory) (b a : BitVec 64) (v : BitVec 8) (h : a ≠ b) :
    (m.write8 b v).cells a = m.cells a := by
  unfold Memory.write8; simp [h]

theorem perm_write8 (m : Memory) (b a : BitVec 64) (v : BitVec 8) :
    (m.write8 b v).perm a = m.perm a := by
  unfold Memory.write8 Memory.rawPerm Memory.perm
  by_cases h : a = b
  · subst h
    dsimp only
    simp only [↓reduceIte]
    rcases m.cells a with _ | ⟨_ | p, _⟩ <;> rfl
  · simp [h]

theorem allPerm_iff (m : Memory) (p : Option Perm → Bool) (a : BitVec 64) (n : Nat) :
    m.allPerm p a n = true ↔ ∀ i < n, p (m.perm (a + BitVec.ofNat 64 i)) = true := by
  induction n generalizing a with
  | zero => simp [Memory.allPerm]
  | succ n ih =>
    simp only [Memory.allPerm, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, hs⟩ i hi
      rcases i with _ | i
      · simpa using h0
      · have := hs i (by omega)
        have e : a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
          apply BitVec.eq_of_toNat_eq; simp; omega
        rw [e] at this
        exact this
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun i hi => ?_⟩
      have := h (i + 1) (by omega)
      have e : a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
        apply BitVec.eq_of_toNat_eq; simp; omega
      rw [e]
      exact this


theorem KeepRx.refl (m : Memory) : KeepRx m m := fun _ _ => rfl

theorem perm_eq_of_cells {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) :
    m'.perm a = m.perm a := by
  unfold Memory.perm; rw [h]

theorem KeepRx.trans {m₁ m₂ m₃ : Memory} (h₁ : KeepRx m₁ m₂) (h₂ : KeepRx m₂ m₃) : KeepRx m₁ m₃ := by
  intro a ha
  have e1 := h₁ a ha
  have hp : m₂.perm a = some Perm.rx := by rw [perm_eq_of_cells e1]; exact ha
  rw [h₂ a hp, e1]

theorem ne_of_writable {m : Memory} {a b : BitVec 64} (ha : m.perm a = some Perm.rx)
    (hb : ((fun p : Option Perm => p.w && !p.x) (m.perm b)) = true) : a ≠ b := by
  rintro rfl
  rw [ha] at hb
  simp [Option.w, Option.x, Perm.rx] at hb

theorem keep_write8 {m : Memory} {b : BitVec 64} (hb : ((fun p : Option Perm => p.w && !p.x) (m.perm b)) = true)
    (v : BitVec 8) : KeepRx m (m.write8 b v) :=
  fun a ha => write8_cells_ne m b a v (ne_of_writable ha hb)

theorem wr_at {m : Memory} {b : BitVec 64} {n : Nat} (h : m.canWrite b n = true) {i : Nat}
    (hi : i < n) : Wr m (b + BitVec.ofNat 64 i) := (allPerm_iff m _ b n).1 h i hi

theorem keep_write16 {m : Memory} {b : BitVec 64} (h : m.canWrite b 2 = true) (v : BitVec 16) :
    KeepRx m (m.write16 b v) := by
  have h0 : Wr m (b + 0#64) := wr_at h (i := 0) (by omega)
  have h1 : Wr m (b + 1#64) := wr_at h (i := 1) (by omega)
  simp only [Memory.write16]
  refine (keep_write8 h0 _).trans (keep_write8 ?_ _)
  simp only [Wr, perm_write8] at h1 ⊢; exact h1

theorem keep_write32 {m : Memory} {b : BitVec 64} (h : m.canWrite b 4 = true) (v : BitVec 32) :
    KeepRx m (m.write32 b v) := by
  have h0 : Wr m (b + 0#64) := wr_at h (i := 0) (by omega)
  have h1 : Wr m (b + 1#64) := wr_at h (i := 1) (by omega)
  have h2 : Wr m (b + 2#64) := wr_at h (i := 2) (by omega)
  have h3 : Wr m (b + 3#64) := wr_at h (i := 3) (by omega)
  simp only [Memory.write32]
  refine (keep_write8 h0 _).trans ((keep_write8 ?_ _).trans ((keep_write8 ?_ _).trans (keep_write8 ?_ _)))
  all_goals simp only [Wr, perm_write8] at *
  all_goals assumption

theorem keep_write64 {m : Memory} {b : BitVec 64} (h : m.canWrite b 8 = true) (v : BitVec 64) :
    KeepRx m (m.write64 b v) := by
  have h0 : Wr m (b + 0#64) := wr_at h (i := 0) (by omega)
  have h1 : Wr m (b + 1#64) := wr_at h (i := 1) (by omega)
  have h2 : Wr m (b + 2#64) := wr_at h (i := 2) (by omega)
  have h3 : Wr m (b + 3#64) := wr_at h (i := 3) (by omega)
  have h4 : Wr m (b + 4#64) := wr_at h (i := 4) (by omega)
  have h5 : Wr m (b + 5#64) := wr_at h (i := 5) (by omega)
  have h6 : Wr m (b + 6#64) := wr_at h (i := 6) (by omega)
  have h7 : Wr m (b + 7#64) := wr_at h (i := 7) (by omega)
  simp only [Memory.write64]
  refine (keep_write8 h0 _).trans ((keep_write8 ?_ _).trans ((keep_write8 ?_ _).trans
    ((keep_write8 ?_ _).trans ((keep_write8 ?_ _).trans ((keep_write8 ?_ _).trans
    ((keep_write8 ?_ _).trans (keep_write8 ?_ _)))))))
  all_goals simp only [Wr, perm_write8] at *
  all_goals assumption

theorem perm_writeSized (m : Memory) (sz : MemWidth) (b v : BitVec 64) :
    (m.writeSized sz b v).perm = m.perm := by
  funext a
  cases sz <;> simp only [Memory.writeSized, Memory.write16, Memory.write32, Memory.write64, perm_write8]

theorem keep_writeSized {m : Memory} {sz : MemWidth} {b : BitVec 64} (h : m.canWrite b sz.bytes = true)
    (v : BitVec 64) : KeepRx m (m.writeSized sz b v) := by
  cases sz
  · exact keep_write8 (by simpa [Memory.canWrite, Memory.allPerm] using h) _
  · exact keep_write16 h _
  · exact keep_write32 h _
  · exact keep_write64 h _


theorem allPerm_congr {m m' : Memory} (h : m'.perm = m.perm) (p : Option Perm → Bool) (a : BitVec 64)
    (n : Nat) : m'.allPerm p a n = m.allPerm p a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm, h, ih]

theorem foldl_write_keep (sz : MemWidth) (addr : Nat → BitVec 64) (val : Nat → BitVec 64) (l : List Nat) :
    ∀ (m : Memory), (∀ k ∈ l, m.canWrite (addr k) sz.bytes = true) →
      KeepRx m (l.foldl (fun m k => m.writeSized sz (addr k) (val k)) m) := by
  induction l with
  | nil => intro m _; exact KeepRx.refl _
  | cons k l ih =>
    intro m hl
    simp only [List.foldl_cons]
    refine (keep_writeSized (hl k (by simp)) _).trans (ih _ fun k' hk' => ?_)
    have e : (m.writeSized sz (addr k) (val k)).canWrite (addr k') sz.bytes = m.canWrite (addr k') sz.bytes :=
      allPerm_congr (perm_writeSized m sz _ _) _ _ _
    rw [e]; exact hl k' (by simp [hk'])

theorem canWrite_sub {m : Memory} {ea : BitVec 64} {e n : Nat} (h : m.canWrite ea (n * e) = true)
    {k : Nat} (hk : k < n) : m.canWrite (ea + BitVec.ofNat 64 (k * e)) e = true := by
  refine (allPerm_iff m _ _ e).2 fun i hi => ?_
  have := wr_at h (i := k * e + i) (by
    have : (k + 1) * e ≤ n * e := Nat.mul_le_mul_right e hk
    rw [Nat.add_mul] at this; omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact this

theorem foldl_mem (F : State → Nat → State) (hF : ∀ acc k, (F acc k).mem = acc.mem) (l : List Nat) :
    ∀ s : State, (l.foldl F s).mem = s.mem := by
  induction l with
  | nil => intro s; rfl
  | cons k l ih => intro s; simp only [List.foldl_cons]; rw [ih, hF]

theorem advancePC_mem (s : State) : s.advancePC.mem = s.mem := rfl
theorem writeReg64_mem (s : State) (r : Reg) (v : BitVec 64) : (s.writeReg64 r v).mem = s.mem := by
  cases r <;> rfl
theorem setMem_mem (s : State) (m : Memory) : (s.setMem m).mem = m := rfl

theorem lane_keep (i : V2.SimdLaneInstr) (s : State) : KeepRx s.mem (V2.execSimdLane i s).mem := by
  unfold V2.execSimdLane
  dsimp only
  repeat' split
  all_goals first | exact KeepRx.refl _ | skip
  all_goals
    first
    | (repeat rw [advancePC_mem]
       repeat rw [writeReg64_mem]
       rw [foldl_mem _ ?_]
       · exact KeepRx.refl _
       · intro acc k; rfl)
    | (repeat rw [advancePC_mem]
       repeat rw [writeReg64_mem]
       rw [setMem_mem]
       refine foldl_write_keep _ _ _ _ _ fun k hk => ?_
       exact canWrite_sub (by simpa using ‹¬(!s.mem.canWrite _ _) = true›) (List.mem_range.1 hk))
    | skip


/-! ## The other extension groups write no memory -/

theorem fin_mem (s : State) (rd : BitVec 5) (res : BitVec 128) (f : BitVec 32) :
    (V2.SimdScalar.finish s rd res f).mem = s.mem := rfl
theorem undef_mem (s : State) (w : String) : (V2.SimdScalar.undefinedFields s w).mem = s.mem := rfl
theorem finEx_mem (s : State) (rd : BitVec 5) (e : Nat) (r : Except String (BitVec 128))
    (f : Option (BitVec 32)) : (V2.SimdScalar.finishExcept s rd e r f).mem = s.mem := by
  unfold V2.SimdScalar.finishExcept; split <;> rfl

theorem shiftImm_mem (u : Bool) (immh : BitVec 4) (immb : BitVec 3) (op : BitVec 5) (rn rd : BitVec 5)
    (s : State) : (V2.SimdScalar.execShiftImm u immh immb op rn rd s).mem = s.mem := by
  unfold V2.SimdScalar.execShiftImm
  repeat' (first | exact fin_mem _ _ _ _ | exact finEx_mem _ _ _ _ _ | exact undef_mem _ _ | rfl | split | dsimp only)

theorem threeSame_mem (u : Bool) (size : BitVec 2) (rm op rn rd : BitVec 5) (s : State) :
    (V2.SimdScalar.execThreeSame u size rm op rn rd s).mem = s.mem := by
  unfold V2.SimdScalar.execThreeSame
  repeat' (first | exact fin_mem _ _ _ _ | exact finEx_mem _ _ _ _ _ | exact undef_mem _ _ | rfl | split | dsimp only)

theorem threeDiff_mem (size : BitVec 2) (rm : BitVec 5) (op : BitVec 4) (rn rd : BitVec 5) (s : State) :
    (V2.SimdScalar.execThreeDiff size rm op rn rd s).mem = s.mem := by
  unfold V2.SimdScalar.execThreeDiff
  repeat' (first | exact fin_mem _ _ _ _ | exact finEx_mem _ _ _ _ _ | exact undef_mem _ _ | rfl | split | dsimp only)

theorem twoReg_mem (u : Bool) (size : BitVec 2) (op rn rd : BitVec 5) (s : State) :
    (V2.SimdScalar.execTwoRegMisc u size op rn rd s).mem = s.mem := by
  unfold V2.SimdScalar.execTwoRegMisc
  repeat' (first | exact fin_mem _ _ _ _ | exact finEx_mem _ _ _ _ _ | exact undef_mem _ _ | rfl | split | dsimp only)

theorem pairwise_mem (size : BitVec 2) (op rn rd : BitVec 5) (s : State) :
    (V2.SimdScalar.execPairwise size op rn rd s).mem = s.mem := by
  unfold V2.SimdScalar.execPairwise
  repeat' (first | exact fin_mem _ _ _ _ | exact finEx_mem _ _ _ _ _ | exact undef_mem _ _ | rfl | split | dsimp only)

theorem scalar_mem (i : V2.SimdScalar.Instr) (s : State) : (V2.SimdScalar.exec i s).mem = s.mem := by
  cases i <;> simp only [V2.SimdScalar.exec] <;> split
  all_goals first
    | exact shiftImm_mem _ _ _ _ _ _ _ | exact threeSame_mem _ _ _ _ _ _ _
    | exact threeDiff_mem _ _ _ _ _ _ | exact twoReg_mem _ _ _ _ _ _ | exact pairwise_mem _ _ _ _ _
    | rfl

theorem elem_mem (i : V2.SimdElem.Instr) (s : State) : (V2.SimdElem.exec i s).mem = s.mem := by
  unfold V2.SimdElem.exec
  dsimp only
  split <;> rfl

theorem sm_mem (i : V2.CryptoSm.Instr) (s : State) : (V2.CryptoSm.exec i s).mem = s.mem := by
  unfold V2.CryptoSm.exec
  cases i <;> rfl

theorem keep_of_eq {m m' : Memory} (h : m' = m) : KeepRx m m' := by subst h; exact KeepRx.refl _

theorem isa_keep (i : V2.isa.Instr) (s : State) : KeepRx s.mem (V2.isa.exec i s).mem := by
  rcases i with (i | i) | (i | i)
  · exact keep_of_eq (scalar_mem i s)
  · exact keep_of_eq (elem_mem i s)
  · exact lane_keep i s
  · exact keep_of_eq (sm_mem i s)


/-! ## One v2 step keeps the code loaded -/

theorem cl_of_keepRx {p : Program} {m m' : Memory} (h : p.CodeLoaded m) (hk : KeepRx m m') :
    p.CodeLoaded m' := by
  unfold Program.CodeLoaded at h ⊢
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  obtain ⟨e1, e2, e3⟩ := h.2.2 i hi
  have hcl := hk _ e2
  simp only [Memory.read8, Memory.perm, Memory.isLazyFree, hcl] at e1 e2 e3 ⊢
  exact ⟨e1, e2, e3⟩

theorem cl_of_keepsFrozen {p : Program} {m m' : Memory} (h : p.CodeLoaded m)
    (hk : m.KeepsFrozen m') : p.CodeLoaded m' := by
  unfold Program.CodeLoaded at h ⊢
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  obtain ⟨hb, hp, hlf⟩ := h.2.2 i hi
  have hf : m.Frozen (p.base + BitVec.ofNat 64 i) := by
    unfold Memory.Frozen; rw [hp]; rfl
  obtain ⟨hb', hp', hlf', _⟩ := hk _ hf
  exact ⟨hb'.trans hb, hp'.trans hp, hlf'.trans hlf⟩

theorem fetch_base {p : Program} {m : Memory} {pc : BitVec 64} {i : Instr}
    (h : V2.fetchMem V2.isa p m pc = some (.base i)) : p.fetchMem m pc = some i := by
  unfold V2.fetchMem at h
  unfold Program.fetchMem
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · unfold V2.decode at h
        rename_i h1 h2 h3
        simp only [h1, h2, h3, if_false, Bool.false_eq_true, Bool.not_eq_true] at *
        revert h
        cases hd : Arm64.decode (m.read32 pc) with
        | none => simp
        | some j => intro h; simp at h; simp [h]

theorem execBase_cases (cpu : V2.Cpu) (p : Program) (i : Instr) (s : State) :
    (V2.execBase cpu p i s).mem = s.mem ∨ V2.execBase cpu p i s = p.evalInst i s := by
  unfold V2.execBase
  split
  · split
    · split
      · left; show ((s.writeReg64 _ cpu.midr).advancePC).mem = s.mem
        rw [advancePC_mem, writeReg64_mem]
      · left; rfl
    · right; rfl
  · right; rfl

theorem step_cl {cpu : V2.Cpu} {p : Program} {s s' : State} (h : V2.Step V2.isa cpu p s s')
    (p' : Program) (hL : p'.CodeLoaded s.mem) : p'.CodeLoaded s'.mem := by
  cases h with
  | exec hr hf =>
    rename_i d
    unfold V2.execDecoded
    split
    · cases d with
      | base i =>
        have hst : Step p s (p.evalInst i s) := Step.exec hr (fetch_base hf)
        show p'.CodeLoaded (V2.execBase cpu p i s).mem
        rcases execBase_cases cpu p i s with h | h
        · rw [h]; exact hL
        · rw [h]; exact Arm64Facts.steps_codeLoaded_v2 (Steps.step hst (Steps.refl _)) hL
      | ext i => exact cl_of_keepRx hL (isa_keep i s)
    · exact hL
  | halt_unmapped hr hf he => exact hL
  | externHook hr he hk hs => exact cl_of_keepsFrozen hL hk
  | extern_fault hr he hn => exact hL

theorem steps_cl {cpu : V2.Cpu} {p : Program} {s s' : State} (h : V2.Steps V2.isa cpu p s s')
    (p' : Program) (hL : p'.CodeLoaded s.mem) : p'.CodeLoaded s'.mem := by
  induction h with
  | refl _ => exact hL
  | step h1 _ ih => exact ih (step_cl h1 p' hL)

end AeadNoLeaksK10Kern.Frozen
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.SealMath
attribute [-instance] _root_.Arm64.instAssociativeSepConj _root_.Arm64.instCommutativeSepConj
attribute [-simp] _root_.Arm64.Heap.disjoint_empty_left _root_.Arm64.Heap.disjoint_empty_right _root_.Arm64.Heap.union_empty_left _root_.Arm64.Heap.union_empty_right _root_.Arm64.sepConj_assoc _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
/-!
# Pure-math facts about the RFC 8439 reference functions, for the seal kernel

Lengths, the block structure of `chacha20Encrypt`, the Poly1305 loop `accumulate` on 16-aligned
pieces, the AEAD message `macData`, and the order in which the seal kernel hashes
`ct ++ ex ++ pad16 (ct ++ ex)`. `List.replicate n 0#8` plays the role of `zeros n`.
-/

namespace AeadNoLeaksK10OS

open ChachaPolyBoringssl Poly1305Boringssl

/-! ## ChaCha20 block length -/

/-! ## xorBytes -/

/-! ## ChaCha20 encryption: block structure -/

/-! ## pad16 and the AEAD message -/

/-! ## Little-endian values -/

theorem leBytesToNum_nil : leBytesToNum [] = 0 := rfl

theorem leBytesToNum_cons (b : BitVec 8) (bs : List (BitVec 8)) :
    leBytesToNum (b :: bs) = b.toNat + 256 * leBytesToNum bs := rfl

theorem leBytesToNum_append (xs ys : List (BitVec 8)) :
    leBytesToNum (xs ++ ys) = leBytesToNum xs + 256 ^ xs.length * leBytesToNum ys := by
  induction xs with
  | nil => simp [leBytesToNum_nil]
  | cons x xs ih =>
    rw [List.cons_append, leBytesToNum_cons, leBytesToNum_cons, ih, List.length_cons,
      Nat.pow_succ, Nat.mul_add, Nat.add_assoc, Nat.mul_comm (256 ^ xs.length) 256,
      Nat.mul_assoc]

theorem leBytesToNum_leBytes (a n : Nat) :
    leBytesToNum ((List.range n).map fun i => BitVec.ofNat 8 (a / 256 ^ i)) = a % 256 ^ n := by
  induction n with
  | zero => simp [leBytesToNum_nil, Nat.mod_one]
  | succ n ih =>
    rw [List.range_succ, List.map_append, leBytesToNum_append, ih, List.length_map,
      List.length_range, Nat.pow_succ, Nat.mod_mul]
    simp [leBytesToNum_cons, leBytesToNum_nil, BitVec.toNat_ofNat]

/-! ## The Poly1305 loop -/

/-! ## The AEAD tag -/

/-! ## The order in which the seal kernel hashes `ct ++ ex` -/

end AeadNoLeaksK10OS
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Lib
/-! # Shared pieces of the 64-byte and 16-byte tail loops of the open kernel (copied from q724's seal TailLib)

Facts from `Hyp` (placement, CPU bits, `KernelPre`, the buffers' layout, `sp` alignment), memory
permissions in the form the generated segments take (`Rd`, `Wr`), the values of loaded blocks
(`vbytes`, `umovL`), the ciphertext 16 bytes at a time, one Poly1305 block on the registers, and
the fetch of `poly_mul` at a text offset. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10O.L

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern AeadNoLeaksK10OS
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## From `Hyp` -/

section hyp
variable {c : Ctx}

theorem hP (hc : Hyp c) : bsslAeadLib.Placeable c.env.pl := placeable hc.entry.1

theorem hcpu (hc : Hyp c) : CpuHas kbits c.cpu := by
  intro b hb
  simp only [kbits, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact (cpuOk hc.entry.1).1
  · exact (cpuOk hc.entry.1).2

theorem pre (hc : Hyp c) : KernelPre c.g c.s0 ∧ c.g.io.Ok := by
  have h := W.unwithin hc.within
  simp only [kernelOpenSpec] at h
  rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at h
  refine ⟨h.1.1, ?_⟩
  have h2 := h.2
  unfold IoBuf.pre at h2
  rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at h2
  exact h2.1

theorem al (hc : Hyp c) {s : State} (h : s.sp = c.sp1) : s.spAligned = true := by
  have h0 : (c.s0.sp &&& 0b1111#64) = 0#64 := hc.entry.2.2.2.2.1
  unfold State.spAligned
  rw [h]
  unfold Ctx.sp1
  have e : ∀ x : BitVec 64, (x &&& 0b1111#64).toNat = x.toNat % 16 := by
    intro x
    rw [BitVec.toNat_and, show (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have h1 : c.s0.sp.toNat % 16 = 0 := by
    have := congrArg BitVec.toNat h0; rw [e] at this; simpa using this
  simp only [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [e, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

end hyp

/-! ## Permissions -/

/-! ## Values -/

theorem extract8_eq (w : BitVec 128) (i : Nat) :
    w.extractLsb' (8 * i) 8 = BitVec.ofNat 8 (w.toNat / 256 ^ i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [show (256 : Nat) ^ i = 2 ^ (8 * i) by rw [Nat.pow_mul]]

theorem leBytesToNum_vbytes (w : BitVec 128) : leBytesToNum (vbytes w) = w.toNat := by
  have e : vbytes w = (List.range 16).map fun i => BitVec.ofNat 8 (w.toNat / 256 ^ i) := by
    simp only [vbytes, extract8_eq]
  rw [e, leBytesToNum_leBytes]
  exact Nat.mod_eq_of_lt (by have := w.isLt; simpa using this)

theorem umov_val (w : BitVec 128) :
    (umovL 64 0 w).toNat + 2 ^ 64 * (umovL 64 1 w).toNat = w.toNat := by
  simp only [umovL, getSimdLane, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hm : ((1#128 <<< 64) - 1#128).toNat = 2 ^ 64 - 1 := by decide
  rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  have := w.isLt
  simp only [Nat.zero_mul, Nat.pow_zero, Nat.div_one, Nat.one_mul]
  omega

/-! ## The ciphertext 16 bytes at a time -/

/-! ## One Poly1305 block on the registers -/

theorem accR_eq (r : BitVec 5 → BitVec 64) : accR r = acc3 (r 8#5) (r 9#5) (r 10#5) := rfl

/-! ## `poly_mul` fetched at a text offset -/

/-! ## Memory at the labels -/

end AeadNoLeaksK10O.L
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.KMath
/-! # Open kernel: ChaCha20 initial states, row vectors, keystream rows (from q724's seal `MainMath`)

`stB c b`: the initial state of block `b`. The constant rows `sigmaV`, `keyV1`, `keyV2`, `ctrV` as
four lanes; a slot whose rows are `v4` of the words of `rounds 10 st + st` holds block `b`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10O.KM

open Arm64 AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem stB_eq (c : Ctx) (b : Nat) :
    stB c b = [C0, C1, C2, C3, kw c 0, kw c 1, kw c 2, kw c 3, kw c 4, kw c 5, kw c 6, kw c 7,
      BitVec.ofNat 32 b, nw c 0, nw c 1, nw c 2] := by
  simp [stB, initState, constants, leWords, List.range, List.range.loop, kw, nw, C0, C1, C2, C3]

theorem stB_length (c : Ctx) (b : Nat) : (stB c b).length = 16 := by rw [stB_eq]; rfl

/-! ## Rows as four lanes -/

theorem byte_app4 (b0 b1 b2 b3 : BitVec 8) :
    (b3.append (b2.append (b1.append b0))).extractLsb' 0 8 = b0 ∧
    (b3.append (b2.append (b1.append b0))).extractLsb' 8 8 = b1 ∧
    (b3.append (b2.append (b1.append b0))).extractLsb' 16 8 = b2 ∧
    (b3.append (b2.append (b1.append b0))).extractLsb' 24 8 = b3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [BitVec.append_eq, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true,
      Bool.true_and] <;>
    interval_cases i <;> simp

theorem ser16 (bs : List (BitVec 8)) (h : bs.length = 16) :
    serialize [leWord bs 0, leWord bs 1, leWord bs 2, leWord bs 3] = bs := by
  match bs, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], _ =>
    have e0 : serialize ([] : List (BitVec 32)) = [] := rfl
    simp only [serialize_cons, leWord, e0, List.append_nil,
      List.getElem!_cons_succ, List.getElem!_cons_zero, Nat.reduceMul, Nat.reduceAdd,
      (byte_app4 _ _ _ _).1, (byte_app4 _ _ _ _).2.1, (byte_app4 _ _ _ _).2.2.1, (byte_app4 _ _ _ _).2.2.2,
      List.cons_append, List.nil_append]

theorem ofLe_v4 (bs : List (BitVec 8)) (h : bs.length = 16) :
    ofLe bs = v4 (leWord bs 0) (leWord bs 1) (leWord bs 2) (leWord bs 3) := by
  apply BitVec.eq_of_toNat_eq
  rw [← L.leBytesToNum_vbytes (v4 _ _ _ _), vbytes_v4, ser16 bs h]
  unfold ofLe
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have := AeadNoLeaksK10Kern.leBytesToNum_lt bs
  rw [h] at this
  simpa using this

theorem sigmaV_eq : sigmaV = v4 C0 C1 C2 C3 := by decide

theorem getElem!_take' (l : List (BitVec 8)) (n i : Nat) (h : i < n) : (l.take n)[i]! = l[i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, h, if_true]

theorem getElem!_drop' (l : List (BitVec 8)) (n i : Nat) : (l.drop n)[i]! = l[n + i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]

theorem leWord_take (l : List (BitVec 8)) (n i : Nat) (h : 4 * i + 4 ≤ n) :
    leWord (l.take n) i = leWord l i := by
  unfold leWord
  rw [getElem!_take' _ _ _ (by omega), getElem!_take' _ _ _ (by omega), getElem!_take' _ _ _ (by omega),
    getElem!_take' _ _ _ (by omega)]

theorem leWord_drop (l : List (BitVec 8)) (m i : Nat) :
    leWord (l.drop (4 * m)) i = leWord l (m + i) := by
  unfold leWord
  rw [getElem!_drop', getElem!_drop', getElem!_drop', getElem!_drop']
  simp only [show 4 * m + (4 * i + 3) = 4 * (m + i) + 3 by omega, show 4 * m + (4 * i + 2) = 4 * (m + i) + 2 by omega,
    show 4 * m + (4 * i + 1) = 4 * (m + i) + 1 by omega, show 4 * m + 4 * i = 4 * (m + i) by omega]

theorem keyV1_eq (c : Ctx) (hk : c.g.key.length = 32) : keyV1 c = v4 (kw c 0) (kw c 1) (kw c 2) (kw c 3) := by
  unfold keyV1
  rw [ofLe_v4 _ (by simp [hk]), leWord_take _ _ _ (by omega), leWord_take _ _ _ (by omega),
    leWord_take _ _ _ (by omega), leWord_take _ _ _ (by omega)]; rfl

theorem keyV2_eq (c : Ctx) (hk : c.g.key.length = 32) : keyV2 c = v4 (kw c 4) (kw c 5) (kw c 6) (kw c 7) := by
  unfold keyV2
  rw [ofLe_v4 _ (by simp [hk]), show (16 : Nat) = 4 * 4 from rfl, leWord_drop, leWord_drop, leWord_drop,
    leWord_drop]; rfl

theorem leWord_zeros_nonce (c : Ctx) (i : Nat) :
    leWord (zeros 4 ++ c.g.nonce) (1 + i) = nw c i := by
  rw [show nw c i = leWord ((zeros 4 ++ c.g.nonce).drop (4 * 1)) i by unfold nw; simp [zeros],
    leWord_drop]

theorem leWord_zeros0 (l : List (BitVec 8)) : leWord (zeros 4 ++ l) 0 = 0#32 := by
  simp [leWord, zeros]

theorem ctrV_eq (c : Ctx) (hn : c.g.nonce.length = 12) : ctrV c = v4 0#32 (nw c 0) (nw c 1) (nw c 2) := by
  unfold ctrV
  rw [ofLe_v4 _ (by simp [hn, zeros]), leWord_zeros0, show (1 : Nat) = 1 + 0 from rfl, leWord_zeros_nonce,
    show (2 : Nat) = 1 + 1 from rfl, leWord_zeros_nonce, show (3 : Nat) = 1 + 2 from rfl, leWord_zeros_nonce]

/-! ## Slots -/

theorem serialize_drop (l : List (BitVec 32)) (m : Nat) : (serialize l).drop (4 * m) = serialize (l.drop m) := by
  induction l generalizing m with
  | nil => simp [serialize]
  | cons w l ih =>
    cases m with
    | zero => rfl
    | succ m =>
      rw [serialize_cons, List.drop_succ_cons, show 4 * (m + 1) = 4 + 4 * m by omega, ← List.drop_drop,
        List.drop_left' (by simp), ih]

theorem serialize_take (l : List (BitVec 32)) (m : Nat) : (serialize l).take (4 * m) = serialize (l.take m) := by
  induction l generalizing m with
  | nil => simp [serialize]
  | cons w l ih =>
    cases m with
    | zero => simp [serialize]
    | succ m =>
      rw [serialize_cons, List.take_succ_cons, serialize_cons, show 4 * (m + 1) = 4 + 4 * m by omega,
        List.take_append, List.take_of_length_le (by simp)]
      simp only [List.length_cons, List.length_nil, show 4 + 4 * m - (0 + 1 + 1 + 1 + 1) = 4 * m by omega, ih]

theorem ser_chunk (l : List (BitVec 32)) (h : l.length = 16) (r : Nat) (hr : r < 4) :
    ((serialize l).drop (16 * r)).take 16 = serialize [l[4 * r]!, l[4 * r + 1]!, l[4 * r + 2]!, l[4 * r + 3]!] := by
  rw [show 16 * r = 4 * (4 * r) by omega, show (16 : Nat) = 4 * 4 from rfl, serialize_drop, serialize_take,
    list16_eta l h]
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

theorem getElem!_zipWith16 (f : BitVec 32 → BitVec 32 → BitVec 32) (a b : List (BitVec 32)) (ha : a.length = 16)
    (hb : b.length = 16) (i : Nat) (hi : i < 16) : (List.zipWith f a b)[i]! = f a[i]! b[i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_zipWith,
    List.getElem?_eq_getElem (show i < a.length by omega), List.getElem?_eq_getElem (show i < b.length by omega)]
  rfl

/-- Row `r` of block `b` after ten double rounds and the feed-forward is bytes `16 r …` of block `b`. -/
theorem row_bytes (c : Ctx) (b r : Nat) (hr : r < 4) :
    vbytes (v4 ((rounds 10 (stB c b))[4 * r]! + (stB c b)[4 * r]!)
        ((rounds 10 (stB c b))[4 * r + 1]! + (stB c b)[4 * r + 1]!)
        ((rounds 10 (stB c b))[4 * r + 2]! + (stB c b)[4 * r + 2]!)
        ((rounds 10 (stB c b))[4 * r + 3]! + (stB c b)[4 * r + 3]!)) =
      ((c.kb b).drop (16 * r)).take 16 := by
  have l1 : (rounds 10 (stB c b)).length = 16 := by rw [rounds_length, stB_length]
  have l2 := stB_length c b
  rw [vbytes_v4, Ctx.kb, chacha20Block_eq, ← stB,
    ser_chunk _ (by rw [List.length_zipWith, l1, l2]; rfl) r hr,
    getElem!_zipWith16 _ _ _ l1 l2 _ (by omega), getElem!_zipWith16 _ _ _ l1 l2 _ (by omega),
    getElem!_zipWith16 _ _ _ l1 l2 _ (by omega), getElem!_zipWith16 _ _ _ l1 l2 _ (by omega)]

/-- The initial rows of block `b`: the constants, the key, the counter `b` and the nonce. -/
theorem rows_stB (c : Ctx) (hk : c.g.key.length = 32) (hn : c.g.nonce.length = 12) (b : Nat) :
    rows (stB c b) = (sigmaV, keyV1 c, keyV2 c, v4 (BitVec.ofNat 32 b) (nw c 0) (nw c 1) (nw c 2)) := by
  rw [stB_eq, sigmaV_eq, keyV1_eq c hk, keyV2_eq c hk]; rfl

end AeadNoLeaksK10O.KM
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.HashAdCall
/-! # The kernels' call to `.Lpoly_hash_ad_internal`

`bl` at text offset `Fo` (a pc-relative word, no relocation) to the helper at text `0x2e80`
(`hashAdAddr`, 320 bytes before `chacha20_poly1305_seal`), through the sibling statement
`codeOk_poly_hash_ad_internal_v2`: the AD `bytesIn ro x3 ad` and the lent data are passed and given back,
the accumulator advances by `ad ++ pad16 ad`, registers outside `hashAdWrites` and vector registers
other than `v20` are kept. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Kern

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem hashAdAddr_base (pl : Placement) : hashAdAddr pl = pl.base + BitVec.ofNat 64 11904 := by
  have hl : lookup "chacha20_poly1305_seal" bsslAeadText.symbols = some 12224 := by
    unfold bsslAeadText; decide +kernel
  unfold hashAdAddr
  rw [fnAddr_of hl]
  bv_omega

/-- The call: from the `bl` at text offset `Fo` to the instruction after it, with the
contract of `.Lpoly_hash_ad_internal`. -/
theorem hashAd_call {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    (hE : EnvOk cpu env ex) {Fo : Nat} {w : BitVec 32} {off : BitVec 64}
    (S : Slice Fo [w]) (hr : bsslAeadText.relocAt? Fo = none) (hFo : Fo % 4 = 0 ∧ Fo + 4 ≤ 28888)
    (hd : decode w = some (.bl off)) (ht : BitVec.ofNat 64 Fo + off = BitVec.ofNat 64 11904)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P env.pl ex).CodeLoaded m) (hal : sp &&& 0b1111#64 = 0#64)
    {ro : Bool} {ad : List (BitVec 8)} {F : SepProp}
    (h4 : (r 4#5).toNat = ad.length)
    (hcl : clamp ((r 16#5).toNat + 2 ^ 64 * (r 17#5).toNat) = (r 16#5).toNat + 2 ^ 64 * (r 17#5).toNat)
    (h15 : r 15#5 = 1#64) (h10 : (r 10#5).toNat ≤ 4)
    (hB : W.Bnd (bytesIn ro (r 3#5) ad ∗ Lent env.pl))
    (hm : m ⊨ (bytesIn ro (r 3#5) ad ∗ Lent env.pl) ∗ F)
    (h : ∀ (sb : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory) (v' : BitVec 5 → BitVec 128),
      sb.status = .Running → (P env.pl ex).CodeLoaded m' →
      (r' 10#5).toNat ≤ 4 →
      acc3 (r' 8#5) (r' 9#5) (r' 10#5) % p1305 =
        accumulate ((r 16#5).toNat + 2 ^ 64 * (r 17#5).toNat) (acc3 (r 8#5) (r 9#5) (r 10#5))
          (ad ++ pad16 ad) % p1305 →
      (∀ i : BitVec 5, i.toNat ∉ hashAdWrites →
        r' i = upd r 30#5 (env.pl.base + BitVec.ofNat 64 Fo + 4#64) i) →
      (∀ i : BitVec 5, i ≠ 20#5 → v' i = v i) →
      (m' ⊨ (bytesIn ro (r 3#5) ad ∗ Lent env.pl) ∗ F) →
      Reach cpu (P env.pl ex)
        (mkS sb (env.pl.base + BitVec.ofNat 64 Fo + 4#64) r' sp ps' m' v') Q) :
    Reach cpu (P env.pl ex) (mkS s0 (env.pl.base + BitVec.ofNat 64 Fo) r sp ps m v) Q := by
  have hP := placeable hE
  have hf : (P env.pl ex).fetchMem m (env.pl.base + BitVec.ofNat 64 Fo) = some (.bl off) := by
    have := fetch_slice hP hCL S 0 Fo (w := w) rfl ⟨by simp, hFo.1, hFo.2⟩ hr hd
    exact this
  refine reach_stepCL hrun hCL hf (ex_bl off) ?_
  intro _
  have htgt : env.pl.base + BitVec.ofNat 64 Fo + off = hashAdAddr env.pl := by
    rw [hashAdAddr_base, BitVec.add_assoc, ht]
  have rd : ∀ i : BitVec 5, i ≠ 31#5 → i ≠ 30#5 →
      (mkS s0 (env.pl.base + BitVec.ofNat 64 Fo + off)
        (upd r 30#5 (env.pl.base + BitVec.ofNat 64 Fo + 4#64)) sp ps m v).readReg64 (.gpr i) = r i := by
    intro i h1 h2
    rw [mkS_readGpr, if_neg h1, upd_ne _ _ h2]
  have hw : m ⊨ UserSpace.within (hashAdSpec.pre (ro, ad)
      (mkS s0 (env.pl.base + BitVec.ofNat 64 Fo + off)
        (upd r 30#5 (env.pl.base + BitVec.ofNat 64 Fo + 4#64)) sp ps m v) ∗ Lent env.pl) ∗ F := by
    simp only [hashAdSpec, rOf]
    rw [rd 3#5 (by decide) (by decide), rd 4#5 (by decide) (by decide), rd 10#5 (by decide) (by decide),
      rd 15#5 (by decide) (by decide), rd 16#5 (by decide) (by decide), rd 17#5 (by decide) (by decide)]
    refine W.within_pre ?_ ?_
    · rw [sepConj_assoc]; exact W.Bnd_pure_sep fun _ => hB
    · rw [sepConj_assoc, sepConj_assoc, sat_pure_sep]
      rw [sepConj_assoc] at hm
      exact ⟨⟨h4, hcl, h15, h10⟩, hm⟩
  have hpan : ∀ x s s', (hashAdSpec).onPanic x s s' = ⌜False⌝ := fun _ _ _ => rfl
  have hexit : ∀ x c s s', (hashAdSpec).onExit x c s s' = ⌜False⌝ := fun _ _ _ _ => rfl
  have hoom : ∀ x s s', (hashAdSpec).onOom x s s' = ⌜False⌝ := fun _ _ _ => rfl
  refine call_codeOk (spec := fun _ _ => hashAdSpec.keepsTrace) (ro, ad)
    AeadNoLeaksBoringssl.codeOk_poly_hash_ad_internal hE hpan hexit hoom htgt F hrun hal hCL ?_ hw ?_ ?_
  · exact fun sf hs => Frozen.steps_cl hs _ hCL
  · intro sf hpost
    simp only [Spec.keepsTrace] at hpost
    rw [sepConj_assoc, sat_pure_sep] at hpost
    exact hpost.1
  intro sf hret hpost
  have e : mkS sf sf.pc sf.regs.regs sf.sp sf.pstate sf.mem sf.vregs.regs = sf := mkS_self sf
  rw [hret.pc, hret.sp, upd_same] at e
  rw [← e]
  simp only [Spec.keepsTrace] at hpost
  rw [sepConj_assoc, sat_pure_sep] at hpost
  replace hpost := hpost.2
  simp only [hashAdSpec] at hpost
  rw [sepConj_assoc, sat_pure_sep] at hpost
  obtain ⟨⟨p10, pacc, pregs, pv⟩, hm'⟩ := hpost
  have rf : ∀ i : BitVec 5, i ≠ 31#5 → sf.readReg64 (.gpr i) = sf.regs.regs i :=
    fun i hi => readGpr_eq sf i hi
  rw [rd 3#5 (by decide) (by decide)] at hm'
  rw [rf 10#5 (by decide)] at p10
  simp only [accOf, rOf] at pacc
  rw [rf 8#5 (by decide), rf 9#5 (by decide), rf 10#5 (by decide), rd 8#5 (by decide) (by decide),
    rd 9#5 (by decide) (by decide), rd 10#5 (by decide) (by decide), rd 16#5 (by decide) (by decide),
    rd 17#5 (by decide) (by decide)] at pacc
  exact h sf _ _ _ _ hret.running hret.code p10 pacc (fun i hi => pregs i hi) (fun i hi => pv i hi)
    (Satisfies.of_eq hm' (by ac_rfl))

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.T16Ok
/-! # The last partial block of the open kernel (`0xda8–0xe6c`)

`cbz x2, finalize`; then the `m = n - k < 16` remaining input bytes are gathered into `v20`
(backwards, `ldrb` pre-index on `x7`, `ext #15` rotating up) with the mask `v21` (`0xff` per
byte gathered); `and`, hashed as one padded block (`adds/adcs/adc` with `x15 = 1`, `poly_mul`),
xored with the keystream `v0` and stored one byte at a time (`umov`, `strb` post-index on `x0`,
`ext #1` rotating down). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AeadNoLeaksK10O

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

namespace T16

theorem sub1_ofNat (a : Nat) (ha : 1 ≤ a) (ha' : a < 2 ^ 38) :
    BitVec.ofNat 64 a - (0x001#12).zeroExtend 64 = BitVec.ofNat 64 (a - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat, Nat.reducePow]
  rw [show ((0x001#12 : BitVec 12).zeroExtend 64).toNat = 1 by decide]
  omega

/-! ## The store loop (`0xe5c–0xe6c`) -/

/-! ## The compose loop (`0xdc0–0xdd4`) -/

/-! ## The padded block: `and`, hash, `poly_mul`, xor (`0xdd8–0xe58`) -/

end T16

end AeadNoLeaksK10O
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.KeyOk
/-! # More than 128 bytes: the key block and the AD call (`0x48–0x10c`)

`mov v0, v24; mov v5, v28; mov v10, v29; mov v15, v30; mov x6, #10` (segment `KS`), ten double rounds
on the rows (`KeyRound`, `subs x6, x6, #1` included; `b.hi 0x60`), `add v0, v0, v24; add v5, v5, v28`,
the clamp `and v0, v0, v27`, `mov x16, v0.d[0]; mov x17, v0.d[1]; mov v27, v5` (`KF`): the Poly1305
key `r` (clamped) and `s` from the first 32 bytes of block 0. Then `bl .Lpoly_hash_ad_internal` and
`mov x3, x1` (`KM`): the main loop head with nothing written. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AeadNoLeaksK10O

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

namespace Key

/-! ## The clamp -/

theorem mask64 : ((1#128 <<< 64) - 1#128 : BitVec 128) = (BitVec.allOnes 64).setWidth 128 := by decide

theorem umovL_and (a b : BitVec 128) (i : Nat) (hi : i < 2) :
    umovL 64 i (a &&& b) = umovL 64 i a &&& umovL 64 i b := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [umovL, getSimdLane, mask64, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [hj, show j < 128 by omega]

theorem clamp_regs (A : BitVec 128) :
    (umovL 64 0 (A &&& clampM)).toNat + 2 ^ 64 * (umovL 64 1 (A &&& clampM)).toNat = clamp A.toNat ∧
      (umovL 64 0 (A &&& clampM)).toNat < 2 ^ 60 ∧ (umovL 64 1 (A &&& clampM)).toNat < 2 ^ 60 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [L.umov_val, BitVec.toNat_and]; rfl
  · rw [umovL_and _ _ _ (by decide), show umovL 64 0 clampM = 0x0ffffffc0fffffff#64 by decide,
      BitVec.toNat_and]
    exact lt_of_le_of_lt Nat.and_le_right (by decide)
  · rw [umovL_and _ _ _ (by decide), show umovL 64 1 clampM = 0x0ffffffc0ffffffc#64 by decide,
      BitVec.toNat_and]
    exact lt_of_le_of_lt Nat.and_le_right (by decide)

theorem clamp_clamp (x : Nat) : clamp (clamp x) = clamp x := by
  unfold clamp; rw [Nat.and_assoc, Nat.and_self]

/-! ## The rounds loop (`0x60–0xec`) -/

theorem kr_x (s : State) (i : BitVec 5) (h : i ≠ 6#5) : (runI iKeyRound s).regs.regs i = s.regs.regs i := by
  rw [KeyRoundSeg.runI_parts, KeyRoundSeg.P3.x_keep _ _ (by simpa using h), KeyRoundSeg.P2.x_keep _ _ (by simp),
    KeyRoundSeg.P1.x_keep _ _ (by simp)]

theorem kr_x6 (s : State) : (runI iKeyRound s).regs.regs 6#5 = s.regs.regs 6#5 - (0x001#12).zeroExtend 64 := by
  rw [KeyRoundSeg.runI_parts, KeyRoundSeg.P3.out_x6, KeyRoundSeg.P2.x_keep _ _ (by simp),
    KeyRoundSeg.P1.x_keep _ _ (by simp)]

theorem kr_flags (s : State) : (runI iKeyRound s).pstate =
    (AddWithCarry64 (s.regs.regs 6#5) (~~~((0x001#12).zeroExtend 64)) true).2 := by
  rw [KeyRoundSeg.runI_parts, KeyRoundSeg.P3.out_flags, KeyRoundSeg.P2.x_keep _ _ (by simp),
    KeyRoundSeg.P1.x_keep _ _ (by simp)]

theorem kr_v (s : State) (i : BitVec 5) (h : i ∉ ([0#5, 5#5, 10#5, 15#5, 20#5] : List (BitVec 5))) :
    (runI iKeyRound s).vregs.regs i = s.vregs.regs i := by
  rw [KeyRoundSeg.runI_parts, KeyRoundSeg.P3.v_keep _ _ (by simp at h ⊢; tauto), KeyRoundSeg.P2.v_keep _ _ h,
    KeyRoundSeg.P1.v_keep _ _ h]

theorem kr_mem (s : State) : (runI iKeyRound s).mem = s.mem := by
  rw [KeyRoundSeg.runI_parts, KeyRoundSeg.P3.out_mem, KeyRoundSeg.P2.out_mem, KeyRoundSeg.P1.out_mem]

theorem sBr : Slice 16940 [0x54fffba8#32] := by unfold Slice; decide +kernel

theorem fBr {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl)
    {m : Memory} (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 16940) = some (.bCond .HI 0xffffffffffffff74#64) :=
  fetch1 hP sBr (by decide +kernel) (by decide) (by decide) (by decide +kernel) hCL

theorem rstep (c : Ctx) (hc : Hyp c) (s1 : State) (h26 : s1.vregs.regs 26#5 = rol8C)
    (hal : s1.spAligned = true) (Q : State → Prop)
    (hx : ∀ s, RInv c s1 0xf0 10 s → Reach c.cpu c.p s Q) (d : Nat) (s : State) (hd : d < 10)
    (hi : RInv c s1 0x60 d s)
    (ih : d + 1 < 10 → ∀ s', RInv c s1 0x60 (d + 1) s' → Reach c.cpu c.p s' Q) :
    Reach c.cpu c.p s Q := by
  have hP := L.hP hc
  have hcpu := L.hcpu hc
  refine reachKeyRound hP s _ hi.run hi.cl (by rw [hi.pc]; rfl) (by
    have : s.spAligned = s1.spAligned := by simp [State.spAligned, hi.sp]
    rw [this]; exact hal) ?_
  intro hrun hpc hcl hsp _
  have hrows : rowsOf (runI iKeyRound s) = rows (rounds (d + 1) (KM.stB c 0)) := by
    rw [keyRound_rows s (by rw [hi.vk _ (by decide)]; exact h26) _
      (by rw [rounds_length, KM.stB_length]) hi.rows, rounds_succ]
  have hx6 : (runI iKeyRound s).regs.regs 6#5 = BitVec.ofNat 64 (10 - (d + 1)) := by
    rw [kr_x6, hi.x6, T16.sub1_ofNat _ (by omega) (by omega)]; congr 1
  have hcond : ConditionHolds .HI (runI iKeyRound s).pstate = decide (d + 1 < 10) := by
    rw [kr_flags, hi.x6, hi_cmp]
    simp only [BitVec.toNat_ofNat]
    rw [show ((0x001#12 : BitVec 12).zeroExtend 64).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]
    simp only [decide_eq_decide]; omega
  have kx : ∀ i : BitVec 5, i ≠ 6#5 → (runI iKeyRound s).regs.regs i = s1.regs.regs i :=
    fun i h => by rw [kr_x s i h]; exact hi.xk i h
  have kv : ∀ i : BitVec 5, i ∉ ([0#5, 5#5, 10#5, 15#5, 20#5] : List (BitVec 5)) →
      (runI iKeyRound s).vregs.regs i = s1.vregs.regs i :=
    fun i h => by rw [kr_v s i h]; exact hi.vk i h
  have km : (runI iKeyRound s).mem = s1.mem := by rw [kr_mem]; exact hi.mem
  have ksp : (runI iKeyRound s).sp = s1.sp := by rw [hsp]; exact hi.sp
  refine reach_bcond hrun (by rw [hpc]; exact fBr hP hcl) ?_
  rw [hcond]
  generalize runI iKeyRound s = t at *
  have mk : ∀ (o : Nat) (q : BitVec 64), q = c.pcAt o → RInv c s1 o (d + 1) { t with pc := q } :=
    fun o q hq => ⟨hrun, hcl, hq, ksp, hx6, kx, kv, km, hrows⟩
  by_cases hlt : d + 1 < 10
  · rw [decide_eq_true hlt, if_pos rfl]
    exact ih hlt _ (mk 0x60 (t.pc + 0xffffffffffffff74#64) (by rw [hpc, BitVec.add_assoc]; rfl))
  · rw [decide_eq_false hlt]
    simp only [Bool.false_eq_true, if_false]
    have h10 : d + 1 = 10 := by omega
    have := mk 0xf0 (t.pc + 4#64) (by rw [hpc, BitVec.add_assoc]; rfl)
    rw [h10] at this
    exact hx _ this

theorem loop (c : Ctx) (hc : Hyp c) (s1 : State) (h26 : s1.vregs.regs 26#5 = rol8C)
    (hal : s1.spAligned = true) (Q : State → Prop)
    (hx : ∀ s, RInv c s1 0xf0 10 s → Reach c.cpu c.p s Q) :
    ∀ s, RInv c s1 0x60 0 s → Reach c.cpu c.p s Q := by
  have main : ∀ e d s, 10 - d ≤ e + 1 → d < 10 → RInv c s1 0x60 d s → Reach c.cpu c.p s Q := by
    intro e
    induction e with
    | zero => intro d s he hd hi; exact rstep c hc s1 h26 hal Q hx d s hd hi (fun h => absurd h (by omega))
    | succ e ih =>
      intro d s he hd hi
      exact rstep c hc s1 h26 hal Q hx d s hd hi (fun h s' hi' => ih (d + 1) s' (by omega) h hi')
  intro s hi
  exact main 9 0 s (by omega) (by omega) hi

theorem notin_sub {i : BitVec 5} {l l' : List (BitVec 5)} (hs : ∀ x ∈ l', x ∈ l) (h : i ∉ l) : i ∉ l' :=
  fun h' => h (hs _ h')

/-! ## Feed-forward of rows 0 and 1 of block 0 -/

theorem ff_rows (c : Ctx) (hk : c.g.key.length = 32) (hn : c.g.nonce.length = 12) :
    vbytes (add4s (rows (rounds 10 (KM.stB c 0))).1 sigmaV) = (c.kb 0).take 16 ∧
      vbytes (add4s (rows (rounds 10 (KM.stB c 0))).2.1 (keyV1 c)) = ((c.kb 0).drop 16).take 16 := by
  have e := KM.rows_stB c hk hn 0
  have e1 : sigmaV = (rows (KM.stB c 0)).1 := by rw [e]
  have e2 : keyV1 c = (rows (KM.stB c 0)).2.1 := by rw [e]
  rw [e1, e2]
  simp only [rows, add4s_v4]
  refine ⟨?_, ?_⟩
  · have h := KM.row_bytes c 0 0 (by decide)
    simpa using h
  · have h := KM.row_bytes c 0 1 (by decide)
    simpa using h

theorem sCall : Slice 16968 [0x97fffb0e#32] := by unfold Slice; decide +kernel

/-- More than 128 bytes: the key block, the AD call, then the main loop. -/
theorem key_ok_oai (c : Ctx) (hc : Hyp c) (hm : KMain c) : KKey c := by
  intro ro A s0 hp hn
  have hP := L.hP hc
  have hcpu := L.hcpu hc
  have hpre := (L.pre hc).1
  have hk : c.g.key.length = 32 := hpre.2.1
  have hnl : c.g.nonce.length = 12 := hpre.2.2.1
  refine reachKS hP s0 _ hp.run hp.cl (by rw [hp.pc]; rfl) (L.al hc hp.sp) ?_
  intro hrunS hpcS hclS hspS _
  generalize hs1 : runI iKS s0 = s1 at *
  have s1x : ∀ i : BitVec 5, i ≠ 6#5 → s1.regs.regs i = s0.regs.regs i := fun i h => by
    rw [← hs1]; exact KSSeg.x_keep s0 i (by simpa using h)
  have s1v : ∀ i : BitVec 5, i ∉ ([0#5, 5#5, 10#5, 15#5] : List (BitVec 5)) →
      s1.vregs.regs i = s0.vregs.regs i := fun i h => by rw [← hs1]; exact KSSeg.v_keep s0 i h
  have s1rows : rowsOf s1 = rows (rounds 0 (KM.stB c 0)) := by
    show rowsOf s1 = rows (KM.stB c 0)
    rw [KM.rows_stB c hk hnl 0, ← hs1]
    simp only [rowsOf, KSSeg.out_v0, KSSeg.out_v5, KSSeg.out_v10, KSSeg.out_v15, hp.v24, hp.v28, hp.v29,
      hp.v30, KM.ctrV_eq c hnl]
  have s1x6 : s1.regs.regs 6#5 = BitVec.ofNat 64 (10 - 0) := by rw [← hs1, KSSeg.out_x6]; decide
  have s1m : s1.mem = s0.mem := by rw [← hs1]; exact KSSeg.out_mem s0
  have s1sp : s1.sp = c.sp1 := by rw [hspS]; exact hp.sp
  refine loop c hc s1 (by rw [s1v _ (by decide)]; exact hp.v26) (L.al hc s1sp) _ ?_ s1
    ⟨hrunS, hclS, by rw [hpcS]; rfl, rfl, s1x6, fun _ _ => rfl, fun _ _ => rfl, rfl, s1rows⟩
  intro s hr
  have v0s : s.vregs.regs 0#5 = (rows (rounds 10 (KM.stB c 0))).1 := congrArg Prod.fst hr.rows
  have v5s : s.vregs.regs 5#5 = (rows (rounds 10 (KM.stB c 0))).2.1 := congrArg (fun x => x.2.1) hr.rows
  have sx : ∀ i : BitVec 5, i ≠ 6#5 → s.regs.regs i = s0.regs.regs i := fun i h => by
    rw [hr.xk i h, s1x i h]
  have sv : ∀ i : BitVec 5, i ∉ ([0#5, 5#5, 10#5, 15#5, 20#5] : List (BitVec 5)) →
      s.vregs.regs i = s0.vregs.regs i := fun i h => by
    rw [hr.vk i h, s1v i (by simp at h ⊢; tauto)]
  have ssp : s.sp = c.sp1 := by rw [hr.sp, s1sp]
  refine reachKF hP s _ hr.run hr.cl (by rw [hr.pc]; rfl) (L.al hc ssp) ?_
  intro hrunF hpcF hclF hspF _
  have ff := ff_rows c hk hnl
  -- the key `r` (clamped) and `s`
  have eA : (runI iKF s).vregs.regs 0#5 =
      add4s (rows (rounds 10 (KM.stB c 0))).1 sigmaV &&& Key.clampM := by
    rw [KFSeg.out_v0, v0s, sv _ (by decide), hp.v24, sv _ (by decide), hp.v27]; rfl
  have hcr := clamp_regs (add4s (rows (rounds 10 (KM.stB c 0))).1 sigmaV)
  have e16 : (runI iKF s).regs.regs 16#5 = umovL 64 0 (add4s (rows (rounds 10 (KM.stB c 0))).1 sigmaV &&& clampM) := by
    rw [KFSeg.out_x16, ← KFSeg.out_v0, eA]
  have e17 : (runI iKF s).regs.regs 17#5 = umovL 64 1 (add4s (rows (rounds 10 (KM.stB c 0))).1 sigmaV &&& clampM) := by
    rw [KFSeg.out_x17, ← KFSeg.out_v0, eA]
  have hkey : keyR (runI iKF s).regs.regs = c.rN := by
    unfold keyR; rw [e16, e17, hcr.1, ← L.leBytesToNum_vbytes, ff.1]; rfl
  have hsN : c.sN < 2 ^ 128 := by
    unfold Ctx.sN
    have := AeadNoLeaksK10Kern.leBytesToNum_lt (((c.kb 0).drop 16).take 16)
    have hl : (((c.kb 0).drop 16).take 16).length ≤ 16 := by simp
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) hl |>.trans (by decide))
  have e27 : (runI iKF s).vregs.regs 27#5 = BitVec.ofNat 128 c.sN := by
    rw [KFSeg.out_v27, v5s, sv _ (by decide), hp.v28]
    apply BitVec.eq_of_toNat_eq
    rw [← L.leBytesToNum_vbytes, ff.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsN]; rfl
  -- the AD call
  have fx : ∀ i : BitVec 5, i ∉ ([6#5, 16#5, 17#5] : List (BitVec 5)) →
      (runI iKF s).regs.regs i = s0.regs.regs i := fun i h => by
    rw [KFSeg.x_keep s i (notin_sub (by decide) h), sx i (by rintro rfl; exact h (by decide))]
  have fv : ∀ i : BitVec 5, i ∉ ([0#5, 5#5, 10#5, 15#5, 20#5, 27#5] : List (BitVec 5)) →
      (runI iKF s).vregs.regs i = s0.vregs.regs i := fun i h => by
    rw [KFSeg.v_keep s i (notin_sub (by decide) h), sv i (notin_sub (by decide) h)]
  have fm : (runI iKF s).mem = s0.mem := by rw [KFSeg.out_mem, hr.mem, s1m]
  have fsp : (runI iKF s).sp = c.sp1 := by rw [hspF, ssp]
  have hal : (runI iKF s).sp &&& 0b1111#64 = 0#64 := by
    have := L.al hc fsp; simpa [State.spAligned] using this
  have h3 : (runI iKF s).regs.regs 3#5 = c.adPtr := by rw [fx _ (by decide), hp.x3]
  refine Reach.congr (mkS_self (runI iKF s)) ?_
  rw [hpcF]
  refine hashAd_call hc.entry.1 sCall (off := 0xffffffffffffec38#64) (by decide +kernel) ⟨by decide, by decide⟩ (by decide) (by decide)
    hrunF hclF hal (ro := ro) (ad := c.g.ad)
    (F := A ∗ (c.data ↦ₛ c.dataBytes) ∗ (c.sp1 ↦ₛ saved c.s0.regs.regs c.s0.vregs.regs) ∗ c.R)
    (by rw [fx _ (by decide), hp.x4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp.adLen])
    (by rw [← keyR, hkey]; exact clamp_clamp _)
    (by rw [fx _ (by decide)]; exact hp.x15) (by rw [fx _ (by decide), hp.x10]; decide)
    (by rw [h3]; exact hp.adB) (by rw [h3, fm]; exact hp.mem) ?_
  intro sb r' ps' m' v' hrun' hcl' h10' hacc' hkeep hv' hm'
  have rk : ∀ i : BitVec 5, i.toNat ∉ hashAdWrites → i ≠ 30#5 → r' i = (runI iKF s).regs.regs i :=
    fun i h1 h2 => by rw [hkeep i h1, upd_ne _ _ h2]
  have sCL : ∀ q, (mkS sb q r' (runI iKF s).sp ps' m' v').spAligned = true := fun q => by
    simp only [mkS_spAligned, fsp]; have := L.al hc fsp; simpa [State.spAligned, fsp] using this
  refine reachKM hP _ _ hrun' hcl' (by rw [mkS_pc, BitVec.add_assoc]; rfl) (sCL _) ?_
  intro hrunM hpcM hclM hspM _
  generalize ht : mkS sb (c.env.pl.base + BitVec.ofNat 64 16968 + 4#64) r' (runI iKF s).sp ps' m' v' = t at *
  have tr : t.regs.regs = r' := by rw [← ht]; rfl
  have tv : t.vregs.regs = v' := by rw [← ht]; rfl
  have tm : t.mem = m' := by rw [← ht]; rfl
  have tsp : t.sp = c.sp1 := by rw [← ht, mkS_sp, fsp]
  have ux : ∀ i : BitVec 5, i ∉ ([3#5, 4#5, 6#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 16#5, 17#5, 30#5] :
      List (BitVec 5)) → (runI iKM t).regs.regs i = s0.regs.regs i := by
    intro i h
    rw [KMSeg.x_keep t i (notin_sub (by decide) h), tr, rk i (by
      intro h'; apply h; revert h'; revert i; decide) (by rintro rfl; exact h (by decide)),
      fx i (notin_sub (by decide) h)]
  have uk : ∀ i : BitVec 5, i.toNat ∉ hashAdWrites → i ≠ 30#5 → i ≠ 3#5 →
      (runI iKM t).regs.regs i = (runI iKF s).regs.regs i := fun i h1 h2 h3 => by
    rw [KMSeg.x_keep t i (by simpa using h3), tr, rk i h1 h2]
  have uv : ∀ i : BitVec 5, i ∉ ([0#5, 5#5, 10#5, 15#5, 20#5, 27#5] : List (BitVec 5)) →
      (runI iKM t).vregs.regs i = s0.vregs.regs i := fun i h => by
    rw [KMSeg.v_keep t i (by simp), tv, hv' i (by rintro rfl; exact h (by decide)), fv i h]
  have u27 : (runI iKM t).vregs.regs 27#5 = BitVec.ofNat 128 c.sN := by
    rw [KMSeg.v_keep t _ (by simp), tv, hv' _ (by decide), e27]
  have u16 := uk 16#5 (by decide) (by decide) (by decide)
  have u17 := uk 17#5 (by decide) (by decide) (by decide)
  have u8 : (runI iKM t).regs.regs 8#5 = r' 8#5 := by rw [KMSeg.x_keep t _ (by decide), tr]
  have u9 : (runI iKM t).regs.regs 9#5 = r' 9#5 := by rw [KMSeg.x_keep t _ (by decide), tr]
  have u10 : (runI iKM t).regs.regs 10#5 = r' 10#5 := by rw [KMSeg.x_keep t _ (by decide), tr]
  have hz : acc3 ((runI iKF s).regs.regs 8#5) ((runI iKF s).regs.regs 9#5) ((runI iKF s).regs.regs 10#5) = 0 := by
    rw [fx _ (by decide), fx _ (by decide), fx _ (by decide), hp.x8, hp.x9, hp.x10]; rfl
  refine hm 0 _ ⟨⟨hrunM, hclM, by rw [hspM, tsp], by rw [ux _ (by decide)]; exact hp.x5,
      by rw [ux _ (by decide)]; exact hp.x15, fun j h1 h2 => ?_, by rw [uv _ (by decide)]; exact hp.v31⟩,
    by rw [hpcM]; rfl, by decide, by omega, fun h => absurd h (by decide), ?_, ?_, ?_, ?_,
    by rw [uv _ (by decide)]; exact hp.v24, by rw [uv _ (by decide)]; exact hp.v25,
    by rw [uv _ (by decide)]; exact hp.v26, by rw [uv _ (by decide)]; exact hp.v28,
    by rw [uv _ (by decide)]; exact hp.v29, by rw [uv _ (by decide)]; exact hp.v30,
    ⟨by unfold keyR; rw [u16, u17]; exact hkey, by rw [u16, e16]; exact hcr.2.1,
      by rw [u17, e17]; exact hcr.2.2, u27, by rw [u10]; exact h10', ?_⟩, ?_⟩
  · rw [ux j (by intro h; revert h1 h2 h; revert j; decide)]; exact hp.cs j h1 h2
  · rw [ux _ (by decide), hp.x0, BitVec.add_zero]
  · rw [ux _ (by decide), hp.x1, BitVec.add_zero]
  · rw [ux _ (by decide), hp.x2, Nat.sub_zero]
  · rw [KMSeg.out_x3, tr, rk _ (by decide) (by decide), fx _ (by decide), hp.x1, BitVec.add_zero]
  · rw [L.accR_eq, u8, u9, u10, hacc', hz, ← keyR, hkey]
    simp only [List.take_zero, List.append_nil]; rfl
  · rw [KMSeg.out_mem, tm]
    unfold Ctx.memK Ctx.rest
    have h2 : m' ⊨ (bytesIn ro c.adPtr c.g.ad ∗ A) ∗ ((c.data ↦ₛ c.dataBytes) ∗
        (c.sp1 ↦ₛ saved c.s0.regs.regs c.s0.vregs.regs) ∗ Lent c.env.pl ∗ c.R) := by
      rw [h3] at hm'; exact Satisfies.of_eq hm' (by ac_rfl)
    exact Satisfies.of_eq (sat_sep_mono h2 hp.adBack) (by ac_rfl)

end Key

end AeadNoLeaksK10O
end

theorem solution : type_of% @AeadNoLeaksK10O.Key.key_ok_oai := @AeadNoLeaksK10O.Key.key_ok_oai
