-- Prove2me | solution 1 for AesGcmDebianAll.Bs.Main.big_loop_bs
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:15:48.65716+00:00
-- url     : https://prove2.me/submissions/c24b1633-28ca-4c00-8779-e151673a203e

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.List.Induction
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_76.hex_0a.Def_AesGcmDebian_Ref
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_41.hex_0f.Def_UserSpace_Addr
import Definitions.hex_97.hex_06.Def_BsD002
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Theorems.hex_a1.hex_21.Thm_AesGcmDebianAll_Bs_e8run_correct_bs

section
-- module Solutions.AesGcmDebianAllBsC.Fw.SepCore
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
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
theorem holds_emp_iff {h : Heap} : (emp : SepProp).holds h ↔ h = Heap.empty := Iff.rfl
theorem holds_sepConj_iff {P Q : SepProp} {h : Heap} :
    (P ∗ Q).holds h ↔
      ∃ h₁ h₂ : Heap, h₁.Disjoint h₂ ∧ h = h₁.union h₂ ∧ P.holds h₁ ∧ Q.holds h₂ := Iff.rfl
theorem holds_sepExists_iff {α : Sort _} {P : α → SepProp} {h : Heap} :
    (sepExists P).holds h ↔ ∃ x, (P x).holds h := Iff.rfl
end SepProp

theorem holds_pointsTo8_iff {a : BitVec 64} {v : BitVec 8} {h : Heap} :
    (pointsTo8 a v).holds h ↔ h = Heap.singleton a v := Iff.rfl
theorem holds_pointsTo8RO_iff {a : BitVec 64} {v : BitVec 8} {h : Heap} :
    (pointsTo8RO a v).holds h ↔ h = Heap.singletonRO a v := Iff.rfl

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

theorem GhostValid.of_union_left {h₁ h₂ : Heap} (hv : (h₁.union h₂).GhostValid) :
    h₁.GhostValid := by
  rcases hv with ⟨b, hb⟩
  refine ⟨b, fun γ hγ k => ?_⟩
  have ⟨hau, hfu⟩ := hb γ hγ k
  dsimp [Heap.union] at hau hfu
  constructor
  · cases h : h₁.auth γ k with
    | none => rfl
    | some _ => rw [h] at hau; contradiction
  · cases h : h₁.frag γ k with
    | none => rfl
    | some _ => rw [h] at hfu; contradiction

theorem Matches.of_union_left {h₁ h₂ : Heap} {m : Memory}
    (hm : (h₁.union h₂).Matches m) :
    h₁.Matches m :=
  ⟨fun a c h1 => hm.1 a c (by dsimp [Heap.union]; rw [h1]),
    GhostValid.of_union_left hm.2.1,
    fun a h1 => hm.2.2 a (by dsimp [Heap.union]; rw [h1, Bool.true_or])⟩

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

instance instAssociativeSepConj : Std.Associative SepProp.sepConj where
  assoc := sepConj_assoc

instance instCommutativeSepConj : Std.Commutative SepProp.sepConj where
  comm := sepConj_comm

theorem Entails.of_eq {P Q : SepProp} (heq : P = Q := by ac_rfl) : P ⊢ Q :=
  heq ▸ Entails.refl P

theorem Satisfies.of_eq {P Q : SepProp} {m : Memory}
    (h : m ⊨ P) (heq : P = Q := by ac_rfl) : m ⊨ Q :=
  heq ▸ h

@[simp]
theorem emp_sepConj (P : SepProp) : (SepProp.emp ∗ P) = P := by
  ext h
  simp only [SepProp.holds_sepConj_iff, SepProp.holds_emp_iff]
  constructor
  · rintro ⟨h₁, h₂, _, rfl, rfl, hp⟩
    simpa using hp
  · intro hp
    exact ⟨Heap.empty, h, Heap.disjoint_empty_left h, (Heap.union_empty_left h).symm, rfl, hp⟩

@[simp]
theorem sepConj_emp (P : SepProp) : (P ∗ SepProp.emp) = P := by
  rw [sepConj_comm, emp_sepConj]


end Arm64
end

section
-- module Solutions.AesGcmDebianAllBsC.Fw.Pieces
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Byte-slice ownership: reads, writes, splits

Plain-Lean replacements for the parts of DeepMind's ProofLib (google-deepmind/code-verification
@ 8c8d371f, Apache-2.0, `ProofLib/SepLogic/Bytes.lean`) that the x25519 ladder proofs use:
`a ↦ₛ bs` owns `bs` at `a`; a store to an owned byte updates the list; `pointsTo64` and `memRegion`
are byte slices. -/

set_option autoImplicit false

namespace Arm64

theorem pointsToBytes_cons (a : BitVec 64) (b : BitVec 8) (bs : List (BitVec 8)) :
    (a ↦ₛ (b :: bs)) = (a ↦₈ b) ∗ ((a + 1#64) ↦ₛ bs) := rfl
theorem pointsToBytes_nil (a : BitVec 64) : (a ↦ₛ ([] : List (BitVec 8))) = emp := rfl

namespace Heap

theorem upd_union_left (h₁ h₂ : Heap) (x : BitVec 64) (c : HeapCell) :
    (h₁.union h₂).upd x c = (h₁.upd x c).union h₂ := by
  apply Heap.ext
  · funext y; by_cases hy : y = x <;> simp [upd, union, hy]
  · rfl
  · rfl
  · rfl

theorem upd_union_right (h₁ h₂ : Heap) (x : BitVec 64) (c : HeapCell) (hx : h₁.phys x = none) :
    (h₁.union h₂).upd x c = h₁.union (h₂.upd x c) := by
  apply Heap.ext
  · funext y; by_cases hy : y = x
    · subst hy; simp [upd, union, hx]
    · simp [upd, union, hy]
  · rfl
  · rfl
  · rfl

theorem Disjoint.upd_left {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} (c : HeapCell)
    (hx : h₂.phys x = none) : (h₁.upd x c).Disjoint h₂ := by
  refine ⟨fun y => ?_, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2⟩
  by_cases hy : y = x
  · subst hy; exact Or.inr (Or.inl hx)
  · simp only [upd, hy, if_false]; exact hd.1 y

theorem Disjoint.upd_right {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} (c : HeapCell)
    (hx : h₁.phys x = none) : h₁.Disjoint (h₂.upd x c) :=
  (hd.symm.upd_left c hx).symm

theorem rw_phys_right_none {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} {b : BitVec 8}
    (hx : h₁.phys x = some (.rw b)) : h₂.phys x = none := by
  rcases hd.1 x with h | h | ⟨b', h1, _⟩
  · rw [hx] at h; cases h
  · exact h
  · rw [hx] at h1; cases h1

theorem rw_phys_left_none {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} {b : BitVec 8}
    (hx : h₂.phys x = some (.rw b)) : h₁.phys x = none :=
  rw_phys_right_none hd.symm hx

end Heap

/-! ## Memory facts about `write8` -/

namespace Memory

theorem read8_write8_same' (m : Memory) (x : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).read8 x = v := by
  simp [write8, read8]

theorem read8_write8_ne' (m : Memory) {x y : BitVec 64} (v : BitVec 8) (h : y ≠ x) :
    (m.write8 x v).read8 y = m.read8 y := by
  simp [write8, read8, h]

theorem perm_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).perm y = m.perm y := by
  by_cases h : y = x
  · subst h; simp only [write8, perm, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, perm, h]

theorem isAnon_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).isAnon y = m.isAnon y := by
  by_cases h : y = x
  · subst h; simp only [write8, isAnon, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, isAnon, h]

theorem isLazyFree_write8_same' (m : Memory) (x : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).isLazyFree x = false := by
  simp only [write8, isLazyFree, rawPerm, if_true]
  cases hc : m.cells x with
  | none => rfl
  | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl

theorem isLazyFree_write8_ne' (m : Memory) {x y : BitVec 64} (v : BitVec 8) (h : y ≠ x) :
    (m.write8 x v).isLazyFree y = m.isLazyFree y := by
  simp [write8, isLazyFree, h]

end Memory

namespace Heap

theorem Matches.upd_write {h : Heap} {m : Memory} (hm : h.Matches m) {x : BitVec 64} {b : BitVec 8}
    (hx : h.phys x = some (.rw b)) (v : BitVec 8) :
    (h.upd x (.rw v)).Matches (m.write8 x v) := by
  refine ⟨fun y c hy => ?_, hm.2.1, fun y hy => ?_⟩
  · by_cases hyx : y = x
    · subst hyx
      simp only [upd, if_true, Option.some.injEq] at hy
      subst hy
      have h0 := hm.1 y _ hx
      simp only at h0
      refine ⟨Memory.read8_write8_same' _ _ _, ?_, Memory.isLazyFree_write8_same' _ _ _⟩
      rw [Memory.perm_write8']; exact h0.2.1
    · simp only [upd, hyx, if_false] at hy
      have h0 := hm.1 y c hy
      rw [Memory.read8_write8_ne' _ _ hyx, Memory.perm_write8', Memory.isLazyFree_write8_ne' _ _ hyx]
      exact h0
  · have h0 := hm.2.2 y hy
    rw [Memory.perm_write8', Memory.isAnon_write8']; exact h0

end Heap

/-! ## Byte slices as heaps -/

theorem bytes_phys : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ₛ bs).holds h → ∀ (j : Nat) (hj : j < bs.length),
      h.phys (a + BitVec.ofNat 64 j) = some (.rw bs[j])
  | _, [], _, _, j, hj => by simp at hj
  | a, b :: bs, h, hh, j, hj => by
    obtain ⟨h1, h2, hd, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8_iff] at h1e; subst h1e
    cases j with
    | zero => simp [Heap.union, Heap.singleton]
    | succ j =>
      have ih := bytes_phys h2h j (by simp at hj; omega)
      have ha : a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      have hne : a + 1#64 + BitVec.ofNat 64 j ≠ a := by
        intro he
        have := Heap.rw_phys_left_none hd ih
        rw [he] at this; simp [Heap.singleton] at this
      rw [ha]
      simp only [Heap.union, Heap.singleton, hne, if_false, ih, List.getElem_cons_succ]

theorem bytesRO_phys : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ᵣ bs).holds h → ∀ (j : Nat) (hj : j < bs.length),
      h.phys (a + BitVec.ofNat 64 j) = some (.ro bs[j])
  | _, [], _, _, j, hj => by simp at hj
  | a, b :: bs, h, hh, j, hj => by
    obtain ⟨h1, h2, hd, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8RO_iff] at h1e; subst h1e
    cases j with
    | zero => simp [Heap.union, Heap.singletonRO]
    | succ j =>
      have ih := bytesRO_phys h2h j (by simp at hj; omega)
      have ha : a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      rw [ha]
      by_cases hne : a + 1#64 + BitVec.ofNat 64 j = a
      · -- both sides own the same read-only cell: the values agree by disjointness
        rcases hd.1 a with h0 | h0 | ⟨c, h1c, h2c⟩
        · simp [Heap.singletonRO] at h0
        · rw [← hne] at h0; rw [ih] at h0; cases h0
        · simp only [Heap.singletonRO, if_true, Option.some.injEq, HeapCell.ro.injEq] at h1c
          rw [← hne] at h2c; rw [ih] at h2c
          simp only [Option.some.injEq, HeapCell.ro.injEq] at h2c
          simp only [Heap.union, Heap.singletonRO, hne, if_true, List.getElem_cons_succ]
          rw [h1c, h2c]
      · simp only [Heap.union, Heap.singletonRO, hne, if_false, ih, List.getElem_cons_succ]

theorem bytes_upd : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ₛ bs).holds h → ∀ (j : Nat) (hj : j < bs.length) (v : BitVec 8),
      (a ↦ₛ bs.set j v).holds (h.upd (a + BitVec.ofNat 64 j) (.rw v))
  | _, [], _, _, j, hj, _ => by simp at hj
  | a, b :: bs, h, hh, j, hj, v => by
    obtain ⟨h1, h2, hd, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8_iff] at h1e; subst h1e
    have h2a : h2.phys a = none :=
      Heap.rw_phys_right_none hd (b := b) (by simp [Heap.singleton])
    cases j with
    | zero =>
      simp only [List.set_cons_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
      rw [Heap.upd_union_left]
      refine SepProp.holds_sepConj_iff.mpr ⟨Heap.singleton a v, h2, ?_, ?_, rfl, h2h⟩
      · exact Heap.Disjoint.of_phys_left rfl rfl (fun y => by
          by_cases hy : y = a
          · subst hy; exact Or.inr (Or.inl h2a)
          · exact Or.inl (by simp [Heap.singleton, hy])) rfl
      · apply Heap.ext
        · funext y; by_cases hy : y = a <;> simp [Heap.upd, Heap.union, Heap.singleton, hy]
        · rfl
        · rfl
        · rfl
    | succ j =>
      have hj' : j < bs.length := by simp at hj; omega
      have ih := bytes_upd h2h j hj' v
      have ha : a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      have hph := bytes_phys h2h j hj'
      have hne : a + 1#64 + BitVec.ofNat 64 j ≠ a := by
        intro he; rw [he] at hph; rw [h2a] at hph; cases hph
      have h1x : (Heap.singleton a b).phys (a + 1#64 + BitVec.ofNat 64 j) = none := by
        simp [Heap.singleton, hne]
      rw [ha, Heap.upd_union_right _ _ _ _ h1x, List.set_cons_succ]
      exact SepProp.holds_sepConj_iff.mpr ⟨_, _, hd.upd_right _ h1x, rfl, rfl, ih⟩

/-! ## Satisfaction-level reads and writes -/

theorem sat_bytes_read {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (j : Nat) (hj : j < bs.length) :
    m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧ m.perm (a + BitVec.ofNat 64 j) = some Perm.rw ∧
      m.isLazyFree (a + BitVec.ofNat 64 j) = false := by
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
  obtain ⟨h1, h2, hd, rfl, h1h, _⟩ := SepProp.holds_sepConj_iff.mp hh
  have hp := bytes_phys h1h j hj
  have := (Heap.Matches.of_union_left hm).1 _ _ hp
  exact this

theorem sat_bytesRO_read {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ᵣ bs) ∗ F) (j : Nat) (hj : j < bs.length) :
    m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧ (m.perm (a + BitVec.ofNat 64 j)).r = true ∧
      m.isLazyFree (a + BitVec.ofNat 64 j) = false := by
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
  obtain ⟨h1, h2, hd, rfl, h1h, _⟩ := SepProp.holds_sepConj_iff.mp hh
  have hp := bytesRO_phys h1h j hj
  have := (Heap.Matches.of_union_left hm).1 _ _ hp
  exact this

theorem sat_bytes_write {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (j : Nat) (hj : j < bs.length) (v : BitVec 8) :
    (m.write8 (a + BitVec.ofNat 64 j) v) ⊨ (a ↦ₛ bs.set j v) ∗ F := by
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
  obtain ⟨h1, h2, hd, rfl, h1h, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
  have hp := bytes_phys h1h j hj
  refine SepProp.satisfies_iff.mpr ⟨(h1.upd (a + BitVec.ofNat 64 j) (.rw v)).union h2, ?_, ?_⟩
  · exact SepProp.holds_sepConj_iff.mpr ⟨_, _, hd.upd_left _ (Heap.rw_phys_right_none hd hp), rfl,
      bytes_upd h1h j hj v, h2h⟩
  · rw [← Heap.upd_union_left]
    exact hm.upd_write (b := bs[j]) (by simp [Heap.union, hp]) v

/-! ## Splitting byte slices -/

theorem pointsToBytes_append (a : BitVec 64) (xs ys : List (BitVec 8)) :
    (a ↦ₛ (xs ++ ys)) = (a ↦ₛ xs) ∗ ((a + BitVec.ofNat 64 xs.length) ↦ₛ ys) := by
  induction xs generalizing a with
  | nil => simp [pointsToBytes_nil]
  | cons x xs ih =>
    rw [List.cons_append, pointsToBytes_cons, pointsToBytes_cons, ih, sepConj_assoc]
    have e : a + 1#64 + BitVec.ofNat 64 xs.length = a + BitVec.ofNat 64 (x :: xs).length := by
      simp only [List.length_cons]; rw [BitVec.add_assoc]; congr 1; bv_omega
    rw [e]

theorem pointsToBytes_split (a : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (hn : n ≤ bs.length) :
    (a ↦ₛ bs) = (a ↦ₛ bs.take n) ∗ ((a + BitVec.ofNat 64 n) ↦ₛ bs.drop n) := by
  have h := pointsToBytes_append a (bs.take n) (bs.drop n)
  rw [List.take_append_drop, List.length_take_of_le hn] at h
  exact h

theorem pointsTo64_eq_bytes (a : BitVec 64) (v : BitVec 64) :
    (a ↦₆₄ v) = (a ↦ₛ unpack64 v) := by
  simp only [pointsTo64, unpack64, pointsToBytes_cons, pointsToBytes_nil, sepConj_emp,
    BitVec.add_zero]
  have h2 : a + 1#64 + 1#64 = a + 2#64 := by bv_omega
  have h3 : a + 2#64 + 1#64 = a + 3#64 := by bv_omega
  have h4 : a + 3#64 + 1#64 = a + 4#64 := by bv_omega
  have h5 : a + 4#64 + 1#64 = a + 5#64 := by bv_omega
  have h6 : a + 5#64 + 1#64 = a + 6#64 := by bv_omega
  have h7 : a + 6#64 + 1#64 = a + 7#64 := by bv_omega
  rw [h2, h3, h4, h5, h6, h7]

end Arm64
end

section
-- module Solutions.AesGcmDebianAllBsC.Fw.Region
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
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

theorem sepExists_sepConj {α : Sort _} (P : α → SepProp) (Q : SepProp) :
    ((∃∗ x, P x) ∗ Q) = ∃∗ x, (P x ∗ Q) := by
  ext h
  simp only [SepProp.holds_sepConj_iff, SepProp.holds_sepExists_iff]
  constructor
  · rintro ⟨h₁, h₂, hd, rfl, ⟨x, hp⟩, hq⟩; exact ⟨x, h₁, h₂, hd, rfl, hp, hq⟩
  · rintro ⟨x, h₁, h₂, hd, rfl, hp, hq⟩; exact ⟨h₁, h₂, hd, rfl, ⟨x, hp⟩, hq⟩

theorem regionHeap_phys (base : BitVec 64) (len : Nat) (m : Memory) (y : BitVec 64) :
    (regionHeap base len m).phys y =
      if (y - base).toNat < len then some (.rw (m.read8 y)) else none := by
  unfold regionHeap InRegion; exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-! ## Byte-slice heaps carry no ghost state and nothing outside the slice -/

theorem bytes_shape : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ₛ bs).holds h →
      h.auth = (fun _ _ => none) ∧ h.frag = (fun _ _ => none) ∧ h.mapped = (fun _ => false) ∧
      ∀ y, bs.length ≤ (y - a).toNat → h.phys y = none
  | a, [], h, hh => by
    rw [pointsToBytes_nil, SepProp.holds_emp_iff] at hh; subst hh
    exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | a, b :: bs, h, hh => by
    obtain ⟨h1, h2, _, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8_iff] at h1e; subst h1e
    obtain ⟨ha, hf, hm, hp⟩ := bytes_shape h2h
    refine ⟨?_, ?_, ?_, fun y hy => ?_⟩
    · funext γ k; simp [Heap.union, Heap.singleton, ha]
    · funext γ k; simp [Heap.union, Heap.singleton, hf]
    · funext y; simp [Heap.union, Heap.singleton, hm]
    · have hya : y ≠ a := by
        intro he; subst he; simp at hy
      have : bs.length ≤ (y - (a + 1#64)).toNat := by
        simp only [List.length_cons] at hy; bv_omega
      simp [Heap.union, Heap.singleton, hya, hp y this]

theorem bytes_entails_memRegion (a : BitVec 64) (bs : List (BitVec 8)) :
    (a ↦ₛ bs) ⊢ memRegion a bs.length := by
  intro h hh
  obtain ⟨ha, hf, hm, hp⟩ := bytes_shape hh
  refine ⟨Memory.ofFn (fun y => bs.getD (y - a).toNat 0), ?_⟩
  show h = regionHeap a bs.length _
  apply Heap.ext
  · funext y
    rw [regionHeap_phys]
    split
    · rename_i hy
      have := bytes_phys hh (y - a).toNat hy
      rw [show a + BitVec.ofNat 64 (y - a).toNat = y by bv_omega] at this
      rw [this]
      simp only [Memory.read8, Memory.ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy,
        Option.getD_some]
    · rename_i hy; exact hp y (by omega)
  · exact ha
  · exact hf
  · exact hm

theorem regionHeap_holds_bytes : ∀ (n : Nat) (a : BitVec 64) (m : Memory), n < 2 ^ 64 →
    (a ↦ₛ m.readBytes a n).holds (regionHeap a n m)
  | 0, a, m, _ => by
    show _ = _
    apply Heap.ext
    · funext y; simp [regionHeap, InRegion, Heap.empty]
    · rfl
    · rfl
    · rfl
  | n + 1, a, m, hn => by
    have ih := regionHeap_holds_bytes n (a + 1#64) m (by omega)
    refine SepProp.holds_sepConj_iff.mpr ⟨Heap.singleton a (m.read8 a), regionHeap (a + 1#64) n m,
      ?_, ?_, rfl, ih⟩
    · exact Heap.Disjoint.of_phys_left rfl rfl (fun y => by
        by_cases hy : y = a
        · subst hy; right; left
          rw [regionHeap_phys, if_neg]; bv_omega
        · left; simp [Heap.singleton, hy]) rfl
    · apply Heap.ext
      · funext y
        by_cases hy : y = a
        · subst hy
          simp only [Heap.union, Heap.singleton, if_true, regionHeap_phys]
          rw [if_pos (by bv_omega)]
        · simp only [Heap.union, Heap.singleton, hy, if_false, regionHeap_phys]
          have e : ((y - a).toNat < n + 1) ↔ ((y - (a + 1#64)).toNat < n) := by
            constructor <;> intro h <;> bv_omega
          by_cases hc : (y - (a + 1#64)).toNat < n
          · rw [if_pos (e.mpr hc), if_pos hc]
          · rw [if_neg (fun h => hc (e.mp h)), if_neg hc]
      · rfl
      · rfl
      · rfl

theorem readBytes_length (m : Memory) : ∀ (a : BitVec 64) (n : Nat), (m.readBytes a n).length = n
  | _, 0 => rfl
  | a, n + 1 => by simp [Memory.readBytes, readBytes_length m (a + 1#64) n]

theorem memRegion_entails_bytes (a : BitVec 64) (n : Nat) (hn : n < 2 ^ 64) :
    memRegion a n ⊢ ∃∗ bs, ⌜bs.length = n⌝ ∗ (a ↦ₛ bs) := by
  intro h hh
  obtain ⟨m, hm⟩ := hh
  change h = regionHeap a n m at hm
  subst hm
  exact ⟨m.readBytes a n, pure_sepConj_holds.mpr ⟨readBytes_length m a n,
    regionHeap_holds_bytes n a m hn⟩⟩

end Arm64
end

section
-- module Solutions.AesGcmDebianAllBsC.Fw.Mem64
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # 64-bit cells and byte reads: values and permissions from ownership -/

set_option autoImplicit false

namespace Arm64

theorem concat8_extract (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
      v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem canRead_of {m : Memory} : ∀ {x : BitVec 64} {n : Nat},
    (∀ i < n, (m.perm (x + BitVec.ofNat 64 i)).r = true ∧
      m.isLazyFree (x + BitVec.ofNat 64 i) = false) → m.canRead x n = true
  | _, 0, _ => rfl
  | x, n + 1, h => by
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
    have ih := canRead_of (x := x + 1#64) (n := n) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show x + BitVec.ofNat 64 (i + 1) = x + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc]; congr 1; bv_omega] at this)
    simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree] at ih ⊢
    simp only [Bool.and_eq_true] at ih
    simp [h0.1, h0.2, ih.1, ih.2]

theorem canWrite_of {m : Memory} : ∀ {x : BitVec 64} {n : Nat},
    (∀ i < n, m.perm (x + BitVec.ofNat 64 i) = some Perm.rw) → m.canWrite x n = true
  | _, 0, _ => rfl
  | x, n + 1, h => by
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
    have ih := canWrite_of (x := x + 1#64) (n := n) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show x + BitVec.ofNat 64 (i + 1) = x + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc]; congr 1; bv_omega] at this)
    simp only [Memory.canWrite, Memory.allPerm] at ih ⊢
    simp [h0, ih, Perm.rw]

/-- Byte `i` of `unpack64 v`. -/
theorem unpack64_getElem (v : BitVec 64) (i : Nat) (hi : i < 8) :
    (unpack64 v)[i]'(by simp; omega) = v.extractLsb' (8 * i) 8 := by
  interval_cases i <;> rfl

theorem sat64_byte {m : Memory} {a v : BitVec 64} {F : SepProp} (hs : m ⊨ (a ↦₆₄ v) ∗ F)
    (i : Nat) (hi : i < 8) :
    m.read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 ∧
      m.perm (a + BitVec.ofNat 64 i) = some Perm.rw ∧
      m.isLazyFree (a + BitVec.ofNat 64 i) = false := by
  rw [pointsTo64_eq_bytes] at hs
  have := sat_bytes_read hs i (by simp; omega)
  rwa [unpack64_getElem v i hi] at this

theorem sat64_read {m : Memory} {a v : BitVec 64} {F : SepProp} (hs : m ⊨ (a ↦₆₄ v) ∗ F) :
    m.read64 a = v ∧ m.canRead a 8 = true ∧ m.canWrite a 8 = true := by
  refine ⟨?_, canRead_of (fun i hi => ?_), canWrite_of (fun i hi => (sat64_byte hs i hi).2.1)⟩
  · have h0 := (sat64_byte hs 0 (by omega)).1
    have h1 := (sat64_byte hs 1 (by omega)).1
    have h2 := (sat64_byte hs 2 (by omega)).1
    have h3 := (sat64_byte hs 3 (by omega)).1
    have h4 := (sat64_byte hs 4 (by omega)).1
    have h5 := (sat64_byte hs 5 (by omega)).1
    have h6 := (sat64_byte hs 6 (by omega)).1
    have h7 := (sat64_byte hs 7 (by omega)).1
    simp only [BitVec.ofNat_eq_ofNat, Nat.reduceMul] at h0 h1 h2 h3 h4 h5 h6 h7
    simp only [Memory.read64]
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    exact concat8_extract v
  · have := sat64_byte hs i hi
    rw [this.2.1]; exact ⟨rfl, this.2.2⟩

theorem sat64_write {m : Memory} {a v : BitVec 64} {F : SepProp} (hs : m ⊨ (a ↦₆₄ v) ∗ F)
    (w : BitVec 64) : m.write64 a w ⊨ (a ↦₆₄ w) ∗ F := by
  rw [pointsTo64_eq_bytes] at hs ⊢
  have e : ∀ i : Nat, a + BitVec.ofNat 64 i = a + BitVec.ofNat 64 i := fun _ => rfl
  have s0 := sat_bytes_write hs 0 (by simp) (w.extractLsb' 0 8)
  have s1 := sat_bytes_write s0 1 (by simp) (w.extractLsb' 8 8)
  have s2 := sat_bytes_write s1 2 (by simp) (w.extractLsb' 16 8)
  have s3 := sat_bytes_write s2 3 (by simp) (w.extractLsb' 24 8)
  have s4 := sat_bytes_write s3 4 (by simp) (w.extractLsb' 32 8)
  have s5 := sat_bytes_write s4 5 (by simp) (w.extractLsb' 40 8)
  have s6 := sat_bytes_write s5 6 (by simp) (w.extractLsb' 48 8)
  have s7 := sat_bytes_write s6 7 (by simp) (w.extractLsb' 56 8)
  clear e
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at s7
  simp only [Memory.write64, BitVec.add_zero]
  convert s7 using 3
  simp [unpack64]

end Arm64
end

section
-- module Solutions.AesGcmDebianAllBsC.Fw.Mem
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj
open AesGcmDebian (leBytes)

theorem memRegion_merge (a b : BitVec 64) (n k : Nat) (hb : b = a + BitVec.ofNat 64 n)
    (hn : n < 2 ^ 64) (hk : k < 2 ^ 64) :
    memRegion a n ∗ memRegion b k ⊢ memRegion a (n + k) := by
  subst hb
  intro h hh
  have h2 := sepConj_mono (memRegion_entails_bytes a n hn)
    (memRegion_entails_bytes (a + BitVec.ofNat 64 n) k hk) h hh
  rw [sepExists_sepConj] at h2
  obtain ⟨bs1, h2⟩ := h2
  dsimp only at h2
  rw [sepConj_comm, sepExists_sepConj] at h2
  obtain ⟨bs2, h2⟩ := h2
  dsimp only at h2
  have h3 : (⌜bs1.length = n⌝ ∗ ⌜bs2.length = k⌝ ∗ (a ↦ₛ bs1) ∗
      ((a + BitVec.ofNat 64 n) ↦ₛ bs2)).holds h := by
    have := Entails.of_eq (P := (⌜bs2.length = k⌝ ∗ ((a + BitVec.ofNat 64 n) ↦ₛ bs2)) ∗
      (⌜bs1.length = n⌝ ∗ (a ↦ₛ bs1)))
      (Q := ⌜bs1.length = n⌝ ∗ ⌜bs2.length = k⌝ ∗ (a ↦ₛ bs1) ∗
      ((a + BitVec.ofNat 64 n) ↦ₛ bs2))
    exact this h h2
  obtain ⟨hl1, h3⟩ := pure_sepConj_holds.mp h3
  obtain ⟨hl2, h3⟩ := pure_sepConj_holds.mp h3
  have := bytes_entails_memRegion a (bs1 ++ bs2)
  rw [pointsToBytes_append, hl1, List.length_append, hl1, hl2] at this
  exact this h h3

/-! ## Reading -/

theorem readable_of_rw {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) : Readable m a bs := by
  intro j hj
  obtain ⟨h1, h2, h3⟩ := sat_bytes_read hs j hj
  exact ⟨h1, by rw [h2]; rfl, h3⟩

theorem readable_of_ro {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ᵣ bs) ∗ F) : Readable m a bs :=
  fun j hj => sat_bytesRO_read hs j hj

theorem add_add_ofNat (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem canRead_slice {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off n : Nat) (hn : off + n ≤ bs.length) : m.canRead (a + BitVec.ofNat 64 off) n = true := by
  refine canRead_of fun i hi => ?_
  rw [add_add_ofNat]
  exact (h (off + i) (by omega)).2

/-- Byte `j` of a `read64` is the memory byte at `a + j`. -/
theorem read64_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 8) :
    (m.read64 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  simp only [Memory.read64]
  rw [show a + 0#64 = a + BitVec.ofNat 64 0 by rfl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  interval_cases j <;> interval_cases i <;> simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append] <;> simp

/-- Byte `j` of a `read128` is the memory byte at `a + j`. -/
theorem read128_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 16) :
    (m.read128 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  simp only [Memory.read128]
  by_cases h : j < 8
  · have : (m.read64 (a + 8#64) ++ m.read64 a).extractLsb' (8 * j) 8 =
        (m.read64 a).extractLsb' (8 * j) 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp [show 8 * j + i < 64 by omega]
    rw [this, read64_byte m a j h]
  · have : (m.read64 (a + 8#64) ++ m.read64 a).extractLsb' (8 * j) 8 =
        (m.read64 (a + 8#64)).extractLsb' (8 * (j - 8)) 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      rw [show 8 * j + i - 64 = 8 * (j - 8) + i by omega]
      simp [show ¬ 8 * j + i < 64 by omega]
    rw [this, read64_byte m (a + 8#64) (j - 8) (by omega),
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat,
      show 8 + (j - 8) = j by omega]

/-- A `read128` inside readable bytes, byte by byte. -/
theorem read128_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length) (j : Nat) (hj : j < 16) :
    (m.read128 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 = bs[off + j]'(by omega) := by
  rw [read128_byte _ _ _ hj, add_add_ofNat]
  exact (h (off + j) (by omega)).1

/-! ## Writing -/

theorem splice_length (bs new : List (BitVec 8)) (off : Nat) (h : off + new.length ≤ bs.length) :
    (splice bs off new).length = bs.length := by
  simp [splice]; omega

theorem leBytes_length {w : Nat} (n : Nat) (v : BitVec w) : (leBytes n v).length = n := by
  simp [leBytes]

theorem leBytes_getElem {w : Nat} (n : Nat) (v : BitVec w) (j : Nat)
    (hj : j < (leBytes n v).length) : (leBytes n v)[j] = v.extractLsb' (8 * j) 8 := by
  simp [leBytes]

theorem leBytes16_split (v : BitVec 128) :
    leBytes 16 v = unpack64 (v.extractLsb' 0 64) ++ unpack64 (v.extractLsb' 64 64) := by
  apply List.ext_getElem (by simp [leBytes_length])
  intro j h1 h2
  rw [leBytes_getElem]
  rw [leBytes_length] at h1
  rw [List.getElem_append]
  split
  · rename_i h
    rw [unpack64_length] at h
    rw [unpack64_getElem _ _ h]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb']
    simp [hi, show 8 * j + i < 64 by omega]
  · rename_i h
    rw [unpack64_length] at h
    simp only [unpack64_length]
    rw [unpack64_getElem _ _ (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb']
    simp [hi, show 8 * (j - 8) + i < 64 by omega,
      show 64 + (8 * (j - 8) + i) = 8 * j + i by omega]

/-- A 64-bit store at offset `off` of owned bytes. -/
theorem sat_write64' {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (off : Nat) (h : off + 8 ≤ bs.length) (w : BitVec 64) :
    m.canWrite (a + BitVec.ofNat 64 off) 8 = true ∧
    m.write64 (a + BitVec.ofNat 64 off) w ⊨ (a ↦ₛ splice bs off (unpack64 w)) ∗ F := by
  have e1 : (a ↦ₛ bs) = (a ↦ₛ bs.take off) ∗
      (((a + BitVec.ofNat 64 off) ↦ₛ (bs.drop off).take 8) ∗
        ((a + BitVec.ofNat 64 (off + 8)) ↦ₛ bs.drop (off + 8))) := by
    rw [pointsToBytes_split a bs off (by omega),
      pointsToBytes_split _ (bs.drop off) 8 (by simp; omega), List.drop_drop, add_add_ofNat]
  have lmid : ((bs.drop off).take 8).length = 8 := by simp; omega
  have conv : ∀ l : List (BitVec 8), l.length = 8 → ∃ v : BitVec 64, unpack64 v = l := by
    intro l hl
    match l, hl with
    | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
      refine ⟨b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0, ?_⟩
      simp only [unpack64, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
        interval_cases i <;> simp
  obtain ⟨old, hold⟩ := conv _ lmid
  rw [e1, ← hold, ← pointsTo64_eq_bytes] at hs
  have hs' : m ⊨ ((a + BitVec.ofNat 64 off) ↦₆₄ old) ∗
      ((a ↦ₛ bs.take off) ∗ ((a + BitVec.ofNat 64 (off + 8)) ↦ₛ bs.drop (off + 8)) ∗ F) :=
    Satisfies.of_eq hs (by ac_rfl)
  refine ⟨(sat64_read hs').2.2, ?_⟩
  have hw := sat64_write hs' w
  have e : splice bs off (unpack64 w) = bs.take off ++ (unpack64 w ++ bs.drop (off + 8)) := by
    simp [splice]
  rw [e, pointsToBytes_append, pointsToBytes_append, ← pointsTo64_eq_bytes]
  have l1 : (bs.take off).length = off := by simp; omega
  rw [l1, add_add_ofNat, show off + (unpack64 w).length = off + 8 by simp]
  exact Satisfies.of_eq hw (by ac_rfl)

/-- A 128-bit store at offset `off` of owned bytes. -/
theorem sat_write128 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (off : Nat) (h : off + 16 ≤ bs.length) (w : BitVec 128) :
    m.canWrite (a + BitVec.ofNat 64 off) 16 = true ∧
    m.write128 (a + BitVec.ofNat 64 off) w ⊨ (a ↦ₛ splice bs off (leBytes 16 w)) ∗ F := by
  have h1 := sat_write64' hs off (by omega) (w.extractLsb' 0 64)
  have l1 : (splice bs off (unpack64 (w.extractLsb' 0 64))).length = bs.length :=
    splice_length _ _ _ (by simp; omega)
  have h2 := sat_write64' h1.2 (off + 8) (by omega) (w.extractLsb' 64 64)
  have h0 := sat_write64' hs (off + 8) (by omega) (w.extractLsb' 64 64)
  refine ⟨?_, ?_⟩
  · refine canWrite_of fun i hi => ?_
    have := sat_bytes_read hs (off + i) (by omega)
    rw [add_add_ofNat]; exact this.2.1
  · have e : splice (splice bs off (unpack64 (w.extractLsb' 0 64))) (off + 8)
        (unpack64 (w.extractLsb' 64 64)) = splice bs off (leBytes 16 w) := by
      rw [leBytes16_split]
      unfold splice
      simp only [unpack64_length, List.length_append]
      have lt : (bs.take off).length = off := by simp; omega
      have l2 : (bs.take off ++ unpack64 (w.extractLsb' 0 64)).length = off + 8 := by
        rw [List.length_append, lt, unpack64_length]
      rw [List.take_left' l2, show off + 8 + 8 = off + 16 by omega, List.drop_append,
        List.drop_of_length_le (show (bs.take off ++ unpack64 (w.extractLsb' 0 64)).length ≤ off + 16
          by omega), l2, List.nil_append, List.drop_drop,
        show off + 8 + (off + 16 - (off + 8)) = off + (8 + 8) by omega]
      simp only [List.append_assoc]
    rw [← e]
    simp only [Memory.write128, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
    exact h2.2

/-- The memory bytes `readBytes` returns are `bs` when they are readable as `bs`. -/
theorem readable_take_drop {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off n : Nat) : Readable m (a + BitVec.ofNat 64 off) ((bs.drop off).take n) := by
  intro j hj
  simp only [List.length_take, List.length_drop] at hj
  have := h (off + j) (by omega)
  rw [add_add_ofNat]
  simpa using this

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllBsC.Fw.MkS
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AesGcmAllFw


open Arm64

theorem upd_ne {α : Type} (r : BitVec 5 → α) {i j : BitVec 5} (v : α) (h : j ≠ i) :
    upd r i v j = r j := by
  simp [upd, h]

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllBsC.Fw.Int
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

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

theorem ex_ldp64_post_sp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hr1 : m.canRead sp 8 = true)
    (hr2 : m.canRead (sp + 8#64) 8 = true) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.PostIndex .sp off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a (m.read64 sp)) b (m.read64 (sp + 8#64)))
        (sp + off) ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hr1, hr2, ha, hb,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_mov (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr n) .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n)) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift64, hd, hn]

theorem ex_add_gpr_sp (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (sp + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd]

theorem ex_add_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd, hn]

theorem ex_sub_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub, hd, hn]

theorem ex_cmp_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, hn]

theorem ex_bcond (c : CondCode) (off : BitVec 64) :
    execInstWithSvc svc (.bCond c off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if ConditionHolds c ps then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : ConditionHolds c ps <;> simp [execInstWithSvc, h]

theorem ex_bl (off : BitVec 64) :
    execInstWithSvc svc (.bl off) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + off) (upd r 30#5 (pc + 4#64)) sp ps m v := by
  simp [execInstWithSvc]

theorem ex_b (off : BitVec 64) :
    execInstWithSvc svc (.b off) (mkS s0 pc r sp ps m v) = mkS s0 (pc + off) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_ret :
    execInstWithSvc svc (.ret (.gpr 30#5)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r 30#5) r sp ps m v := by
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
theorem ne_cmp (x y : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = decide (x ≠ y) := by
  simp only [ConditionHolds, res_eq]; simp

theorem al16_iff (x : BitVec 64) : (x &&& 0b1111#64 = 0#64) ↔ x.toNat % 16 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and]
  have : (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  simp

theorem al16_sub (x : BitVec 64) (k : Nat) (hk : k % 16 = 0) (hk2 : k < 2 ^ 64)
    (h : x &&& 0b1111#64 = 0#64) : (x - BitVec.ofNat 64 k) &&& 0b1111#64 = 0#64 := by
  rw [al16_iff] at h ⊢
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk2]
  have := x.isLt
  omega

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllBsC.Fw.Exec
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Execution by backward chaining, and the loop rules

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` on `cpu`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AesGcmAllFw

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
        exact absurd rfl (hg.2 rt)
      · rfl
    · rfl
  rw [← hx]
  exact V2.Step.exec hrun (fetchMem_of_v1' hf)

theorem Reach.done {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} (h : Q s) :
    Reach cpu p s Q :=
  ⟨s, V2.Steps.refl s, h⟩

theorem Reach.exec {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i) (hg : Gate cpu i)
    (h : Reach cpu p (execInstWithSvc (evalSvc p.svc) i s) Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, hq⟩ := h
  exact ⟨sf, V2.Steps.step (v2_step_of_gate hrun hf hg) hst2, hq⟩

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

/-- One step, keeping track of the loaded code. -/
theorem Reach.mkC {cpu : V2.Cpu} {p : Program} {s0 : State} {pc : BitVec 64}
    {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} (hrun : s0.status = .Running) (hCL : p.CodeLoaded m)
    (hf : p.fetchMem m pc = some i)
    (h : p.CodeLoaded (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)).mem →
      Reach cpu p (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)) Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu p (mkS s0 pc r sp ps m v) Q := by
  have hst : Step p (mkS s0 pc r sp ps m v) (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)) :=
    Step.exec hrun hf
  exact Reach.exec hrun hf hg (h (Arm64Facts.steps_codeLoaded_v2 (Steps.step hst (Steps.refl _)) hCL))

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- `pc + 4` at an address `base + k`. -/
theorem pc4 (b : BitVec 64) (k : Nat) :
    b + BitVec.ofNat 64 k + 4#64 = b + BitVec.ofNat 64 (k + 4) :=
  pc_add b k 4

/-! ## Loops -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllBsC.Fw.Program
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # The placed program: environment, hooks, and instruction fetch through code slices

`P pl ex` is `opensslDebianAesGcmAllLib.program pl ex`. No hook has its entry point inside the text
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

namespace AesGcmAllFw

open Arm64 Arm64.Obj AesGcmDebianAll

theorem lib_text : opensslDebianAesGcmAllLib.text = opensslDebianAesGcmAllText := by
  unfold opensslDebianAesGcmAllLib; rfl

theorem text_code : opensslDebianAesGcmAllText.code = opensslDebianAesGcmAllPlacedCode := by
  unfold opensslDebianAesGcmAllText; rfl

theorem code_length : opensslDebianAesGcmAllPlacedCode.length = 79792 := by decide +kernel

theorem text_length : opensslDebianAesGcmAllLib.text.code.length = 79792 := by
  rw [lib_text, text_code, code_length]

theorem text_align : opensslDebianAesGcmAllText.align = 32 := by unfold opensslDebianAesGcmAllText; rfl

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
    (opensslDebianAesGcmAllLib.text.patched pl).length = 79792 := by
  rw [patched_length_gen, text_length]

theorem prog_code (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).code = opensslDebianAesGcmAllLib.text.patched pl := by
  rw [P, PlacedLib.program]

theorem prog_base (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).base = pl.base := by
  rw [P, PlacedLib.program]

/-! ## The environment -/

theorem placeable {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    opensslDebianAesGcmAllLib.Placeable pl := h.1

theorem textPlaceable {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) :
    opensslDebianAesGcmAllText.Placeable pl := lib_text ▸ hP.text

theorem base_mod4 {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) :
    pl.base.toNat % 4 = 0 := by
  have := (textPlaceable hP).base_aligned
  rw [text_align] at this; omega

theorem base_nowrap {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) :
    pl.base.toNat + 79792 ≤ 2 ^ 64 := by
  have := (textPlaceable hP).no_wrap
  rwa [text_code, code_length] at this

/-! ## Hooks -/

theorem stub_far {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) (e : String)
    (he : e ∈ opensslDebianAesGcmAllText.externs) : 79792 ≤ (pl.ρ e - pl.base).toNat := by
  have := ((textPlaceable hP).externs_ok e he).2
  rwa [text_code, code_length] at this

theorem prog_externAt (pl : Placement) (ex : String → Option (State → State)) (a : BitVec 64) :
    (P pl ex).externAt? a =
      ((opensslDebianAesGcmAllText.externs.map fun e' => (e', (pl.ρ e' - pl.base).toNat)).findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then ex n else none)).or
      (opensslDebianAesGcmAllText.symbols.findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then (none : Option (State → State)) else none)) := by
  simp only [Program.externAt?, Program.hookAtOff?, P, PlacedLib.program, lib_text]

theorem findSome_none {α β : Type} (L : List α) (f : α → Option β) (h : ∀ x ∈ L, f x = none) :
    L.findSome? f = none := by
  rw [List.findSome?_eq_none_iff]; exact h

/-- No hook has its entry point inside the text block. -/
theorem hook_none_in {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl)
    (ex : String → Option (State → State)) {off : Nat} (hoff : off < 79792) :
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
    (hal : off % 4 = 0) (hlen : off + 4 ≤ 79792) (hk : k < 4) :
    m.read8 (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
      (opensslDebianAesGcmAllLib.text.patchedWord pl off).extractLsb' (8 * k) 8 ∧
    m.perm (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = some Perm.rx := by
  have hl : (P pl ex).code.length = 79792 := by rw [prog_code]; exact patched_length pl
  have h := codeLoaded_cell hCL (off + k) (by omega)
  have ha : pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
      (P pl ex).base + BitVec.ofNat 64 (off + k) := by
    rw [prog_base, pc_add]
  rw [ha]
  refine ⟨?_, h.2⟩
  rw [h.1]
  have ht := take4_drop_patched (blk := opensslDebianAesGcmAllLib.text) (pl := pl) hal
    (by rw [text_length]; exact hlen)
  have e1 : (P pl ex).code[off + k]'(by omega) =
      (((opensslDebianAesGcmAllLib.text.patched pl).drop off).take 4)[k]'(by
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
    (hP : opensslDebianAesGcmAllLib.Placeable pl)
    (hCL : (P pl ex).CodeLoaded m) {off : Nat} (hal : off % 4 = 0) (hlen : off + 4 ≤ 79792) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      decode (opensslDebianAesGcmAllText.patchedWord pl off) := by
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
  simp only [Program.fetchMem, hook_none_in hP ex (show off < 79792 by omega), Option.isSome_none,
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
    (h : opensslDebianAesGcmAllText.relocAt? off = none) :
    opensslDebianAesGcmAllText.patchedWord pl off = opensslDebianAesGcmAllText.wordAt off := by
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
    (hi : i < W.length) : opensslDebianAesGcmAllText.wordAt (F + 4 * i) = W[i] := by
  unfold CodeBlock.wordAt
  rw [text_code]
  exact wordOfBytesLE_flatMap W i hi _ F S

/-- Fetch of the unrelocated instruction `i` of a slice, at offset `off = F + 4 i`. -/
theorem fetch_slice {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32} {ins : Instr}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 79792)
    (hr : opensslDebianAesGcmAllText.relocAt? off = none) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [fetch_word hP hCL hoff.2.1 hoff.2.2, patchedWord_plain pl hr, hoff.1,
    wordAt_of_slice S i hi, hw', hd]

/-- No relocation lies in `[F, F + len)`: then `relocAt?` is `none` there. -/
theorem relocAt_none_of_range {F len off : Nat}
    (h : (opensslDebianAesGcmAllText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off)) = true)
    (h1 : F ≤ off) (h2 : off < F + len) : opensslDebianAesGcmAllText.relocAt? off = none := by
  unfold CodeBlock.relocAt?
  rw [List.find?_eq_none]
  intro r hr
  have := of_decide_eq_true (List.all_eq_true.mp h r hr)
  simp only [beq_iff_eq]; omega

/-! ## Function addresses -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllBsC.Fw.Vec
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

/-! ## Loads and stores of vector registers

`LD1`/`ST1` of 1–4 `Q` registers, without and with post-increment by the transfer size
(`rm = 31`), and `LDR`/`STR`/`LDP`/`STP` of `Q` registers. -/

theorem ex_ld1_4_post (sz : BitVec 2) (n t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canRead (r n) 64 = true) :
    execInstWithSvc svc (.simdLdSt1Multi true true sz 4 (.gpr n) true 31#5 t)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + 64#64)) sp ps m
        (upd (upd (upd (upd v t (m.read128 (r n))) (t + 1#5) (m.read128 (r n + 16#64)))
          (t + 1#5 + 1#5) (m.read128 (r n + 16#64 + 16#64))) (t + 1#5 + 1#5 + 1#5)
          (m.read128 (r n + 16#64 + 16#64 + 16#64))) := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdLoadRegs, Memory.readSimdSized,
    hn, hc]

theorem ex_ldrq_off (t n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hc : m.canRead (r n + off) 16 = true) :
    execInstWithSvc svc (.ldrSimd .Q128 t (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v t (m.read128 (r n + off))) := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.readSimdSized, hn, hc]

theorem ex_ldpd_sp (a b : BitVec 5) (off : BitVec 64) (hal : (sp &&& 0b1111#64) = 0#64)
    (h1 : m.canRead (sp + off) 8 = true) (h2 : m.canRead (sp + off + 8#64) 8 = true) :
    execInstWithSvc svc (.ldpSimd .D64 a b (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m
        (upd (upd v a ((m.read64 (sp + off)).zeroExtend 128)) b
          ((m.read64 (sp + off + 8#64)).zeroExtend 128)) := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.readSimdSized, hal, h1, h2]

end exec

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllBsC.Fw.Port.Bytes
/-! # Bytes of 128-bit values: memory loads, byte reversal, SP 800-38D block conversion -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPort

open Arm64 Arm64.Obj AesGcmDebian

theorem eq_of_bytes {w : Nat} {v u : BitVec w} (h : ∀ j, 8 * j < w → byte v j = byte u j) : v = u := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) (h (i / 8) (by omega))
  simp only [byte, BitVec.getLsbD_extractLsb'] at this
  have e : 8 * (i / 8) + i % 8 = i := by omega
  simpa [show i % 8 < 8 by omega, e] using this

/-- `blockOfBytes` puts the last byte lowest. -/
theorem foldl_block_byte : ∀ (l : List (BitVec 8)) (j : Nat), j < 16 →
    byte (l.foldl (fun acc b => (acc <<< 8) ||| b.setWidth 128) 0) j = l.reverse.getD j 0 := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro j hj; simp [byte]
  | append_singleton l b ih =>
    intro j hj
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.reverse_append]
    generalize List.foldl _ _ l = acc at ih
    rcases j with _ | j
    · simp only [List.reverse_singleton, List.singleton_append, List.getD_cons_zero]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [hi, show i < 128 by omega]
    · simp only [List.reverse_singleton, List.singleton_append, List.getD_cons_succ]
      rw [← ih j (by omega)]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [byte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_setWidth]
      have h1 : 8 * (j + 1) + i < 128 := by omega
      have h2 : ¬ 8 * (j + 1) + i < 8 := by omega
      have h3 : b.getLsbD (8 * (j + 1) + i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      simp [hi, h1, h2, h3, show 8 * (j + 1) + i - 8 = 8 * j + i by omega, show 8 * j + i < 128 by omega]

theorem blockOfBytes_byte (bs : List (BitVec 8)) (hl : bs.length = 16) (j : Nat) (hj : j < 16) :
    byte (Sp80038D.blockOfBytes bs) j = bs[15 - j]'(by omega) := by
  rw [Sp80038D.blockOfBytes, foldl_block_byte bs j hj, List.getD_eq_getElem?_getD,
    List.getElem?_reverse (by omega)]
  simp only [hl, show 16 - 1 - j = 15 - j by omega]
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]

end AesGcmPort
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.E8Ops
/-! # `_bsaes_encrypt8_alt`: the vector instructions compute `VOp.run`

`lift V` is the register file `V : Nat → BitVec 128` as the machine's `BitVec 5 → BitVec 128`.
`tr i` translates a decoded vector instruction of the bit-sliced code into a `VOp`; `ex_tr` says
the instruction's execution is `VOp.run` on the lifted register file, with `pc + 4`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.E8

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

theorem upd_lift (V : VF) (d : BitVec 5) (x : BitVec 128) :
    AesGcmAllFw.upd (lift V) d x = lift (Bs.upd V d.toNat x) := by
  funext b
  simp only [AesGcmAllFw.upd, lift, Bs.upd]
  by_cases h : b = d
  · subst h; simp
  · have : b.toNat ≠ d.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    simp [h, this]

/-! ## Lane computations -/

theorem ushr1_raw (x : BitVec 128) : mapSimdLanes true 64 x (fun lane => lane >>> 1) = vushr x 1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [vushr, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight]
  interval_cases i <;> simp [mapSimdLanes, List.range']

theorem ushr2_raw (x : BitVec 128) : mapSimdLanes true 64 x (fun lane => lane >>> 2) = vushr x 2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [vushr, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight]
  interval_cases i <;> simp [mapSimdLanes, List.range']

theorem ushr4_raw (x : BitVec 128) : mapSimdLanes true 64 x (fun lane => lane >>> 4) = vushr x 4 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [vushr, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight]
  interval_cases i <;> simp [mapSimdLanes, List.range']

theorem shl1_raw (x : BitVec 128) : mapSimdLanes true 64 x (fun lane => lane <<< 1) = vshl x 1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [vshl, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft]
  interval_cases i <;> simp [mapSimdLanes, List.range']

theorem shl2_raw (x : BitVec 128) : mapSimdLanes true 64 x (fun lane => lane <<< 2) = vshl x 2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [vshl, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft]
  interval_cases i <;> simp [mapSimdLanes, List.range']

theorem shl4_raw (x : BitVec 128) : mapSimdLanes true 64 x (fun lane => lane <<< 4) = vshl x 4 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [vshl, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft]
  interval_cases i <;> simp [mapSimdLanes, List.range']


/-! ## Execution of each shape -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_eor (m' n d : BitVec 5) :
    execInstWithSvc svc (.simdThreeSame true true 0#2 m' 3#5 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (AesGcmAllFw.upd v d (v n ^^^ v m')) := by
  simp [execInstWithSvc]

theorem ex_and (m' n d : BitVec 5) :
    execInstWithSvc svc (.simdThreeSame true false 0#2 m' 3#5 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (AesGcmAllFw.upd v d (v n &&& v m')) := by
  simp [execInstWithSvc]

theorem ex_orr (m' n d : BitVec 5) :
    execInstWithSvc svc (.simdThreeSame true false 2#2 m' 3#5 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (AesGcmAllFw.upd v d (v n ||| v m')) := by
  simp [execInstWithSvc]

theorem ex_bsl (m' n d : BitVec 5) :
    execInstWithSvc svc (.simdThreeSame true true 1#2 m' 3#5 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (AesGcmAllFw.upd v d (vbsl (v d) (v n) (v m'))) := by
  simp [execInstWithSvc, vbsl]

theorem ex_tbl (rm rn rd : BitVec 5) :
    execInstWithSvc svc (.simdTbl true rm 0#2 false rn rd) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (AesGcmAllFw.upd v rd (vtbl (v rn) (v rm))) := by
  simp only [execInstWithSvc, mkS_readV, mkS_writeV, mkS_advancePC]
  congr 3
  simp only [if_true, Bool.false_eq_true, if_false, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add,
    Nat.mul_one]
  congr 2
  funext i acc
  congr 3
  split
  · rename_i h
    rw [Nat.div_eq_of_lt h]; simp
  · rfl

theorem ex_ext (m' n d : BitVec 5) (k : BitVec 4) :
    execInstWithSvc svc (.simdExt true m' k n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (AesGcmAllFw.upd v d (vext (v n) (v m') k.toNat)) := by
  simp [execInstWithSvc, vext]

theorem ex_ushr1 (n d : BitVec 5) :
    execInstWithSvc svc (.simdImmShift true true 0xf#4 7#3 0#5 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (AesGcmAllFw.upd v d (vushr (v n) 1)) := by
  rw [← ushr1_raw]; simp [execInstWithSvc]

theorem ex_ushr2 (n d : BitVec 5) :
    execInstWithSvc svc (.simdImmShift true true 0xf#4 6#3 0#5 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (AesGcmAllFw.upd v d (vushr (v n) 2)) := by
  rw [← ushr2_raw]; simp [execInstWithSvc]

theorem ex_ushr4 (n d : BitVec 5) :
    execInstWithSvc svc (.simdImmShift true true 0xf#4 4#3 0#5 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (AesGcmAllFw.upd v d (vushr (v n) 4)) := by
  rw [← ushr4_raw]; simp [execInstWithSvc]

theorem ex_shl1 (n d : BitVec 5) :
    execInstWithSvc svc (.simdImmShift true false 8#4 1#3 0xa#5 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (AesGcmAllFw.upd v d (vshl (v n) 1)) := by
  rw [← shl1_raw]; simp [execInstWithSvc]

theorem ex_shl2 (n d : BitVec 5) :
    execInstWithSvc svc (.simdImmShift true false 8#4 2#3 0xa#5 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (AesGcmAllFw.upd v d (vshl (v n) 2)) := by
  rw [← shl2_raw]; simp [execInstWithSvc]

theorem ex_shl4 (n d : BitVec 5) :
    execInstWithSvc svc (.simdImmShift true false 8#4 4#3 0xa#5 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (AesGcmAllFw.upd v d (vshl (v n) 4)) := by
  rw [← shl4_raw]; simp [execInstWithSvc]

theorem ex_movi (immb : BitVec 3) (n d : BitVec 5) :
    execInstWithSvc svc (.simdImmShift true false 0#4 immb 0x1c#5 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (AesGcmAllFw.upd v d (rep8 (immb ++ n))) := by
  simp [execInstWithSvc, rep8]

end exec

/-- A translated instruction runs its `VOp` on the lifted register file. -/
theorem ex_tr {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {i : Instr} {op : VOp} (h : tr i = some op)
    (env : Nat → BitVec 128) (V : VF) :
    execInstWithSvc svc i (mkS s0 pc r sp ps m (lift V)) =
      mkS s0 (pc + 4#64) r sp ps m (lift (VOp.run env V op)) := by
  cases i <;> simp only [tr, reduceCtorEq] at h
  case simdThreeSame q u size m' opc n d =>
    obtain ⟨rfl, rfl⟩ : q = true ∧ opc = 3#5 := by
      by_contra hc; rw [if_neg hc] at h; cases h
    simp only [true_and, if_true] at h
    split_ifs at h with h1 h2 h3 h4 <;> cases h
    · obtain ⟨rfl, rfl⟩ := h1; rw [ex_eor, upd_lift]; rfl
    · obtain ⟨rfl, rfl⟩ := h2; rw [ex_and, upd_lift]; rfl
    · obtain ⟨rfl, rfl⟩ := h3; rw [ex_orr, upd_lift]; rfl
    · obtain ⟨rfl, rfl⟩ := h4; rw [ex_bsl, upd_lift]; rfl
  case simdTbl q m' len tbx n d =>
    split_ifs at h with h1
    cases h
    obtain ⟨rfl, rfl, rfl⟩ := h1; rw [ex_tbl, upd_lift]; rfl
  case simdExt q m' k n d =>
    split_ifs at h with h1
    cases h
    subst h1; rw [ex_ext, upd_lift]; rfl
  case simdImmShift q op' immh immb opc n d =>
    split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8 h9 <;> cases h
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h1; subst h2; rw [ex_ushr1, upd_lift]; rfl
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h1; subst h3; rw [ex_ushr2, upd_lift]; rfl
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h1; subst h4; rw [ex_ushr4, upd_lift]; rfl
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h5; subst h6; rw [ex_shl1, upd_lift]; rfl
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h5; subst h7; rw [ex_shl2, upd_lift]; rfl
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h5; subst h8; rw [ex_shl4, upd_lift]; rfl
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h9; rw [ex_movi, upd_lift]; rfl


end AesGcmDebianAll.Bs.E8
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.E8Code
/-! # `_bsaes_encrypt8_alt`: the code (text offset 0x11fa0 = 73632, 381 words) and straight-line blocks

The function is `libcrypto-lib-bsaes-armv8.o` offsets 0x6a0-0xc90; that object's text sits at
0x11900 of the library's text block, so the entry is `pl.base + 73632`. Instruction `k` is at
`A pl k`. `run_block` runs a block of words that `chk` translates to a `VOp` list. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.E8

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

theorem words_length : words.length = 381 := by unfold words; rfl

theorem sl : Slice F words := by
  unfold Slice words F
  decide +kernel

theorem nrel : (opensslDebianAesGcmAllText.relocs.all
    fun r => decide (r.off < F ∨ F + 1524 ≤ r.off)) = true := by decide +kernel

theorem A4 {pl : Placement} (k : Nat) : A pl k + 4#64 = A pl (k + 1) := by
  unfold A
  rw [show F + 4 * (k + 1) = F + 4 * k + 4 by omega, BitVec.ofNat_add (F + 4 * k) 4,
    BitVec.add_assoc]

/-- Branch targets. -/
theorem br {pl : Placement} (k k' : Nat) (off : BitVec 64)
    (h : BitVec.ofNat 64 (F + 4 * k) + off = BitVec.ofNat 64 (F + 4 * k')) :
    A pl k + off = A pl k' := by
  unfold A; rw [BitVec.add_assoc, h]

section
variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

theorem ft (hE : EnvOk pl ex) {m : Memory} (hC : (P pl ex).CodeLoaded m) (k : Nat)
    (hk : k < 381) (ins : Instr) (hd : words[k]?.bind decode = some ins) :
    (P pl ex).fetchMem m (A pl k) = some ins := by
  have hlen := words_length
  have hk' : k < words.length := by omega
  have hw : words[k]? = some words[k] := List.getElem?_eq_getElem hk'
  rw [hw] at hd
  exact fetch_slice (AesGcmAllFw.placeable hE) hC sl k _ hw
    ⟨rfl, by unfold F; omega, by unfold F; omega⟩
    (relocAt_none_of_range (len := 1524) (off := F + 4 * k) nrel (by unfold F; omega)
      (by unfold F; omega)) hd

theorem gate_of_b (hcpu : CpuHas fbits cpu) {i : Instr} (h : gateB i = true) : Gate cpu i := by
  simp only [gateB, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  refine Gate.of_has hcpu (fun b hb => h.1 b hb) (fun rt hrt => ?_)
  subst hrt; simp [noMidr] at h

theorem runOps_cons (env : Nat → BitVec 128) (op : VOp) (ops : List VOp) (V : VF) :
    runOps env (op :: ops) V = runOps env ops (VOp.run env V op) := rfl

theorem runOps_append (env : Nat → BitVec 128) (a b : List VOp) (V : VF) :
    runOps env (a ++ b) V = runOps env b (runOps env a V) := by
  simp [runOps, List.foldl_append]

/-- Run a block of translated words. -/
theorem run_block (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (hcpu : CpuHas fbits cpu) {m : Memory} (hC : (P pl ex).CodeLoaded m)
    (env : Nat → BitVec 128) {Q : State → Prop} :
    ∀ (ws : List (BitVec 32)) (k : Nat) (ops : List VOp) (r : BitVec 5 → BitVec 64) (sp : BitVec 64)
      (ps : PState) (V : VF),
      (words.drop k).take ws.length = ws → k + ws.length ≤ 381 → chk ws = some ops →
      Reach cpu (P pl ex) (mkS s0 (A pl (k + ws.length)) r sp ps m (lift (runOps env ops V))) Q →
      Reach cpu (P pl ex) (mkS s0 (A pl k) r sp ps m (lift V)) Q
  | [], k, ops, r, sp, ps, V, _, _, hc, h => by
    simp only [chk, Option.some.injEq] at hc
    subst hc
    exact h
  | w :: ws, k, ops, r, sp, ps, V, hw, hk, hc, h => by
    simp only [chk, Option.bind_eq_some_iff] at hc
    obtain ⟨i, hi, hc⟩ := hc
    split at hc
    · rename_i hg
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨op, hop, ops', hrest, rfl⟩ := hc
      have hdk : words.drop k = w :: words.drop (k + 1) := by
        cases hd : words.drop k with
        | nil => rw [hd] at hw; simp at hw
        | cons a rest =>
          rw [hd] at hw
          simp only [List.length_cons, List.take_succ_cons, List.cons.injEq] at hw
          have e : words.drop (k + 1) = rest := by
            rw [← List.drop_drop, hd]; rfl
          rw [e, hw.1]
      have hwk : words[k]? = some w := by
        have := congrArg (fun l => l[0]?) hdk
        simpa using this
      have hw' : (words.drop (k + 1)).take ws.length = ws := by
        rw [hdk] at hw; simpa using hw
      refine Reach.step hrun (ft hE hC k (by simp at hk; omega) i (by rw [hwk]; exact hi))
        (ex_tr hop env V) ?_ (gate_of_b hcpu hg)
      rw [A4]
      refine run_block hE hrun hcpu hC env ws (k + 1) ops' r sp ps _ hw' (by simp at hk; omega) hrest ?_
      rw [runOps_cons] at h
      simpa [Nat.add_assoc, Nat.add_comm 1] using h
    · cases hc

end

end AesGcmDebianAll.Bs.E8
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.E8Chk
/-! # `_bsaes_encrypt8_alt`: the straight-line pieces of the code are the `VOp` segments -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.E8

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

theorem cA1 : chk ((words.drop 0).take 2) = some (segA.take 2) := by decide +kernel
theorem cA2 : chk ((words.drop 3).take 89) = some (segA.drop 2) := by decide +kernel
theorem cS1 : chk ((words.drop 116).take 2) = some (segS.take 2) := by decide +kernel
theorem cS2 : chk ((words.drop 119).take 127) = some (segS.drop 2) := by decide +kernel
theorem cM1 : chk ((words.drop 247).take 2) = some (segM.take 2) := by decide +kernel
theorem cM2 : chk ((words.drop 250).take 41) = some (segM.drop 3) := by decide +kernel
theorem cK1 : chk ((words.drop 98).take 1) = some ((segK.drop 6).take 1) := by decide +kernel
theorem cK2 : chk ((words.drop 100).take 1) = some ((segK.drop 8).take 1) := by decide +kernel
theorem cK3 : chk ((words.drop 102).take 14) = some (segK.drop 10) := by decide +kernel
theorem cL1 : chk ((words.drop 296).take 2) = some (segL.take 2) := by decide +kernel
theorem cL2 : chk ((words.drop 299).take 81) = some (segL.drop 3) := by decide +kernel

end AesGcmDebianAll.Bs.E8
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.E8Seg
/-! # `_bsaes_encrypt8_alt`: the segments as `Reach` steps -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.E8

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

/-! ## The scalar and load instructions -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_subs_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (AesGcmAllFw.upd r d (r n - imm.zeroExtend 64)) sp
        (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub, hd, hn]

theorem ex_ldpq_post (a b n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (h1 : m.canRead (r n) 16 = true) (h2 : m.canRead (r n + 16#64) 16 = true) :
    execInstWithSvc svc (.ldpSimd .Q128 a b (.PostIndex (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (AesGcmAllFw.upd r n (r n + off)) sp ps m
        (AesGcmAllFw.upd (AesGcmAllFw.upd v a (m.read128 (r n))) b (m.read128 (r n + 16#64))) := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.readSimdSized, hn, h1, h2]

theorem ex_ldrq_post (t n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (h1 : m.canRead (r n) 16 = true) :
    execInstWithSvc svc (.ldrSimd .Q128 t (.PostIndex (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (AesGcmAllFw.upd r n (r n + off)) sp ps m
        (AesGcmAllFw.upd v t (m.read128 (r n))) := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.readSimdSized, hn, h1]

theorem ex_ldrq_pre (t n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (h1 : m.canRead (r n + off) 16 = true) :
    execInstWithSvc svc (.ldrSimd .Q128 t (.PreIndex (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (AesGcmAllFw.upd r n (r n + off)) sp ps m
        (AesGcmAllFw.upd v t (m.read128 (r n + off))) := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.readSimdSized, hn, h1]

end exec

theorem Rd.at {m : Memory} {b : BitVec 64} {n : Nat} (h : Rd m b n) (k len : Nat) (hk : k + len ≤ n) :
    m.canRead (b + BitVec.ofNat 64 k) len = true := h k len hk

theorem Rd.at0 {m : Memory} {b : BitVec 64} {n : Nat} (h : Rd m b n) (len : Nat) (hk : len ≤ n) :
    m.canRead b len = true := by
  have := h 0 len (by omega); simpa using this

theorem upd_upd (r : BitVec 5 → BitVec 64) (i : BitVec 5) (a b : BitVec 64) :
    AesGcmAllFw.upd (AesGcmAllFw.upd r i a) i b = AesGcmAllFw.upd r i b := by
  funext j; simp only [AesGcmAllFw.upd]; split <;> rfl

theorem vld1 (env : Nat → BitVec 128) (V : VF) (x0 x1 x2 x3 : BitVec 128) (h0 : env 0 = x0)
    (h1 : env 1 = x1) (h2 : env 2 = x2) (h3 : env 3 = x3) :
    AesGcmAllFw.upd (AesGcmAllFw.upd (AesGcmAllFw.upd (AesGcmAllFw.upd (lift V) 16#5 x0)
      (16#5 + 1#5) x1) (16#5 + 1#5 + 1#5) x2) (16#5 + 1#5 + 1#5 + 1#5) x3 =
      lift (runOps env (segK.take 4) V) := by
  subst h0 h1 h2 h3; simp only [upd_lift]; rfl

theorem vldp (env : Nat → BitVec 128) (V : VF) (x4 x5 : BitVec 128) (h4 : env 4 = x4)
    (h5 : env 5 = x5) :
    AesGcmAllFw.upd (AesGcmAllFw.upd (lift V) 8#5 x4) 9#5 x5 =
      lift (runOps env ((segK.drop 4).take 2) V) := by
  subst h4 h5; simp only [upd_lift]; rfl

theorem vldr6 (env : Nat → BitVec 128) (V : VF) (x : BitVec 128) (h : env 6 = x) :
    AesGcmAllFw.upd (lift V) 10#5 x = lift (runOps env ((segK.drop 7).take 1) V) := by
  subst h; simp only [upd_lift]; rfl

theorem vldr7 (env : Nat → BitVec 128) (V : VF) (x : BitVec 128) (h : env 7 = x) :
    AesGcmAllFw.upd (lift V) 16#5 x = lift (runOps env ((segK.drop 9).take 1) V) := by
  subst h; simp only [upd_lift]; rfl

theorem segK_split (env : Nat → BitVec 128) (V : VF) :
    runOps env segK V = runOps env (segK.drop 10) (runOps env ((segK.drop 9).take 1)
      (runOps env ((segK.drop 8).take 1) (runOps env ((segK.drop 7).take 1)
        (runOps env ((segK.drop 6).take 1) (runOps env ((segK.drop 4).take 2)
          (runOps env (segK.take 4) V)))))) := rfl

theorem segM_split (env : Nat → BitVec 128) (V : VF) :
    runOps env segM V = runOps env (segM.drop 3) (VOp.run env (runOps env (segM.take 2) V) (.ld 28 0)) :=
  rfl

theorem segL_split (env : Nat → BitVec 128) (V : VF) :
    runOps env segL V = runOps env (segL.drop 3) (VOp.run env (runOps env (segL.take 2) V) (.ld 10 0)) :=
  rfl

section
variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

theorem go (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running) {m : Memory}
    (hC : (P pl ex).CodeLoaded m) {k : Nat} (hk : k < 381)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} (ins : Instr)
    (hd : words[k]?.bind decode = some ins) {s' : State}
    (he : execInstWithSvc (evalSvc (P pl ex).svc) ins (mkS s0 (A pl k) r sp ps m v) = s')
    (h : Reach cpu (P pl ex) s' Q)
    (hg : Gate cpu ins := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (mkS s0 (A pl k) r sp ps m v) Q :=
  Reach.step hrun (ft hE hC k hk ins hd) he h hg

/-- Run the translated block of `n` words at instruction `k`. -/
theorem run_seg (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (hcpu : CpuHas fbits cpu) {m : Memory} (hC : (P pl ex).CodeLoaded m)
    (env : Nat → BitVec 128) {Q : State → Prop} (k n : Nat) {ops : List VOp}
    (hc : chk ((words.drop k).take n) = some ops) (hkn : k + n ≤ 381)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {V : VF}
    (h : Reach cpu (P pl ex) (mkS s0 (A pl (k + n)) r sp ps m (lift (runOps env ops V))) Q) :
    Reach cpu (P pl ex) (mkS s0 (A pl k) r sp ps m (lift V)) Q := by
  have hl : ((words.drop k).take n).length = n := by
    simp only [List.length_take, List.length_drop, words_length]; omega
  refine run_block hE hrun hcpu hC env ((words.drop k).take n) k ops r sp ps V ?_ (by omega) hc ?_
  · rw [hl]
  · rw [hl]; exact h

theorem split_ops (env : Nat → BitVec 128) (l : List VOp) (n : Nat) (V : VF) :
    runOps env l V = runOps env (l.drop n) (runOps env (l.take n) V) := by
  rw [← runOps_append, List.take_append_drop]

/-- The entry segment and the branch to the S-box. -/
theorem segA_run (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (hcpu : CpuHas fbits cpu) {m : Memory} (hC : (P pl ex).CodeLoaded m)
    (env : Nat → BitVec 128) {Q : State → Prop}
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {V : VF}
    (h : Reach cpu (P pl ex) (mkS s0 (A pl 116) (AesGcmAllFw.upd r 10#5 (r 10#5 - 1#64)) sp ps m
      (lift (runOps env segA V))) Q) :
    Reach cpu (P pl ex) (mkS s0 (A pl 0) r sp ps m (lift V)) Q := by
  refine run_seg hE hrun hcpu hC env 0 2 cA1 (by omega) ?_
  refine go hE hrun hC (k := 2) (by omega) _ (by decide +kernel)
    (ex_sub_imm 10#5 10#5 (by decide) (by decide) 1#12) ?_
  rw [A4]
  refine run_seg hE hrun hcpu hC env 3 89 cA2 (by omega) ?_
  refine go hE hrun hC (k := 92) (by omega) (.b 0x60#64) (by decide +kernel) (ex_b _) ?_
  rw [br 92 116 _ (by decide)]
  rw [split_ops env segA 2] at h
  exact h

/-- The S-box segment, with `subs x10, x10, #1`. -/
theorem segS_run (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (hcpu : CpuHas fbits cpu) {m : Memory} (hC : (P pl ex).CodeLoaded m)
    (env : Nat → BitVec 128) {Q : State → Prop}
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {V : VF}
    (h : Reach cpu (P pl ex) (mkS s0 (A pl 246) (AesGcmAllFw.upd r 10#5 (r 10#5 - 1#64)) sp
      (AddWithCarry64 (r 10#5) (~~~1#64) true).2 m (lift (runOps env segS V))) Q) :
    Reach cpu (P pl ex) (mkS s0 (A pl 116) r sp ps m (lift V)) Q := by
  refine run_seg hE hrun hcpu hC env 116 2 cS1 (by omega) ?_
  refine go hE hrun hC (k := 118) (by omega) _ (by decide +kernel)
    (ex_subs_imm 10#5 10#5 (by decide) (by decide) 1#12) ?_
  rw [A4]
  refine run_seg hE hrun hcpu hC env 119 127 cS2 (by omega) ?_
  rw [split_ops env segS 2] at h
  exact h

/-- MixColumns, loading `v28` from `[x11]`. -/
theorem segM_run (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (hcpu : CpuHas fbits cpu) {m : Memory} (hC : (P pl ex).CodeLoaded m) {Q : State → Prop}
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {V : VF}
    (hrd : m.canRead (r 11#5) 16 = true)
    (h : Reach cpu (P pl ex) (mkS s0 (A pl 291) r sp ps m
      (lift (runOps (fun _ => m.read128 (r 11#5)) segM V))) Q) :
    Reach cpu (P pl ex) (mkS s0 (A pl 247) r sp ps m (lift V)) Q := by
  have hrd' : m.canRead (r 11#5 + 0#64) 16 = true := by rw [BitVec.add_zero]; exact hrd
  refine run_seg hE hrun hcpu hC (fun _ => m.read128 (r 11#5)) 247 2 cM1 (by omega) ?_
  refine go hE hrun hC (k := 249) (by omega) _ (by decide +kernel)
    (ex_ldrq_off 28#5 11#5 (by decide) 0#64 hrd') ?_
  rw [A4, BitVec.add_zero, upd_lift]
  refine run_seg hE hrun hcpu hC (fun _ => m.read128 (r 11#5)) 250 41 cM2 (by omega) ?_
  rw [segM_split] at h
  exact h

/-- The last round, loading `v10` from `[x9]`, and `ret`. -/
theorem segL_run (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (hcpu : CpuHas fbits cpu) {m : Memory} (hC : (P pl ex).CodeLoaded m) {Q : State → Prop}
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {V : VF}
    (hrd : m.canRead (r 9#5) 16 = true)
    (h : Reach cpu (P pl ex) (mkS s0 (r 30#5) r sp ps m
      (lift (runOps (fun _ => m.read128 (r 9#5)) segL V))) Q) :
    Reach cpu (P pl ex) (mkS s0 (A pl 296) r sp ps m (lift V)) Q := by
  have hrd' : m.canRead (r 9#5 + 0#64) 16 = true := by rw [BitVec.add_zero]; exact hrd
  refine run_seg hE hrun hcpu hC (fun _ => m.read128 (r 9#5)) 296 2 cL1 (by omega) ?_
  refine go hE hrun hC (k := 298) (by omega) _ (by decide +kernel)
    (ex_ldrq_off 10#5 9#5 (by decide) 0#64 hrd') ?_
  rw [A4, BitVec.add_zero, upd_lift]
  refine run_seg hE hrun hcpu hC (fun _ => m.read128 (r 9#5)) 299 81 cL2 (by omega) ?_
  refine go hE hrun hC (k := 380) (by omega) _ (by decide +kernel) ex_ret ?_
  rw [segL_split] at h
  exact h

/-- The loop head: the round key planes from `[x9]` (post-incremented by 128). -/
theorem segK_run (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (hcpu : CpuHas fbits cpu) {m : Memory} (hC : (P pl ex).CodeLoaded m) {Q : State → Prop}
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {V : VF}
    (hrd : Rd m (r 9#5) 128)
    (h : Reach cpu (P pl ex) (mkS s0 (A pl 116) (AesGcmAllFw.upd r 9#5 (r 9#5 + 128#64)) sp ps m
      (lift (runOps (fun j => m.read128 (r 9#5 + BitVec.ofNat 64 (16 * j))) segK V))) Q) :
    Reach cpu (P pl ex) (mkS s0 (A pl 96) r sp ps m (lift V)) Q := by
  generalize henv : (fun j => m.read128 (r 9#5 + BitVec.ofNat 64 (16 * j))) = env at h
  have he : ∀ j, env j = m.read128 (r 9#5 + BitVec.ofNat 64 (16 * j)) := fun j => by rw [← henv]
  rw [segK_split] at h
  refine go hE hrun hC (k := 96) (by omega) _ (by decide +kernel)
    (ex_ld1_4_post 0#2 9#5 16#5 (by decide) (hrd.at0 64 (by omega))) ?_
  rw [A4, vld1 env V _ _ _ _ (by rw [he]; simp) (by rw [he])
    (by rw [he, BitVec.add_assoc]; rfl) (by rw [he, BitVec.add_assoc, BitVec.add_assoc]; rfl)]
  refine go hE hrun hC (k := 97) (by omega) _ (by decide +kernel)
    (ex_ldpq_post 8#5 9#5 9#5 (by decide) 32#64 ?_ ?_) ?_
  · simp only [upd_apply, if_true]; exact hrd.at 64 16 (by omega)
  · simp only [upd_apply, if_true]; rw [pc_add]; exact hrd.at 80 16 (by omega)
  simp only [upd_apply, if_true]
  rw [A4, vldp env _ _ _ (by rw [he]) (by rw [he, pc_add]), upd_upd]
  refine run_seg hE hrun hcpu hC env 98 1 cK1 (by omega) ?_
  refine go hE hrun hC (k := 99) (by omega) _ (by decide +kernel)
    (ex_ldrq_post 10#5 9#5 (by decide) 16#64 ?_) ?_
  · simp only [upd_apply, if_true]; rw [pc_add]; exact hrd.at 96 16 (by omega)
  simp only [upd_apply, if_true]
  rw [A4, vldr6 env _ _ (by rw [he, pc_add]), upd_upd]
  refine run_seg hE hrun hcpu hC env 100 1 cK2 (by omega) ?_
  refine go hE hrun hC (k := 101) (by omega) _ (by decide +kernel)
    (ex_ldrq_post 16#5 9#5 (by decide) 16#64 ?_) ?_
  · simp only [upd_apply, if_true]; rw [pc_add, pc_add]; exact hrd.at 112 16 (by omega)
  simp only [upd_apply, if_true]
  rw [A4, vldr7 env _ _ (by rw [he, pc_add, pc_add]), upd_upd]
  refine run_seg hE hrun hcpu hC env 102 14 cK3 (by omega) ?_
  rw [pc_add, pc_add, pc_add]
  exact h

end

end AesGcmDebianAll.Bs.E8
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.E8Loop
/-! # `_bsaes_encrypt8_alt`: the round loop -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.E8

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

/-! ## Arithmetic and flags -/

theorem sub1 (a : Nat) (h1 : 1 ≤ a) (h2 : a < 2 ^ 64) :
    BitVec.ofNat 64 a - 1#64 = BitVec.ofNat 64 (a - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega : a - 1 < 2 ^ 64)]
  omega

theorem cc_flag (c : Nat) (h : c < 2 ^ 64) :
    ConditionHolds .CC (AddWithCarry64 (BitVec.ofNat 64 c) (~~~1#64) true).2 = decide (c = 0) := by
  simp only [ConditionHolds, c_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  by_cases hc : c = 0
  · simp [hc]
  · simp [hc]; omega

theorem ne_flag (c : Nat) (h : c < 2 ^ 64) :
    ConditionHolds .NE (AddWithCarry64 (BitVec.ofNat 64 c) (~~~1#64) true).2 = decide (c ≠ 1) := by
  rw [ne_cmp]
  by_cases hc : c = 1
  · subst hc; simp
  · have : BitVec.ofNat 64 c ≠ 1#64 := by
      intro e; apply hc
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this
      simpa using this
    simp [hc, this]

theorem Rd.shift {m : Memory} {b : BitVec 64} {n : Nat} (h : Rd m b n) (k len : Nat) (hk : k + len ≤ n) :
    Rd m (b + BitVec.ofNat 64 k) len := by
  intro j l hj
  rw [pc_add]
  exact h (k + j) l (by omega)

/-! ## Environments -/

theorem runOps_env_congr (env env' : Nat → BitVec 128) (n : Nat) (he : ∀ i, i < n → env i = env' i) :
    ∀ (ops : List VOp) (V : VF), (∀ op ∈ ops, ldLt n op = true) → runOps env ops V = runOps env' ops V
  | [], _, _ => rfl
  | op :: ops, V, h => by
    rw [runOps_cons, runOps_cons]
    have e : VOp.run env V op = VOp.run env' V op := by
      have hop := h op (List.mem_cons_self ..)
      cases op <;> simp only [VOp.run]
      case ld d i => simp only [ldLt, decide_eq_true_eq] at hop; rw [he i hop]
    rw [e]
    exact runOps_env_congr env env' n he ops _ (fun o ho => h o (List.mem_cons_of_mem _ ho))

theorem segK_ld : ∀ op ∈ segK, ldLt 8 op = true := by decide

/-! ## The model's states at the loop's exit test -/

theorem W_succ (K : Nat → Nat → BitVec 128) (sr srm0 : BitVec 128) (nr : Nat) (V0 : VF) (i : Nat) :
    W K sr srm0 nr V0 (i + 1) = rnd K sr srm0 nr (W K sr srm0 nr V0 i) (i + 1) := by
  unfold W
  rw [List.range'_concat, List.foldl_append]
  simp [Nat.add_comm]

theorem e8run_eq (nr : Nat) (V0 : VF) (K : Nat → Nat → BitVec 128) (sr srm0 kl : BitVec 128) :
    e8run nr V0 K sr srm0 kl = runOps (fun _ => kl) segL (W K sr srm0 nr V0 (nr - 1)) := rfl

/-! ## The loop -/

section
variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

/-- From the exit test after pass `i` (`c = nr - 1 - i` passes left), the function returns with
`e8run`. -/
theorem loop (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (hcpu : CpuHas fbits cpu) {m : Memory} (hC : (P pl ex).CodeLoaded m) {Q : State → Prop}
    {sp : BitVec 64} {nr : Nat} (hnr : nr < 2 ^ 64) {x9 x11 : BitVec 64}
    {r0 : BitVec 5 → BitVec 64} {K : Nat → Nat → BitVec 128} {sr srm0 kl : BitVec 128} {V0 : VF}
    (hR9 : Rd m x9 ((nr - 1) * 128 + 16))
    (hK : ∀ i j, 1 ≤ i → i < nr → j < 8 →
      m.read128 (x9 + BitVec.ofNat 64 (128 * (i - 1) + 16 * j)) = K i j)
    (hkl : m.read128 (x9 + BitVec.ofNat 64 (128 * (nr - 1))) = kl)
    (hR11 : Rd m x11 32) (hsr : m.read128 x11 = sr) (hsrm0 : m.read128 (x11 + 16#64) = srm0)
    (hfin : ∀ (r : BitVec 5 → BitVec 64) (ps : PState),
      r 9#5 = x9 + BitVec.ofNat 64 (128 * (nr - 1)) → r 10#5 = 0#64 - 1#64 → r 11#5 = x11 + 16#64 →
      (∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → r j = r0 j) →
      Reach cpu (P pl ex) (mkS s0 (r0 30#5) r sp ps m (lift (e8run nr V0 K sr srm0 kl))) Q) :
    ∀ (c i : Nat) (r : BitVec 5 → BitVec 64), i + c = nr - 1 →
      r 9#5 = x9 + BitVec.ofNat 64 (128 * i) → r 10#5 = BitVec.ofNat 64 c - 1#64 →
      r 11#5 = (if c = 0 then x11 + 16#64 else x11) →
      (∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → r j = r0 j) →
      Reach cpu (P pl ex) (mkS s0 (A pl 246) r sp
        (AddWithCarry64 (BitVec.ofNat 64 c) (~~~1#64) true).2 m (lift (W K sr srm0 nr V0 i))) Q := by
  intro c
  induction c with
  | zero =>
    intro i r hi h9 h10 h11 hr
    simp only [if_true] at h11
    refine go hE hrun hC (k := 246) (by omega) (.bCond .CC 0xc8#64) (by decide +kernel) (ex_bcond _ _) ?_
    rw [cc_flag 0 (by omega)]
    simp only [decide_true, if_true]
    rw [br 246 296 _ (by decide)]
    refine segL_run hE hrun hcpu hC (hR9.at (128 * i) 16 (by omega) |> fun h => by rw [h9]; exact h) ?_
    have hi' : i = nr - 1 := by omega
    subst hi'
    rw [hr 30#5 (by decide) (by decide) (by decide), h9, hkl, ← e8run_eq]
    exact hfin r _ h9 (by rw [h10]) h11 hr
  | succ c ih =>
    intro i r hi h9 h10 h11 hr
    simp only [Nat.succ_ne_zero, if_false] at h11
    refine go hE hrun hC (k := 246) (by omega) (.bCond .CC 0xc8#64) (by decide +kernel) (ex_bcond _ _) ?_
    rw [cc_flag (c + 1) (by omega)]
    simp only [Nat.succ_ne_zero, decide_false, Bool.false_eq_true, if_false]
    rw [A4]
    refine segM_run hE hrun hcpu hC (by rw [h11]; exact hR11.at0 16 (by omega)) ?_
    rw [h11, hsr]
    refine go hE hrun hC (k := 291) (by omega) (.bCond .NE 0xfffffffffffffcf4#64) (by decide +kernel)
      (ex_bcond _ _) ?_
    rw [ne_flag (c + 1) (by omega)]
    -- the state before the round key: `r1`, `V1`
    have hseg : ∀ (r1 : BitVec 5 → BitVec 64) (V1 : VF), r1 9#5 = x9 + BitVec.ofNat 64 (128 * i) →
        r1 10#5 = BitVec.ofNat 64 c →
        r1 11#5 = (if c = 0 then x11 + 16#64 else x11) →
        (∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → r1 j = r0 j) →
        V1 = (if i + 1 + 1 = nr then Bs.upd (runOps (fun _ => sr) segM (W K sr srm0 nr V0 i)) 28 srm0
          else runOps (fun _ => sr) segM (W K sr srm0 nr V0 i)) →
        Reach cpu (P pl ex) (mkS s0 (A pl 96) r1 sp
          (AddWithCarry64 (BitVec.ofNat 64 (c + 1)) (~~~1#64) true).2 m (lift V1)) Q := by
      intro r1 V1 g9 g10 g11 gr gV
      refine segK_run hE hrun hcpu hC (by rw [g9]; exact hR9.shift (128 * i) 128 (by omega)) ?_
      rw [runOps_env_congr _ (K (i + 1)) 8 (fun j hj => ?_) segK V1 segK_ld]
      · refine segS_run hE hrun hcpu hC (fun _ => 0) ?_
        have e10 : AesGcmAllFw.upd r1 9#5 (r1 9#5 + 128#64) 10#5 = BitVec.ofNat 64 c := by
          simp only [upd_apply]; exact g10
        have eV : runOps (fun _ => 0) segS (runOps (K (i + 1)) segK V1) = W K sr srm0 nr V0 (i + 1) := by
          rw [W_succ, gV]; rfl
        rw [e10, eV]
        refine ih (i + 1) _ (by omega) ?_ ?_ ?_ ?_
        · simp only [upd_apply]
          rw [g9, pc_add]
          congr 2
        · simp only [upd_apply]; rfl
        · simp only [upd_apply]; exact g11
        · intro j a b d
          simp only [upd_apply, a, b, if_false]
          exact gr j a b d
      · rw [g9, pc_add, ← hK (i + 1) j (by omega) (by omega) hj]
        congr 2
    by_cases hc : c = 0
    · subst hc
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
      rw [A4]
      refine go hE hrun hC (k := 292) (by omega) _ (by decide +kernel)
        (ex_ldrq_pre 28#5 11#5 (by decide) 16#64 (by rw [h11]; exact hR11.at 16 16 (by omega))) ?_
      rw [A4, upd_lift]
      refine go hE hrun hC (k := 293) (by omega) (.b 0xfffffffffffffcec#64) (by decide +kernel) (ex_b _) ?_
      rw [br 293 96 _ (by decide)]
      refine hseg _ _ (by simp only [upd_apply]; exact h9) ?_ ?_ ?_ ?_
      · simp only [upd_apply]; rw [h10]; rfl
      · simp only [upd_apply, if_true]; rw [h11]
      · intro j a b d
        simp only [upd_apply, d, if_false]
        exact hr j a b d
      · rw [if_pos (by omega), h11, hsrm0]; rfl
    · have hc1 : c + 1 ≠ 1 := by omega
      simp only [ne_eq, hc1, not_false_eq_true, decide_true, if_true]
      rw [br 291 96 _ (by decide)]
      refine hseg r _ h9 ?_ (by rw [if_neg hc]; exact h11) hr ?_
      · rw [h10, sub1 (c + 1) (by omega) (by omega)]; rfl
      · rw [if_neg (by omega)]

end

end AesGcmDebianAll.Bs.E8
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.E8Run
/-! # `_bsaes_encrypt8_alt` computes `e8run`

`e8_reach`: from the entry of `_bsaes_encrypt8_alt` (text offset 0x11fa0 = 73632 of the library's
text block, i.e. offset 0x6a0 of `libcrypto-lib-bsaes-armv8.o`), with `x10 = nr ≥ 2`, `x9`
pointing to `(nr - 1) * 128 + 16` readable bytes (the bit-sliced round-key planes `K i j` of rounds
`i = 1 … nr - 1`, planes `j = 0 … 7`, then the last round key `kl`) and `x11` pointing to 32
readable bytes (`sr`, then `srm0`), the function returns (`ret` to `x30`) with all 32 vector
registers equal to `e8run nr V K sr srm0 kl` (`V` the entry vector registers), the memory, `sp`
and every general register except `x9`, `x10`, `x11` unchanged, `x9` advanced by
`(nr - 1) * 128`, `x10 = -1`, `x11` advanced by 16, and the flags arbitrary. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.E8

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

theorem e8_reach {cpu : Arm64.V2.Cpu} (hcpu : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu)
    {pl : Placement} {ex : String → Option (State → State)} (hE : EnvOk pl ex)
    {s : State} {Q : State → Prop} (hrun : s.status = .Running) (hC : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 73632)
    {nr : Nat} (hnr2 : 2 ≤ nr) (hnr : nr < 2 ^ 64) (hx10 : s.regs.regs 10#5 = BitVec.ofNat 64 nr)
    {K : Nat → Nat → BitVec 128} {sr srm0 kl : BitVec 128}
    (hR9 : Rd s.mem (s.regs.regs 9#5) ((nr - 1) * 128 + 16))
    (hK : ∀ i j, 1 ≤ i → i < nr → j < 8 →
      s.mem.read128 (s.regs.regs 9#5 + BitVec.ofNat 64 (128 * (i - 1) + 16 * j)) = K i j)
    (hkl : s.mem.read128 (s.regs.regs 9#5 + BitVec.ofNat 64 (128 * (nr - 1))) = kl)
    (hR11 : Rd s.mem (s.regs.regs 11#5) 32) (hsr : s.mem.read128 (s.regs.regs 11#5) = sr)
    (hsrm0 : s.mem.read128 (s.regs.regs 11#5 + 16#64) = srm0)
    (h : ∀ (r : BitVec 5 → BitVec 64) (ps : PState),
      r 9#5 = s.regs.regs 9#5 + BitVec.ofNat 64 (128 * (nr - 1)) → r 10#5 = 0#64 - 1#64 →
      r 11#5 = s.regs.regs 11#5 + 16#64 →
      (∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → r j = s.regs.regs j) →
      Reach cpu (P pl ex) (mkS s (s.regs.regs 30#5) r s.sp ps s.mem
        (lift (e8run nr (fun n => s.vregs.regs (BitVec.ofNat 5 n)) K sr srm0 kl))) Q) :
    Reach cpu (P pl ex) s Q := by
  have hcpu' : CpuHas fbits cpu := hcpu
  have hv : lift (fun n => s.vregs.regs (BitVec.ofNat 5 n)) = s.vregs.regs := by
    funext b; simp [lift]
  have e : mkS s (A pl 0) s.regs.regs s.sp s.pstate s.mem
      (lift (fun n => s.vregs.regs (BitVec.ofNat 5 n))) = s := by
    rw [hv, show A pl 0 = s.pc from hpc.symm]; rfl
  refine Reach.congr e ?_
  refine segA_run hE hrun hcpu' hC (fun _ => 0) ?_
  refine segS_run hE hrun hcpu' hC (fun _ => 0) ?_
  have e10 : AesGcmAllFw.upd s.regs.regs 10#5 (s.regs.regs 10#5 - 1#64) 10#5 = BitVec.ofNat 64 (nr - 1) := by
    simp only [upd_apply, if_true]; rw [hx10, sub1 nr (by omega) hnr]
  rw [e10]
  refine loop hE hrun hcpu' hC hnr hR9 hK hkl hR11 hsr hsrm0 h (nr - 1) 0 _ (by omega) ?_ ?_ ?_ ?_
  · simp only [upd_apply]; simp
  · simp only [upd_apply, if_true]
  · simp only [upd_apply]
    rw [if_neg (show (11#5 : BitVec 5) ≠ 10#5 by decide), if_neg (show (11#5 : BitVec 5) ≠ 10#5 by decide),
      if_neg (show nr - 1 ≠ 0 by omega)]
  · intro j a b d
    simp only [upd_apply, b, if_false]

end AesGcmDebianAll.Bs.E8
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.KCOps
/-! # `_bsaes_key_convert`: step lemmas for the instruction shapes `_bsaes_encrypt8_alt` lacks

`REV32 Vd.16B` (`rv32`), `CMTST Vd.16B` (`vcmtst`), `STR Qt, [Xn], #off` and `CBNZ Xt`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.KC

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

/-! ## `REV32` -/

/-! ## `CMTST` -/

/-! ## Execution -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_strq_post (t n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hc : m.canWrite (r n) 16 = true) :
    execInstWithSvc svc (.strSimd .Q128 t (.PostIndex (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (AesGcmAllFw.upd r n (r n + off)) sp ps (m.write128 (r n) (v t)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.writeSimdSized, hn, hc]

end exec

end AesGcmDebianAll.Bs.KC
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathBits
attribute [-instance] _root_.Arm64.instAssociativeSepConj _root_.Arm64.instCommutativeSepConj
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same _root_.Arm64.Heap.disjoint_empty_left _root_.Arm64.Heap.disjoint_empty_right _root_.Arm64.Heap.union_empty_left _root_.Arm64.Heap.union_empty_right _root_.Arm64.emp_sepConj _root_.Arm64.sepConj_assoc _root_.Arm64.sepConj_emp
/-! # Bit-level behaviour of the vector operations of `Defs.lean` -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

/-! ## `vtbl` -/

/-! ## `vext`, `vushr`, `vshl`, `rep8` -/

/-! ## `vOfBytes`, `rv32`, `vcmtst`, `leBytes` -/

theorem getLsbD_vOfBytes (l : List (BitVec 8)) (q s : Nat) (hs : s < 8) (hq : 8 * q + s < 128) :
    (vOfBytes l).getLsbD (8 * q + s) = (l.getD q 0).getLsbD s := by
  induction l generalizing q with
  | nil => simp [vOfBytes]
  | cons b l ih =>
    simp only [vOfBytes, List.foldr_cons] at ih ⊢
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    cases q with
    | zero => simp [hs, show s < 128 by omega]
    | succ q =>
      have h1 : 8 * (q + 1) + s - 8 = 8 * q + s := by omega
      rw [h1, ih q (by omega)]
      simp [show ¬ 8 * (q + 1) + s < 8 by omega, hq,
        BitVec.getLsbD_of_ge b (8 * (q + 1) + s) (by omega)]

theorem getLsbD_rv32 (v : BitVec 128) (q s : Nat) (hq : q < 16) (hs : s < 8) :
    (rv32 v).getLsbD (8 * q + s) = v.getLsbD (8 * rvq q + s) := by
  unfold rv32
  rw [getLsbD_vOfBytes _ _ _ hs (by omega)]
  rw [List.getD_eq_getElem?_getD]
  simp [hq, BitVec.getLsbD_extractLsb', hs, rvq]

theorem rvq_rvq (q : Nat) (hq : q < 16) : rvq (rvq q) = q := by
  interval_cases q <;> rfl

theorem rvq_lt (q : Nat) (hq : q < 16) : rvq q < 16 := by
  unfold rvq; omega

/-! ## Byte lists -/

end AesGcmDebianAll.Bs
end

section
-- module Solutions.AesGcmDebianAllBsC.CaesMath.KeyMath
attribute [-instance] _root_.Arm64.instAssociativeSepConj _root_.Arm64.instCommutativeSepConj
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same _root_.Arm64.Heap.disjoint_empty_left _root_.Arm64.Heap.disjoint_empty_right _root_.Arm64.Heap.union_empty_left _root_.Arm64.Heap.union_empty_right _root_.Arm64.emp_sepConj _root_.Arm64.sepConj_assoc _root_.Arm64.sepConj_emp
/-! # AES key expansion: FIPS 197 `KEYEXPANSION` word by word, and OpenSSL's register steps -/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace AesGcmDebianAll.CaesKey

open AesGcmDebian.Fips197

theorem keyExpansion_eq (key : List (BitVec 8)) :
    keyExpansion key = kfold key (4 * (key.length / 4 + 6) + 4 - key.length / 4) := rfl

theorem kfold_succ (key : List (BitVec 8)) (n : Nat) :
    kfold key (n + 1) = kstep (key.length / 4) (kfold key n) n := by
  simp [kfold, List.range_succ, List.foldl_append]

theorem kw0_length (key : List (BitVec 8)) : (kw0 key).length = key.length / 4 := by simp [kw0]

theorem kfold_length (key : List (BitVec 8)) (n : Nat) :
    (kfold key n).length = key.length / 4 + n := by
  induction n with
  | zero => simp [kfold, kw0_length]
  | succ n ih => rw [kfold_succ]; simp [kstep, ih]; omega

theorem kfold_getD (key : List (BitVec 8)) (i n : Nat) (hk : 0 < key.length / 4)
    (h : i < key.length / 4 + n) :
    (kfold key n).getD i [] = W key i := by
  have stab : ∀ n m, i < key.length / 4 + n → n ≤ m →
      (kfold key m).getD i [] = (kfold key n).getD i [] := by
    intro n m hn hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [kfold_succ, kstep, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [kfold_length]; omega), ← List.getD_eq_getElem?_getD, ih]
  unfold W
  by_cases hi : n ≤ i
  · exact (stab n i h hi).symm
  · exact stab i n (by omega) (by omega)

theorem W_init (key : List (BitVec 8)) (i : Nat) (h : i < key.length / 4) :
    W key i = (key.drop (4 * i)).take 4 := by
  rw [← kfold_getD key i 0 (by omega) (by omega)]
  simp [kfold, kw0, h]

theorem W_rec (key : List (BitVec 8)) (i : Nat) (hk : 0 < key.length / 4) (h : key.length / 4 ≤ i) :
    W key i = xorBytes (W key (i - key.length / 4)) (temp (key.length / 4) i (W key (i - 1))) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = key.length / 4 + n := ⟨i - key.length / 4, by omega⟩
  rw [← kfold_getD key (key.length / 4 + n) (n + 1) hk (by omega), kfold_succ, kstep,
    List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [kfold_length]),
    kfold_length]
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  have h1 : key.length / 4 + n - key.length / 4 = n := by omega
  rw [h1, kfold_getD key n n hk (by omega)]
  congr 2
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, kfold_length,
    ← List.getD_eq_getElem?_getD, kfold_getD key _ n hk (by omega)]

theorem keyExpansion_eq_map (key : List (BitVec 8)) (hk : 0 < key.length / 4) :
    keyExpansion key = (List.range (4 * (key.length / 4 + 7 - 1) + 4)).map (W key) ∨
      4 * (key.length / 4 + 6) + 4 < key.length / 4 := by
  by_cases h : key.length / 4 ≤ 4 * (key.length / 4 + 6) + 4
  · left
    apply List.ext_getElem
    · rw [keyExpansion_eq, kfold_length]; simp; omega
    · intro i h1 h2
      rw [List.getElem_map, List.getElem_range, ← kfold_getD key i
        (4 * (key.length / 4 + 6) + 4 - key.length / 4) hk
        (by rw [keyExpansion_eq, kfold_length] at h1; omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [← keyExpansion_eq]; exact h1)]
      rfl
  · right; omega

theorem W_length (key : List (BitVec 8)) (hk : KeyLenOk key.length) (i : Nat)
    (hi : i < 4 * (key.length / 4 + 6) + 4) : (W key i).length = 4 := by
  have hk0 : 4 ≤ key.length / 4 ∧ key.length % 4 = 0 := by
    rcases hk with h | h | h <;> omega
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases h : i < key.length / 4
    · rw [W_init key i h]; simp; omega
    · rw [W_rec key i (by omega) (by omega)]
      have a := ih (i - key.length / 4) (by omega) (by omega)
      have b := ih (i - 1) (by omega) (by omega)
      have t : (temp (key.length / 4) i (W key (i - 1))).length = 4 := by
        unfold temp
        split
        · simp [xorBytes, subWord, rotWord, rcon, b]
        · split
          · simp [subWord, b]
          · exact b
      simp [xorBytes, a, t]

theorem flatten_map_range_length (f : Nat → Word) (n : Nat) (h : ∀ i < n, (f i).length = 4) :
    ((List.range n).map f).flatten.length = 4 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append,
      ih (fun i hi => h i (by omega))]
    simp [h n (by omega)]; omega

theorem expandedKey_eq (key : List (BitVec 8)) (hk : KeyLenOk key.length) :
    expandedKey key = ((List.range (4 * (key.length / 4 + 6) + 4)).map (W key)).flatten := by
  have hk0 : 4 ≤ key.length / 4 := by rcases hk with h | h | h <;> omega
  unfold expandedKey
  rcases keyExpansion_eq_map key (by omega) with h | h
  · rw [h, show 4 * (key.length / 4 + 7 - 1) + 4 = 4 * (key.length / 4 + 6) + 4 by omega]
  · omega

theorem expandedKey_length (key : List (BitVec 8)) (hk : KeyLenOk key.length) :
    (expandedKey key).length = 16 * (key.length / 4 + 7) := by
  rw [expandedKey_eq key hk, flatten_map_range_length _ _ (fun i hi => W_length key hk i hi)]
  omega

end AesGcmDebianAll.CaesKey
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainDefs
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: the data of a run and the loop invariants

The function is `libcrypto-lib-bsaes-armv8.o` offset `0x10a0`, text-block offset
`0x11900 + 0x10a0 = 76192`; `Af pl k` is the address of byte `k` of the function (object offset
`0x10a0 + k`).

* blocks `< 8` (`b.lo 0x1278`): a 96-byte frame and a loop calling `AES_encrypt` on the counter
  block at `sp + 0x50` (`SInv` at `0x12a8`, `SExit` at `0x12dc`);
* blocks `≥ 8`: an 80-byte save area, the bit-sliced key schedule at `T = sp₀ - (128 nr - 16)`
  (`_bsaes_key_convert`), then a loop of `_bsaes_encrypt8_alt` on 8 counters (`BigInv` at `0x1120`,
  `BigMid` at `0x1158` after the call, `BigExit` at `0x124c`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197
  AesGcmDebian.Sp80038D

/-! ## Addresses -/

/-! ## GCTR block by block (as `AesGcmDebian.Ctr` of the `aes_v8` proofs, which cannot be imported
beside the bsaes modules) -/

theorem incN_succ (n : Nat) (X : BitVec 128) : incN (n + 1) X = inc32 (incN n X) := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih => exact ih (inc32 X)

theorem out_succ (key : List (BitVec 8)) (icb : BitVec 128) (x : List (BitVec 8)) (n : Nat) :
    out key icb x (n + 1) = out key icb x n ++ outBlk key icb x n := by
  simp [out, List.range_succ, List.flatMap_append]

theorem out_length (key : List (BitVec 8)) (icb : BitVec 128) (x : List (BitVec 8)) (n : Nat)
    (h : ∀ i < n, (outBlk key icb x i).length = 16) : (out key icb x n).length = 16 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [out_succ, List.length_append, ih (fun i hi => h i (by omega)), h n (by omega)]; omega

/-! ## Values -/

/-! ## The data of a run -/

/-! ## The 8-block path -/

/-! ## The small path (blocks < 8) -/

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainMem
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: reads from the key area and from `_bsaes_consts` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197

/-! ## Lists of uniform blocks -/

theorem fmL_length {α : Type} (L : Nat) (f : Nat → List α) (n : Nat)
    (hf : ∀ i < n, (f i).length = L) : ((List.range n).flatMap f).length = L * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih (fun i hi => hf i (by omega))]
    simp [hf n (by omega)]; rw [Nat.mul_succ]

theorem fmL_get {α : Type} (L : Nat) (f : Nat → List α) (n : Nat)
    (hf : ∀ i < n, (f i).length = L) (j t : Nat) (hj : j < n) (ht : t < L) :
    ((List.range n).flatMap f)[L * j + t]? = (f j)[t]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases h : j < n
    · rw [List.getElem?_append_left]
      · exact ih (fun i hi => hf i (by omega)) h
      · rw [fmL_length L f n (fun i hi => hf i (by omega))]
        have : L * j + L ≤ L * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
        omega
    · have hj' : j = n := by omega
      subst hj'
      rw [List.getElem?_append_right]
      · rw [fmL_length L f j (fun i hi => hf i (by omega))]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        congr 1; omega
      · rw [fmL_length L f j (fun i hi => hf i (by omega))]; omega

theorem bytesOf_length (v : BitVec 128) : (bytesOf v).length = 16 := by simp [leBytes]

theorem planes_length (nr : Nat) (C : Nat → BitVec 128) : (planes nr C).length = 128 * (nr - 1) := by
  unfold planes
  rw [fmL_length 128 _ _ fun i _ => by rw [fmL_length 16 _ _ fun j _ => bytesOf_length _]]

theorem planes_get (nr : Nat) (C : Nat → BitVec 128) (i j t : Nat) (hi : i < nr - 1) (hj : j < 8)
    (ht : t < 16) : (planes nr C)[128 * i + 16 * j + t]? = (bytesOf (kplane (C (i + 1)) j))[t]? := by
  unfold planes
  rw [Nat.add_assoc, fmL_get 128 _ _ (fun i _ => by rw [fmL_length 16 _ _ fun j _ => bytesOf_length _])
    i _ hi (by omega)]
  exact fmL_get 16 _ _ (fun j _ => bytesOf_length _) j t hj ht

theorem kimgC_length (nr : Nat) (C : Nat → BitVec 128) :
    (kimgC nr C).length = 128 * (nr - 1) + 32 := by
  simp only [kimgC, List.length_append, bytesOf_length, planes_length]; omega

/-- A `read128` inside readable bytes, as the vector whose bytes they are. -/
theorem read_vec {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length) (w : BitVec 128)
    (hw : ∀ t, t < 16 → bs[off + t]? = (bytesOf w)[t]?) :
    m.read128 (a + BitVec.ofNat 64 off) = w := by
  refine AesGcmPort.eq_of_bytes fun t ht => ?_
  have ht' : t < 16 := by omega
  unfold AesGcmPort.byte
  rw [read128_of h off hn t ht']
  have := hw t ht'
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by rw [bytesOf_length]; omega)]
    at this
  rw [Option.some.inj this]
  simp [leBytes]

theorem rd_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off n : Nat) (hn : off + n ≤ bs.length) : E8.Rd m (a + BitVec.ofNat 64 off) n := by
  intro k len hk
  rw [add_add_ofNat]
  exact canRead_slice h _ _ (by omega)

theorem kimg_reads_pf (c : Run) {m : Memory} {k : Nat} (hm : c.Mem m k (bigStack c)) :
    E8.Rd m (c.T + 16#64) ((c.nr - 1) * 128 + 16) ∧
    (∀ i j, 1 ≤ i → i < c.nr → j < 8 →
      m.read128 (c.T + 16#64 + BitVec.ofNat 64 (128 * (i - 1) + 16 * j)) = kplane (c.C i) j) ∧
    m.read128 (c.T + 16#64 + BitVec.ofNat 64 (128 * (c.nr - 1))) =
      rep8 0x63#8 ^^^ rv32 (c.C c.nr) := by
  have hR : Readable m c.T (kimgC c.nr c.C) := by
    unfold Run.Mem bigStack at hm
    exact readable_of_rw (F := ((c.s0.sp - 80#64) ↦ₛ bsave c.s0) ∗ (c.O ↦ₛ c.y k) ∗ c.J ∗
      bytesIn c.roK c.K c.ks ∗ bytesIn c.roV c.IV c.ivb ∗ roData c.pl ∗ c.R)
      (Satisfies.of_eq hm (by ac_rfl))
  have hl := kimgC_length c.nr c.C
  have e16 : ∀ x : Nat, c.T + 16#64 + BitVec.ofNat 64 x = c.T + BitVec.ofNat 64 (16 + x) := by
    intro x; rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]
  refine ⟨?_, ?_, ?_⟩
  · have := rd_of hR 16 ((c.nr - 1) * 128 + 16) (by rw [hl]; omega)
    simpa using this
  · intro i j h1 h2 hj
    rw [e16]
    refine read_vec hR _ (by rw [hl]; omega) _ fun t ht => ?_
    have e : 16 + (128 * (i - 1) + 16 * j) + t = 16 + (128 * (i - 1) + 16 * j + t) := by omega
    rw [e, kimgC, List.append_assoc, List.getElem?_append_right (by rw [bytesOf_length]; omega),
      bytesOf_length, show 16 + (128 * (i - 1) + 16 * j + t) - 16 = 128 * (i - 1) + 16 * j + t by omega,
      List.getElem?_append_left (by rw [planes_length]; omega), planes_get _ _ _ _ _ (by omega) hj ht,
      show i - 1 + 1 = i by omega]
  · rw [e16]
    refine read_vec hR _ (by rw [hl]; omega) _ fun t ht => ?_
    have hl1 : (bytesOf (rv32 (rv32 (c.C 0))) ++ planes c.nr c.C).length = 16 + 128 * (c.nr - 1) := by
      simp only [List.length_append, bytesOf_length, planes_length]
    rw [kimgC, List.getElem?_append_right (by rw [hl1]; omega), hl1]
    congr 1; omega

/-! ## `_bsaes_consts` -/

theorem sepAll_cons' (p : SepProp) (l : List SepProp) (h : l ≠ []) :
    sepAll (p :: l) = p ∗ sepAll l := by
  cases l with
  | nil => exact absurd rfl h
  | cons y ys => rfl

theorem sepAll_snoc : ∀ (l : List SepProp) (x : SepProp), ∃ A, sepAll (l ++ [x]) = A ∗ x
  | [], x => ⟨emp, (emp_sepConj x).symm⟩
  | a :: t, x => by
    obtain ⟨A, hA⟩ := sepAll_snoc t x
    refine ⟨a ∗ A, ?_⟩
    rw [List.cons_append, sepAll_cons' a _ (by simp), hA, sepConj_assoc]

theorem roData_cst (pl : Placement) : ∃ A, roData pl = A ∗ (cst pl ↦ᵣ cbytes) := by
  have h : opensslDebianAesGcmAllLib.data = opensslDebianAesGcmAllData := by
    unfold opensslDebianAesGcmAllLib; rfl
  have hd : opensslDebianAesGcmAllData = opensslDebianAesGcmAllData.take 10 ++
      [opensslDebianAesGcmAllData[10]] := by decide +kernel
  have hro : opensslDebianAesGcmAllData[10].readOnly = true := by decide +kernel
  have hrel : opensslDebianAesGcmAllData[10].relocs = [] := by decide +kernel
  have hz : opensslDebianAesGcmAllData[10].zeroTail = 0 := by decide +kernel
  have hs : opensslDebianAesGcmAllData[10].sym = "_bsaes_consts [libcrypto_lib_bsaes_armv8]" := by
    decide +kernel
  unfold roData
  rw [h, hd]
  simp only [List.filter_append, List.filter_cons, hro, if_true, List.filter_nil, List.map_append,
    List.map_cons, List.map_nil]
  obtain ⟨A, hA⟩ := sepAll_snoc (((opensslDebianAesGcmAllData.take 10).filter (·.readOnly)).map
    fun d => pl.ρ d.sym ↦ᵣ opensslDebianAesGcmAllLib.patchedData pl d)
    (pl.ρ opensslDebianAesGcmAllData[10].sym ↦ᵣ
      opensslDebianAesGcmAllLib.patchedData pl opensslDebianAesGcmAllData[10])
  refine ⟨A, ?_⟩
  rw [hA]
  congr 2
  all_goals first
    | rfl
    | (rw [hs]; rfl)
    | (unfold PlacedLib.patchedData; rw [hrel, hz]; rfl)
    | (unfold PlacedLib.patchedData; rw [hrel, hz]; simp [cbytes])

theorem cb_SR : ∀ t, t < 16 → cbytes[64 + t]? = (bytesOf cSR)[t]? := by
  unfold cbytes; decide +kernel
theorem cb_SRM0 : ∀ t, t < 16 → cbytes[80 + t]? = (bytesOf cSRM0)[t]? := by
  unfold cbytes; decide +kernel
theorem cb_M0SR : ∀ t, t < 16 → cbytes[128 + t]? = (bytesOf cM0SR)[t]? := by
  unfold cbytes; decide +kernel
theorem cb_len : cbytes.length = 192 := by unfold cbytes; decide +kernel

theorem cst_readable {pl : Placement} {m : Memory} {F : SepProp} (h : m ⊨ roData pl ∗ F) :
    Readable m (cst pl) cbytes := by
  obtain ⟨A, hA⟩ := roData_cst pl
  rw [hA] at h
  exact readable_of_ro (F := A ∗ F) (Satisfies.of_eq h (by ac_rfl))

theorem consts_reads_pf (c : Run) {m : Memory} {k : Nat} {G : SepProp} (hm : c.Mem m k G) :
    E8.Rd m (cst c.pl + 64#64) 32 ∧ m.read128 (cst c.pl + 64#64) = cSR ∧
    m.read128 (cst c.pl + 64#64 + 16#64) = cSRM0 := by
  have hR : Readable m (cst c.pl) cbytes := by
    unfold Run.Mem at hm
    exact cst_readable (F := (c.O ↦ₛ c.y k) ∗ c.J ∗ G ∗ bytesIn c.roK c.K c.ks ∗
      bytesIn c.roV c.IV c.ivb ∗ c.R) (Satisfies.of_eq hm (by ac_rfl))
  have e64 : cst c.pl + 64#64 = cst c.pl + BitVec.ofNat 64 64 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [e64]; exact rd_of hR 64 32 (by rw [cb_len]; omega)
  · rw [e64]; exact read_vec hR 64 (by rw [cb_len]; omega) _ cb_SR
  · rw [e64, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]
    exact read_vec hR 80 (by rw [cb_len]; omega) _ cb_SRM0

/-- `M0SR` at `_bsaes_consts + 0x80` (what the 8-block loop loads into `v9`). -/
theorem m0sr_read (c : Run) {m : Memory} {k : Nat} {G : SepProp} (hm : c.Mem m k G) :
    m.canRead (cst c.pl + 128#64) 16 = true ∧ m.read128 (cst c.pl + 128#64) = cM0SR := by
  have hR : Readable m (cst c.pl) cbytes := by
    unfold Run.Mem at hm
    exact cst_readable (F := (c.O ↦ₛ c.y k) ∗ c.J ∗ G ∗ bytesIn c.roK c.K c.ks ∗
      bytesIn c.roV c.IV c.ivb ∗ c.R) (Satisfies.of_eq hm (by ac_rfl))
  have e : cst c.pl + 128#64 = cst c.pl + BitVec.ofNat 64 128 := rfl
  rw [e]
  exact ⟨canRead_slice hR 128 16 (by rw [cb_len]; omega),
    read_vec hR 128 (by rw [cb_len]; omega) _ cb_M0SR⟩

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainCode
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: the code (text offset 76192, 151 words) and fetches

Generated from the library's placed code (`opensslDebianAesGcmAllPlacedCode`). Word `k` is at
`Af pl (4 * k)`; word 133 (`0x12b4`) is the `bl AES_encrypt` with its `CALL26` relocation, the
only relocation of the function. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

theorem words_length : words.length = 151 := by unfold words; rfl

theorem sl : Slice F0 words := by
  unfold Slice words F0
  decide +kernel

theorem nrel1 : (opensslDebianAesGcmAllText.relocs.all
    fun r => decide (r.off < F0 ∨ F0 + 532 ≤ r.off)) = true := by decide +kernel

theorem nrel2 : (opensslDebianAesGcmAllText.relocs.all
    fun r => decide (r.off < F0 + 536 ∨ F0 + 604 ≤ r.off)) = true := by decide +kernel

theorem Af4 (pl : Placement) (k : Nat) : Af pl k + 4#64 = Af pl (k + 4) := by
  unfold Af; rw [pc4]; rfl

section
variable {pl : Placement} {ex : String → Option (State → State)}

/-- Fetch of word `k ≠ 133` of the function. -/
theorem ft (hE : EnvOk pl ex) {m : Memory} (hC : (P pl ex).CodeLoaded m) (k : Nat)
    (hk : k < 151) (hk' : k ≠ 133) (ins : Instr) (hd : words[k]?.bind decode = some ins) :
    (P pl ex).fetchMem m (Af pl (4 * k)) = some ins := by
  have hlen := words_length
  have hk2 : k < words.length := by omega
  have hw : words[k]? = some words[k] := List.getElem?_eq_getElem hk2
  rw [hw] at hd
  have hr : opensslDebianAesGcmAllText.relocAt? (F0 + 4 * k) = none := by
    by_cases h : k < 133
    · exact relocAt_none_of_range (len := 532) nrel1 (by omega) (by omega)
    · exact relocAt_none_of_range (F := F0 + 536) (len := 68) (by simpa using nrel2) (by omega)
        (by omega)
  exact fetch_slice (AesGcmAllFw.placeable hE) hC sl k _ hw
    ⟨rfl, by unfold F0; omega, by unfold F0; omega⟩ hr hd

end

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainE3
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: step lemmas for the 8-block entry, setup and loop head

`ADD Vd.4S`, `MOVI Vd.4S, #1`, `MOV sp, Xn`, `SUB Xd, Xn, Xm, LSL #k`, `LDR Wt, [Xn, #off]`,
`LDR/STR Qt, [sp, #off]`, and the lane arithmetic of the counters (`addTop`, `lane`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main.E

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_add4s (m' n d : BitVec 5) :
    execInstWithSvc svc (.simdThreeSame true false 2#2 m' 0x10#5 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (AesGcmAllFw.upd v d (add4s (v n) (v m'))) := by
  simp [execInstWithSvc, add4s]

/-- `LDR Qt, [sp, #off]`. -/
theorem ex_ldrq_sp (t : BitVec 5) (off : BitVec 64) (hal : (sp &&& 0b1111#64) = 0#64)
    (hc : m.canRead (sp + off) 16 = true) :
    execInstWithSvc svc (.ldrSimd .Q128 t (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (AesGcmAllFw.upd v t (m.read128 (sp + off))) := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.readSimdSized, hal, hc]

end exec

/-! ## Lanes -/

theorem add4s_eq (a b : BitVec 128) : add4s a b =
    (a.extractLsb' 96 32 + b.extractLsb' 96 32) ++ (a.extractLsb' 64 32 + b.extractLsb' 64 32) ++
      (a.extractLsb' 32 32 + b.extractLsb' 32 32) ++ (a.extractLsb' 0 32 + b.extractLsb' 0 32) := by
  have r : add4s a b = 0#128 |||
      ((((a >>> (0 * 32) &&& ((1#128 <<< 32) - 1#128)) + (b >>> (0 * 32) &&& ((1#128 <<< 32) - 1#128))) &&& ((1#128 <<< 32) - 1#128)) <<< (0 * 32)) |||
      ((((a >>> (1 * 32) &&& ((1#128 <<< 32) - 1#128)) + (b >>> (1 * 32) &&& ((1#128 <<< 32) - 1#128))) &&& ((1#128 <<< 32) - 1#128)) <<< (1 * 32)) |||
      ((((a >>> (2 * 32) &&& ((1#128 <<< 32) - 1#128)) + (b >>> (2 * 32) &&& ((1#128 <<< 32) - 1#128))) &&& ((1#128 <<< 32) - 1#128)) <<< (2 * 32)) |||
      ((((a >>> (3 * 32) &&& ((1#128 <<< 32) - 1#128)) + (b >>> (3 * 32) &&& ((1#128 <<< 32) - 1#128))) &&& ((1#128 <<< 32) - 1#128)) <<< (3 * 32)) := by
    simp [add4s, zipSimdLanes, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      List.range']
  have lane : ∀ (x : BitVec 128) (s : Nat),
      ((x >>> s) &&& 4294967295#128) = (x.extractLsb' s 32).setWidth 128 := by
    intro x s
    rw [show 4294967295#128 = BitVec.ofNat 128 (2 ^ 32 - 1) by decide]
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat,
      Nat.testBit_two_pow_sub_one, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
    by_cases h : i < 32 <;> simp [h, hi', -BitVec.getLsbD_eq_getElem]
  have add : ∀ x y : BitVec 32,
      (x.setWidth 128 + y.setWidth 128) &&& 4294967295#128 = (x + y).setWidth 128 := by
    intro x y
    rw [show 4294967295#128 = BitVec.ofNat 128 (2 ^ 32 - 1) by decide]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat,
      show (2 ^ 32 - 1) % 2 ^ 128 = 2 ^ 32 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    have := x.isLt; have := y.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth]
    omega
  rw [r]
  simp only [show (1#128 <<< 32) - 1#128 = 4294967295#128 by decide, Nat.zero_mul, Nat.one_mul,
    Nat.reduceMul, lane, add]
  generalize a.extractLsb' 0 32 + b.extractLsb' 0 32 = w0
  generalize a.extractLsb' 32 32 + b.extractLsb' 32 32 = w1
  generalize a.extractLsb' 64 32 + b.extractLsb' 64 32 = w2
  generalize a.extractLsb' 96 32 + b.extractLsb' 96 32 = w3
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append, BitVec.getLsbD_zero]
  by_cases h1 : i < 32
  · simp [h1, show i < 64 by omega, show i < 96 by omega, hi']
  by_cases h2 : i < 64
  · simp [h1, h2, hi', show i - 32 < 32 by omega, show i - 32 < 128 by omega, show ¬ 96 ≤ i by omega,
      show ¬ 64 ≤ i by omega, BitVec.getLsbD_of_ge w0 i (by omega)]
  by_cases h3 : i < 96
  · simp [h1, h2, h3, hi', show ¬ i - 32 < 32 by omega, show i - 32 - 32 < 32 by omega,
      show i - 32 - 32 = i - 64 by omega, show ¬ 96 ≤ i by omega, show ¬ 32 ≤ i - 64 by omega,
      show i - 32 < 128 by omega, show i - 64 < 128 by omega,
      BitVec.getLsbD_of_ge w1 (i-32) (by omega), BitVec.getLsbD_of_ge w0 i (by omega)]
  · simp [h1, h2, h3, hi', show ¬ i - 32 < 32 by omega, show ¬ i - 32 - 32 < 32 by omega,
      show i - 32 - 32 - 32 = i - 96 by omega, show i - 32 < 128 by omega, show i - 64 < 128 by omega,
      show i - 96 < 128 by omega, BitVec.getLsbD_of_ge w1 (i-32) (by omega),
      BitVec.getLsbD_of_ge w0 i (by omega), BitVec.getLsbD_of_ge w2 (i-64) (by omega)]

theorem lane_app (j : Nat) (hj : j < 2 ^ 32) : lane j = BitVec.ofNat 32 j ++ 0#96 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append]
  simp only [lane, BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.or_zero, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt (by omega), Nat.zero_mod, Nat.or_zero]

theorem app_hi (x : BitVec 32) : (x ++ 0#96).extractLsb' 96 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

theorem app_lo (x : BitVec 32) (s : Nat) (hs : s + 32 ≤ 96) : (x ++ 0#96).extractLsb' s 32 = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi, show s + i < 96 by omega]

theorem ext96 (v : BitVec 128) :
    v.extractLsb' 64 32 ++ v.extractLsb' 32 32 ++ v.extractLsb' 0 32 = v.extractLsb' 0 96 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 32
  · simp [h1, hi]
  by_cases h2 : i - 32 < 32
  · simp [h1, h2, hi, show i < 96 by omega, show 32 + (i - 32) = i by omega]
  · simp [h1, h2, hi, show i - 32 - 32 < 32 by omega, show 64 + (i - 32 - 32) = i by omega]

theorem add4s_lane (v : BitVec 128) (j : Nat) (hj : j < 2 ^ 32) : add4s v (lane j) = addTop v j := by
  rw [add4s_eq, lane_app j hj, app_hi, app_lo _ 64 (by omega), app_lo _ 32 (by omega),
    app_lo _ 0 (by omega)]
  simp only [BitVec.add_zero]
  unfold addTop
  generalize v.extractLsb' 96 32 + BitVec.ofNat 32 j = w
  rw [← ext96 v]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append]
  by_cases h1 : i < 32
  · simp [h1, show i < 96 by omega]
  by_cases h2 : i - 32 < 32
  · simp [h1, h2, show i < 96 by omega]
  by_cases h3 : i - 32 - 32 < 32
  · simp [h1, h2, h3, show i < 96 by omega]
  · simp [h1, h2, h3, show ¬ i < 96 by omega, show i - 32 - 32 - 32 = i - 96 by omega]

theorem addTop_addTop (v : BitVec 128) (a b : Nat) : addTop (addTop v a) b = addTop v (a + b) := by
  have h1 : (addTop v a).extractLsb' 96 32 = v.extractLsb' 96 32 + BitVec.ofNat 32 a := by
    unfold addTop
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi', show ¬ 96 + i < 96 by omega]
  have h2 : (addTop v a).extractLsb' 0 96 = v.extractLsb' 0 96 := by
    unfold addTop
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi']
  show (_ ++ _) = (_ ++ _)
  rw [h1, h2, BitVec.add_assoc, BitVec.ofNat_add]

end AesGcmDebianAll.Bs.Main.E
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainE4
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: the 8-block loop head (`0x1120`-`0x1154`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197

variable {cpu : V2.Cpu}

namespace E

theorem ctrv_add (c : Run) (a b : Nat) : addTop (c.ctrv a) b = c.ctrv (a + b) := by
  unfold Run.ctrv; rw [addTop_addTop]

theorem ctrv_lane (c : Run) (a b : Nat) (hb : b < 2 ^ 32) : add4s (c.ctrv a) (lane b) = c.ctrv (a + b) := by
  rw [add4s_lane _ _ hb, ctrv_add]

theorem nr_cases (c : Run) : c.nr = 10 ∨ c.nr = 12 ∨ c.nr = 14 := by
  have := c.hkey.1; unfold KeyLenOk at this; unfold Run.nr rounds; omega

theorem T_al (c : Run) : c.T &&& 0b1111#64 = 0#64 := by
  have := nr_cases c
  exact al16_sub c.s0.sp (frB c.nr) (by unfold frB; omega) (by unfold frB; omega) c.hal

theorem bigRegs_congr {c : Run} {k : Nat} {r r' : BitVec 5 → BitVec 64} (h : BigRegs c k r)
    (hr : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 30#5 → r' j = r j) :
    BigRegs c k r' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr _ (by decide) (by decide) (by decide) (by decide)]; exact h.x0
  · rw [hr _ (by decide) (by decide) (by decide) (by decide)]; exact h.x1
  · rw [hr _ (by decide) (by decide) (by decide) (by decide)]; exact h.x2
  · rw [hr _ (by decide) (by decide) (by decide) (by decide)]; exact h.x13
  · rw [hr _ (by decide) (by decide) (by decide) (by decide)]; exact h.x14
  · rw [hr _ (by decide) (by decide) (by decide) (by decide)]; exact h.x15
  · intro i h1 h2
    have n9 : i ≠ 9#5 := fun e => by subst e; simp at h1
    have n10 : i ≠ 10#5 := fun e => by subst e; simp at h1
    have n11 : i ≠ 11#5 := fun e => by subst e; simp at h1
    have n30 : i ≠ 30#5 := fun e => by subst e; simp at h2
    rw [hr i n9 n10 n11 n30]; exact h.high i h1 h2

/-- The first 16 bytes of the key area: the round-0 key, read at `T`. -/
theorem kimg0_read (c : Run) {m : Memory} {k : Nat} (hm : c.Mem m k (bigStack c)) :
    m.canRead (c.T + 0#64) 16 = true ∧ m.read128 (c.T + 0#64) = rv32 (rv32 (c.C 0)) := by
  have hR : Readable m c.T (kimgC c.nr c.C) := by
    unfold Run.Mem bigStack at hm
    exact readable_of_rw (F := ((c.s0.sp - 80#64) ↦ₛ bsave c.s0) ∗ (c.O ↦ₛ c.y k) ∗ c.J ∗
      bytesIn c.roK c.K c.ks ∗ bytesIn c.roV c.IV c.ivb ∗ roData c.pl ∗ c.R)
      (Satisfies.of_eq hm (by ac_rfl))
  have hl := kimgC_length c.nr c.C
  rw [show c.T + 0#64 = c.T + BitVec.ofNat 64 0 from rfl]
  refine ⟨canRead_slice hR 0 16 (by omega), read_vec hR 0 (by omega) _ fun t ht => ?_⟩
  unfold kimgC
  rw [List.append_assoc, List.getElem?_append_left (by rw [bytesOf_length]; omega)]
  simp

end E

/-- The 8-block loop head. -/
theorem big_head_pf (hcpu : CpuHas Bits cpu) (c : Run) (hE : EnvOk c.pl c.ex) {sb : State}
    (hrun : sb.status = .Running) {k : Nat} {r : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hC : (P c.pl c.ex).CodeLoaded m)
    (hI : BigInv c k r v m) {Q : State → Prop}
    (h : ∀ (r' : BitVec 5 → BitVec 64) (ps' : PState) (v' : BitVec 5 → BitVec 128),
      BigRegs c k r' → r' 9#5 = c.T + 16#64 → r' 10#5 = BitVec.ofNat 64 c.nr →
      r' 11#5 = cst c.pl + 64#64 → r' 30#5 = Af c.pl 184 →
      (∀ q, q < 8 → v' (BitVec.ofNat 5 q) = c.ctrv (k + q)) →
      v' 8#5 = rv32 (rv32 (c.C 0)) → v' 9#5 = cM0SR →
      v' 11#5 = lane 1 → v' 12#5 = lane 2 → v' 13#5 = lane 3 → v' 14#5 = lane 4 →
      v' 15#5 = c.ctrv (k + 8) →
      Reach cpu (P c.pl c.ex) (mkS sb (c.pl.base + BitVec.ofNat 64 E8off) r' c.T ps' m v') Q) :
    Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl 128) r c.T ps m v) Q := by
  have hal := E.T_al c
  obtain ⟨hr9, hv9⟩ := m0sr_read c hI.mem
  obtain ⟨hr8, hv8⟩ := E.kimg0_read c hI.mem
  have h13 := hI.regs.x13
  refine Reach.mk hrun (ft hE hC 32 (by decide) (by decide)
    (.simdThreeSame true false 2#2 11#5 16#5 15#5 1#5) (by decide +kernel)) ?_
  rw [E.ex_add4s, Af4]
  refine Reach.mk hrun (ft hE hC 33 (by decide) (by decide)
    (.addSubImm .W64 .ADD (.gpr 9#5) .sp 16#12 false) (by decide +kernel)) ?_
  rw [ex_add_gpr_sp 9#5 (by decide), Af4]
  refine Reach.mk hrun (ft hE hC 34 (by decide) (by decide)
    (.simdThreeSame true false 2#2 12#5 16#5 15#5 2#5) (by decide +kernel)) ?_
  rw [E.ex_add4s, Af4]
  refine Reach.mk hrun (ft hE hC 35 (by decide) (by decide)
    (.ldrSimd .Q128 9#5 (.Offset (.gpr 13#5) 0#64)) (by decide +kernel)) ?_
  rw [ex_ldrq_off 9#5 13#5 (by decide) 0#64 (by
    simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h13, BitVec.add_zero]; exact hr9), Af4]
  refine Reach.mk hrun (ft hE hC 36 (by decide) (by decide)
    (.ldrSimd .Q128 8#5 (.Offset .sp 0#64)) (by decide +kernel)) ?_
  rw [E.ex_ldrq_sp 8#5 0#64 hal hr8, Af4]
  refine Reach.mk hrun (ft hE hC 37 (by decide) (by decide)
    (.simdThreeSame true false 2#2 13#5 16#5 15#5 3#5) (by decide +kernel)) ?_
  rw [E.ex_add4s, Af4]
  refine Reach.mk hrun (ft hE hC 38 (by decide) (by decide)
    (.logicalShift .W64 .ORR (.gpr 10#5) .xzr (.gpr 15#5) .LSL 0) (by decide +kernel)) ?_
  rw [ex_mov 10#5 15#5 (by decide) (by decide), Af4]
  refine Reach.mk hrun (ft hE hC 39 (by decide) (by decide)
    (.addSubImm .W64 .SUB (.gpr 11#5) (.gpr 13#5) 64#12 false) (by decide +kernel)) ?_
  rw [ex_sub_imm 11#5 13#5 (by decide) (by decide), Af4]
  refine Reach.mk hrun (ft hE hC 40 (by decide) (by decide)
    (.simdThreeSame true false 2#2 14#5 16#5 2#5 6#5) (by decide +kernel)) ?_
  rw [E.ex_add4s, Af4]
  refine Reach.mk hrun (ft hE hC 41 (by decide) (by decide)
    (.simdThreeSame true false 2#2 14#5 16#5 15#5 4#5) (by decide +kernel)) ?_
  rw [E.ex_add4s, Af4]
  refine Reach.mk hrun (ft hE hC 42 (by decide) (by decide)
    (.simdThreeSame true false 2#2 14#5 16#5 3#5 7#5) (by decide +kernel)) ?_
  rw [E.ex_add4s, Af4]
  refine Reach.mk hrun (ft hE hC 43 (by decide) (by decide)
    (.simdThreeSame true false 2#2 14#5 16#5 4#5 15#5) (by decide +kernel)) ?_
  rw [E.ex_add4s, Af4]
  refine Reach.mk hrun (ft hE hC 44 (by decide) (by decide)
    (.simdThreeSame true false 2#2 14#5 16#5 1#5 5#5) (by decide +kernel)) ?_
  rw [E.ex_add4s, Af4]
  refine Reach.mk hrun (ft hE hC 45 (by decide) (by decide)
    (.bl 0xfffffffffffff54c#64) (by decide +kernel)) ?_
  rw [ex_bl, Af4]
  have epc : Af c.pl 180 + 0xfffffffffffff54c#64 = c.pl.base + BitVec.ofNat 64 E8off := by
    unfold Af; rw [BitVec.add_assoc]; rfl
  rw [epc]
  have v11 := hI.v11
  have v12 := hI.v12
  have v13 := hI.v13
  have v14 := hI.v14
  have v15 := hI.v15
  have v0 := hI.v0
  have r15 := hI.regs.x15
  refine h _ _ _ (E.bigRegs_congr hI.regs fun j a b d e => by simp [a, b, d, e]) (by simp)
    (by simp [r15]) (by simp [h13]; bv_omega) (by simp) ?_ (by simpa using hv8) (by simpa [h13] using hv9)
    (by simp [v11]) (by simp [v12]) (by simp [v13]) (by simp [v14]) ?_
  · intro q hq
    have l1 : (1 : Nat) < 2 ^ 32 := by norm_num
    have l2 : (2 : Nat) < 2 ^ 32 := by norm_num
    have l3 : (3 : Nat) < 2 ^ 32 := by norm_num
    have l4 : (4 : Nat) < 2 ^ 32 := by norm_num
    interval_cases q <;> simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, BitVec.ofNat_eq_ofNat,
      Nat.reduceMod] <;>
      simp only [v0, v11, v12, v13, v14, v15, E.ctrv_lane c _ _ l1, E.ctrv_lane c _ _ l2,
        E.ctrv_lane c _ _ l3, E.ctrv_lane c _ _ l4, Nat.add_zero, Nat.add_assoc]
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
    simp only [v15, v14, E.ctrv_lane c _ _ (by norm_num : (4 : Nat) < 2 ^ 32), Nat.add_assoc]

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainMath
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: the math stubs of the Blueprint -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open AesGcmDebianAll AesGcmDebian AesGcmDebian.Fips197 AesGcmDebian.Sp80038D

/-! ## `REV32` -/

theorem rv32_rv32_pf (v : BitVec 128) : rv32 (rv32 v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e : i = 8 * (i / 8) + i % 8 := by omega
  rw [e, getLsbD_rv32 _ _ _ (by omega) (by omega),
    getLsbD_rv32 _ _ _ (rvq_lt _ (by omega)) (by omega), rvq_rvq _ (by omega)]

/-! ## The model keeps `v11`-`v15` -/

theorem run_keep (env : Nat → BitVec 128) (V : VF) (op : VOp) (i : Nat) (h : op.dst ≠ i) :
    VOp.run env V op i = V i := by
  cases op <;> (simp only [VOp.run, upd]; exact if_neg (Ne.symm h))

theorem runOps_keep (env : Nat → BitVec 128) (i : Nat) :
    ∀ (ops : List VOp) (V : VF), (∀ op ∈ ops, op.dst ≠ i) → runOps env ops V i = V i
  | [], _, _ => rfl
  | op :: ops, V, h => by
    show runOps env ops (VOp.run env V op) i = V i
    rw [runOps_keep env i ops _ (fun o ho => h o (List.mem_cons_of_mem _ ho)),
      run_keep env V op i (h op List.mem_cons_self)]

theorem far_keep {ops : List VOp} (h : far ops = true) (i : Nat) (h1 : 11 ≤ i) (h2 : i ≤ 15) :
    ∀ op ∈ ops, op.dst ≠ i := by
  intro op hop e
  unfold far at h
  have := (List.all_eq_true.mp h) op hop
  simp only [decide_eq_true_eq] at this
  omega

theorem far_A : far segA = true := by decide +kernel
theorem far_S : far segS = true := by decide +kernel
theorem far_M : far segM = true := by decide +kernel
theorem far_K : far segK = true := by decide +kernel
theorem far_L : far segL = true := by decide +kernel

theorem e8run_keep_pf (nr : Nat) (V : VF) (K : Nat → Nat → BitVec 128) (sr srm0 kl : BitVec 128)
    (i : Nat) (h1 : 11 ≤ i) (h2 : i ≤ 15) : e8run nr V K sr srm0 kl i = V i := by
  have kS := far_keep far_S i h1 h2
  have kA := far_keep far_A i h1 h2
  have kM := far_keep far_M i h1 h2
  have kK := far_keep far_K i h1 h2
  have kL := far_keep far_L i h1 h2
  have hr : ∀ (W : VF) (j : Nat), rnd K sr srm0 nr W j i = W i := by
    intro W j
    simp only [rnd]
    rw [runOps_keep _ i _ _ kS, runOps_keep _ i _ _ kK]
    split
    · rw [upd, if_neg (by omega), runOps_keep _ i _ _ kM]
    · rw [runOps_keep _ i _ _ kM]
  have hf : ∀ (l : List Nat) (W : VF), l.foldl (rnd K sr srm0 nr) W i = W i := by
    intro l
    induction l with
    | nil => intro W; rfl
    | cons j l ih => intro W; rw [List.foldl_cons, ih, hr]
  simp only [e8run]
  rw [runOps_keep _ i _ _ kL, hf, runOps_keep _ i _ _ kS, runOps_keep _ i _ _ kA]

/-! ## The C key schedule -/

theorem fm_length {α : Type} (f : Nat → List α) (n : Nat) (hf : ∀ i < n, (f i).length = 4) :
    ((List.range n).flatMap f).length = 4 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih (fun i hi => hf i (by omega))]
    simp [hf n (by omega)]; omega

theorem fm_get {α : Type} (f : Nat → List α) (n : Nat) (hf : ∀ i < n, (f i).length = 4) (j jj : Nat)
    (hj : j < n) (hjj : jj < 4) :
    ((List.range n).flatMap f)[4 * j + jj]? = (f j)[jj]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases h : j < n
    · rw [List.getElem?_append_left]
      · exact ih (fun i hi => hf i (by omega)) h
      · rw [fm_length f n (fun i hi => hf i (by omega))]; omega
    · have hj' : j = n := by omega
      subst hj'
      rw [List.getElem?_append_right]
      · rw [fm_length f j (fun i hi => hf i (by omega))]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        congr 1; omega
      · rw [fm_length f j (fun i hi => hf i (by omega))]; omega

/-- Byte `4 j + jj` of `expandedKeyC key`. -/
theorem ekC_get (key : List (BitVec 8)) (j jj : Nat)
    (hj : 4 * j + 4 ≤ (expandedKey key).length) (hjj : jj < 4) :
    (expandedKeyC key)[4 * j + jj]? = (expandedKey key)[4 * j + 3 - jj]? := by
  unfold expandedKeyC
  have hf : ∀ i < (expandedKey key).length / 4,
      (((expandedKey key).drop (4 * i)).take 4).reverse.length = 4 := by
    intro i hi; simp; omega
  rw [fm_get (fun i => (((expandedKey key).drop (4 * i)).take 4).reverse) _ hf j jj (by omega) hjj]
  rw [List.getElem?_reverse]
  · simp only [List.length_take, List.length_drop]
    rw [show min 4 ((expandedKey key).length - 4 * j) = 4 by omega]
    have h3 : 4 - 1 - jj < 4 := by omega
    rw [List.getElem?_take_of_lt h3, List.getElem?_drop]
    congr 1; omega
  · simp; omega

theorem ksC_eq_pf {key ks : List (BitVec 8)} (h : KeySchedOkC key ks) (i : Nat)
    (hi : i ≤ rounds key.length) : ksC ks i = rv32 (vOfBytes (rk key i)) := by
  obtain ⟨hkl, hsl, htk, -⟩ := h
  have hr : rounds key.length ≤ 14 := by unfold KeyLenOk at hkl; unfold rounds; omega
  have hel : 16 * (rounds key.length + 1) ≤ (expandedKey key).length := by
    rw [AesGcmDebianAll.CaesKey.expandedKey_length key hkl]
    unfold KeyLenOk at hkl; unfold rounds; omega
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have e : b = 8 * (b / 8) + b % 8 := by omega
  rw [e]
  set q := b / 8 with hq
  set s := b % 8 with hs
  have hq16 : q < 16 := by omega
  have hs8 : s < 8 := by omega
  rw [getLsbD_rv32 _ _ _ hq16 hs8, ksC, getLsbD_vOfBytes _ _ _ hs8 (by omega),
    getLsbD_vOfBytes _ _ _ hs8 (by have := rvq_lt q hq16; omega)]
  congr 1
  have a : ((ks.drop (16 * i)).take 16).getD q 0 = (ks[16 * i + q]?).getD 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hq16, List.getElem?_drop]
  have b' : ks[16 * i + q]? = (expandedKeyC key)[16 * i + q]? := by
    rw [← htk, List.getElem?_take_of_lt (by omega)]
  have c := ekC_get key (4 * i + q / 4) (q % 4) (by omega) (by omega)
  rw [show 4 * (4 * i + q / 4) + q % 4 = 16 * i + q by omega] at c
  have d : (rk key i).getD (rvq q) 0 = ((expandedKey key)[16 * i + rvq q]?).getD 0 := by
    unfold rk
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (rvq_lt q hq16), List.getElem?_drop]
  rw [a, b', c, d]
  congr 2
  unfold rvq; omega

/-! ## Counters -/

theorem inc32_split (X : BitVec 128) :
    inc32 X = X.extractLsb' 32 96 ++ (X.extractLsb' 0 32 + 1#32) := by
  have low : ((X + 1#128).extractLsb' 0 32) = X.extractLsb' 0 32 + 1#32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [← low]
  unfold inc32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have m : ∀ j, j < 128 → (0xffffffff#128).getLsbD j = decide (j < 32) := by
    intro j hj
    rw [show (0xffffffff#128) = BitVec.ofNat 128 (2 ^ 32 - 1) from rfl, BitVec.getLsbD_ofNat,
      Nat.testBit_two_pow_sub_one]
    simp [hj]
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_append, m i hi]
  by_cases h : i < 32
  · simp [h, hi, BitVec.getLsbD_extractLsb', -BitVec.getLsbD_eq_getElem]
  · simp [h, hi, BitVec.getLsbD_extractLsb', show 32 + (i - 32) = i by omega,
      show i - 32 < 96 by omega, -BitVec.getLsbD_eq_getElem]

theorem incN_split (n : Nat) (X : BitVec 128) :
    incN n X = X.extractLsb' 32 96 ++ (X.extractLsb' 0 32 + BitVec.ofNat 32 n) := by
  induction n with
  | zero =>
    simp only [incN]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_append]
    by_cases h : i < 32
    · simp [h, BitVec.getLsbD_extractLsb', -BitVec.getLsbD_eq_getElem]
    · simp [h, BitVec.getLsbD_extractLsb', show 32 + (i - 32) = i by omega,
        show i - 32 < 96 by omega, -BitVec.getLsbD_eq_getElem]
  | succ n ih =>
    have hi : ∀ (a : BitVec 96) (b : BitVec 32), (a ++ b : BitVec 128).extractLsb' 32 96 = a ∧
        (a ++ b : BitVec 128).extractLsb' 0 32 = b := by
      intro a b
      constructor
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
        simp [hi, -BitVec.getLsbD_eq_getElem]
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
        simp [hi, -BitVec.getLsbD_eq_getElem]
    rw [incN_succ, ih, inc32_split, (hi _ _).1, (hi _ _).2, BitVec.add_assoc,
      ← BitVec.ofNat_add]

theorem bytesOfBlock_blockOfBytes (bs : List (BitVec 8)) (hl : bs.length = 16) :
    bytesOfBlock (blockOfBytes bs) = bs := by
  apply List.ext_getElem (by simp [bytesOfBlock, hl])
  intro i h1 h2
  have hi : i < 16 := by simpa [bytesOfBlock] using h1
  simp only [bytesOfBlock, List.getElem_map, List.getElem_range]
  have := AesGcmPort.blockOfBytes_byte bs hl (15 - i) (by omega)
  simp only [AesGcmPort.byte] at this
  rw [this]
  congr 1; omega

/-- The bits of `rev32` of a block's bytes. -/
theorem f_bit (X : BitVec 128) (q s : Nat) (hq : q < 16) (hs : s < 8) :
    (rv32 (vOfBytes (bytesOfBlock X))).getLsbD (8 * q + s) = X.getLsbD (8 * (15 - rvq q) + s) := by
  have hr := rvq_lt q hq
  rw [getLsbD_rv32 _ _ _ hq hs, getLsbD_vOfBytes _ _ _ hs (by omega)]
  rw [List.getD_eq_getElem?_getD]
  simp [bytesOfBlock, hr, hs]

theorem ctrv_eq_pf (c : Run) (j : Nat) :
    c.ctrv j = rv32 (vOfBytes (bytesOfBlock (incN j c.icb))) := by
  unfold Run.ctrv
  rw [← bytesOfBlock_blockOfBytes c.ivb c.hivl]
  show addTop (rv32 (vOfBytes (bytesOfBlock c.icb))) j = _
  generalize c.icb = X
  unfold addTop
  rw [incN_split]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have e : b = 8 * (b / 8) + b % 8 := by omega
  rw [BitVec.getLsbD_append]
  by_cases h96 : b < 96
  · rw [if_pos h96, BitVec.getLsbD_extractLsb']
    simp only [h96, decide_true, Bool.true_and, Nat.zero_add]
    have hn : ¬ 8 * (15 - rvq (b / 8)) + b % 8 < 32 := by
      have : b / 8 < 12 := by omega
      unfold rvq; omega
    have h1 : 8 * (15 - rvq (b / 8)) + b % 8 - 32 < 96 := by
      have := rvq_lt (b / 8) (by omega); omega
    rw [e, f_bit _ _ _ (by omega) (by omega), f_bit _ _ _ (by omega) (by omega),
      BitVec.getLsbD_append, if_neg hn, BitVec.getLsbD_extractLsb']
    simp only [h1, decide_true, Bool.true_and]
    congr 1; omega
  · rw [if_neg h96]
    have htop : ∀ Y : BitVec 128, (rv32 (vOfBytes (bytesOfBlock Y))).extractLsb' 96 32 =
        Y.extractLsb' 0 32 := by
      intro Y
      apply BitVec.eq_of_getLsbD_eq
      intro t ht
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
      have e2 : 96 + t = 8 * (12 + t / 8) + t % 8 := by omega
      rw [e2, f_bit _ _ _ (by omega) (by omega)]
      simp only [ht, decide_true, Bool.true_and]
      congr 1; unfold rvq; omega
    have hlow : (X.extractLsb' 32 96 ++ (X.extractLsb' 0 32 + BitVec.ofNat 32 j) : BitVec 128).extractLsb' 0 32
        = X.extractLsb' 0 32 + BitVec.ofNat 32 j := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp [hi, -BitVec.getLsbD_eq_getElem]
    have := congrArg (fun z : BitVec 32 => z.getLsbD (b - 96))
      ((htop (X.extractLsb' 32 96 ++ (X.extractLsb' 0 32 + BitVec.ofNat 32 j))).trans hlow)
    simp only [BitVec.getLsbD_extractLsb', show b - 96 < 32 by omega, decide_true,
      Bool.true_and, show 96 + (b - 96) = b by omega] at this
    rw [htop X, this]

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainS0
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: step lemmas for the epilogues, the small path and the
8-block store (instruction shapes the shared files lack) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

/-- `STP Qa, Qb, [sp], #off`. -/
theorem ex_stpq_post_sp (a b : BitVec 5) (off : BitVec 64) (hal : (sp &&& 0b1111#64) = 0#64)
    (h1 : m.canWrite sp 16 = true) (h2 : m.canWrite (sp + 16#64) 16 = true) :
    execInstWithSvc svc (.stpSimd .Q128 a b (.PostIndex .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r (sp + off) ps ((m.write128 sp (v a)).write128 (sp + 16#64) (v b)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.writeSimdSized, hal, h1, h2]

/-- `CMP sp, Xn` (`SUBS xzr, sp, Xn, UXTX`). -/
theorem ex_cmp_sp (n : BitVec 5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.addSubExt .W64 .SUBS .xzr .sp (.gpr n) .UXTX 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 sp (~~~(r n)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, hn, extendVal]

/-- `LDR Qt, [Xn]`. -/
theorem ex_ldrq_0 (t n : BitVec 5) (hn : n ≠ 31#5) (hc : m.canRead (r n) 16 = true) :
    execInstWithSvc svc (.ldrSimd .Q128 t (.Offset (.gpr n) 0#64)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (AesGcmAllFw.upd v t (m.read128 (r n))) := by
  have := ex_ldrq_off (svc := svc) (s0 := s0) (pc := pc) (r := r) (sp := sp) (ps := ps) (m := m)
    (v := v) t n hn 0#64 (by rw [BitVec.add_zero]; exact hc)
  rw [this, BitVec.add_zero]

end exec

end AesGcmDebianAll.Bs.Main

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197

/-! ## Memory helpers -/

/-- A 64-bit load inside owned bytes. -/
theorem rd64 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (off : Nat) (hl : off + 8 ≤ bs.length) (w : BitVec 64)
    (h : (bs.drop off).take 8 = unpack64 w) :
    m.read64 (a + BitVec.ofNat 64 off) = w ∧ m.canRead (a + BitVec.ofNat 64 off) 8 = true := by
  have e1 : (a ↦ₛ bs) = (a ↦ₛ bs.take off) ∗
      (((a + BitVec.ofNat 64 off) ↦ₛ (bs.drop off).take 8) ∗
        ((a + BitVec.ofNat 64 (off + 8)) ↦ₛ bs.drop (off + 8))) := by
    rw [pointsToBytes_split a bs off (by omega),
      pointsToBytes_split _ (bs.drop off) 8 (by simp; omega), List.drop_drop, add_add_ofNat]
  rw [e1, h, ← pointsTo64_eq_bytes] at hs
  have hs' : m ⊨ ((a + BitVec.ofNat 64 off) ↦₆₄ w) ∗
      ((a ↦ₛ bs.take off) ∗ ((a + BitVec.ofNat 64 (off + 8)) ↦ₛ bs.drop (off + 8)) ∗ F) :=
    Satisfies.of_eq hs (by ac_rfl)
  exact ⟨(sat64_read hs').1, (sat64_read hs').2.1⟩

/-- Owned bytes as a region. -/
theorem to_region {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) : m ⊨ memRegion a bs.length ∗ F :=
  sat_sep_mono hs (bytes_entails_memRegion a bs)

/-- A region and the owned bytes right after it, as one region. -/
theorem region_snoc {m : Memory} {a : BitVec 64} {n : Nat} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ memRegion a n ∗ ((a + BitVec.ofNat 64 n) ↦ₛ bs) ∗ F)
    (hn : n + bs.length < 2 ^ 64) : m ⊨ memRegion a (n + bs.length) ∗ F := by
  have h1 : m ⊨ (memRegion a n ∗ memRegion (a + BitVec.ofNat 64 n) bs.length) ∗ F := by
    rw [sepConj_assoc]
    have := sat_sep_mono (Satisfies.of_eq hs (Q := ((a + BitVec.ofNat 64 n) ↦ₛ bs) ∗
      (memRegion a n ∗ F)) (by ac_rfl)) (bytes_entails_memRegion _ bs)
    exact Satisfies.of_eq this (by ac_rfl)
  exact sat_sep_mono h1 (memRegion_merge a _ n bs.length rfl (by omega) (by omega))

/-- The `ret` of an epilogue: the caller's goal from `Fin`. -/
theorem fin_ret {cpu : V2.Cpu} (c : Run) {Q : State → Prop} (hQ : Fin c Q) {sb : State}
    (hrun : sb.status = .Running) {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (hf : (P c.pl c.ex).fetchMem m pc = some (.ret (.gpr 30#5)))
    (h30 : r 30#5 = c.s0.regs.regs 30#5) (hsp : sp = c.s0.sp)
    (hm : c.Mem m c.n (memRegion c.T (frB c.nr))) (hk : c.Kept r v) :
    Reach cpu (P c.pl c.ex) (mkS sb pc r sp ps m v) Q := by
  refine Reach.mk hrun hf ?_
  rw [ex_ret, h30, hsp]
  exact Reach.done (hQ sb r ps m v hrun hm hk)

theorem nr_cases' (c : Run) : c.nr = 10 ∨ c.nr = 12 ∨ c.nr = 14 := by
  have := c.hkey.1; unfold KeyLenOk at this; unfold Run.nr rounds; omega

theorem frB_ge (c : Run) : 1264 ≤ frB c.nr ∧ frB c.nr ≤ 1776 := by
  rcases nr_cases' c with h | h | h <;> simp [frB, h]

/-- An address inside the contract frame, from its bottom `T`. -/
theorem T_add (c : Run) (j : Nat) (hj : j ≤ frB c.nr) :
    c.T + BitVec.ofNat 64 (frB c.nr - j) = c.s0.sp - BitVec.ofNat 64 j := by
  have hf := frB_ge c
  unfold Run.T
  apply BitVec.eq_of_toNat_eq
  have hs := c.s0.sp.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show frB c.nr - j < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show frB c.nr < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]
  omega

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainS2
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: the 8-block path's epilogue (`0x124c`-`0x1274`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197

variable {cpu : V2.Cpu}

theorem bsave_slice (s0 : State) (i : Nat) (hi : i < 10) :
    ((bsave s0).drop (8 * i)).take 8 = unpack64 ([s0.regs.regs 29#5, s0.regs.regs 30#5,
      (s0.vregs.regs 8#5).truncate 64, (s0.vregs.regs 9#5).truncate 64,
      (s0.vregs.regs 10#5).truncate 64, (s0.vregs.regs 11#5).truncate 64,
      (s0.vregs.regs 12#5).truncate 64, (s0.vregs.regs 13#5).truncate 64,
      (s0.vregs.regs 14#5).truncate 64, (s0.vregs.regs 15#5).truncate 64].getD i 0) := by
  interval_cases i <;> simp [bsave, unpack64, List.range_succ]

theorem bsave_length (s0 : State) : (bsave s0).length = 80 := by
  simp [bsave, unpack64, List.range_succ]

theorem al_T (c : Run) (j : Nat) (hj : 32 * j ≤ frB c.nr) :
    (c.T + BitVec.ofNat 64 (32 * j)) &&& 0b1111#64 = 0#64 := by
  have hf := frB_ge c
  have e := T_add c (frB c.nr - 32 * j) (by omega)
  rw [show frB c.nr - (frB c.nr - 32 * j) = 32 * j by omega] at e
  rw [e]
  refine al16_sub c.s0.sp _ ?_ (by omega) c.hal
  rcases nr_cases' c with h | h | h <;> simp only [frB, h] at hf ⊢ <;> omega

theorem back8 (pl : Placement) : Af pl 444 + 0xfffffffffffffff8#64 = Af pl 436 := by
  unfold Af; bv_omega

/-- The wipe loop `stp q0, q1, [sp], #0x20; cmp sp, x14; b.ne`. -/
theorem wipe_loop (hcpu : CpuHas Bits cpu) (c : Run) (hE : EnvOk c.pl c.ex) {Q : State → Prop}
    {sb : State} (hrun : sb.status = .Running) (Fr : SepProp) (v : BitVec 5 → BitVec 128) :
    ∀ (d j : Nat) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (bs : List (BitVec 8)),
      (frB c.nr - 80) / 32 - j = d → j < (frB c.nr - 80) / 32 →
      (m ⊨ (c.T ↦ₛ bs) ∗ Fr) → bs.length = frB c.nr - 80 → r 14#5 = c.s0.sp - 80#64 →
      (P c.pl c.ex).CodeLoaded m →
      (∀ (ps' : PState) (m' : Memory) (bs' : List (BitVec 8)), bs'.length = frB c.nr - 80 →
        (m' ⊨ (c.T ↦ₛ bs') ∗ Fr) → (P c.pl c.ex).CodeLoaded m' →
        Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl 448) r (c.s0.sp - 80#64) ps' m' v) Q) →
      Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl 436) r (c.T + BitVec.ofNat 64 (32 * j)) ps m v) Q := by
  have hf := frB_ge c
  have hL : frB c.nr - 80 = 32 * ((frB c.nr - 80) / 32) := by
    rcases nr_cases' c with h | h | h <;> simp only [frB, h] <;> omega
  intro d
  induction d with
  | zero => intro j r ps m bs hd hj; omega
  | succ d ih =>
    intro j r ps m bs hd hj hm hl h14 hC hk
    have hal := al_T c j (by omega)
    have w1 := sat_write128 hm (32 * j) (by omega) (v 0#5)
    have w0 := sat_write128 hm (32 * j + 16) (by omega) (v 1#5)
    have w2 := sat_write128 w1.2 (32 * j + 16) (by simp only [splice, List.length_append, List.length_take, List.length_drop, leBytes_length]; omega)
      (v 1#5)
    have a16 : c.T + BitVec.ofNat 64 (32 * j) + 16#64 = c.T + BitVec.ofNat 64 (32 * j + 16) := by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]
    have a32 : c.T + BitVec.ofNat 64 (32 * j) + 0x20#64 = c.T + BitVec.ofNat 64 (32 * (j + 1)) := by
      rw [show (0x20#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, add_add_ofNat]; congr 2
    refine Reach.mkC hrun hC (ft hE hC 109 (by decide) (by decide)
      (.stpSimd .Q128 0#5 1#5 (.PostIndex .sp 0x20#64)) (by decide +kernel)) fun hC1 => ?_
    rw [ex_stpq_post_sp 0#5 1#5 _ hal w1.1 (by rw [a16]; exact w0.1), Af4, a16, a32] at hC1 ⊢
    simp only [mkS_mem] at hC1
    refine Reach.mk hrun (ft hE hC1 110 (by decide) (by decide)
      (.addSubExt .W64 .SUBS .xzr .sp (.gpr 14#5) .UXTX 0) (by decide +kernel)) ?_
    rw [ex_cmp_sp 14#5 (by decide), Af4]
    refine Reach.mk hrun (ft hE hC1 111 (by decide) (by decide)
      (.bCond .NE 0xfffffffffffffff8#64) (by decide +kernel)) ?_
    rw [ex_bcond, ne_cmp, h14]
    have hl2 : (splice (splice bs (32 * j) (leBytes 16 (v 0#5))) (32 * j + 16)
        (leBytes 16 (v 1#5))).length = frB c.nr - 80 := by
      simp only [splice, List.length_append, List.length_take, List.length_drop, leBytes_length]
      omega
    have e80 := T_add c 80 (by omega)
    by_cases hlast : j + 1 = (frB c.nr - 80) / 32
    · have heq : c.T + BitVec.ofNat 64 (32 * (j + 1)) = c.s0.sp - 80#64 := by
        rw [hlast, ← hL]; exact e80
      rw [decide_eq_false (by rw [heq]; exact fun h => h rfl), if_neg (by decide), heq, Af4]
      exact hk _ _ _ hl2 w2.2 hC1
    · have hne : c.T + BitVec.ofNat 64 (32 * (j + 1)) ≠ c.s0.sp - 80#64 := by
        rw [← e80]
        intro h
        have h2 := congrArg BitVec.toNat h
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h2
        have := c.T.isLt
        omega
      rw [decide_eq_true hne, if_pos rfl, back8]
      exact ih (j + 1) _ _ _ _ (by omega) (by omega) w2.2 hl2 h14 hC1 hk

theorem trunc_zext (x : BitVec 64) : (x.zeroExtend 128).truncate 64 = x := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem big_exit_pf (hcpu : CpuHas Bits cpu) (c : Run) (hE : EnvOk c.pl c.ex) {sb : State}
    (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (hC : (P c.pl c.ex).CodeLoaded m) (hX : BigExit c r m)
    {Q : State → Prop} (hQ : Fin c Q) :
    Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl 428) r c.T ps m v) Q := by
  have hf := frB_ge c
  have hL : frB c.nr - 80 = 32 * ((frB c.nr - 80) / 32) := by
    rcases nr_cases' c with h | h | h <;> simp only [frB, h] <;> omega
  have hkl : (kimgC c.nr c.C).length = frB c.nr - 80 := by
    rw [kimgC_length]; rcases nr_cases' c with h | h | h <;> simp only [frB, h]
  set Fr : SepProp := ((c.s0.sp - 80#64) ↦ₛ bsave c.s0) ∗ (c.O ↦ₛ c.y c.n) ∗ c.J ∗
    bytesIn c.roK c.K c.ks ∗ bytesIn c.roV c.IV c.ivb ∗ roData c.pl ∗ c.R with hFr
  have hm : m ⊨ (c.T ↦ₛ kimgC c.nr c.C) ∗ Fr := by
    have := hX.mem; unfold Run.Mem bigStack at this
    rw [hFr]; exact Satisfies.of_eq this (by ac_rfl)
  refine Reach.mk hrun (ft hE hC 107 (by decide) (by decide)
    (.simdImmShift true false 0#4 0#3 0x1c#5 0#5 0#5) (by decide +kernel)) ?_
  rw [E8.ex_movi, Af4]
  refine Reach.mk hrun (ft hE hC 108 (by decide) (by decide)
    (.simdImmShift true false 0#4 0#3 0x1c#5 0#5 1#5) (by decide +kernel)) ?_
  rw [E8.ex_movi, Af4]
  rw [show c.T = c.T + BitVec.ofNat 64 (32 * 0) from (BitVec.add_zero _).symm]
  refine wipe_loop hcpu c hE hrun Fr _ _ 0 r ps m _ rfl (by omega) hm hkl hX.x14 hC ?_
  intro ps1 m1 bs1 hl1 hm1 hC1
  set B : BitVec 64 := c.s0.sp - 80#64 with hB
  have hal : B &&& 0b1111#64 = 0#64 := al16_sub c.s0.sp 80 rfl (by decide) c.hal
  have hb : m1 ⊨ (B ↦ₛ bsave c.s0) ∗ (c.T ↦ₛ bs1) ∗ (c.O ↦ₛ c.y c.n) ∗ c.J ∗
      bytesIn c.roK c.K c.ks ∗ bytesIn c.roV c.IV c.ivb ∗ roData c.pl ∗ c.R := by
    rw [hFr] at hm1; exact Satisfies.of_eq hm1 (by ac_rfl)
  have hl := bsave_length c.s0
  have q := fun i (hi : i < 10) => rd64 hb (8 * i) (by omega) _ (bsave_slice c.s0 i hi)
  obtain ⟨q29, c29⟩ := q 0 (by omega)
  obtain ⟨q30, c30⟩ := q 1 (by omega)
  obtain ⟨q8, c8⟩ := q 2 (by omega)
  obtain ⟨q9, c9⟩ := q 3 (by omega)
  obtain ⟨q10, c10⟩ := q 4 (by omega)
  obtain ⟨q11, c11⟩ := q 5 (by omega)
  obtain ⟨q12, c12⟩ := q 6 (by omega)
  obtain ⟨q13, c13⟩ := q 7 (by omega)
  obtain ⟨q14, c14⟩ := q 8 (by omega)
  obtain ⟨q15, c15⟩ := q 9 (by omega)
  simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.mul_zero, Nat.reduceMul] at q29 c29 q30 c30 q8 c8 q9 c9 q10 c10 q11 c11 q12 c12 q13 c13 q14 c14 q15 c15
  rw [BitVec.add_zero] at q29 c29
  have a8 : B + 8#64 = B + BitVec.ofNat 64 8 := rfl
  have a16 : B + 0x10#64 = B + BitVec.ofNat 64 16 := rfl
  have a24 : B + 0x10#64 + 8#64 = B + BitVec.ofNat 64 24 := by rw [a16, add_add_ofNat]
  have a32 : B + 0x20#64 = B + BitVec.ofNat 64 32 := rfl
  have a40 : B + 0x20#64 + 8#64 = B + BitVec.ofNat 64 40 := by rw [a32, add_add_ofNat]
  have a48 : B + 0x30#64 = B + BitVec.ofNat 64 48 := rfl
  have a56 : B + 0x30#64 + 8#64 = B + BitVec.ofNat 64 56 := by rw [a48, add_add_ofNat]
  have a64 : B + 0x40#64 = B + BitVec.ofNat 64 64 := rfl
  have a72 : B + 0x40#64 + 8#64 = B + BitVec.ofNat 64 72 := by rw [a64, add_add_ofNat]
  refine Reach.mk hrun (ft hE hC1 112 (by decide) (by decide)
    (.ldpSimd .D64 8#5 9#5 (.Offset .sp 0x10#64)) (by decide +kernel)) ?_
  rw [ex_ldpd_sp 8#5 9#5 _ hal (by rw [a16]; exact c8) (by rw [a24]; exact c9), Af4, a16, a24, q8, q9]
  refine Reach.mk hrun (ft hE hC1 113 (by decide) (by decide)
    (.ldpSimd .D64 10#5 11#5 (.Offset .sp 0x20#64)) (by decide +kernel)) ?_
  rw [ex_ldpd_sp 10#5 11#5 _ hal (by rw [a32]; exact c10) (by rw [a40]; exact c11), Af4, a32, a40,
    q10, q11]
  refine Reach.mk hrun (ft hE hC1 114 (by decide) (by decide)
    (.ldpSimd .D64 12#5 13#5 (.Offset .sp 0x30#64)) (by decide +kernel)) ?_
  rw [ex_ldpd_sp 12#5 13#5 _ hal (by rw [a48]; exact c12) (by rw [a56]; exact c13), Af4, a48, a56,
    q12, q13]
  refine Reach.mk hrun (ft hE hC1 115 (by decide) (by decide)
    (.ldpSimd .D64 14#5 15#5 (.Offset .sp 0x40#64)) (by decide +kernel)) ?_
  rw [ex_ldpd_sp 14#5 15#5 _ hal (by rw [a64]; exact c14) (by rw [a72]; exact c15), Af4, a64, a72,
    q14, q15]
  refine Reach.mk hrun (ft hE hC1 116 (by decide) (by decide)
    (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x50#64)) (by decide +kernel)) ?_
  rw [ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) _ hal c29 (by rw [a8]; exact c30), Af4,
    a8, q29, q30]
  refine fin_ret c hQ hrun (ft hE hC1 117 (by decide) (by decide) (.ret (.gpr 30#5))
    (by decide +kernel)) (by simp) (by rw [hB]; bv_omega) ?_ ?_
  · have t80 := T_add c 80 (by omega)
    have g1 := to_region (Satisfies.of_eq hb (Q := (c.T ↦ₛ bs1) ∗ ((c.T + BitVec.ofNat 64 (frB c.nr - 80)) ↦ₛ bsave c.s0) ∗
      (c.O ↦ₛ c.y c.n) ∗ c.J ∗ bytesIn c.roK c.K c.ks ∗ bytesIn c.roV c.IV c.ivb ∗ roData c.pl ∗ c.R)
      (by rw [t80, ← hB]; ac_rfl))
    rw [hl1] at g1
    have g2 := region_snoc g1 (by rw [hl]; omega)
    rw [hl, show frB c.nr - 80 + 80 = frB c.nr by omega] at g2
    unfold Run.Mem
    exact Satisfies.of_eq g2 (by ac_rfl)
  · refine ⟨fun i h1 h2 => ?_, fun i h1 h2 => ?_⟩
    · have hk : i = BitVec.ofNat 5 i.toNat := by simp
      generalize hj : i.toNat = j at hk h1 h2
      subst hk
      interval_cases j <;> simp <;> exact hX.high _ (by decide) (by decide)
    · have hk : i = BitVec.ofNat 5 i.toNat := by simp
      generalize hj : i.toNat = j at hk h1 h2
      subst hk
      interval_cases j <;> simp [trunc_zext]

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainS4
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: the small path's entry (`0x10a0`-`0x10a8`, `0x1278`-`0x12a4`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197 AesGcmDebian.Sp80038D

variable {cpu : V2.Cpu}

/-! ## Helpers -/

theorem cc_cmp' (x y : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat < y.toNat) := by
  simp only [ConditionHolds, c_eq]
  by_cases h : y.toNat ≤ x.toNat
  · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl

theorem leBytes_read128 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (hl : bs.length = 16) : leBytes 16 (m.read128 a) = bs := by
  apply List.ext_getElem (by simp [leBytes, hl])
  intro j h1 h2
  have hj : j < 16 := by simpa [leBytes] using h1
  have := read128_of h 0 (by omega) j hj
  rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at this
  simp only [leBytes, List.getElem_map, List.getElem_range]
  rw [this]; simp

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainS5
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: input blocks, output blocks (after the `aes_v8` ctr32 proof's
`Base`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197 AesGcmDebian.Sp80038D

theorem encrypt_len (c : Run) (p : List (BitVec 8)) : (encrypt c.key p).length = 16 := by
  have h := c.hkey.1
  have hk : (expandedKey c.key).length = 16 * (rounds c.key.length + 1) := by
    rw [AesGcmDebianAll.CaesKey.expandedKey_length c.key h]; unfold rounds; unfold KeyLenOk at h; omega
  unfold Fips197.encrypt cipher xorBytes
  simp only [List.length_zipWith, List.length_take, List.length_drop, hk]
  have : (shiftRows (subBytes (List.foldl
      (fun s j => List.zipWith (· ^^^ ·) (mixColumns (shiftRows (subBytes s)))
        (List.take 16 (List.drop (16 * (j + 1)) (expandedKey c.key))))
      (List.zipWith (· ^^^ ·) p (List.take 16 (List.drop (16 * 0) (expandedKey c.key))))
      (List.range (rounds c.key.length - 1))))).length = 16 := by simp [shiftRows]
  rw [this]; omega

namespace Run

variable (c : Run)

theorem outBlk_len (i : Nat) (hi : i < c.n) : (outBlk c.key c.icb c.x i).length = 16 := by
  have hx := c.hxl
  have e := encrypt_len c (bytesOfBlock (incN i c.icb))
  simp only [outBlk, xorBytes, List.length_zipWith, List.length_take, List.length_drop, e]
  omega

theorem out_len (k : Nat) (hk : k ≤ c.n) : (out c.key c.icb c.x k).length = 16 * k :=
  out_length _ _ _ _ fun i hi => c.outBlk_len i (by omega)

theorem y_len (k : Nat) (hk : k ≤ c.n) : (c.y k).length = c.x.length := by
  have := c.hbl; have := c.hxl
  rw [y, List.length_append, c.out_len k hk, List.length_drop]; omega

theorem y_drop (k off : Nat) (hk : k ≤ c.n) (ho : 16 * k ≤ off) :
    (c.y k).drop off = c.buf.drop off := by
  rw [y, List.drop_append, List.drop_of_length_le (by rw [c.out_len k hk]; exact ho),
    c.out_len k hk, List.nil_append, List.drop_drop]
  congr 1; omega

end Run

theorem leBytes_xor (a b : BitVec 128) :
    leBytes 16 (a ^^^ b) = xorBytes (leBytes 16 a) (leBytes 16 b) := by
  apply List.ext_getElem (by simp [leBytes, xorBytes])
  intro j h1 h2
  have e : ∀ (s : Nat), (a ^^^ b).extractLsb' s 8 = a.extractLsb' s 8 ^^^ b.extractLsb' s 8 := by
    intro s; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  simp [leBytes, xorBytes, e]

/-- Input block `i` is readable while at most `i` blocks have been written. -/
theorem input (c : Run) {m : Memory} {k : Nat} {G : SepProp} (h : c.Mem m k G) (i : Nat)
    (hk : k ≤ i) (hi : i < c.n) :
    m.canRead (c.I + BitVec.ofNat 64 (16 * i)) 16 = true ∧
    leBytes 16 (m.read128 (c.I + BitVec.ofNat 64 (16 * i))) = (c.x.drop (16 * i)).take 16 := by
  have hx := c.hxl
  have h' : m ⊨ (c.O ↦ₛ c.y k) ∗ c.J ∗ (G ∗ bytesIn c.roK c.K c.ks ∗ bytesIn c.roV c.IV c.ivb ∗
      roData c.pl ∗ c.R) := Satisfies.of_eq h (by ac_rfl)
  have hr := c.hIn m _ _ h' (16 * i) (c.y_drop k _ (by omega) (by omega))
  have hr2 := readable_take_drop hr 0 16
  rw [BitVec.add_zero, List.drop_zero] at hr2
  have hl : ((c.x.drop (16 * i)).take 16).length = 16 := by simp; omega
  refine ⟨?_, leBytes_read128 hr2 hl⟩
  have := canRead_slice hr2 0 16 (by omega)
  rwa [BitVec.add_zero] at this

/-- Output block `k` stored. -/
theorem store (c : Run) {m : Memory} {k : Nat} {G : SepProp} (h : c.Mem m k G) (hk : k < c.n)
    (w : BitVec 128) (hw : leBytes 16 w = outBlk c.key c.icb c.x k) :
    m.canWrite (c.O + BitVec.ofNat 64 (16 * k)) 16 = true ∧
      c.Mem (m.write128 (c.O + BitVec.ofNat 64 (16 * k)) w) (k + 1) G := by
  have hx := c.hxl
  have hb := c.hbl
  have hl := c.y_len k (by omega)
  have s := sat_write128 h (16 * k) (by omega) w
  refine ⟨s.1, ?_⟩
  have e : splice (c.y k) (16 * k) (leBytes 16 w) = c.y (k + 1) := by
    have l1 : (out c.key c.icb c.x k).length = 16 * k := c.out_len k (by omega)
    unfold splice
    rw [hw, c.outBlk_len k hk, c.y_drop k _ (by omega) (by omega)]
    unfold Run.y
    rw [out_succ, List.take_left' l1, show 16 * k + 16 = 16 * (k + 1) by omega]
  unfold Run.Mem
  rw [← e]
  exact s.2

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainT1
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: the 8-block store (`0x1158`-`0x1248`), step lemmas

`SP c k r0 i j r m`: in the store phase after the `k`-th pass, `j` input blocks loaded and `i`
output blocks stored (`i ≤ j`); `x0`, `x1` the input and output pointers, every other general
register as in `r0`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197 AesGcmDebian.Sp80038D

variable {cpu : V2.Cpu}

/-- An output block from the input block and the encrypted counter, either XOR order. -/
theorem xor_out (c : Run) (q : Nat) {A E : BitVec 128}
    (hA : leBytes 16 A = (c.x.drop (16 * q)).take 16)
    (hE : leBytes 16 E = encrypt c.key (bytesOfBlock (incN q c.icb))) :
    leBytes 16 (A ^^^ E) = outBlk c.key c.icb c.x q ∧
      leBytes 16 (E ^^^ A) = outBlk c.key c.icb c.x q := by
  have e1 : leBytes 16 (A ^^^ E) = outBlk c.key c.icb c.x q := by
    rw [leBytes_xor, hA, hE]; rfl
  exact ⟨e1, by rw [BitVec.xor_comm]; exact e1⟩

theorem gate_fp {ins : Instr} (h : V2.baseReqs ins = V2.fpsimd) (hm : ∀ rt, ins ≠ Instr.sysReg true V2.midrSysReg rt)
    (hcpu : CpuHas Bits cpu) : Gate cpu ins :=
  Gate.of_has hcpu (by intro b hb; simp [h, V2.fpsimd] at hb; rcases hb with rfl | rfl <;> simp) hm

section steps
variable (hcpu : CpuHas Bits cpu) (c : Run) (hE : EnvOk c.pl c.ex) {sb : State}
  (hrun : sb.status = .Running)
include hcpu hE hrun

/-- `LDR Qt, [x0], #16`: input block `k + j`. -/
theorem ld_step {a : Nat} (ha : a < 151) (ha' : a ≠ 133) {t : BitVec 5}
    (hd : words[a]?.bind decode = some (.ldrSimd .Q128 t (.PostIndex (.gpr 0#5) 0x10#64)))
    {k i j : Nat} {r0 r : BitVec 5 → BitVec 64} {m : Memory} {v : BitVec 5 → BitVec 128}
    {ps : PState} (hC : (P c.pl c.ex).CodeLoaded m) (hS : SP c k r0 i j r m)
    (hj : k + j < c.n) {Q : State → Prop}
    (h : ∀ (r' : BitVec 5 → BitVec 64) (X : BitVec 128), SP c k r0 i (j + 1) r' m →
      leBytes 16 X = (c.x.drop (16 * (k + j))).take 16 →
      Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl (4 * a + 4)) r' c.T ps m
        (AesGcmAllFw.upd v t X)) Q) :
    Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl (4 * a)) r c.T ps m v) Q := by
  have hin := input c hS.mem (k + j) (by have := hS.ij; omega) hj
  refine Reach.mk hrun (ft hE hC a ha ha' _ hd) ?_ (gate_fp (by simp [V2.baseReqs]) (fun rt h => by cases h) hcpu)
  rw [E8.ex_ldrq_post t 0#5 (by decide) _ (by rw [hS.x0]; exact hin.1), Af4, hS.x0]
  refine h _ _ ⟨?_, ?_, ?_, by have := hS.ij; omega, hS.mem⟩ hin.2
  · rw [AesGcmAllFw.upd_same, show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      add_add_ofNat]
    congr 2
  · rw [AesGcmAllFw.upd_ne _ _ (by decide), hS.x1]
  · intro g h0 h1
    rw [AesGcmAllFw.upd_ne _ _ h0, hS.same g h0 h1]

/-- `LDR Qt, [x0]`: input block `k + j` (the last one, `x0` not advanced). -/
theorem ld0_step {a : Nat} (ha : a < 151) (ha' : a ≠ 133) {t : BitVec 5}
    (hd : words[a]?.bind decode = some (.ldrSimd .Q128 t (.Offset (.gpr 0#5) 0#64)))
    {k i j : Nat} {r0 r : BitVec 5 → BitVec 64} {m : Memory} {v : BitVec 5 → BitVec 128}
    {ps : PState} (hC : (P c.pl c.ex).CodeLoaded m) (hS : SP c k r0 i j r m)
    (hj : k + j < c.n) {Q : State → Prop}
    (h : ∀ (X : BitVec 128), leBytes 16 X = (c.x.drop (16 * (k + j))).take 16 →
      Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl (4 * a + 4)) r c.T ps m
        (AesGcmAllFw.upd v t X)) Q) :
    Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl (4 * a)) r c.T ps m v) Q := by
  have hin := input c hS.mem (k + j) (by have := hS.ij; omega) hj
  refine Reach.mk hrun (ft hE hC a ha ha' _ hd) ?_ (gate_fp (by simp [V2.baseReqs]) (fun rt h => by cases h) hcpu)
  rw [ex_ldrq_0 t 0#5 (by decide) (by rw [hS.x0]; exact hin.1), Af4, hS.x0]
  exact h _ hin.2

/-- `STR Qt, [x1], #16`: output block `k + i`. -/
theorem st_step {a : Nat} (ha : a < 151) (ha' : a ≠ 133) {t : BitVec 5}
    (hd : words[a]?.bind decode = some (.strSimd .Q128 t (.PostIndex (.gpr 1#5) 0x10#64)))
    {k i j : Nat} {r0 r : BitVec 5 → BitVec 64} {m : Memory} {v : BitVec 5 → BitVec 128}
    {ps : PState} (hC : (P c.pl c.ex).CodeLoaded m) (hS : SP c k r0 i j r m)
    (hi : k + i < c.n) (hij : i < j) (hv : leBytes 16 (v t) = outBlk c.key c.icb c.x (k + i))
    {Q : State → Prop}
    (h : ∀ (r' : BitVec 5 → BitVec 64) (m' : Memory), SP c k r0 (i + 1) j r' m' →
      (P c.pl c.ex).CodeLoaded m' →
      Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl (4 * a + 4)) r' c.T ps m' v) Q) :
    Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl (4 * a)) r c.T ps m v) Q := by
  have hst := store c hS.mem hi (v t) hv
  refine Reach.mkC hrun hC (ft hE hC a ha ha' _ hd) (fun hC' => ?_) (gate_fp (by simp [V2.baseReqs]) (fun rt h => by cases h) hcpu)
  rw [KC.ex_strq_post t 1#5 (by decide) _ (by rw [hS.x1]; exact hst.1)] at hC' ⊢
  simp only [mkS_mem] at hC'
  rw [Af4, hS.x1] at *
  refine h _ _ ⟨?_, ?_, ?_, hij, hst.2⟩ hC'
  · rw [AesGcmAllFw.upd_ne _ _ (by decide), hS.x0]
  · rw [AesGcmAllFw.upd_same, show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      add_add_ofNat]
    congr 2
  · intro g h0 h1
    rw [AesGcmAllFw.upd_ne _ _ h1, hS.same g h0 h1]

/-- `EOR Vd.16B, Vn.16B, Vm.16B`. -/
theorem eor_step {a : Nat} (ha : a < 151) (ha' : a ≠ 133) {mm n d : BitVec 5}
    (hd : words[a]?.bind decode = some (.simdThreeSame true true 0#2 mm 3#5 n d))
    {r : BitVec 5 → BitVec 64} {m : Memory} {v : BitVec 5 → BitVec 128}
    {ps : PState} (hC : (P c.pl c.ex).CodeLoaded m) {Q : State → Prop}
    (h : Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl (4 * a + 4)) r c.T ps m
      (AesGcmAllFw.upd v d (v n ^^^ v mm))) Q) :
    Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl (4 * a)) r c.T ps m v) Q := by
  refine Reach.mk hrun (ft hE hC a ha ha' _ hd) ?_ (gate_fp (by simp [V2.baseReqs]) (fun rt h => by cases h) hcpu)
  rw [E8.ex_eor, Af4]
  exact h

end steps

end AesGcmDebianAll.Bs.Main

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197 AesGcmDebian.Sp80038D

variable {cpu : V2.Cpu}

/-- `EOR`, the result named. -/
theorem eor_step' (hcpu : CpuHas Bits cpu) (c : Run) (hE : EnvOk c.pl c.ex) {sb : State}
    (hrun : sb.status = .Running) {a : Nat} (ha : a < 151) (ha' : a ≠ 133) {mm n d : BitVec 5}
    (hd : words[a]?.bind decode = some (.simdThreeSame true true 0#2 mm 3#5 n d))
    {r : BitVec 5 → BitVec 64} {m : Memory} {v : BitVec 5 → BitVec 128}
    {ps : PState} (hC : (P c.pl c.ex).CodeLoaded m) {Q : State → Prop}
    (h : ∀ Z : BitVec 128, Z = v n ^^^ v mm → Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl (4 * a + 4)) r c.T ps m
      (AesGcmAllFw.upd v d Z)) Q) :
    Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl (4 * a)) r c.T ps m v) Q :=
  eor_step hcpu c hE hrun ha ha' hd hC (h _ rfl)

/-- The registers of the loop from the store-phase facts. -/
theorem bigRegs_of_SP {c : Run} {k i : Nat} {r r0 r' : BitVec 5 → BitVec 64} {m : Memory}
    (hR : BigRegs c k r) (hr0 : ∀ g : BitVec 5, g ≠ 2#5 → r0 g = r g)
    (hS : SP c k r0 i i r' m) (hx2 : r0 2#5 = BitVec.ofNat 64 (c.n - (k + i))) :
    BigRegs c (k + i) r' := by
  refine ⟨hS.x0, hS.x1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS.same _ (by decide) (by decide), hx2]
  · rw [hS.same _ (by decide) (by decide), hr0 _ (by decide), hR.x13]
  · rw [hS.same _ (by decide) (by decide), hr0 _ (by decide), hR.x14]
  · rw [hS.same _ (by decide) (by decide), hr0 _ (by decide), hR.x15]
  · intro g h1 h2
    have n0 : g ≠ 0#5 := fun e => by subst e; simp at h1
    have n1 : g ≠ 1#5 := fun e => by subst e; simp at h1
    have n2 : g ≠ 2#5 := fun e => by subst e; simp at h1
    rw [hS.same g n0 n1, hr0 g n2, hR.high g h1 h2]

/-- The exit from the store-phase facts. -/
theorem bigExit_of_SP {c : Run} {k i j : Nat} {r r0 r' : BitVec 5 → BitVec 64} {m : Memory}
    (hR : BigRegs c k r) (hr0 : ∀ g : BitVec 5, g ≠ 2#5 → r0 g = r g)
    (hS : SP c k r0 i j r' m) (hn : k + i = c.n) : BigExit c r' m := by
  refine ⟨?_, ?_, hn ▸ hS.mem⟩
  · rw [hS.same _ (by decide) (by decide), hr0 _ (by decide), hR.x14]
  · intro g h1 h2
    have n0 : g ≠ 0#5 := fun e => by subst e; simp at h1
    have n1 : g ≠ 1#5 := fun e => by subst e; simp at h1
    have n2 : g ≠ 2#5 := fun e => by subst e; simp at h1
    rw [hS.same g n0 n1, hr0 g n2, hR.high g h1 h2]

theorem af_lo (pl : Placement) : Af pl 188 + 0x74#64 = Af pl 304 := by unfold Af; bv_omega
theorem af_ne (pl : Placement) : Af pl 292 + 0xffffffffffffff5c#64 = Af pl 128 := by
  unfold Af; bv_omega
theorem af_b (pl : Placement) : Af pl 296 + 0x84#64 = Af pl 428 := by unfold Af; bv_omega
theorem af_t1 (pl : Placement) : Af pl 324 + 0x68#64 = Af pl 428 := by unfold Af; bv_omega
theorem af_t2 (pl : Placement) : Af pl 340 + 0x58#64 = Af pl 428 := by unfold Af; bv_omega
theorem af_t3 (pl : Placement) : Af pl 360 + 0x44#64 = Af pl 428 := by unfold Af; bv_omega
theorem af_t4 (pl : Placement) : Af pl 376 + 0x34#64 = Af pl 428 := by unfold Af; bv_omega
theorem af_t5 (pl : Placement) : Af pl 396 + 0x20#64 = Af pl 428 := by unfold Af; bv_omega
theorem af_t6 (pl : Placement) : Af pl 412 + 0x10#64 = Af pl 428 := by unfold Af; bv_omega

theorem eq_cmp (x y : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  simp only [ConditionHolds, res_eq]

theorem toNat_nk (c : Run) (k : Nat) : (BitVec.ofNat 64 (c.n - k)).toNat = c.n - k := by
  have := c.hn; simp; omega

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainT2
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: the 8-block store, the full case (`0x1160`-`0x11c8`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197 AesGcmDebian.Sp80038D

variable {cpu : V2.Cpu}

/-- Eight blocks loaded, XORed and stored, `v0 := v15`, then `b.ne` / `b`. -/
theorem big_full (hcpu : CpuHas Bits cpu) (c : Run) (hE : EnvOk c.pl c.ex) {sb : State}
    (hrun : sb.status = .Running) {k : Nat} {r r0 : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hC : (P c.pl c.ex).CodeLoaded m)
    (hM : BigMid c k r v m) (h8 : k + 8 ≤ c.n)
    (hr0 : ∀ g : BitVec 5, g ≠ 2#5 → r0 g = r g)
    (hx2 : r0 2#5 = BitVec.ofNat 64 (c.n - (k + 8)))
    (hps : ConditionHolds .NE ps = decide (k + 8 ≠ c.n))
    (hx0 : r0 0#5 = c.I + BitVec.ofNat 64 (16 * (k + 0)))
    (hx1 : r0 1#5 = c.O + BitVec.ofNat 64 (16 * (k + 0)))
    {Q : State → Prop}
    (hloop : ∀ (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
      (v' : BitVec 5 → BitVec 128), BigInv c (k + 8) r' v' m' → (P c.pl c.ex).CodeLoaded m' →
      Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl 128) r' c.T ps' m' v') Q)
    (hexit : ∀ (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
      (v' : BitVec 5 → BitVec 128), BigExit c r' m' → (P c.pl c.ex).CodeLoaded m' →
      Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl 428) r' c.T ps' m' v') Q) :
    Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl 192) r0 c.T ps m v) Q := by
  have hS0 : SP c k r0 0 0 r0 m := ⟨hx0, hx1, fun _ _ _ => rfl, le_rfl, hM.mem⟩
  have o0 : leBytes 16 (v 0#5) = encrypt c.key (bytesOfBlock (incN (k + 0) c.icb)) :=
    hM.out 0 (by omega)
  have o1 : leBytes 16 (v 1#5) = encrypt c.key (bytesOfBlock (incN (k + 1) c.icb)) :=
    hM.out 1 (by omega)
  have o2 : leBytes 16 (v 4#5) = encrypt c.key (bytesOfBlock (incN (k + 2) c.icb)) :=
    hM.out 2 (by omega)
  have o3 : leBytes 16 (v 6#5) = encrypt c.key (bytesOfBlock (incN (k + 3) c.icb)) :=
    hM.out 3 (by omega)
  have o4 : leBytes 16 (v 3#5) = encrypt c.key (bytesOfBlock (incN (k + 4) c.icb)) :=
    hM.out 4 (by omega)
  have o5 : leBytes 16 (v 7#5) = encrypt c.key (bytesOfBlock (incN (k + 5) c.icb)) :=
    hM.out 5 (by omega)
  have o6 : leBytes 16 (v 2#5) = encrypt c.key (bytesOfBlock (incN (k + 6) c.icb)) :=
    hM.out 6 (by omega)
  have o7 : leBytes 16 (v 5#5) = encrypt c.key (bytesOfBlock (incN (k + 7) c.icb)) :=
    hM.out 7 (by omega)
  -- 48: ldr q16 (block 0)
  refine ld_step hcpu c hE hrun (a := 48) (t := 16#5) (by decide) (by decide) (by decide +kernel) hC hS0
    (by omega) fun r1 X0 hS1 hX0 => ?_
  -- 49: ldr q17 (block 1)
  refine ld_step hcpu c hE hrun (a := 49) (t := 17#5) (by decide) (by decide) (by decide +kernel) hC hS1
    (by omega) fun r2 X1 hS2 hX1 => ?_
  -- 50: eor v1, v1, v17
  refine eor_step' hcpu c hE hrun (a := 50) (mm := 17#5) (n := 1#5) (d := 1#5) (by decide) (by decide) (by decide +kernel) hC
    fun Z1 hZ1 => ?_
  simp only [AesGcmAllFw.upd_apply, BitVec.reduceEq, if_false, if_true] at hZ1
  -- 51: ldr q17 (block 2)
  refine ld_step hcpu c hE hrun (a := 51) (t := 17#5) (by decide) (by decide) (by decide +kernel) hC hS2
    (by omega) fun r3 X2 hS3 hX2 => ?_
  -- 52: eor v0, v0, v16
  refine eor_step' hcpu c hE hrun (a := 52) (mm := 16#5) (n := 0#5) (d := 0#5) (by decide) (by decide) (by decide +kernel) hC
    fun Z0 hZ0 => ?_
  simp only [AesGcmAllFw.upd_apply, BitVec.reduceEq, if_false, if_true] at hZ0
  -- 53: eor v4, v4, v17
  refine eor_step' hcpu c hE hrun (a := 53) (mm := 17#5) (n := 4#5) (d := 4#5) (by decide) (by decide) (by decide +kernel) hC
    fun Z2 hZ2 => ?_
  simp only [AesGcmAllFw.upd_apply, BitVec.reduceEq, if_false, if_true] at hZ2
  have z0 : leBytes 16 Z0 = outBlk c.key c.icb c.x (k + 0) := by
    rw [hZ0]; exact (xor_out c (k + 0) hX0 o0).2
  have z1 : leBytes 16 Z1 = outBlk c.key c.icb c.x (k + 1) := by
    rw [hZ1]; exact (xor_out c (k + 1) hX1 o1).2
  have z2 : leBytes 16 Z2 = outBlk c.key c.icb c.x (k + 2) := by
    rw [hZ2]; exact (xor_out c (k + 2) hX2 o2).2
  -- 54: str q0 (block 0)
  refine st_step hcpu c hE hrun (a := 54) (t := 0#5) (by decide) (by decide) (by decide +kernel) hC hS3
    (by omega) (by omega)
    (by simp only [AesGcmAllFw.upd_apply, BitVec.reduceEq, if_false, if_true]; exact z0) fun r4 m4 hS4 hC4 => ?_
  -- 55: ldr q16 (block 3)
  refine ld_step hcpu c hE hrun (a := 55) (t := 16#5) (by decide) (by decide) (by decide +kernel) hC4 hS4
    (by omega) fun r5 X3 hS5 hX3 => ?_
  -- 56: str q1 (block 1)
  refine st_step hcpu c hE hrun (a := 56) (t := 1#5) (by decide) (by decide) (by decide +kernel) hC4 hS5
    (by omega) (by omega)
    (by simp only [AesGcmAllFw.upd_apply, BitVec.reduceEq, if_false, if_true]; exact z1) fun r6 m6 hS6 hC6 => ?_
  -- 57: mov v0, v15
  refine Reach.mk hrun (ft hE hC6 57 (by decide) (by decide)
    (.simdThreeSame true false 2#2 15#5 3#5 15#5 0#5) (by decide +kernel)) ?_
  rw [E8.ex_orr, Af4]
  -- 58: str q4 (block 2)
  refine st_step hcpu c hE hrun (a := 58) (t := 4#5) (by decide) (by decide) (by decide +kernel) hC6 hS6
    (by omega) (by omega)
    (by simp only [AesGcmAllFw.upd_apply, BitVec.reduceEq, if_false, if_true]; exact z2) fun r7 m7 hS7 hC7 => ?_
  -- 59: ldr q1 (block 4)
  refine ld_step hcpu c hE hrun (a := 59) (t := 1#5) (by decide) (by decide) (by decide +kernel) hC7 hS7
    (by omega) fun r8 X4 hS8 hX4 => ?_
  -- 60: eor v4, v6, v16
  refine eor_step' hcpu c hE hrun (a := 60) (mm := 16#5) (n := 6#5) (d := 4#5) (by decide) (by decide) (by decide +kernel) hC7
    fun Z3 hZ3 => ?_
  simp only [AesGcmAllFw.upd_apply, BitVec.reduceEq, if_false, if_true] at hZ3
  -- 61: eor v1, v3, v1
  refine eor_step' hcpu c hE hrun (a := 61) (mm := 1#5) (n := 3#5) (d := 1#5) (by decide) (by decide) (by decide +kernel) hC7
    fun Z4 hZ4 => ?_
  simp only [AesGcmAllFw.upd_apply, BitVec.reduceEq, if_false, if_true] at hZ4
  -- 62: ldr q3 (block 5)
  refine ld_step hcpu c hE hrun (a := 62) (t := 3#5) (by decide) (by decide) (by decide +kernel) hC7 hS8
    (by omega) fun r9 X5 hS9 hX5 => ?_
  -- 63: eor v3, v7, v3
  refine eor_step' hcpu c hE hrun (a := 63) (mm := 3#5) (n := 7#5) (d := 3#5) (by decide) (by decide) (by decide +kernel) hC7
    fun Z5 hZ5 => ?_
  simp only [AesGcmAllFw.upd_apply, BitVec.reduceEq, if_false, if_true] at hZ5
  -- 64: ldr q6 (block 6)
  refine ld_step hcpu c hE hrun (a := 64) (t := 6#5) (by decide) (by decide) (by decide +kernel) hC7 hS9
    (by omega) fun r10 X6 hS10 hX6 => ?_
  -- 65: eor v2, v2, v6
  refine eor_step' hcpu c hE hrun (a := 65) (mm := 6#5) (n := 2#5) (d := 2#5) (by decide) (by decide) (by decide +kernel) hC7
    fun Z6 hZ6 => ?_
  simp only [AesGcmAllFw.upd_apply, BitVec.reduceEq, if_false, if_true] at hZ6
  -- 66: ldr q6 (block 7)
  refine ld_step hcpu c hE hrun (a := 66) (t := 6#5) (by decide) (by decide) (by decide +kernel) hC7 hS10
    (by omega) fun r11 X7 hS11 hX7 => ?_
  -- 67: eor v5, v5, v6
  refine eor_step' hcpu c hE hrun (a := 67) (mm := 6#5) (n := 5#5) (d := 5#5) (by decide) (by decide) (by decide +kernel) hC7
    fun Z7 hZ7 => ?_
  simp only [AesGcmAllFw.upd_apply, BitVec.reduceEq, if_false, if_true] at hZ7
  have z3 : leBytes 16 Z3 = outBlk c.key c.icb c.x (k + 3) := by
    rw [hZ3]; exact (xor_out c (k + 3) hX3 o3).2
  have z4 : leBytes 16 Z4 = outBlk c.key c.icb c.x (k + 4) := by
    rw [hZ4]; exact (xor_out c (k + 4) hX4 o4).2
  have z5 : leBytes 16 Z5 = outBlk c.key c.icb c.x (k + 5) := by
    rw [hZ5]; exact (xor_out c (k + 5) hX5 o5).2
  have z6 : leBytes 16 Z6 = outBlk c.key c.icb c.x (k + 6) := by
    rw [hZ6]; exact (xor_out c (k + 6) hX6 o6).2
  have z7 : leBytes 16 Z7 = outBlk c.key c.icb c.x (k + 7) := by
    rw [hZ7]; exact (xor_out c (k + 7) hX7 o7).2
  -- 68-72: str q4, q1, q3, q2, q5 (blocks 3-7)
  refine st_step hcpu c hE hrun (a := 68) (t := 4#5) (by decide) (by decide) (by decide +kernel) hC7 hS11
    (by omega) (by omega)
    (by simp only [AesGcmAllFw.upd_apply, BitVec.reduceEq, if_false, if_true]; exact z3) fun r12 m12 hS12 hC12 => ?_
  refine st_step hcpu c hE hrun (a := 69) (t := 1#5) (by decide) (by decide) (by decide +kernel) hC12 hS12
    (by omega) (by omega)
    (by simp only [AesGcmAllFw.upd_apply, BitVec.reduceEq, if_false, if_true]; exact z4) fun r13 m13 hS13 hC13 => ?_
  refine st_step hcpu c hE hrun (a := 70) (t := 3#5) (by decide) (by decide) (by decide +kernel) hC13 hS13
    (by omega) (by omega)
    (by simp only [AesGcmAllFw.upd_apply, BitVec.reduceEq, if_false, if_true]; exact z5) fun r14 m14 hS14 hC14 => ?_
  refine st_step hcpu c hE hrun (a := 71) (t := 2#5) (by decide) (by decide) (by decide +kernel) hC14 hS14
    (by omega) (by omega)
    (by simp only [AesGcmAllFw.upd_apply, BitVec.reduceEq, if_false, if_true]; exact z6) fun r15 m15 hS15 hC15 => ?_
  refine st_step hcpu c hE hrun (a := 72) (t := 5#5) (by decide) (by decide) (by decide +kernel) hC15 hS15
    (by omega) (by omega)
    (by simp only [AesGcmAllFw.upd_apply, BitVec.reduceEq, if_false, if_true]; exact z7) fun r16 m16 hS16 hC16 => ?_
  -- 73: b.ne
  refine Reach.mk hrun (ft hE hC16 73 (by decide) (by decide)
    (.bCond .NE 0xffffffffffffff5c#64) (by decide +kernel)) ?_
  rw [ex_bcond, hps, show 4 * 72 + 4 = 292 from rfl]
  by_cases hlt : k + 8 < c.n
  · rw [decide_eq_true (by omega), if_pos rfl, af_ne]
    refine hloop _ _ _ _ ⟨hlt, bigRegs_of_SP hM.regs hr0 hS16 hx2, ?_, ?_, ?_, ?_, ?_, ?_,
      hS16.mem⟩ hC16 <;>
      simp only [AesGcmAllFw.upd_apply, BitVec.reduceEq, if_false, if_true, BitVec.or_self]
    · exact hM.v15
    · exact hM.v11
    · exact hM.v12
    · exact hM.v13
    · exact hM.v14
    · exact hM.v15
  · rw [decide_eq_false (by omega), if_neg Bool.false_ne_true, Af4]
    show Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl (4 * 74)) _ _ _ _ _) Q
    -- 74: b
    refine Reach.mk hrun (ft hE hC16 74 (by decide) (by decide) (.b 0x84#64) (by decide +kernel)) ?_
    rw [ex_b, af_b]
    exact hexit _ _ _ _ (bigExit_of_SP hM.regs hr0 hS16 (by omega)) hC16

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainT3
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: the 8-block store, the 1-7 block tail (`0x11d4`-`0x1248`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197 AesGcmDebian.Sp80038D

variable {cpu : V2.Cpu}

theorem lo_nk (c : Run) (k j : Nat) (hj : j < 4096) :
    ConditionHolds .CC (AddWithCarry64 (BitVec.ofNat 64 (c.n - k))
      (~~~((BitVec.ofNat 12 j).zeroExtend 64)) true).2 = decide (c.n - k < j) := by
  rw [cc_cmp', toNat_nk]
  congr 1
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show j < 2 ^ 12 by omega), Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]

theorem eq_nk (c : Run) (k j : Nat) (hj : j < 4096) :
    ConditionHolds .EQ (AddWithCarry64 (BitVec.ofNat 64 (c.n - k))
      (~~~((BitVec.ofNat 12 j).zeroExtend 64)) true).2 = decide (c.n - k = j) := by
  rw [eq_cmp]
  have h := toNat_nk c k
  congr 1
  apply propext
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    rw [h] at this
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (show j < 2 ^ 12 by omega), Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]
      at this
    exact this
  · intro e
    apply BitVec.eq_of_toNat_eq
    rw [h]
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show j < 2 ^ 12 by omega), Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]
    exact e

/-- The last `STR Qt, [x1], #16` (after a load that did not advance `x0`). -/
theorem st_last (hcpu : CpuHas Bits cpu) (c : Run) (hE : EnvOk c.pl c.ex) {sb : State}
    (hrun : sb.status = .Running) {a : Nat} (ha : a < 151) (ha' : a ≠ 133) {t : BitVec 5}
    (hd : words[a]?.bind decode = some (.strSimd .Q128 t (.PostIndex (.gpr 1#5) 0x10#64)))
    {k i j : Nat} {r0 r : BitVec 5 → BitVec 64} {m : Memory} {v : BitVec 5 → BitVec 128}
    {ps : PState} (hC : (P c.pl c.ex).CodeLoaded m) (hS : SP c k r0 i j r m)
    (hi : k + i < c.n) (hv : leBytes 16 (v t) = outBlk c.key c.icb c.x (k + i))
    {Q : State → Prop}
    (h : ∀ (r' : BitVec 5 → BitVec 64) (m' : Memory),
      (∀ g : BitVec 5, g ≠ 0#5 → g ≠ 1#5 → r' g = r0 g) → c.Mem m' (k + i + 1) (bigStack c) →
      (P c.pl c.ex).CodeLoaded m' →
      Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl (4 * a + 4)) r' c.T ps m' v) Q) :
    Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl (4 * a)) r c.T ps m v) Q := by
  have hst := store c hS.mem hi (v t) hv
  refine Reach.mkC hrun hC (ft hE hC a ha ha' _ hd) (fun hC' => ?_)
    (gate_fp (by simp [V2.baseReqs]) (fun rt h => by cases h) hcpu)
  rw [KC.ex_strq_post t 1#5 (by decide) _ (by rw [hS.x1]; exact hst.1)] at hC' ⊢
  simp only [mkS_mem] at hC'
  rw [Af4, hS.x1] at *
  refine h _ _ ?_ hst.2 hC'
  intro g h0 h1
  rw [AesGcmAllFw.upd_ne _ _ h1, hS.same g h0 h1]

/-- The tail: `n - k` (1 to 7) blocks, then the exit. -/
theorem big_tail (hcpu : CpuHas Bits cpu) (c : Run) (hE : EnvOk c.pl c.ex) {sb : State}
    (hrun : sb.status = .Running) {k : Nat} {r r0 : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hC : (P c.pl c.ex).CodeLoaded m)
    (hM : BigMid c k r v m) (h8 : c.n - k < 8)
    (hr0 : ∀ g : BitVec 5, g ≠ 2#5 → r0 g = r g)
    (hx2 : r0 2#5 = BitVec.ofNat 64 (c.n - k))
    (hx0 : r0 0#5 = c.I + BitVec.ofNat 64 (16 * (k + 0)))
    (hx1 : r0 1#5 = c.O + BitVec.ofNat 64 (16 * (k + 0)))
    {Q : State → Prop}
    (hexit : ∀ (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
      (v' : BitVec 5 → BitVec 128), BigExit c r' m' → (P c.pl c.ex).CodeLoaded m' →
      Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl 428) r' c.T ps' m' v') Q) :
    Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl 308) r0 c.T ps m v) Q := by
  have hk := hM.hk
  have hS0 : SP c k r0 0 0 r0 m := ⟨hx0, hx1, fun _ _ _ => rfl, le_rfl, hM.mem⟩
  have o0 : leBytes 16 (v 0#5) = encrypt c.key (bytesOfBlock (incN (k + 0) c.icb)) :=
    hM.out 0 (by omega)
  have o1 : leBytes 16 (v 1#5) = encrypt c.key (bytesOfBlock (incN (k + 1) c.icb)) :=
    hM.out 1 (by omega)
  have o2 : leBytes 16 (v 4#5) = encrypt c.key (bytesOfBlock (incN (k + 2) c.icb)) :=
    hM.out 2 (by omega)
  have o3 : leBytes 16 (v 6#5) = encrypt c.key (bytesOfBlock (incN (k + 3) c.icb)) :=
    hM.out 3 (by omega)
  have o4 : leBytes 16 (v 3#5) = encrypt c.key (bytesOfBlock (incN (k + 4) c.icb)) :=
    hM.out 4 (by omega)
  have o5 : leBytes 16 (v 7#5) = encrypt c.key (bytesOfBlock (incN (k + 5) c.icb)) :=
    hM.out 5 (by omega)
  have o6 : leBytes 16 (v 2#5) = encrypt c.key (bytesOfBlock (incN (k + 6) c.icb)) :=
    hM.out 6 (by omega)
  -- block 0: 77 ldr q16, 78 eor v0, 79 str q0
  refine ld_step hcpu c hE hrun (a := 77) (t := 16#5) (by decide) (by decide)
    (by decide +kernel) hC hS0 (by omega) fun r1 X0 hS1 hX0 => ?_
  refine eor_step' hcpu c hE hrun (a := 78) (mm := 16#5) (n := 0#5) (d := 0#5) (by decide)
    (by decide) (by decide +kernel) hC fun Z0 hZ0 => ?_
  simp only [AesGcmAllFw.upd_apply, BitVec.reduceEq, if_false, if_true] at hZ0
  have z0 : leBytes 16 Z0 = outBlk c.key c.icb c.x (k + 0) := by
    rw [hZ0]; exact (xor_out c (k + 0) hX0 o0).2
  refine st_step hcpu c hE hrun (a := 79) (t := 0#5) (by decide) (by decide)
    (by decide +kernel) hC hS1 (by omega) (by omega)
    (by simp only [AesGcmAllFw.upd_apply, BitVec.reduceEq, if_false, if_true]; exact z0)
    fun r2 m2 hS2 hC2 => ?_
  -- 80: cmp x2, #2
  refine Reach.mk hrun (ft hE hC2 80 (by decide) (by decide)
    (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 2#12 false) (by decide +kernel)) ?_
  rw [ex_cmp_imm 2#5 (by decide), Af4, hS2.same 2#5 (by decide) (by decide), hx2]
  -- 81: b.lo
  refine Reach.mk hrun (ft hE hC2 81 (by decide) (by decide)
    (.bCond .CC 0x68#64) (by decide +kernel)) ?_
  rw [ex_bcond, lo_nk c k 2 (by omega), show 4 * 79 + 4 + 4 = 324 from rfl]
  by_cases e1 : c.n - k < 2
  · rw [decide_eq_true e1, if_pos rfl, af_t1]
    exact hexit _ _ _ _ (bigExit_of_SP hM.regs hr0 hS2 (by omega)) hC2
  rw [decide_eq_false e1, if_neg Bool.false_ne_true, Af4]
  -- block 1: 82 ldr q17, 83 eor v1, 84 str q1
  refine ld_step hcpu c hE hrun (a := 82) (t := 17#5) (by decide) (by decide)
    (by decide +kernel) hC2 hS2 (by omega) fun r3 X1 hS3 hX1 => ?_
  refine eor_step' hcpu c hE hrun (a := 83) (mm := 17#5) (n := 1#5) (d := 1#5) (by decide)
    (by decide) (by decide +kernel) hC2 fun Z1 hZ1 => ?_
  simp only [AesGcmAllFw.upd_apply, BitVec.reduceEq, if_false, if_true] at hZ1
  have z1 : leBytes 16 Z1 = outBlk c.key c.icb c.x (k + 1) := by
    rw [hZ1]; exact (xor_out c (k + 1) hX1 o1).2
  refine st_step hcpu c hE hrun (a := 84) (t := 1#5) (by decide) (by decide)
    (by decide +kernel) hC2 hS3 (by omega) (by omega)
    (by simp only [AesGcmAllFw.upd_apply, BitVec.reduceEq, if_false, if_true]; exact z1)
    fun r4 m4 hS4 hC4 => ?_
  -- 85: b.eq
  refine Reach.mk hrun (ft hE hC4 85 (by decide) (by decide)
    (.bCond .EQ 0x58#64) (by decide +kernel)) ?_
  rw [ex_bcond, eq_nk c k 2 (by omega), show 4 * 84 + 4 = 340 from rfl]
  by_cases e2 : c.n - k = 2
  · rw [decide_eq_true e2, if_pos rfl, af_t2]
    exact hexit _ _ _ _ (bigExit_of_SP hM.regs hr0 hS4 (by omega)) hC4
  rw [decide_eq_false e2, if_neg Bool.false_ne_true, Af4]
  -- block 2: 86 ldr q18, 87 eor v4, 88 str q4
  refine ld_step hcpu c hE hrun (a := 86) (t := 18#5) (by decide) (by decide)
    (by decide +kernel) hC4 hS4 (by omega) fun r5 X2 hS5 hX2 => ?_
  refine eor_step' hcpu c hE hrun (a := 87) (mm := 18#5) (n := 4#5) (d := 4#5) (by decide)
    (by decide) (by decide +kernel) hC4 fun Z2 hZ2 => ?_
  simp only [AesGcmAllFw.upd_apply, BitVec.reduceEq, if_false, if_true] at hZ2
  have z2 : leBytes 16 Z2 = outBlk c.key c.icb c.x (k + 2) := by
    rw [hZ2]; exact (xor_out c (k + 2) hX2 o2).2
  refine st_step hcpu c hE hrun (a := 88) (t := 4#5) (by decide) (by decide)
    (by decide +kernel) hC4 hS5 (by omega) (by omega)
    (by simp only [AesGcmAllFw.upd_apply, BitVec.reduceEq, if_false, if_true]; exact z2)
    fun r6 m6 hS6 hC6 => ?_
  -- 89: cmp x2, #4
  refine Reach.mk hrun (ft hE hC6 89 (by decide) (by decide)
    (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 4#12 false) (by decide +kernel)) ?_
  rw [ex_cmp_imm 2#5 (by decide), Af4, hS6.same 2#5 (by decide) (by decide), hx2]
  -- 90: b.lo
  refine Reach.mk hrun (ft hE hC6 90 (by decide) (by decide)
    (.bCond .CC 0x44#64) (by decide +kernel)) ?_
  rw [ex_bcond, lo_nk c k 4 (by omega), show 4 * 88 + 4 + 4 = 360 from rfl]
  by_cases e3 : c.n - k < 4
  · rw [decide_eq_true e3, if_pos rfl, af_t3]
    exact hexit _ _ _ _ (bigExit_of_SP hM.regs hr0 hS6 (by omega)) hC6
  rw [decide_eq_false e3, if_neg Bool.false_ne_true, Af4]
  -- block 3: 91 ldr q19, 92 eor v6, 93 str q6
  refine ld_step hcpu c hE hrun (a := 91) (t := 19#5) (by decide) (by decide)
    (by decide +kernel) hC6 hS6 (by omega) fun r7 X3 hS7 hX3 => ?_
  refine eor_step' hcpu c hE hrun (a := 92) (mm := 19#5) (n := 6#5) (d := 6#5) (by decide)
    (by decide) (by decide +kernel) hC6 fun Z3 hZ3 => ?_
  simp only [AesGcmAllFw.upd_apply, BitVec.reduceEq, if_false, if_true] at hZ3
  have z3 : leBytes 16 Z3 = outBlk c.key c.icb c.x (k + 3) := by
    rw [hZ3]; exact (xor_out c (k + 3) hX3 o3).2
  refine st_step hcpu c hE hrun (a := 93) (t := 6#5) (by decide) (by decide)
    (by decide +kernel) hC6 hS7 (by omega) (by omega)
    (by simp only [AesGcmAllFw.upd_apply, BitVec.reduceEq, if_false, if_true]; exact z3)
    fun r8 m8 hS8 hC8 => ?_
  -- 94: b.eq
  refine Reach.mk hrun (ft hE hC8 94 (by decide) (by decide)
    (.bCond .EQ 0x34#64) (by decide +kernel)) ?_
  rw [ex_bcond, eq_nk c k 4 (by omega), show 4 * 93 + 4 = 376 from rfl]
  by_cases e4 : c.n - k = 4
  · rw [decide_eq_true e4, if_pos rfl, af_t4]
    exact hexit _ _ _ _ (bigExit_of_SP hM.regs hr0 hS8 (by omega)) hC8
  rw [decide_eq_false e4, if_neg Bool.false_ne_true, Af4]
  -- block 4: 95 ldr q20, 96 eor v3, 97 str q3
  refine ld_step hcpu c hE hrun (a := 95) (t := 20#5) (by decide) (by decide)
    (by decide +kernel) hC8 hS8 (by omega) fun r9 X4 hS9 hX4 => ?_
  refine eor_step' hcpu c hE hrun (a := 96) (mm := 20#5) (n := 3#5) (d := 3#5) (by decide)
    (by decide) (by decide +kernel) hC8 fun Z4 hZ4 => ?_
  simp only [AesGcmAllFw.upd_apply, BitVec.reduceEq, if_false, if_true] at hZ4
  have z4 : leBytes 16 Z4 = outBlk c.key c.icb c.x (k + 4) := by
    rw [hZ4]; exact (xor_out c (k + 4) hX4 o4).2
  refine st_step hcpu c hE hrun (a := 97) (t := 3#5) (by decide) (by decide)
    (by decide +kernel) hC8 hS9 (by omega) (by omega)
    (by simp only [AesGcmAllFw.upd_apply, BitVec.reduceEq, if_false, if_true]; exact z4)
    fun r10 m10 hS10 hC10 => ?_
  -- 98: cmp x2, #6
  refine Reach.mk hrun (ft hE hC10 98 (by decide) (by decide)
    (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 6#12 false) (by decide +kernel)) ?_
  rw [ex_cmp_imm 2#5 (by decide), Af4, hS10.same 2#5 (by decide) (by decide), hx2]
  -- 99: b.lo
  refine Reach.mk hrun (ft hE hC10 99 (by decide) (by decide)
    (.bCond .CC 0x20#64) (by decide +kernel)) ?_
  rw [ex_bcond, lo_nk c k 6 (by omega), show 4 * 97 + 4 + 4 = 396 from rfl]
  by_cases e5 : c.n - k < 6
  · rw [decide_eq_true e5, if_pos rfl, af_t5]
    exact hexit _ _ _ _ (bigExit_of_SP hM.regs hr0 hS10 (by omega)) hC10
  rw [decide_eq_false e5, if_neg Bool.false_ne_true, Af4]
  -- block 5: 100 ldr q21, 101 eor v7, 102 str q7
  refine ld_step hcpu c hE hrun (a := 100) (t := 21#5) (by decide) (by decide)
    (by decide +kernel) hC10 hS10 (by omega) fun r11 X5 hS11 hX5 => ?_
  refine eor_step' hcpu c hE hrun (a := 101) (mm := 21#5) (n := 7#5) (d := 7#5) (by decide)
    (by decide) (by decide +kernel) hC10 fun Z5 hZ5 => ?_
  simp only [AesGcmAllFw.upd_apply, BitVec.reduceEq, if_false, if_true] at hZ5
  have z5 : leBytes 16 Z5 = outBlk c.key c.icb c.x (k + 5) := by
    rw [hZ5]; exact (xor_out c (k + 5) hX5 o5).2
  refine st_step hcpu c hE hrun (a := 102) (t := 7#5) (by decide) (by decide)
    (by decide +kernel) hC10 hS11 (by omega) (by omega)
    (by simp only [AesGcmAllFw.upd_apply, BitVec.reduceEq, if_false, if_true]; exact z5)
    fun r12 m12 hS12 hC12 => ?_
  -- 103: b.eq
  refine Reach.mk hrun (ft hE hC12 103 (by decide) (by decide)
    (.bCond .EQ 0x10#64) (by decide +kernel)) ?_
  rw [ex_bcond, eq_nk c k 6 (by omega), show 4 * 102 + 4 = 412 from rfl]
  by_cases e6 : c.n - k = 6
  · rw [decide_eq_true e6, if_pos rfl, af_t6]
    exact hexit _ _ _ _ (bigExit_of_SP hM.regs hr0 hS12 (by omega)) hC12
  rw [decide_eq_false e6, if_neg Bool.false_ne_true, Af4]
  -- block 6: 104 ldr q22, [x0], 105 eor v2, 106 str q2
  refine ld0_step hcpu c hE hrun (a := 104) (t := 22#5) (by decide) (by decide)
    (by decide +kernel) hC12 hS12 (by omega) fun X6 hX6 => ?_
  refine eor_step' hcpu c hE hrun (a := 105) (mm := 22#5) (n := 2#5) (d := 2#5) (by decide)
    (by decide) (by decide +kernel) hC12 fun Z6 hZ6 => ?_
  simp only [AesGcmAllFw.upd_apply, BitVec.reduceEq, if_false, if_true] at hZ6
  have z6 : leBytes 16 Z6 = outBlk c.key c.icb c.x (k + 6) := by
    rw [hZ6]; exact (xor_out c (k + 6) hX6 o6).2
  refine st_last hcpu c hE hrun (a := 106) (t := 2#5) (by decide) (by decide)
    (by decide +kernel) hC12 hS12 (by omega)
    (by simp only [AesGcmAllFw.upd_apply, BitVec.reduceEq, if_false, if_true]; exact z6)
    fun r13 m13 h13 hm13 hC13 => ?_
  refine hexit _ _ _ _ ⟨?_, ?_, by rw [show c.n = k + 6 + 1 by omega]; exact hm13⟩ hC13
  · rw [h13 _ (by decide) (by decide), hr0 _ (by decide), hM.regs.x14]
  · intro g a b
    have n0 : g ≠ 0#5 := fun e => by subst e; simp at a
    have n1 : g ≠ 1#5 := fun e => by subst e; simp at a
    have n2 : g ≠ 2#5 := fun e => by subst e; simp at a
    rw [h13 g n0 n1, hr0 g n2, hM.regs.high g a b]

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainT4
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: the 8-block store (`0x1158`-`0x1248`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197 AesGcmDebian.Sp80038D

variable {cpu : V2.Cpu}

/-- `subs x2, x2, #8`, `b.lo`, then the full case or (`add x2, x2, #8`) the tail. -/
theorem big_store_pf (hcpu : CpuHas Bits cpu) (c : Run) (hE : EnvOk c.pl c.ex) {sb : State}
    (hrun : sb.status = .Running) {k : Nat} {r : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hC : (P c.pl c.ex).CodeLoaded m)
    (hM : BigMid c k r v m) {Q : State → Prop}
    (hloop : ∀ (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
      (v' : BitVec 5 → BitVec 128), BigInv c (k + 8) r' v' m' → (P c.pl c.ex).CodeLoaded m' →
      Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl 128) r' c.T ps' m' v') Q)
    (hexit : ∀ (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
      (v' : BitVec 5 → BitVec 128), BigExit c r' m' → (P c.pl c.ex).CodeLoaded m' →
      Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl 428) r' c.T ps' m' v') Q) :
    Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl 184) r c.T ps m v) Q := by
  have hk := hM.hk
  have hn := c.hn
  have hR := hM.regs
  -- 46: subs x2, x2, #8
  refine Reach.mk hrun (ft hE hC 46 (by decide) (by decide)
    (.addSubImm .W64 .SUBS (.gpr 2#5) (.gpr 2#5) 8#12 false) (by decide +kernel)) ?_
  rw [E8.ex_subs_imm 2#5 2#5 (by decide) (by decide), Af4, hR.x2]
  -- 47: b.lo
  refine Reach.mk hrun (ft hE hC 47 (by decide) (by decide)
    (.bCond .CC 0x74#64) (by decide +kernel)) ?_
  rw [ex_bcond, lo_nk c k 8 (by omega)]
  by_cases hlt : c.n - k < 8
  · rw [decide_eq_true hlt, if_pos rfl, show 184 + 4 = 188 from rfl, af_lo]
    -- 76: add x2, x2, #8
    refine Reach.mk hrun (ft hE hC 76 (by decide) (by decide)
      (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 2#5) 8#12 false) (by decide +kernel)) ?_
    rw [ex_add_imm 2#5 2#5 (by decide) (by decide), Af4]
    refine big_tail hcpu c hE hrun hC hM hlt (fun g hg => ?_) ?_ ?_ ?_ hexit
    · rw [AesGcmAllFw.upd_ne _ _ hg, AesGcmAllFw.upd_ne _ _ hg]
    · rw [AesGcmAllFw.upd_same, AesGcmAllFw.upd_same, BitVec.sub_add_cancel]
    · rw [AesGcmAllFw.upd_ne _ _ (by decide), AesGcmAllFw.upd_ne _ _ (by decide)]; exact hR.x0
    · rw [AesGcmAllFw.upd_ne _ _ (by decide), AesGcmAllFw.upd_ne _ _ (by decide)]; exact hR.x1
  · rw [decide_eq_false hlt, if_neg Bool.false_ne_true, Af4]
    refine big_full hcpu c hE hrun hC hM (by omega) (fun g hg => ?_) ?_ ?_ ?_ ?_ hloop hexit
    · rw [AesGcmAllFw.upd_ne _ _ hg]
    · rw [AesGcmAllFw.upd_same]
      apply BitVec.eq_of_toNat_eq
      simp
      omega
    · rw [ne_cmp]
      apply decide_eq_decide.mpr
      constructor
      · intro h e
        apply h
        apply BitVec.eq_of_toNat_eq
        rw [toNat_nk]
        simp
        omega
      · intro h e
        apply h
        have := congrArg BitVec.toNat e
        rw [toNat_nk] at this
        simp at this
        omega
    · rw [AesGcmAllFw.upd_ne _ _ (by decide)]; exact hR.x0
    · rw [AesGcmAllFw.upd_ne _ _ (by decide)]; exact hR.x1

end AesGcmDebianAll.Bs.Main
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MainBP
/-! # `ossl_bsaes_ctr32_encrypt_blocks`: the Blueprint

The contract `publicOk_ossl_bsaes_ctr32_encrypt_blocks` (as `ctr32_ok`) assembled from the
machine segments (stubs), `_bsaes_key_convert` (`kc_reach_stub`, stand-in for `KC.kc_reach`),
the proved `_bsaes_encrypt8_alt` (`E8.e8_reach`) and its model's correctness (`e8run_correct`),
and the proved contract of `AES_encrypt` (`publicOk_AES_encrypt`) through `call_internal`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.Bs.Main

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian AesGcmDebian.Fips197
  AesGcmDebian.Sp80038D

variable {cpu : V2.Cpu}

/-! ## Stubs -/

/-- (machine, proved in `MainE4`; `0x1120`-`0x1154`): the eight counters `k … k+7` in `v0`-`v7`, `v15` advanced
by 8, `x9 = sp + 16`, `v9 = M0SR`, `v8 = [sp]`, `x10 = nr`, `x11 = _bsaes_consts + 0x40`, then
`bl _bsaes_encrypt8_alt`. -/
theorem big_head (hcpu : CpuHas Bits cpu) (c : Run) (hE : EnvOk c.pl c.ex) {sb : State}
    (hrun : sb.status = .Running) {k : Nat} {r : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hC : (P c.pl c.ex).CodeLoaded m)
    (hI : BigInv c k r v m) {Q : State → Prop}
    (h : ∀ (r' : BitVec 5 → BitVec 64) (ps' : PState) (v' : BitVec 5 → BitVec 128),
      BigRegs c k r' → r' 9#5 = c.T + 16#64 → r' 10#5 = BitVec.ofNat 64 c.nr →
      r' 11#5 = cst c.pl + 64#64 → r' 30#5 = Af c.pl 184 →
      (∀ q, q < 8 → v' (BitVec.ofNat 5 q) = c.ctrv (k + q)) →
      v' 8#5 = rv32 (rv32 (c.C 0)) → v' 9#5 = cM0SR →
      v' 11#5 = lane 1 → v' 12#5 = lane 2 → v' 13#5 = lane 3 → v' 14#5 = lane 4 →
      v' 15#5 = c.ctrv (k + 8) →
      Reach cpu (P c.pl c.ex) (mkS sb (c.pl.base + BitVec.ofNat 64 E8off) r' c.T ps' m v') Q) :
    Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl 128) r c.T ps m v) Q :=
  big_head_pf hcpu c hE hrun hC hI h

/-- (machine, proved in `MainT4`; `0x1158`-`0x1248`): `subs x2, x2, #8`; eight blocks XORed and stored and
back to the loop head (or to the exit when exactly 8 were left), or the 1-7 block tail and the
exit. -/
theorem big_store (hcpu : CpuHas Bits cpu) (c : Run) (hE : EnvOk c.pl c.ex) {sb : State}
    (hrun : sb.status = .Running) {k : Nat} {r : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hC : (P c.pl c.ex).CodeLoaded m)
    (hM : BigMid c k r v m) {Q : State → Prop}
    (hloop : ∀ (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
      (v' : BitVec 5 → BitVec 128), BigInv c (k + 8) r' v' m' → (P c.pl c.ex).CodeLoaded m' →
      Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl 128) r' c.T ps' m' v') Q)
    (hexit : ∀ (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
      (v' : BitVec 5 → BitVec 128), BigExit c r' m' → (P c.pl c.ex).CodeLoaded m' →
      Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl 428) r' c.T ps' m' v') Q) :
    Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl 184) r c.T ps m v) Q := by
  exact big_store_pf hcpu c hE hrun hC hM hloop hexit

/-- STUB (machine, `0x124c`-`0x1274`): the key area wiped 32 bytes at a time up to `x14`,
`d8`-`d15`, `x29`, `x30` restored, `sp` back, `ret`. -/
theorem big_exit (hcpu : CpuHas Bits cpu) (c : Run) (hE : EnvOk c.pl c.ex) {sb : State}
    (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (hC : (P c.pl c.ex).CodeLoaded m) (hX : BigExit c r m)
    {Q : State → Prop} (hQ : Fin c Q) :
    Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl 428) r c.T ps m v) Q := by
  exact big_exit_pf hcpu c hE hrun hC hX hQ

/-- (memory, proved in `MainMem`): the bit-sliced keys and the last key are readable at `T + 16`. -/
theorem kimg_reads (c : Run) {m : Memory} {k : Nat} (hm : c.Mem m k (bigStack c)) :
    E8.Rd m (c.T + 16#64) ((c.nr - 1) * 128 + 16) ∧
    (∀ i j, 1 ≤ i → i < c.nr → j < 8 →
      m.read128 (c.T + 16#64 + BitVec.ofNat 64 (128 * (i - 1) + 16 * j)) = kplane (c.C i) j) ∧
    m.read128 (c.T + 16#64 + BitVec.ofNat 64 (128 * (c.nr - 1))) =
      rep8 0x63#8 ^^^ rv32 (c.C c.nr) :=
  kimg_reads_pf c hm

/-- (memory, proved in `MainMem`): `SR` and `SRM0` of `_bsaes_consts` (offsets `0x40`, `0x50`). -/
theorem consts_reads (c : Run) {m : Memory} {k : Nat} {G : SepProp} (hm : c.Mem m k G) :
    E8.Rd m (cst c.pl + 64#64) 32 ∧ m.read128 (cst c.pl + 64#64) = cSR ∧
    m.read128 (cst c.pl + 64#64 + 16#64) = cSRM0 :=
  consts_reads_pf c hm

/-- (math, proved in `MainMath`): a C-format key schedule's round keys, as `ldr q` loads them. -/
theorem ksC_eq {key ks : List (BitVec 8)} (h : KeySchedOkC key ks) (i : Nat)
    (hi : i ≤ rounds key.length) : ksC ks i = rv32 (vOfBytes (rk key i)) :=
  ksC_eq_pf h i hi

/-- (math, proved in `MainMath`): `REV32` is an involution. -/
theorem rv32_rv32 (v : BitVec 128) : rv32 (rv32 v) = v :=
  rv32_rv32_pf v

/-- (math, proved in `MainMath`): the 8-block path's counter registers are the `REV32` form of `inc32^j icb`. -/
theorem ctrv_eq (c : Run) (j : Nat) :
    c.ctrv j = rv32 (vOfBytes (bytesOfBlock (incN j c.icb))) :=
  ctrv_eq_pf c j

/-- (model, proved in `MainMath`): `_bsaes_encrypt8_alt` leaves `v11`-`v15` alone. -/
theorem e8run_keep (nr : Nat) (V : VF) (K : Nat → Nat → BitVec 128) (sr srm0 kl : BitVec 128)
    (i : Nat) (h1 : 11 ≤ i) (h2 : i ≤ 15) : e8run nr V K sr srm0 kl i = V i :=
  e8run_keep_pf nr V K sr srm0 kl i h1 h2

/-! ## Assembly -/

theorem bytesOfBlock_length (v : BitVec 128) : (bytesOfBlock v).length = 16 := by
  simp [bytesOfBlock]

theorem outReg_lt (q : Nat) (hq : q < 8) : outReg q < 8 := by
  interval_cases q <;> decide

theorem nr_cases (c : Run) : c.nr = 10 ∨ c.nr = 12 ∨ c.nr = 14 := by
  have := c.hkey.1; unfold KeyLenOk at this; unfold Run.nr rounds; omega

theorem BigRegs.congr {c : Run} {k : Nat} {r r' : BitVec 5 → BitVec 64} (h : BigRegs c k r)
    (hr : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → r' j = r j) : BigRegs c k r' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr _ (by decide) (by decide) (by decide)]; exact h.x0
  · rw [hr _ (by decide) (by decide) (by decide)]; exact h.x1
  · rw [hr _ (by decide) (by decide) (by decide)]; exact h.x2
  · rw [hr _ (by decide) (by decide) (by decide)]; exact h.x13
  · rw [hr _ (by decide) (by decide) (by decide)]; exact h.x14
  · rw [hr _ (by decide) (by decide) (by decide)]; exact h.x15
  · intro i h1 h2
    have n9 : i ≠ 9#5 := fun e => by subst e; simp at h1
    have n10 : i ≠ 10#5 := fun e => by subst e; simp at h1
    have n11 : i ≠ 11#5 := fun e => by subst e; simp at h1
    rw [hr i n9 n10 n11]; exact h.high i h1 h2

/-- One pass of the 8-block loop: the head, `_bsaes_encrypt8_alt`, and the model's correctness. -/
theorem big_pass (hcpu : CpuHas Bits cpu) (c : Run) (hE : EnvOk c.pl c.ex) {sb : State}
    (hrun : sb.status = .Running) {k : Nat} {r : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hC : (P c.pl c.ex).CodeLoaded m)
    (hI : BigInv c k r v m) {Q : State → Prop}
    (h : ∀ (r' : BitVec 5 → BitVec 64) (ps' : PState) (v' : BitVec 5 → BitVec 128),
      BigMid c k r' v' m →
      Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl 184) r' c.T ps' m v') Q) :
    Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl 128) r c.T ps m v) Q := by
  have hN := nr_cases c
  have hkey := c.hkey
  obtain ⟨hR9, hK, hkl⟩ := kimg_reads c hI.mem
  obtain ⟨hR11, hsr, hsrm0⟩ := consts_reads c hI.mem
  refine big_head hcpu c hE hrun hC hI fun r' ps' v' hregs h9 h10 h11 h30 hv hv8 hv9 hv11 hv12
    hv13 hv14 hv15 => ?_
  refine E8.e8_reach hcpu hE (s := mkS sb (c.pl.base + BitVec.ofNat 64 E8off) r' c.T ps' m v')
    hrun hC rfl (nr := c.nr) (by omega) (by omega) h10
    (K := fun i j => kplane (rv32 (vOfBytes (rk c.key i))) j) (sr := cSR) (srm0 := cSRM0)
    (kl := vOfBytes (rk c.key c.nr) ^^^ rep8 0x63#8) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show E8.Rd m (r' 9#5) _
    rw [h9]; exact hR9
  · intro i j h1 h2 hj
    show m.read128 (r' 9#5 + _) = _
    rw [h9, hK i j h1 h2 hj, Run.C, ksC_eq hkey i (by unfold Run.nr at h2; omega)]
  · show m.read128 (r' 9#5 + _) = _
    rw [h9, hkl, Run.C, ksC_eq hkey c.nr le_rfl, rv32_rv32, BitVec.xor_comm]
  · show E8.Rd m (r' 11#5) 32
    rw [h11]; exact hR11
  · show m.read128 (r' 11#5) = cSR
    rw [h11]; exact hsr
  · show m.read128 (r' 11#5 + 16#64) = cSRM0
    rw [h11]; exact hsrm0
  intro r'' ps'' e9 e10 e11 hrest
  have hregs' : BigRegs c k r'' := hregs.congr hrest
  have hb : ∀ q, q < 8 → (bytesOfBlock (incN (k + q) c.icb)).length = 16 :=
    fun q _ => bytesOfBlock_length _
  have hV : ∀ q, q < 8 → (fun n => v' (BitVec.ofNat 5 n)) q =
      rv32 (vOfBytes (bytesOfBlock (incN (k + q) c.icb))) := by
    intro q hq; show v' _ = _; rw [hv q hq, ctrv_eq]
  have hV8 : (fun n => v' (BitVec.ofNat 5 n)) 8 = rv32 (vOfBytes (rk c.key 0)) := by
    show v' 8#5 = _; rw [hv8, rv32_rv32, Run.C, ksC_eq hkey 0 (by omega)]
  have hV9 : (fun n => v' (BitVec.ofNat 5 n)) 9 = cM0SR := hv9
  have hcor := e8run_correct_bs c.key hkey.1 (fun q => bytesOfBlock (incN (k + q) c.icb)) hb
    (fun n => v' (BitVec.ofNat 5 n)) hV hV8 hV9
  have keep : ∀ i : Nat, 11 ≤ i → i ≤ 15 →
      E8.lift (e8run c.nr (fun n => v' (BitVec.ofNat 5 n))
        (fun i j => kplane (rv32 (vOfBytes (rk c.key i))) j) cSR cSRM0
        (vOfBytes (rk c.key c.nr) ^^^ rep8 0x63#8)) (BitVec.ofNat 5 i) = v' (BitVec.ofNat 5 i) := by
    intro i h1 h2
    show e8run _ _ _ _ _ _ (BitVec.ofNat 5 i).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), e8run_keep _ _ _ _ _ _ _ h1 h2]
  have e30 : (mkS sb (c.pl.base + BitVec.ofNat 64 E8off) r' c.T ps' m v').regs.regs 30#5 =
      Af c.pl 184 := h30
  rw [e30]
  refine Reach.congr (s' := mkS sb (Af c.pl 184) r'' c.T ps'' m
    (E8.lift (e8run c.nr (fun n => v' (BitVec.ofNat 5 n))
        (fun i j => kplane (rv32 (vOfBytes (rk c.key i))) j) cSR cSRM0
        (vOfBytes (rk c.key c.nr) ^^^ rep8 0x63#8)))) rfl ?_
  refine h r'' ps'' _ ⟨hI.hk, hregs', ?_, ?_, ?_, ?_, ?_, ?_, hI.mem⟩
  · intro q hq
    have := hcor q hq
    show bytesOf (e8run _ _ _ _ _ _ (BitVec.ofNat 5 (outReg q)).toNat) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := outReg_lt q hq; omega)]
    exact this
  · rw [keep 11 (by omega) (by omega)]; exact hv11
  · rw [keep 12 (by omega) (by omega)]; exact hv12
  · rw [keep 13 (by omega) (by omega)]; exact hv13
  · rw [keep 14 (by omega) (by omega)]; exact hv14
  · rw [keep 15 (by omega) (by omega)]; exact hv15

/-- The 8-block loop, from its head to the return. -/
theorem big_loop_bs_oai (hcpu : CpuHas Bits cpu) (c : Run) (hE : EnvOk c.pl c.ex) {Q : State → Prop}
    (hQ : Fin c Q) : ∀ (d k : Nat) (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState)
      (m : Memory) (v : BitVec 5 → BitVec 128), c.n - k = d → sb.status = .Running →
      (P c.pl c.ex).CodeLoaded m → BigInv c k r v m →
      Reach cpu (P c.pl c.ex) (mkS sb (Af c.pl 128) r c.T ps m v) Q := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro k sb r ps m v hd hrun hC hI
    refine big_pass hcpu c hE hrun hC hI fun r' ps' v' hM => ?_
    refine big_store hcpu c hE hrun hC hM (fun r2 ps2 m2 v2 hI2 hC2 => ?_)
      (fun r2 ps2 m2 v2 hX hC2 => big_exit hcpu c hE hrun hC2 hX hQ)
    have := hI.hk
    exact ih (c.n - (k + 8)) (by omega) (k + 8) sb r2 ps2 m2 v2 rfl hrun hC2 hI2

end AesGcmDebianAll.Bs.Main
end

theorem solution : type_of% @AesGcmDebianAll.Bs.Main.big_loop_bs_oai := @AesGcmDebianAll.Bs.Main.big_loop_bs_oai
