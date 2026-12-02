-- Prove2me | solution 1 for AesGcmDebianAll.publicOk_gcm_init_v8
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:10:14.401894+00:00
-- url     : https://prove2.me/submissions/72942105-e1fb-40e8-b6a1-ae9cbf833f05

import Definitions.hex_43.hex_6e.Def_AesGcmDebianAll_Cpu
import Definitions.hex_6f.hex_9e.Def_AesGcmDebianAll_Math
import Definitions.hex_20.hex_68.Def_AesGcmDebianAll_PlacedObj
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ComputeDegree
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Theorems.hex_b7.hex_93.Thm_AesGcmDebian_montReduce_clmul_twist_eq_mul

section
section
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

@[simp]
theorem union_empty_left (h : Heap) : Heap.empty.union h = h := by
  cases h; rfl

@[simp]
theorem union_empty_right (h : Heap) : h.union Heap.empty = h := by
  apply Heap.ext
  · funext a; dsimp [union, empty]; cases h.phys a <;> rfl
  · funext γ k; dsimp [union, empty]; cases h.auth γ k <;> rfl
  · funext γ k; dsimp [union, empty]; cases h.frag γ k <;> rfl
  · funext a; dsimp [union, empty]; cases h.mapped a <;> rfl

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
end

section
section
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

/-- `h` with the cell at `x` replaced by `c`. -/
def upd (h : Heap) (x : BitVec 64) (c : HeapCell) : Heap :=
  { h with phys := fun y => if y = x then some c else h.phys y }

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

/-- Unpack a 64-bit word into its 8 little-endian bytes. -/
def unpack64 (v : BitVec 64) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
   v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]

@[simp] theorem unpack64_length (v : BitVec 64) : (unpack64 v).length = 8 := rfl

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
end

section
section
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
end

section
section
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
end

section
section
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AesGcmAllFw


open Arm64

def upd {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : BitVec 5 → α :=
  fun j => if j = i then v else r j

@[simp] theorem upd_same {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : upd r i v i = v := by
  simp [upd]

/-- `upd` at literal indices: `simp` decides the index comparison. -/
@[simp] theorem upd_apply {α : Type} (r : BitVec 5 → α) (i j : BitVec 5) (v : α) :
    upd r i v j = if j = i then v else r j := rfl

def mkS (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) : State :=
  { s0 with pc := pc, regs := ⟨r⟩, sp := sp, pstate := ps, mem := m, vregs := ⟨v⟩ }

section
variable (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
  (m : Memory) (v : BitVec 5 → BitVec 128)

@[simp] theorem mkS_pc : (mkS s0 pc r sp ps m v).pc = pc := rfl
@[simp] theorem mkS_sp : (mkS s0 pc r sp ps m v).sp = sp := rfl
@[simp] theorem mkS_mem : (mkS s0 pc r sp ps m v).mem = m := rfl
@[simp] theorem mkS_pstate : (mkS s0 pc r sp ps m v).pstate = ps := rfl
@[simp] theorem mkS_status : (mkS s0 pc r sp ps m v).status = s0.status := rfl
@[simp] theorem mkS_spAligned : (mkS s0 pc r sp ps m v).spAligned = ((sp &&& 0b1111#64) == 0#64) := rfl

@[simp] theorem mkS_readGpr (i : BitVec 5) :
    (mkS s0 pc r sp ps m v).readReg64 (.gpr i) = if i = 31#5 then 0#64 else r i := by
  simp [mkS, State.readReg64, RegFile.read]
@[simp] theorem mkS_readSp : (mkS s0 pc r sp ps m v).readReg64 .sp = sp := rfl
@[simp] theorem mkS_readXzr : (mkS s0 pc r sp ps m v).readReg64 .xzr = 0#64 := rfl

@[simp] theorem mkS_writeGpr (i : BitVec 5) (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 (.gpr i) x =
      mkS s0 pc (if i = 31#5 then r else upd r i x) sp ps m v := by
  by_cases h : i = 31#5
  · simp [mkS, State.writeReg64, h]
  · simp [mkS, State.writeReg64, h, RegFile.write]; rfl
@[simp] theorem mkS_writeSp (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .sp x = mkS s0 pc r x ps m v := rfl
@[simp] theorem mkS_writeXzr (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .xzr x = mkS s0 pc r sp ps m v := rfl

@[simp] theorem mkS_advancePC : (mkS s0 pc r sp ps m v).advancePC = mkS s0 (pc + 4#64) r sp ps m v := rfl
@[simp] theorem mkS_setPC (q : BitVec 64) : (mkS s0 pc r sp ps m v).setPC q = mkS s0 q r sp ps m v := rfl
@[simp] theorem mkS_setPState (q : PState) :
    (mkS s0 pc r sp ps m v).setPState q = mkS s0 pc r sp q m v := rfl
@[simp] theorem mkS_setMem (q : Memory) : (mkS s0 pc r sp ps m v).setMem q = mkS s0 pc r sp ps q v := rfl

@[simp] theorem mkS_readV (i : BitVec 5) : (mkS s0 pc r sp ps m v).readVReg128 i = v i := rfl
@[simp] theorem mkS_writeV (i : BitVec 5) (x : BitVec 128) :
    (mkS s0 pc r sp ps m v).writeVReg128 i x = mkS s0 pc r sp ps m (upd v i x) := by
  simp only [mkS, State.writeVReg128, VRegFile.write]; rfl

end

theorem mkS_self (s : State) : mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs = s := rfl

end AesGcmAllFw

end
end

section
section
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

/-- `cpu` reports every bit of `bits`. -/
def CpuHas (bits : List V2.HwcapBit) (cpu : V2.Cpu) : Prop := ∀ b ∈ bits, cpu.has b = true

/-- The v2 step of `i` on `cpu` is v1's. -/
def Gate (cpu : V2.Cpu) (i : Instr) : Prop :=
  cpu.hasAll (V2.baseReqs i) = true ∧ ∀ rt, i ≠ Instr.sysReg true V2.midrSysReg rt

theorem Gate.of_has {bits : List V2.HwcapBit} {cpu : V2.Cpu} {i : Instr} (h : CpuHas bits cpu)
    (hs : ∀ b ∈ V2.baseReqs i, b ∈ bits) (hm : ∀ rt, i ≠ Instr.sysReg true V2.midrSysReg rt) :
    Gate cpu i := by
  refine ⟨?_, hm⟩
  simp only [V2.Cpu.hasAll, List.all_eq_true]
  exact fun b hb => h b (hs b hb)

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

def Reach (cpu : V2.Cpu) (p : Program) (s : State) (Q : State → Prop) : Prop :=
  ∃ sf, V2.Steps V2.isa cpu p s sf ∧ Q sf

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
end

section
section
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

abbrev P (pl : Placement) (ex : String → Option (State → State)) : Program :=
  opensslDebianAesGcmAllLib.program pl ex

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

/-- The bytes of the code at offset `F` are the little-endian words `W`. Prove it once per
function (or per segment) by `unfold Slice; decide +kernel`. -/
def Slice (F : Nat) (W : List (BitVec 32)) : Prop :=
  (opensslDebianAesGcmAllPlacedCode.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE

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

theorem fnAddr_of {pl : Placement} {name : String} {off : Nat}
    (h : lookup name opensslDebianAesGcmAllText.symbols = some off) :
    opensslDebianAesGcmAllLib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := by
  simp only [PlacedLib.fnAddr, lib_text, h, Option.getD_some]

end AesGcmAllFw

end
end

section
section
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_hint (k : BitVec 7) :
    execInstWithSvc svc (.hint k) (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_ret :
    execInstWithSvc svc (.ret (.gpr 30#5)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r 30#5) r sp ps m v := by
  simp [execInstWithSvc]

end exec

/-! ## Flags of `cmp` -/

end AesGcmAllFw

end
end

section
section
/-! # Relocated instructions: GOT accesses, `ADRP`+`ADD`, and direct branches

* `got_direct`, `got_load`: the two instructions `adrp xN, :got:sym; ldr xN, [xN, :got_lo12:sym]`,
  relaxed (`gotDirect`) or not, leave in `xN` the symbol's address, respectively the word of the GOT
  slot.
* `adrp_add`: an adjacent `adrp xN, sym; add xN, xN, :lo12:sym` pair, relaxed or not, leaves
  `sym + addend` in `xN`.
* `fetch_adrp`, `fetch_addlo`: the same two relocations when not adjacent.
* `fetch_bl`, `fetch_b`: a relocated `bl sym` / `b sym` branches to `sym`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj AesGcmDebianAll

/-! ## Decoding by masks -/

/-! ## Page arithmetic -/

/-! ## The patched words decode -/

/-! ## Relocation entries of the block -/

/-! ## Branches -/

/-! ## `ADRP` and `ADD :lo12:`, not adjacent -/

/-! ## The adjacent `ADRP`+`ADD` pair -/

/-! ## GOT accesses -/

end AesGcmAllFw

end
end

section
section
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

/-! ## Reading -/

/-- The bytes at `a` are `bs`, readable and not lazily freed. -/
def Readable (m : Memory) (a : BitVec 64) (bs : List (BitVec 8)) : Prop :=
  ∀ (j : Nat) (hj : j < bs.length), m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧
    (m.perm (a + BitVec.ofNat 64 j)).r = true ∧ m.isLazyFree (a + BitVec.ofNat 64 j) = false

theorem readable_of_rw {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) : Readable m a bs := by
  intro j hj
  obtain ⟨h1, h2, h3⟩ := sat_bytes_read hs j hj
  exact ⟨h1, by rw [h2]; rfl, h3⟩

theorem readable_of_ro {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ᵣ bs) ∗ F) : Readable m a bs :=
  fun j hj => sat_bytesRO_read hs j hj

theorem readable_of_bytesIn {m : Memory} {ro : Bool} {a : BitVec 64} {bs : List (BitVec 8)}
    {F : SepProp} (hs : m ⊨ AesGcmDebian.bytesIn ro a bs ∗ F) : Readable m a bs := by
  cases ro
  · exact readable_of_rw hs
  · exact readable_of_ro hs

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

/-- `bs` with `new` written over it at offset `off`. -/
def splice (bs : List (BitVec 8)) (off : Nat) (new : List (BitVec 8)) : List (BitVec 8) :=
  bs.take off ++ new ++ bs.drop (off + new.length)

theorem splice_length (bs new : List (BitVec 8)) (off : Nat) (h : off + new.length ≤ bs.length) :
    (splice bs off new).length = bs.length := by
  simp [splice]; omega

theorem unpack64_eq_leBytes (v : BitVec 64) : unpack64 v = leBytes 8 v := by
  simp [unpack64, leBytes, List.range_succ]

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

end AesGcmAllFw

end
end

section
section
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

namespace AesGcmAllFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj AesGcmDebianAll VerifiedLibraries.Musl

/-! ## Judgments -/

/-- The goal of a run: the final state of the subroutine entered at `s0`. -/
def Done {α : Type} (pl : Placement) (spec : Spec α) (x : α) (R : SepProp) (s0 sf : State) : Prop :=
  Returned s0 sf ∧ CallingConventionPreserved s0 sf ∧
    (sf.mem ⊨ spec.post x s0 sf ∗ roData pl ∗ R)

theorem internalOk_of {α : Type} {name : String} {spec : V2.Cpu → Placement → Spec α} (off : Nat)
    (hsym : lookup name opensslDebianAesGcmAllText.symbols = some off)
    (hmem : name ∈ opensslDebianAesGcmAllText.symbols.map Prod.fst)
    (h : ∀ (cpu : V2.Cpu) (pl : Placement) (ex : String → Option (State → State)), EnvOk pl ex →
      ∀ (x : α) (R : SepProp) (s0 : State), s0.pc = pl.base + BitVec.ofNat 64 off →
        s0.status = .Running →
        (s0.mem ⊨ (spec cpu pl).pre x s0 ∗ roData pl ∗ R) →
        (s0.sp &&& 0b1111#64) = 0#64 → (P pl ex).CodeLoaded s0.mem →
        Reach cpu (P pl ex) s0 (Done pl (spec cpu pl) x R s0)) :
    internalOk name spec := by
  refine ⟨hmem, fun cpu pl ex hE => ?_⟩
  unfold V2.subroutine_ok
  intro x R s0 hpc hrun hpre hal
  unfold V2.reaches_outcome
  intro hCL
  have hpre' : s0.mem ⊨ (spec cpu pl).pre x s0 ∗ roData pl ∗ R := by
    have h1 : s0.mem ⊨ (UserSpace.within ((spec cpu pl).pre x s0 ∗ roData pl)) ∗ R := hpre
    have h2 := sat_sep_mono h1 (show UserSpace.within ((spec cpu pl).pre x s0 ∗ roData pl) ⊢
      ((spec cpu pl).pre x s0 ∗ roData pl) from
        SepProp.entails_iff.mpr fun _ hh => hh.1)
    exact Satisfies.of_eq h2 (by simp only [sepConj_assoc])
  obtain ⟨sf, hst, hr, hcc, hpost⟩ := h cpu pl ex hE x R s0 (by rw [hpc, fnAddr_of hsym]) hrun hpre'
    (by simpa [State.spAligned] using hal) hCL
  exact ⟨sf, hst, Or.inl ⟨hr, hcc, Satisfies.of_eq hpost (by simp only [UserSpace.Spec.within, withData, sepConj_assoc])⟩⟩

theorem publicOk_of {α : Type} {name : String} {spec : V2.Cpu → Placement → Spec α} (off : Nat)
    (hexp : name ∈ opensslDebianAesGcmAllLib.exports)
    (hsym : lookup name opensslDebianAesGcmAllText.symbols = some off)
    (hmem : name ∈ opensslDebianAesGcmAllText.symbols.map Prod.fst)
    (h : ∀ (cpu : V2.Cpu) (pl : Placement) (ex : String → Option (State → State)), EnvOk pl ex →
      ∀ (x : α) (R : SepProp) (s0 : State), s0.pc = pl.base + BitVec.ofNat 64 off →
        s0.status = .Running →
        (s0.mem ⊨ (spec cpu pl).pre x s0 ∗ roData pl ∗ R) →
        (s0.sp &&& 0b1111#64) = 0#64 → (P pl ex).CodeLoaded s0.mem →
        Reach cpu (P pl ex) s0 (Done pl (spec cpu pl) x R s0)) :
    publicOk name spec :=
  ⟨hexp, internalOk_of off hsym hmem h⟩

/-! ## Calls -/

/-! ## Hooks -/

end AesGcmAllFw

end
end

section
section
/-! The capabilities this proof assumes of the CPU, as an instance. -/

set_option autoImplicit false

namespace AesGcmGhAllX

open Arm64 AesGcmAllFw

class HasBits (cpu : Arm64.V2.Cpu) : Prop where
  h : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.PMULL] cpu

end AesGcmGhAllX

end
end

section
section
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj

/-- Low 64 bits. -/
def lo (v : BitVec 128) : BitVec 64 := v.extractLsb' 0 64
/-- High 64 bits. -/
def hi (v : BitVec 128) : BitVec 64 := v.extractLsb' 64 64
/-- The `PMULL` product. -/
def pm (a b : BitVec 64) : BitVec 128 := polyMul 64 a b

theorem lo_append (a b : BitVec 64) : lo (a ++ b) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem hi_append (a b : BitVec 64) : hi (a ++ b) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [hi, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem hi_lo_self (y : BitVec 128) : hi y ++ lo y = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, hi, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 64
  · simp [h]
  · simp [h, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

theorem trunc64_eq_lo (v : BitVec 128) : v.truncate 64 = lo v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lo, hi]

theorem ext8_eq (vm vn : BitVec 128) : ((vm ++ vn) >>> (8 * 8)).truncate 128 = lo vm ++ hi vn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, lo, hi, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

/-- `EOR Vd.16B, Vn.16B, Vm.16B`. -/
theorem ex_veor (d n k : BitVec 5) :
    execInstWithSvc svc (.simdThreeSame true true 0#2 k 3#5 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v d (v n ^^^ v k)) := by
  rw [← mkS_advancePC, ← mkS_writeV]; rfl

/-- `PMULL Vd.1Q, Vn.1D, Vm.1D`. -/
theorem ex_pmull (d n k : BitVec 5) :
    execInstWithSvc svc (.simdPmull false true k n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v d (pm (lo (v n)) (lo (v k)))) := by
  rw [← mkS_advancePC, ← mkS_writeV]
  simp only [execInstWithSvc, evalPmull, trunc64_eq_lo, pm]; rfl

/-- `PMULL2 Vd.1Q, Vn.2D, Vm.2D`. -/
theorem ex_pmull2 (d n k : BitVec 5) :
    execInstWithSvc svc (.simdPmull true true k n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v d (pm (hi (v n)) (hi (v k)))) := by
  rw [← mkS_advancePC, ← mkS_writeV]
  simp only [execInstWithSvc, evalPmull, pm, hi]; rfl

/-- `EXT Vd.16B, Vn.16B, Vm.16B, #i`. -/
theorem ex_ext (d n k : BitVec 5) (i : BitVec 4) :
    execInstWithSvc svc (.simdExt true k i n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m
        (upd v d (((v k ++ v n) >>> (i.toNat * 8)).truncate 128)) := by
  rw [← mkS_advancePC, ← mkS_writeV]
  simp [execInstWithSvc]

/-- `EXT Vd.16B, Vn.16B, Vm.16B, #8`: the high half of `Vn` under the low half of `Vm`. -/
theorem ex_ext8 (d n k : BitVec 5) :
    execInstWithSvc svc (.simdExt true k 8#4 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v d (lo (v k) ++ hi (v n))) := by
  rw [ex_ext, ← ext8_eq]; rfl

/-! ## Loads and stores of vector registers

`LD1`/`ST1` of 1–4 `Q` registers, without and with post-increment by the transfer size
(`rm = 31`), and `LDR`/`STR`/`LDP`/`STP` of `Q` registers. -/

theorem ex_ld1_1 (sz : BitVec 2) (n k t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canRead (r n) 16 = true) :
    execInstWithSvc svc (.simdLdSt1Multi true true sz 1 (.gpr n) false k t) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v t (m.read128 (r n))) := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdLoadRegs, Memory.readSimdSized,
    hn, hc]

theorem ex_st1_1_post (sz : BitVec 2) (n t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canWrite (r n) 16 = true) :
    execInstWithSvc svc (.simdLdSt1Multi false true sz 1 (.gpr n) true 31#5 t)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + 16#64)) sp ps (m.write128 (r n) (v t)) v := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdStoreRegs, Memory.writeSimdSized,
    hn, hc]

theorem ex_st1_2_post (sz : BitVec 2) (n t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canWrite (r n) 32 = true) :
    execInstWithSvc svc (.simdLdSt1Multi false true sz 2 (.gpr n) true 31#5 t)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + 32#64)) sp ps
        ((m.write128 (r n) (v t)).write128 (r n + 16#64) (v (t + 1#5))) v := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdStoreRegs, Memory.writeSimdSized,
    hn, hc]

end exec

end AesGcmAllFw

end
end

section
section
/-! # Instruction lemmas of `gcm_init_v8` / `gcm_ghash_v8` that the framework lacks -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmGhAllX
variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj AesGcmAllFw

def eE1 : BitVec 128 := 0xe1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1#128
def eC2 : BitVec 128 := 0xc200000000000000c200000000000000#128
/-- `USHR Vd.2D, Vn.2D, #63`. -/
def ushr63 (x : BitVec 128) : BitVec 128 := (hi x >>> 63) ++ (lo x >>> 63)
/-- `SHL Vd.2D, Vn.2D, #1`. -/
def shl1 (x : BitVec 128) : BitVec 128 := (hi x <<< 1) ++ (lo x <<< 1)
/-- `DUP Vd.4S, Vn.S[1]`. -/
def dup1 (x : BitVec 128) : BitVec 128 :=
  let w : BitVec 32 := x.extractLsb' 32 32
  w ++ w ++ w ++ w
/-- `SSHR Vd.4S, Vn.4S, #31`. -/
def sshr31 (x : BitVec 128) : BitVec 128 :=
  let f (k : Nat) : BitVec 32 := if x.getLsbD (32 * k + 31) then BitVec.allOnes 32 else 0#32
  f 3 ++ f 2 ++ f 1 ++ f 0
/-- `MOV Vd.D[0], Vn.D[1]`. -/
def ins01 (old n : BitVec 128) : BitVec 128 := hi old ++ hi n
/-- `MOV Vd.D[1], Vn.D[0]`. -/
def ins10 (old n : BitVec 128) : BitVec 128 := lo n ++ lo old

theorem ushr63_raw (x : BitVec 128) :
    mapSimdLanes true 64 x (fun lane => lane >>> 63) = ushr63 x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [ushr63, lo, hi, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft]
  interval_cases i <;> simp [mapSimdLanes, List.range']

theorem shl1_raw (x : BitVec 128) :
    mapSimdLanes true 64 x (fun lane => lane <<< 1) = shl1 x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [shl1, lo, hi, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft]
  interval_cases i <;> simp [mapSimdLanes, List.range']

theorem dup1_raw (x : BitVec 128) :
    mapSimdLanes true 32 0#128 (fun _ => getSimdLane x 32 1) = dup1 x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [dup1, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft]
  interval_cases i <;> simp [mapSimdLanes, getSimdLane, List.range']

theorem sshr_lane (l : BitVec 128) (hl : l < 0x100000000#128) :
    intToSimdLane 32 (aslRShr (simdLaneSInt 32 l) 31 false) =
      if l.getLsbD 31 then 0xffffffff#128 else 0#128 := by
  have hl' : l.toNat < 2 ^ 32 := by rw [BitVec.lt_def] at hl; simpa using hl
  have hm : (l &&& ((1#128 <<< 32) - 1#128)) = l := by
    rw [show ((1#128 <<< 32) - 1#128 : BitVec 128) = BitVec.ofNat 128 (2 ^ 32 - 1) by decide]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hl']
  have hb : l.getLsbD 31 = decide (2 ^ 31 ≤ l.toNat) := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    have : l.toNat / 2 ^ 31 < 2 := by omega
    by_cases h : 2 ^ 31 ≤ l.toNat
    · have : l.toNat / 2 ^ 31 = 1 := by omega
      simp [this]; omega
    · have : l.toNat / 2 ^ 31 = 0 := by omega
      simp [this]; omega
  have hs : simdLaneSInt 32 l =
      if 2 ^ 31 ≤ l.toNat then (l.toNat : Int) - 4294967296 else (l.toNat : Int) := by
    simp only [simdLaneSInt, simdLaneUInt, hm, show (32 : Nat) - 1 = 31 from rfl, hb,
      decide_eq_true_eq, Int.ofNat_eq_natCast]
    rfl
  have ha : ∀ x : Int, aslRShr x 31 false = x / 2147483648 := fun x => rfl
  unfold intToSimdLane
  rw [ha, hs, hb]
  by_cases h : 2 ^ 31 ≤ l.toNat
  · have e : ((l.toNat : Int) - 4294967296) / 2147483648 = -1 := by omega
    simp only [h, decide_true, if_true]
    rw [e]; decide
  · have e : (l.toNat : Int) / 2147483648 = 0 := by omega
    simp only [h, decide_false, Bool.false_eq_true, if_false]
    rw [e]; decide

theorem sshr31_raw (x d : BitVec 128) :
    zipSimdLanes true 32 x d (fun lane acc =>
      let val := simdLaneSInt 32 lane
      let sh := intToSimdLane 32 (aslRShr val 31 false)
      if false then acc + sh else sh) = sshr31 x := by
  unfold zipSimdLanes
  simp only [Bool.false_eq_true, if_false, if_true, Nat.reduceDiv, Id.run]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_one_sub_one, Nat.div_one, List.range', List.forIn_pure_yield_eq_foldl, pure_bind,
    List.foldl_cons, List.foldl_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceMul]
  have key : ∀ k, intToSimdLane 32 (aslRShr (simdLaneSInt 32 (x >>> k &&& ((1#128 <<< 32) - 1#128)))
      31 false) = if x.getLsbD (k + 31) then 0xffffffff#128 else 0#128 := by
    intro k
    have hm : (x >>> k &&& ((1#128 <<< 32) - 1#128)) < 0x100000000#128 := by
      rw [BitVec.lt_def, BitVec.toNat_and,
        show ((1#128 <<< 32) - 1#128 : BitVec 128).toNat = 2 ^ 32 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    rw [sshr_lane _ hm]
    have : (x >>> k &&& ((1#128 <<< 32) - 1#128)).getLsbD 31 = x.getLsbD (k + 31) := by
      rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
        show ((1#128 <<< 32) - 1#128 : BitVec 128).getLsbD 31 = true by decide, Bool.and_true]
    rw [this]
  simp only [key]
  unfold sshr31
  generalize h0 : x.getLsbD (0 + 31) = b0
  generalize h1 : x.getLsbD (32 + 31) = b1
  generalize h2 : x.getLsbD (64 + 31) = b2
  generalize h3 : x.getLsbD (96 + 31) = b3
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.zero_add] at h0 h1 h2 h3 ⊢
  simp only [h0, h1, h2, h3]
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

theorem ins01_raw (old vn : BitVec 128) :
    (old &&& ~~~(((1#128 <<< 64) - 1#128) <<< (0 * 64))) |||
      (getSimdLane vn 64 1) <<< (0 * 64) = ins01 old vn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [ins01, getSimdLane, lo, hi, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem ins10_raw (old vn : BitVec 128) :
    (old &&& ~~~(((1#128 <<< 64) - 1#128) <<< (1 * 64))) |||
      (getSimdLane vn 64 0) <<< (1 * 64) = ins10 old vn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [ins10, getSimdLane, lo, hi, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_movi :
    execInstWithSvc svc (.simdImmShift true false 0x0#4 0x7#3 0x1c#5 0x01#5 0x13#5)
        (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m (upd v 0x13#5 eE1) := by
  rw [← mkS_advancePC, ← mkS_writeV]; rfl

theorem ex_shl57 (hv : v 0x13#5 = eE1) :
    execInstWithSvc svc (.simdImmShift true false 0xf#4 0x1#3 0x0a#5 0x13#5 0x13#5)
        (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m (upd v 0x13#5 eC2) := by
  rw [← mkS_advancePC, ← mkS_writeV,
    show eC2 = mapSimdLanes true 64 eE1 (fun lane => lane <<< 57) by decide +kernel, ← hv]
  rfl

theorem ex_ushr63 (d n : BitVec 5) :
    execInstWithSvc svc (.simdImmShift true true 0x8#4 0x1#3 0x00#5 n d)
        (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m (upd v d (ushr63 (v n))) := by
  rw [← mkS_advancePC, ← mkS_writeV, ← ushr63_raw]; rfl

theorem ex_shl1 (d n : BitVec 5) :
    execInstWithSvc svc (.simdImmShift true false 0x8#4 0x1#3 0x0a#5 n d)
        (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m (upd v d (shl1 (v n))) := by
  rw [← mkS_advancePC, ← mkS_writeV, ← shl1_raw]; rfl

theorem ex_sshr31 (d n : BitVec 5) :
    execInstWithSvc svc (.simdImmShift true false 0x4#4 0x1#3 0x00#5 n d)
        (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m (upd v d (sshr31 (v n))) := by
  rw [← mkS_advancePC, ← mkS_writeV, ← sshr31_raw (v n) (v d)]; rfl

theorem ex_dup1 (d n : BitVec 5) :
    execInstWithSvc svc (.simdInsDup true false 0x0c#5 0x0#4 n d)
        (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m (upd v d (dup1 (v n))) := by
  rw [← mkS_advancePC, ← mkS_writeV, ← dup1_raw]; rfl

theorem ex_ins01 (d n : BitVec 5) :
    execInstWithSvc svc (.simdInsDup true true 0x08#5 0x8#4 n d)
        (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m (upd v d (ins01 (v d) (v n))) := by
  rw [← mkS_advancePC, ← mkS_writeV, ← ins01_raw]; rfl

theorem ex_ins10 (d n : BitVec 5) :
    execInstWithSvc svc (.simdInsDup true true 0x18#5 0x0#4 n d)
        (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m (upd v d (ins10 (v d) (v n))) := by
  rw [← mkS_advancePC, ← mkS_writeV, ← ins10_raw]; rfl

theorem ex_and (d n k : BitVec 5) :
    execInstWithSvc svc (.simdThreeSame true false 0#2 k 3#5 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v d (v n &&& v k)) := by
  rw [← mkS_advancePC, ← mkS_writeV]; rfl

theorem ex_orr (d n k : BitVec 5) :
    execInstWithSvc svc (.simdThreeSame true false 2#2 k 3#5 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v d (v n ||| v k)) := by
  rw [← mkS_advancePC, ← mkS_writeV]; rfl

theorem ex_st1_3_post (sz : BitVec 2) (n t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canWrite (r n) 48 = true) :
    execInstWithSvc svc (.simdLdSt1Multi false true sz 3 (.gpr n) true 31#5 t)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + 48#64)) sp ps
        (((m.write128 (r n) (v t)).write128 (r n + 16#64) (v (t + 1#5))).write128
          (r n + 16#64 + 16#64) (v (t + 1#5 + 1#5))) v := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdStoreRegs, Memory.writeSimdSized,
    hn, hc]

theorem ex_st1_3 (sz : BitVec 2) (n k t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canWrite (r n) 48 = true) :
    execInstWithSvc svc (.simdLdSt1Multi false true sz 3 (.gpr n) false k t)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps
        (((m.write128 (r n) (v t)).write128 (r n + 16#64) (v (t + 1#5))).write128
          (r n + 16#64 + 16#64) (v (t + 1#5 + 1#5))) v := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdStoreRegs, Memory.writeSimdSized,
    hn, hc]

end exec

end AesGcmGhAllX

namespace AesGcmGhAllX
variable {cpu : Arm64.V2.Cpu}
open Arm64 Arm64.Obj AesGcmAllFw

end AesGcmGhAllX

namespace AesGcmGhAllX
variable {cpu : Arm64.V2.Cpu}
open Arm64 Arm64.Obj AesGcmAllFw

section
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

end

end AesGcmGhAllX

end
end

section
section
/-! # The instruction at each address of `gcm_init_v8` and `gcm_ghash_v8` (generated) -/

set_option maxRecDepth 100000
set_option autoImplicit false

namespace AesGcmGhAllX

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]

theorem sl_init : Slice 0x3550 [0xd503245f#32, 0x4c407c31#32, 0x4f07e433#32, 0x4f795673#32, 0x6e114223#32, 0x6f410672#32, 0x4e0c0631#32, 0x6e134250#32, 0x6f410472#32, 0x4f210631#32, 0x4e301e52#32, 0x4f415463#32, 0x6e124252#32, 0x4e311e10#32, 0x4eb21c63#32, 0x6e301c74#32, 0x4c9f7c14#32, 0x6e144290#32, 0x0ef4e280#32, 0x6e341e10#32, 0x4ef4e282#32, 0x0ef0e201#32, 0x6e024011#32, 0x6e221c12#32, 0x6e311c21#32, 0x6e321c21#32, 0x0ef3e012#32, 0x6e084422#32, 0x6e180401#32, 0x6e321c20#32, 0x6e004012#32, 0x0ef3e000#32, 0x6e221e52#32, 0x6e321c16#32, 0x6e1642d1#32, 0x6e361e31#32, 0x6e114215#32, 0x4c9fac15#32, 0x0ef6e280#32, 0x0ef6e2c5#32, 0x4ef6e282#32, 0x4ef6e2c7#32, 0x0ef1e201#32, 0x0ef1e226#32, 0x6e024010#32, 0x6e0740b1#32, 0x6e221c12#32, 0x6e301c21#32, 0x6e271ca4#32, 0x6e311cc6#32, 0x6e321c21#32, 0x0ef3e012#32, 0x6e241cc6#32, 0x0ef3e0a4#32, 0x6e084422#32, 0x6e0844c7#32, 0x6e180401#32, 0x6e1804a6#32, 0x6e321c20#32, 0x6e241cc5#32, 0x6e004012#32, 0x6e0540a4#32, 0x0ef3e000#32, 0x0ef3e0a5#32, 0x6e221e52#32, 0x6e271c84#32, 0x6e321c17#32, 0x6e241cb9#32, 0x6e1742f0#32, 0x6e194331#32, 0x6e1642d2#32, 0x6e371e10#32, 0x6e391e31#32, 0x6e361e52#32, 0x6e114218#32, 0x4c9f6c17#32, 0x0ef7e2c0#32, 0x0ef7e2e5#32, 0x4ef7e2c2#32, 0x4ef7e2e7#32, 0x0ef2e201#32, 0x0ef0e206#32, 0x6e024010#32, 0x6e0740b1#32, 0x6e221c12#32, 0x6e301c21#32, 0x6e271ca4#32, 0x6e311cc6#32, 0x6e321c21#32, 0x0ef3e012#32, 0x6e241cc6#32, 0x0ef3e0a4#32, 0x6e084422#32, 0x6e0844c7#32, 0x6e180401#32, 0x6e1804a6#32, 0x6e321c20#32, 0x6e241cc5#32, 0x6e004012#32, 0x6e0540a4#32, 0x0ef3e000#32, 0x0ef3e0a5#32, 0x6e221e52#32, 0x6e271c84#32, 0x6e321c1a#32, 0x6e241cbc#32, 0x6e1a4350#32, 0x6e1c4391#32, 0x6e1642d2#32, 0x6e3a1e10#32, 0x6e3c1e31#32, 0x6e361e52#32, 0x6e11421b#32, 0x4c9f6c1a#32, 0x0efae2c0#32, 0x0efce2c5#32, 0x4efae2c2#32, 0x4efce2c7#32, 0x0ef2e201#32, 0x0ef2e226#32, 0x6e024010#32, 0x6e0740b1#32, 0x6e221c12#32, 0x6e301c21#32, 0x6e271ca4#32, 0x6e311cc6#32, 0x6e321c21#32, 0x0ef3e012#32, 0x6e241cc6#32, 0x0ef3e0a4#32, 0x6e084422#32, 0x6e0844c7#32, 0x6e180401#32, 0x6e1804a6#32, 0x6e321c20#32, 0x6e241cc5#32, 0x6e004012#32, 0x6e0540a4#32, 0x0ef3e000#32, 0x0ef3e0a5#32, 0x6e221e52#32, 0x6e271c84#32, 0x6e321c1d#32, 0x6e241cbf#32, 0x6e1d43b0#32, 0x6e1f43f1#32, 0x6e3d1e10#32, 0x6e3f1e31#32, 0x6e11421e#32, 0x4c006c1d#32, 0xd65f03c0#32, 0xd503201f#32] := by
  unfold Slice; decide +kernel

theorem nr_init : (opensslDebianAesGcmAllText.relocs.all fun r => decide (r.off < 0x3550 ∨ 0x3550 + 608 ≤ r.off)) = true := by
  unfold opensslDebianAesGcmAllText; decide +kernel

section
variable {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
  (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
include hP hCL

theorem f_3550 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3550) =
    some (Arm64.Instr.hint 0x22#7) :=
  fetch_slice hP hCL sl_init 0 0x3550 (w := 0xd503245f#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3554 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3554) =
    some (Arm64.Instr.simdLdSt1Multi true true 0x3#2 1 (Arm64.Reg.gpr 0x01#5) false 0x00#5 0x11#5) :=
  fetch_slice hP hCL sl_init 1 0x3554 (w := 0x4c407c31#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3558 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3558) =
    some (Arm64.Instr.simdImmShift true false 0x0#4 0x7#3 0x1c#5 0x01#5 0x13#5) :=
  fetch_slice hP hCL sl_init 2 0x3558 (w := 0x4f07e433#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_355c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x355c) =
    some (Arm64.Instr.simdImmShift true false 0xf#4 0x1#3 0x0a#5 0x13#5 0x13#5) :=
  fetch_slice hP hCL sl_init 3 0x355c (w := 0x4f795673#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3560 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3560) =
    some (Arm64.Instr.simdExt true 0x11#5 0x8#4 0x11#5 0x03#5) :=
  fetch_slice hP hCL sl_init 4 0x3560 (w := 0x6e114223#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3564 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3564) =
    some (Arm64.Instr.simdImmShift true true 0x8#4 0x1#3 0x00#5 0x13#5 0x12#5) :=
  fetch_slice hP hCL sl_init 5 0x3564 (w := 0x6f410672#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3568 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3568) =
    some (Arm64.Instr.simdInsDup true false 0x0c#5 0x0#4 0x11#5 0x11#5) :=
  fetch_slice hP hCL sl_init 6 0x3568 (w := 0x4e0c0631#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_356c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x356c) =
    some (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x12#5 0x10#5) :=
  fetch_slice hP hCL sl_init 7 0x356c (w := 0x6e134250#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3570 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3570) =
    some (Arm64.Instr.simdImmShift true true 0x8#4 0x1#3 0x00#5 0x03#5 0x12#5) :=
  fetch_slice hP hCL sl_init 8 0x3570 (w := 0x6f410472#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3574 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3574) =
    some (Arm64.Instr.simdImmShift true false 0x4#4 0x1#3 0x00#5 0x11#5 0x11#5) :=
  fetch_slice hP hCL sl_init 9 0x3574 (w := 0x4f210631#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3578 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3578) =
    some (Arm64.Instr.simdThreeSame true false 0x0#2 0x10#5 0x03#5 0x12#5 0x12#5) :=
  fetch_slice hP hCL sl_init 10 0x3578 (w := 0x4e301e52#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_357c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x357c) =
    some (Arm64.Instr.simdImmShift true false 0x8#4 0x1#3 0x0a#5 0x03#5 0x03#5) :=
  fetch_slice hP hCL sl_init 11 0x357c (w := 0x4f415463#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3580 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3580) =
    some (Arm64.Instr.simdExt true 0x12#5 0x8#4 0x12#5 0x12#5) :=
  fetch_slice hP hCL sl_init 12 0x3580 (w := 0x6e124252#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3584 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3584) =
    some (Arm64.Instr.simdThreeSame true false 0x0#2 0x11#5 0x03#5 0x10#5 0x10#5) :=
  fetch_slice hP hCL sl_init 13 0x3584 (w := 0x4e311e10#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3588 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3588) =
    some (Arm64.Instr.simdThreeSame true false 0x2#2 0x12#5 0x03#5 0x03#5 0x03#5) :=
  fetch_slice hP hCL sl_init 14 0x3588 (w := 0x4eb21c63#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_358c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x358c) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x03#5 0x14#5) :=
  fetch_slice hP hCL sl_init 15 0x358c (w := 0x6e301c74#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3590 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3590) =
    some (Arm64.Instr.simdLdSt1Multi false true 0x3#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x14#5) :=
  fetch_slice hP hCL sl_init 16 0x3590 (w := 0x4c9f7c14#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3594 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3594) =
    some (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x10#5) :=
  fetch_slice hP hCL sl_init 17 0x3594 (w := 0x6e144290#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3598 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3598) =
    some (Arm64.Instr.simdPmull false true 0x14#5 0x14#5 0x00#5) :=
  fetch_slice hP hCL sl_init 18 0x3598 (w := 0x0ef4e280#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_359c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x359c) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x14#5 0x03#5 0x10#5 0x10#5) :=
  fetch_slice hP hCL sl_init 19 0x359c (w := 0x6e341e10#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_35a0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x35a0) =
    some (Arm64.Instr.simdPmull true true 0x14#5 0x14#5 0x02#5) :=
  fetch_slice hP hCL sl_init 20 0x35a0 (w := 0x4ef4e282#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_35a4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x35a4) =
    some (Arm64.Instr.simdPmull false true 0x10#5 0x10#5 0x01#5) :=
  fetch_slice hP hCL sl_init 21 0x35a4 (w := 0x0ef0e201#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_35a8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x35a8) =
    some (Arm64.Instr.simdExt true 0x02#5 0x8#4 0x00#5 0x11#5) :=
  fetch_slice hP hCL sl_init 22 0x35a8 (w := 0x6e024011#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_35ac : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x35ac) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl_init 23 0x35ac (w := 0x6e221c12#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_35b0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x35b0) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl_init 24 0x35b0 (w := 0x6e311c21#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_35b4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x35b4) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl_init 25 0x35b4 (w := 0x6e321c21#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_35b8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x35b8) =
    some (Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl_init 26 0x35b8 (w := 0x0ef3e012#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_35bc : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x35bc) =
    some (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x01#5 0x02#5) :=
  fetch_slice hP hCL sl_init 27 0x35bc (w := 0x6e084422#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_35c0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x35c0) =
    some (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x00#5 0x01#5) :=
  fetch_slice hP hCL sl_init 28 0x35c0 (w := 0x6e180401#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_35c4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x35c4) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x00#5) :=
  fetch_slice hP hCL sl_init 29 0x35c4 (w := 0x6e321c20#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_35c8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x35c8) =
    some (Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl_init 30 0x35c8 (w := 0x6e004012#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_35cc : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x35cc) =
    some (Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_init 31 0x35cc (w := 0x0ef3e000#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_35d0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x35d0) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x12#5 0x12#5) :=
  fetch_slice hP hCL sl_init 32 0x35d0 (w := 0x6e221e52#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_35d4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x35d4) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x00#5 0x16#5) :=
  fetch_slice hP hCL sl_init 33 0x35d4 (w := 0x6e321c16#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_35d8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x35d8) =
    some (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x11#5) :=
  fetch_slice hP hCL sl_init 34 0x35d8 (w := 0x6e1642d1#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_35dc : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x35dc) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x16#5 0x03#5 0x11#5 0x11#5) :=
  fetch_slice hP hCL sl_init 35 0x35dc (w := 0x6e361e31#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_35e0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x35e0) =
    some (Arm64.Instr.simdExt true 0x11#5 0x8#4 0x10#5 0x15#5) :=
  fetch_slice hP hCL sl_init 36 0x35e0 (w := 0x6e114215#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_35e4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x35e4) =
    some (Arm64.Instr.simdLdSt1Multi false true 0x3#2 2 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x15#5) :=
  fetch_slice hP hCL sl_init 37 0x35e4 (w := 0x4c9fac15#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_35e8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x35e8) =
    some (Arm64.Instr.simdPmull false true 0x16#5 0x14#5 0x00#5) :=
  fetch_slice hP hCL sl_init 38 0x35e8 (w := 0x0ef6e280#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_35ec : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x35ec) =
    some (Arm64.Instr.simdPmull false true 0x16#5 0x16#5 0x05#5) :=
  fetch_slice hP hCL sl_init 39 0x35ec (w := 0x0ef6e2c5#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_35f0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x35f0) =
    some (Arm64.Instr.simdPmull true true 0x16#5 0x14#5 0x02#5) :=
  fetch_slice hP hCL sl_init 40 0x35f0 (w := 0x4ef6e282#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_35f4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x35f4) =
    some (Arm64.Instr.simdPmull true true 0x16#5 0x16#5 0x07#5) :=
  fetch_slice hP hCL sl_init 41 0x35f4 (w := 0x4ef6e2c7#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_35f8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x35f8) =
    some (Arm64.Instr.simdPmull false true 0x11#5 0x10#5 0x01#5) :=
  fetch_slice hP hCL sl_init 42 0x35f8 (w := 0x0ef1e201#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_35fc : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x35fc) =
    some (Arm64.Instr.simdPmull false true 0x11#5 0x11#5 0x06#5) :=
  fetch_slice hP hCL sl_init 43 0x35fc (w := 0x0ef1e226#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3600 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3600) =
    some (Arm64.Instr.simdExt true 0x02#5 0x8#4 0x00#5 0x10#5) :=
  fetch_slice hP hCL sl_init 44 0x3600 (w := 0x6e024010#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3604 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3604) =
    some (Arm64.Instr.simdExt true 0x07#5 0x8#4 0x05#5 0x11#5) :=
  fetch_slice hP hCL sl_init 45 0x3604 (w := 0x6e0740b1#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3608 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3608) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl_init 46 0x3608 (w := 0x6e221c12#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_360c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x360c) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl_init 47 0x360c (w := 0x6e301c21#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3610 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3610) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x05#5 0x04#5) :=
  fetch_slice hP hCL sl_init 48 0x3610 (w := 0x6e271ca4#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3614 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3614) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x06#5 0x06#5) :=
  fetch_slice hP hCL sl_init 49 0x3614 (w := 0x6e311cc6#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3618 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3618) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl_init 50 0x3618 (w := 0x6e321c21#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_361c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x361c) =
    some (Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl_init 51 0x361c (w := 0x0ef3e012#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3620 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3620) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x06#5 0x06#5) :=
  fetch_slice hP hCL sl_init 52 0x3620 (w := 0x6e241cc6#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3624 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3624) =
    some (Arm64.Instr.simdPmull false true 0x13#5 0x05#5 0x04#5) :=
  fetch_slice hP hCL sl_init 53 0x3624 (w := 0x0ef3e0a4#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3628 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3628) =
    some (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x01#5 0x02#5) :=
  fetch_slice hP hCL sl_init 54 0x3628 (w := 0x6e084422#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_362c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x362c) =
    some (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x06#5 0x07#5) :=
  fetch_slice hP hCL sl_init 55 0x362c (w := 0x6e0844c7#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3630 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3630) =
    some (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x00#5 0x01#5) :=
  fetch_slice hP hCL sl_init 56 0x3630 (w := 0x6e180401#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3634 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3634) =
    some (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x05#5 0x06#5) :=
  fetch_slice hP hCL sl_init 57 0x3634 (w := 0x6e1804a6#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3638 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3638) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x00#5) :=
  fetch_slice hP hCL sl_init 58 0x3638 (w := 0x6e321c20#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_363c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x363c) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x06#5 0x05#5) :=
  fetch_slice hP hCL sl_init 59 0x363c (w := 0x6e241cc5#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3640 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3640) =
    some (Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl_init 60 0x3640 (w := 0x6e004012#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3644 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3644) =
    some (Arm64.Instr.simdExt true 0x05#5 0x8#4 0x05#5 0x04#5) :=
  fetch_slice hP hCL sl_init 61 0x3644 (w := 0x6e0540a4#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3648 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3648) =
    some (Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_init 62 0x3648 (w := 0x0ef3e000#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_364c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x364c) =
    some (Arm64.Instr.simdPmull false true 0x13#5 0x05#5 0x05#5) :=
  fetch_slice hP hCL sl_init 63 0x364c (w := 0x0ef3e0a5#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3650 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3650) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x12#5 0x12#5) :=
  fetch_slice hP hCL sl_init 64 0x3650 (w := 0x6e221e52#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3654 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3654) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x04#5 0x04#5) :=
  fetch_slice hP hCL sl_init 65 0x3654 (w := 0x6e271c84#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3658 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3658) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x00#5 0x17#5) :=
  fetch_slice hP hCL sl_init 66 0x3658 (w := 0x6e321c17#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_365c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x365c) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x05#5 0x19#5) :=
  fetch_slice hP hCL sl_init 67 0x365c (w := 0x6e241cb9#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3660 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3660) =
    some (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x10#5) :=
  fetch_slice hP hCL sl_init 68 0x3660 (w := 0x6e1742f0#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3664 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3664) =
    some (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x11#5) :=
  fetch_slice hP hCL sl_init 69 0x3664 (w := 0x6e194331#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3668 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3668) =
    some (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x12#5) :=
  fetch_slice hP hCL sl_init 70 0x3668 (w := 0x6e1642d2#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_366c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x366c) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x10#5 0x10#5) :=
  fetch_slice hP hCL sl_init 71 0x366c (w := 0x6e371e10#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3670 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3670) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x19#5 0x03#5 0x11#5 0x11#5) :=
  fetch_slice hP hCL sl_init 72 0x3670 (w := 0x6e391e31#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3674 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3674) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x16#5 0x03#5 0x12#5 0x12#5) :=
  fetch_slice hP hCL sl_init 73 0x3674 (w := 0x6e361e52#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3678 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3678) =
    some (Arm64.Instr.simdExt true 0x11#5 0x8#4 0x10#5 0x18#5) :=
  fetch_slice hP hCL sl_init 74 0x3678 (w := 0x6e114218#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_367c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x367c) =
    some (Arm64.Instr.simdLdSt1Multi false true 0x3#2 3 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x17#5) :=
  fetch_slice hP hCL sl_init 75 0x367c (w := 0x4c9f6c17#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3680 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3680) =
    some (Arm64.Instr.simdPmull false true 0x17#5 0x16#5 0x00#5) :=
  fetch_slice hP hCL sl_init 76 0x3680 (w := 0x0ef7e2c0#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3684 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3684) =
    some (Arm64.Instr.simdPmull false true 0x17#5 0x17#5 0x05#5) :=
  fetch_slice hP hCL sl_init 77 0x3684 (w := 0x0ef7e2e5#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3688 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3688) =
    some (Arm64.Instr.simdPmull true true 0x17#5 0x16#5 0x02#5) :=
  fetch_slice hP hCL sl_init 78 0x3688 (w := 0x4ef7e2c2#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_368c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x368c) =
    some (Arm64.Instr.simdPmull true true 0x17#5 0x17#5 0x07#5) :=
  fetch_slice hP hCL sl_init 79 0x368c (w := 0x4ef7e2e7#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3690 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3690) =
    some (Arm64.Instr.simdPmull false true 0x12#5 0x10#5 0x01#5) :=
  fetch_slice hP hCL sl_init 80 0x3690 (w := 0x0ef2e201#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3694 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3694) =
    some (Arm64.Instr.simdPmull false true 0x10#5 0x10#5 0x06#5) :=
  fetch_slice hP hCL sl_init 81 0x3694 (w := 0x0ef0e206#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3698 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3698) =
    some (Arm64.Instr.simdExt true 0x02#5 0x8#4 0x00#5 0x10#5) :=
  fetch_slice hP hCL sl_init 82 0x3698 (w := 0x6e024010#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_369c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x369c) =
    some (Arm64.Instr.simdExt true 0x07#5 0x8#4 0x05#5 0x11#5) :=
  fetch_slice hP hCL sl_init 83 0x369c (w := 0x6e0740b1#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_36a0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x36a0) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl_init 84 0x36a0 (w := 0x6e221c12#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_36a4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x36a4) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl_init 85 0x36a4 (w := 0x6e301c21#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_36a8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x36a8) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x05#5 0x04#5) :=
  fetch_slice hP hCL sl_init 86 0x36a8 (w := 0x6e271ca4#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_36ac : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x36ac) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x06#5 0x06#5) :=
  fetch_slice hP hCL sl_init 87 0x36ac (w := 0x6e311cc6#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_36b0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x36b0) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl_init 88 0x36b0 (w := 0x6e321c21#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_36b4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x36b4) =
    some (Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl_init 89 0x36b4 (w := 0x0ef3e012#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_36b8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x36b8) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x06#5 0x06#5) :=
  fetch_slice hP hCL sl_init 90 0x36b8 (w := 0x6e241cc6#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_36bc : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x36bc) =
    some (Arm64.Instr.simdPmull false true 0x13#5 0x05#5 0x04#5) :=
  fetch_slice hP hCL sl_init 91 0x36bc (w := 0x0ef3e0a4#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_36c0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x36c0) =
    some (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x01#5 0x02#5) :=
  fetch_slice hP hCL sl_init 92 0x36c0 (w := 0x6e084422#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_36c4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x36c4) =
    some (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x06#5 0x07#5) :=
  fetch_slice hP hCL sl_init 93 0x36c4 (w := 0x6e0844c7#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_36c8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x36c8) =
    some (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x00#5 0x01#5) :=
  fetch_slice hP hCL sl_init 94 0x36c8 (w := 0x6e180401#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_36cc : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x36cc) =
    some (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x05#5 0x06#5) :=
  fetch_slice hP hCL sl_init 95 0x36cc (w := 0x6e1804a6#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_36d0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x36d0) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x00#5) :=
  fetch_slice hP hCL sl_init 96 0x36d0 (w := 0x6e321c20#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_36d4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x36d4) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x06#5 0x05#5) :=
  fetch_slice hP hCL sl_init 97 0x36d4 (w := 0x6e241cc5#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_36d8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x36d8) =
    some (Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl_init 98 0x36d8 (w := 0x6e004012#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_36dc : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x36dc) =
    some (Arm64.Instr.simdExt true 0x05#5 0x8#4 0x05#5 0x04#5) :=
  fetch_slice hP hCL sl_init 99 0x36dc (w := 0x6e0540a4#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_36e0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x36e0) =
    some (Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_init 100 0x36e0 (w := 0x0ef3e000#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_36e4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x36e4) =
    some (Arm64.Instr.simdPmull false true 0x13#5 0x05#5 0x05#5) :=
  fetch_slice hP hCL sl_init 101 0x36e4 (w := 0x0ef3e0a5#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_36e8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x36e8) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x12#5 0x12#5) :=
  fetch_slice hP hCL sl_init 102 0x36e8 (w := 0x6e221e52#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_36ec : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x36ec) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x04#5 0x04#5) :=
  fetch_slice hP hCL sl_init 103 0x36ec (w := 0x6e271c84#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_36f0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x36f0) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x00#5 0x1a#5) :=
  fetch_slice hP hCL sl_init 104 0x36f0 (w := 0x6e321c1a#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_36f4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x36f4) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x05#5 0x1c#5) :=
  fetch_slice hP hCL sl_init 105 0x36f4 (w := 0x6e241cbc#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_36f8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x36f8) =
    some (Arm64.Instr.simdExt true 0x1a#5 0x8#4 0x1a#5 0x10#5) :=
  fetch_slice hP hCL sl_init 106 0x36f8 (w := 0x6e1a4350#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_36fc : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x36fc) =
    some (Arm64.Instr.simdExt true 0x1c#5 0x8#4 0x1c#5 0x11#5) :=
  fetch_slice hP hCL sl_init 107 0x36fc (w := 0x6e1c4391#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3700 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3700) =
    some (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x12#5) :=
  fetch_slice hP hCL sl_init 108 0x3700 (w := 0x6e1642d2#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3704 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3704) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x10#5 0x10#5) :=
  fetch_slice hP hCL sl_init 109 0x3704 (w := 0x6e3a1e10#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3708 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3708) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) :=
  fetch_slice hP hCL sl_init 110 0x3708 (w := 0x6e3c1e31#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_370c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x370c) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x16#5 0x03#5 0x12#5 0x12#5) :=
  fetch_slice hP hCL sl_init 111 0x370c (w := 0x6e361e52#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3710 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3710) =
    some (Arm64.Instr.simdExt true 0x11#5 0x8#4 0x10#5 0x1b#5) :=
  fetch_slice hP hCL sl_init 112 0x3710 (w := 0x6e11421b#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3714 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3714) =
    some (Arm64.Instr.simdLdSt1Multi false true 0x3#2 3 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x1a#5) :=
  fetch_slice hP hCL sl_init 113 0x3714 (w := 0x4c9f6c1a#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3718 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3718) =
    some (Arm64.Instr.simdPmull false true 0x1a#5 0x16#5 0x00#5) :=
  fetch_slice hP hCL sl_init 114 0x3718 (w := 0x0efae2c0#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_371c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x371c) =
    some (Arm64.Instr.simdPmull false true 0x1c#5 0x16#5 0x05#5) :=
  fetch_slice hP hCL sl_init 115 0x371c (w := 0x0efce2c5#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3720 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3720) =
    some (Arm64.Instr.simdPmull true true 0x1a#5 0x16#5 0x02#5) :=
  fetch_slice hP hCL sl_init 116 0x3720 (w := 0x4efae2c2#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3724 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3724) =
    some (Arm64.Instr.simdPmull true true 0x1c#5 0x16#5 0x07#5) :=
  fetch_slice hP hCL sl_init 117 0x3724 (w := 0x4efce2c7#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3728 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3728) =
    some (Arm64.Instr.simdPmull false true 0x12#5 0x10#5 0x01#5) :=
  fetch_slice hP hCL sl_init 118 0x3728 (w := 0x0ef2e201#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_372c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x372c) =
    some (Arm64.Instr.simdPmull false true 0x12#5 0x11#5 0x06#5) :=
  fetch_slice hP hCL sl_init 119 0x372c (w := 0x0ef2e226#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3730 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3730) =
    some (Arm64.Instr.simdExt true 0x02#5 0x8#4 0x00#5 0x10#5) :=
  fetch_slice hP hCL sl_init 120 0x3730 (w := 0x6e024010#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3734 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3734) =
    some (Arm64.Instr.simdExt true 0x07#5 0x8#4 0x05#5 0x11#5) :=
  fetch_slice hP hCL sl_init 121 0x3734 (w := 0x6e0740b1#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3738 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3738) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl_init 122 0x3738 (w := 0x6e221c12#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_373c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x373c) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl_init 123 0x373c (w := 0x6e301c21#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3740 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3740) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x05#5 0x04#5) :=
  fetch_slice hP hCL sl_init 124 0x3740 (w := 0x6e271ca4#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3744 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3744) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x06#5 0x06#5) :=
  fetch_slice hP hCL sl_init 125 0x3744 (w := 0x6e311cc6#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3748 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3748) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl_init 126 0x3748 (w := 0x6e321c21#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_374c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x374c) =
    some (Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl_init 127 0x374c (w := 0x0ef3e012#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3750 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3750) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x06#5 0x06#5) :=
  fetch_slice hP hCL sl_init 128 0x3750 (w := 0x6e241cc6#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3754 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3754) =
    some (Arm64.Instr.simdPmull false true 0x13#5 0x05#5 0x04#5) :=
  fetch_slice hP hCL sl_init 129 0x3754 (w := 0x0ef3e0a4#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3758 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3758) =
    some (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x01#5 0x02#5) :=
  fetch_slice hP hCL sl_init 130 0x3758 (w := 0x6e084422#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_375c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x375c) =
    some (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x06#5 0x07#5) :=
  fetch_slice hP hCL sl_init 131 0x375c (w := 0x6e0844c7#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3760 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3760) =
    some (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x00#5 0x01#5) :=
  fetch_slice hP hCL sl_init 132 0x3760 (w := 0x6e180401#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3764 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3764) =
    some (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x05#5 0x06#5) :=
  fetch_slice hP hCL sl_init 133 0x3764 (w := 0x6e1804a6#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3768 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3768) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x00#5) :=
  fetch_slice hP hCL sl_init 134 0x3768 (w := 0x6e321c20#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_376c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x376c) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x06#5 0x05#5) :=
  fetch_slice hP hCL sl_init 135 0x376c (w := 0x6e241cc5#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3770 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3770) =
    some (Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl_init 136 0x3770 (w := 0x6e004012#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3774 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3774) =
    some (Arm64.Instr.simdExt true 0x05#5 0x8#4 0x05#5 0x04#5) :=
  fetch_slice hP hCL sl_init 137 0x3774 (w := 0x6e0540a4#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3778 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3778) =
    some (Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_init 138 0x3778 (w := 0x0ef3e000#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_377c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x377c) =
    some (Arm64.Instr.simdPmull false true 0x13#5 0x05#5 0x05#5) :=
  fetch_slice hP hCL sl_init 139 0x377c (w := 0x0ef3e0a5#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3780 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3780) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x12#5 0x12#5) :=
  fetch_slice hP hCL sl_init 140 0x3780 (w := 0x6e221e52#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3784 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3784) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x04#5 0x04#5) :=
  fetch_slice hP hCL sl_init 141 0x3784 (w := 0x6e271c84#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3788 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3788) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x00#5 0x1d#5) :=
  fetch_slice hP hCL sl_init 142 0x3788 (w := 0x6e321c1d#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_378c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x378c) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x05#5 0x1f#5) :=
  fetch_slice hP hCL sl_init 143 0x378c (w := 0x6e241cbf#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3790 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3790) =
    some (Arm64.Instr.simdExt true 0x1d#5 0x8#4 0x1d#5 0x10#5) :=
  fetch_slice hP hCL sl_init 144 0x3790 (w := 0x6e1d43b0#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3794 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3794) =
    some (Arm64.Instr.simdExt true 0x1f#5 0x8#4 0x1f#5 0x11#5) :=
  fetch_slice hP hCL sl_init 145 0x3794 (w := 0x6e1f43f1#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_3798 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3798) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x1d#5 0x03#5 0x10#5 0x10#5) :=
  fetch_slice hP hCL sl_init 146 0x3798 (w := 0x6e3d1e10#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_379c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x379c) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x1f#5 0x03#5 0x11#5 0x11#5) :=
  fetch_slice hP hCL sl_init 147 0x379c (w := 0x6e3f1e31#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_37a0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x37a0) =
    some (Arm64.Instr.simdExt true 0x11#5 0x8#4 0x10#5 0x1e#5) :=
  fetch_slice hP hCL sl_init 148 0x37a0 (w := 0x6e11421e#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_37a4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x37a4) =
    some (Arm64.Instr.simdLdSt1Multi false true 0x3#2 3 (Arm64.Reg.gpr 0x00#5) false 0x00#5 0x1d#5) :=
  fetch_slice hP hCL sl_init 149 0x37a4 (w := 0x4c006c1d#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

theorem f_37a8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x37a8) =
    some (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) :=
  fetch_slice hP hCL sl_init 150 0x37a8 (w := 0xd65f03c0#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_init (by decide) (by decide)) (by rfl)

end

section
variable {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
  (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
include hP hCL

end

end AesGcmGhAllX

end
end

section
section
/-! # Small helpers of the walks -/

set_option autoImplicit false

namespace AesGcmGhAllX
variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj AesGcmAllFw

theorem canWrite_slice {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (off n : Nat) (h : off + n ≤ bs.length) :
    m.canWrite (a + BitVec.ofNat 64 off) n = true := by
  refine canWrite_of fun i hi => ?_
  rw [add_add_ofNat]
  exact (sat_bytes_read hs (off + i) (by omega)).2.1

theorem off16 (a : BitVec 64) (x : Nat) :
    a + BitVec.ofNat 64 x + 16#64 = a + BitVec.ofNat 64 (x + 16) := by
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]

theorem off32 (a : BitVec 64) (x : Nat) :
    a + BitVec.ofNat 64 x + 32#64 = a + BitVec.ofNat 64 (x + 32) := by
  rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, add_add_ofNat]

theorem off48 (a : BitVec 64) (x : Nat) :
    a + BitVec.ofNat 64 x + 48#64 = a + BitVec.ofNat 64 (x + 48) := by
  rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, add_add_ofNat]

/-- One more block written after `A`. -/
theorem splice_next (ht A N : List (BitVec 8)) (n : Nat) (hn : A.length = n) :
    splice (A ++ ht.drop n) n N = (A ++ N) ++ ht.drop (n + N.length) := by
  subst hn
  simp only [splice, List.take_left, List.drop_append_of_le_length, List.append_assoc]
  rw [← List.drop_drop]
  rw [show A.length + N.length = A.length + N.length from rfl]
  simp [List.drop_append, List.drop_drop, Nat.add_comm]

end AesGcmGhAllX

namespace AesGcmGhAllX
variable {cpu : Arm64.V2.Cpu}
open AesGcmAllFw
open AesGcmDebian (leBytes)

theorem len_splice {bs : List (BitVec 8)} {n : Nat} (h : bs.length = n) (off : Nat)
    (ho : off + 16 ≤ n) (w : BitVec 128) : (splice bs off (leBytes 16 w)).length = n := by
  rw [splice_length _ _ _ (by rw [leBytes_length, h]; exact ho), h]

end AesGcmGhAllX

namespace AesGcmGhAllX
variable {cpu : Arm64.V2.Cpu}
open Arm64 Arm64.Obj AesGcmAllFw

variable {p : Program} {s0 : State} {b : BitVec 64} {k : Nat} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}
  {i : Instr}

/-- A fall-through instruction. -/
theorem st {r' : BitVec 5 → BitVec 64} {ps' : PState} {m' : Memory} {v' : BitVec 5 → BitVec 128}
    (hrun : s0.status = .Running) (hf : p.fetchMem m (b + BitVec.ofNat 64 k) = some i)
    (he : execInstWithSvc (evalSvc p.svc) i (mkS s0 (b + BitVec.ofNat 64 k) r sp ps m v) =
      mkS s0 (b + BitVec.ofNat 64 k + 4#64) r' sp ps' m' v')
    (h : Reach cpu p (mkS s0 (b + BitVec.ofNat 64 (k + 4)) r' sp ps' m' v') Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu p (mkS s0 (b + BitVec.ofNat 64 k) r sp ps m v) Q :=
  Reach.step hrun hf (he.trans (by rw [pc4])) h hg

/-- A vector write, naming the new value. -/
theorem stv {d : BitVec 5} {x : BitVec 128}
    (hrun : s0.status = .Running) (hf : p.fetchMem m (b + BitVec.ofNat 64 k) = some i)
    (he : execInstWithSvc (evalSvc p.svc) i (mkS s0 (b + BitVec.ofNat 64 k) r sp ps m v) =
      mkS s0 (b + BitVec.ofNat 64 k + 4#64) r sp ps m (upd v d x))
    (h : ∀ w, w = x → Reach cpu p (mkS s0 (b + BitVec.ofNat 64 (k + 4)) r sp ps m (upd v d w)) Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu p (mkS s0 (b + BitVec.ofNat 64 k) r sp ps m v) Q :=
  st hrun hf he (h x rfl) hg

/-- A vector write with an explicit new value. -/
theorem stv' {d : BitVec 5} {x y : BitVec 128}
    (hrun : s0.status = .Running) (hf : p.fetchMem m (b + BitVec.ofNat 64 k) = some i)
    (he : execInstWithSvc (evalSvc p.svc) i (mkS s0 (b + BitVec.ofNat 64 k) r sp ps m v) =
      mkS s0 (b + BitVec.ofNat 64 k + 4#64) r sp ps m (upd v d y))
    (hy : y = x)
    (h : ∀ w, w = x → Reach cpu p (mkS s0 (b + BitVec.ofNat 64 (k + 4)) r sp ps m (upd v d w)) Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu p (mkS s0 (b + BitVec.ofNat 64 k) r sp ps m v) Q :=
  stv hrun hf he (hy ▸ h) hg

theorem stC {r' : BitVec 5 → BitVec 64} {m' : Memory}
    (hrun : s0.status = .Running) (hCL : p.CodeLoaded m)
    (hf : p.fetchMem m (b + BitVec.ofNat 64 k) = some i)
    (he : execInstWithSvc (evalSvc p.svc) i (mkS s0 (b + BitVec.ofNat 64 k) r sp ps m v) =
      mkS s0 (b + BitVec.ofNat 64 k + 4#64) r' sp ps m' v)
    (h : p.CodeLoaded m' → Reach cpu p (mkS s0 (b + BitVec.ofNat 64 (k + 4)) r' sp ps m' v) Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu p (mkS s0 (b + BitVec.ofNat 64 k) r sp ps m v) Q := by
  refine Reach.mkC hrun hCL hf (fun hc => ?_) hg
  rw [he] at hc ⊢
  rw [pc4]
  exact h hc

theorem st1_1_post' {svc : State → State} {pc : BitVec 64} (sz : BitVec 2) (n t : BitVec 5)
    (hn : n ≠ 31#5) {A R : BitVec 64} {w : BitVec 128} (hr : r n = A) (hv : v t = w)
    (hR : A + 16#64 = R) (hc : m.canWrite A 16 = true) :
    execInstWithSvc svc (.simdLdSt1Multi false true sz 1 (.gpr n) true 31#5 t)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n R) sp ps (m.write128 A w) v := by
  subst hr hv hR; exact ex_st1_1_post sz n t hn hc

theorem st1_2_post' {svc : State → State} {pc : BitVec 64} (sz : BitVec 2) (n t : BitVec 5)
    (hn : n ≠ 31#5) {A A2 R : BitVec 64} {w1 w2 : BitVec 128} (hr : r n = A) (hv1 : v t = w1)
    (hv2 : v (t + 1#5) = w2) (h2 : A + 16#64 = A2) (hR : A + 32#64 = R)
    (hc : m.canWrite A 32 = true) :
    execInstWithSvc svc (.simdLdSt1Multi false true sz 2 (.gpr n) true 31#5 t)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n R) sp ps ((m.write128 A w1).write128 A2 w2) v := by
  subst hr hv1 hv2 h2 hR; exact ex_st1_2_post sz n t hn hc

theorem st1_3_post' {svc : State → State} {pc : BitVec 64} (sz : BitVec 2) (n t : BitVec 5)
    (hn : n ≠ 31#5) {A A2 A3 R : BitVec 64} {w1 w2 w3 : BitVec 128} (hr : r n = A)
    (hv1 : v t = w1) (hv2 : v (t + 1#5) = w2) (hv3 : v (t + 1#5 + 1#5) = w3)
    (h2 : A + 16#64 = A2) (h3 : A + 16#64 + 16#64 = A3) (hR : A + 48#64 = R)
    (hc : m.canWrite A 48 = true) :
    execInstWithSvc svc (.simdLdSt1Multi false true sz 3 (.gpr n) true 31#5 t)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n R) sp ps
        (((m.write128 A w1).write128 A2 w2).write128 A3 w3) v := by
  subst hr hv1 hv2 hv3 h2 h3 hR; exact ex_st1_3_post sz n t hn hc

theorem st1_3' {svc : State → State} {pc : BitVec 64} (sz : BitVec 2) (n k t : BitVec 5)
    (hn : n ≠ 31#5) {A A2 A3 : BitVec 64} {w1 w2 w3 : BitVec 128} (hr : r n = A) (hv1 : v t = w1)
    (hv2 : v (t + 1#5) = w2) (hv3 : v (t + 1#5 + 1#5) = w3) (h2 : A + 16#64 = A2)
    (h3 : A + 16#64 + 16#64 = A3) (hc : m.canWrite A 48 = true) :
    execInstWithSvc svc (.simdLdSt1Multi false true sz 3 (.gpr n) false k t)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (((m.write128 A w1).write128 A2 w2).write128 A3 w3) v := by
  subst hr hv1 hv2 hv3 h2 h3; exact ex_st1_3 sz n k t hn hc

theorem off16x2 (a : BitVec 64) (x : Nat) :
    a + BitVec.ofNat 64 x + 16#64 + 16#64 = a + BitVec.ofNat 64 (x + 16 + 16) := by
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat, add_add_ofNat]

end AesGcmGhAllX

namespace AesGcmGhAllX
variable {cpu : Arm64.V2.Cpu}
open Arm64 AesGcmAllFw

variable {p : Program} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}
  {d1 d2 d3 d4 : BitVec 5} {x1 x2 x3 x4 : BitVec 128}

end AesGcmGhAllX

end
end

section
section
/-! # GHASH math for Debian OpenSSL `ghashv8-armx` (field facts ported from our AES-GCM pilot) -/

namespace AesGcmGh

open AesGcmDebian AesGcmAllFw
open Polynomial


noncomputable def polyOf (f : ℕ → Bool) (n : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range n, if f i then X ^ i else 0

theorem polyOf_succ (f : ℕ → Bool) (n : ℕ) :
    polyOf f (n + 1) = polyOf f n + if f n then X ^ n else 0 := by
  simp [polyOf, Finset.sum_range_succ]

theorem coeff_polyOf (f : ℕ → Bool) (n j : ℕ) :
    (polyOf f n).coeff j = if j < n ∧ f j then 1 else 0 := by
  simp only [polyOf, finsetSum_coeff]
  have e : ∀ x, (if f x = true then (X ^ x : (ZMod 2)[X]).coeff j else 0) =
      if j = x then (if f j then 1 else 0) else 0 := by
    intro x; by_cases h : j = x <;> simp [h, coeff_X_pow]
  simp only [apply_ite (fun p : (ZMod 2)[X] => p.coeff j), coeff_zero, e, Finset.sum_ite_eq,
    Finset.mem_range]
  by_cases h : j < n <;> simp [h]

noncomputable def poly {n : ℕ} (v : BitVec n) : (ZMod 2)[X] := polyOf v.getLsbD n

theorem coeff_poly {n : ℕ} (v : BitVec n) (j : ℕ) : (poly v).coeff j = if v.getLsbD j then 1 else 0 := by
  rw [poly, coeff_polyOf]
  by_cases h : j < n
  · simp [h]
  · simp [h, BitVec.getLsbD_of_ge v j (by omega)]

theorem poly_xor {n : ℕ} (a b : BitVec n) : poly (a ^^^ b) = poly a + poly b := by
  ext j; simp only [coeff_poly, coeff_add, BitVec.getLsbD_xor]
  cases a.getLsbD j <;> cases b.getLsbD j <;> decide

theorem poly_zero {n : ℕ} : poly (0#n) = 0 := by
  ext j; simp [coeff_poly]

theorem poly_shift (b : BitVec 64) (i : ℕ) (hi : i < 65) :
    poly ((b.zeroExtend 128) <<< i) = X ^ i * poly b := by
  ext j
  rw [coeff_X_pow_mul', coeff_poly]
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h1 : i ≤ j
  · rw [if_pos h1, coeff_poly]
    by_cases h2 : j < 128
    · have : ¬ j < i := by omega
      have h3 : j - i < 128 := by omega
      simp [h2, this, h3]
    · have : b.getLsbD (j - i) = false := BitVec.getLsbD_of_ge b _ (by omega)
      simp [h2, this]
  · have : j < i := by omega
    simp [h1, this]

theorem poly_polyMul (a b : BitVec 64) : poly (Arm64.polyMul 64 a b) = poly a * poly b := by
  have key : ∀ k, k ≤ 64 → poly ((List.range k).foldl (fun res i =>
      if a.getLsbD i then res ^^^ ((b.zeroExtend 128) <<< i) else res) 0#128) =
      polyOf a.getLsbD k * poly b := by
    intro k
    induction k with
    | zero => intro; simp [polyOf, poly_zero]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, polyOf_succ]
      split
      · rename_i h; rw [poly_xor, ih (by omega), poly_shift b k (by omega)]; ring
      · rename_i h; rw [ih (by omega)]; ring
  exact key 64 le_rfl

theorem two_eq_zero' : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero

/-- The field element of a block (SP 800-38D bit order: `x_0` is the msb). -/
noncomputable def phi (v : BitVec 128) : (ZMod 2)[X] := polyOf v.getMsbD 128

theorem coeff_phi (v : BitVec 128) (j : ℕ) : (phi v).coeff j = if v.getMsbD j then 1 else 0 := by
  rw [phi, coeff_polyOf]
  by_cases h : j < 128
  · simp [h]
  · have : v.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
    simp [h, this]

theorem phi_xor (a b : BitVec 128) : phi (a ^^^ b) = phi a + phi b := by
  ext j; simp only [coeff_phi, coeff_add, BitVec.getMsbD_xor]
  cases a.getMsbD j <;> cases b.getMsbD j <;> decide

theorem phi_zero : phi 0#128 = 0 := by ext j; simp [coeff_phi]

noncomputable def Pgcm : (ZMod 2)[X] := X ^ 128 + X ^ 7 + X ^ 2 + X + 1

theorem Pgcm_eq : Pgcm = X ^ 128 + X ^ 7 + X ^ 2 + X + 1 := by unfold Pgcm; rfl

theorem phi_shr (v : BitVec 128) :
    phi (v >>> 1) + (if v.getLsbD 0 then X ^ 128 else 0) = X * phi v := by
  ext j
  rcases j with _ | j
  · have e0 : (if v.getLsbD 0 = true then (X ^ 128 : (ZMod 2)[X]) else 0).coeff 0 = 0 := by
      split <;> simp [coeff_X_pow]
    rw [coeff_add, e0]
    simp [coeff_phi, BitVec.getMsbD_ushiftRight]
  · rw [coeff_add, coeff_X_mul, coeff_phi, coeff_phi]
    simp only [BitVec.getMsbD_ushiftRight]
    by_cases h : j + 1 = 128
    · have hj : j = 127 := by omega
      subst hj
      have : v.getMsbD 127 = v.getLsbD 0 := by simp [BitVec.getMsbD_eq_getLsbD]
      rw [this]; cases hv : v.getLsbD 0 <;> simp [coeff_X_pow]
    · have e : (if v.getLsbD 0 = true then (X ^ 128 : (ZMod 2)[X]) else 0).coeff (j + 1) = 0 := by
        split <;> simp [coeff_X_pow, h]
      rw [e, add_zero]
      by_cases h2 : j + 1 < 128
      · simp [h2]
      · have : v.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
        simp [this]

def Rc : BitVec 128 := 0xe1#128 <<< 120

theorem Rc_bits : ∀ j < 128, Rc.getMsbD j = (j == 0 || j == 1 || j == 2 || j == 7) := by decide

theorem phi_R : phi Rc = 1 + X + X ^ 2 + X ^ 7 := by
  ext j
  rw [coeff_phi]
  simp only [coeff_add, coeff_one, coeff_X, coeff_X_pow]
  by_cases h : j < 128
  · rw [Rc_bits j h]
    by_cases h0 : j = 0
    · subst h0; decide
    by_cases h1 : j = 1
    · subst h1; decide
    by_cases h2 : j = 2
    · subst h2; decide
    by_cases h7 : j = 7
    · subst h7; decide
    simp [h0, h1, h2, h7, Ne.symm h1]
  · have : Rc.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
    have h' : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 7 ∧ 1 ≠ j := by omega
    rw [this]; simp [h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2]

theorem Rc_eq : Rc = Sp80038D.R := rfl

def vstep (v : BitVec 128) : BitVec 128 := if v.getLsbD 0 then (v >>> 1) ^^^ Rc else v >>> 1

theorem phi_vstep (v : BitVec 128) : phi (vstep v) = X * phi v + if v.getLsbD 0 then Pgcm else 0 := by
  have h := phi_shr v
  unfold vstep
  cases hv : v.getLsbD 0
  · simp only [hv] at h ⊢; simpa using h
  · simp only [hv, if_true] at h ⊢
    rw [phi_xor, phi_R, Pgcm_eq]
    generalize phi (v >>> 1) = a at h ⊢
    generalize phi v = b at h ⊢
    linear_combination h + (-X ^ 128) * two_eq_zero'

noncomputable abbrev ι := AdjoinRoot.mk Pgcm

theorem ι_P : ι Pgcm = 0 := AdjoinRoot.mk_self

theorem ι_vstep (v : BitVec 128) : ι (phi (vstep v)) = ι X * ι (phi v) := by
  rw [phi_vstep]; split <;> simp [ι_P]

theorem gmul_inv (A Y : BitVec 128) : ∀ k, k ≤ 128 →
    ι (phi ((List.range k).foldl (fun (zv : BitVec 128 × BitVec 128) i =>
      let (z, v) := zv
      (if A.getMsbD i then z ^^^ v else z,
       if v.getLsbD 0 then (v >>> 1) ^^^ Sp80038D.R else v >>> 1)) (0, Y)).1) =
      ι (polyOf A.getMsbD k) * ι (phi Y) ∧
    ι (phi ((List.range k).foldl (fun (zv : BitVec 128 × BitVec 128) i =>
      let (z, v) := zv
      (if A.getMsbD i then z ^^^ v else z,
       if v.getLsbD 0 then (v >>> 1) ^^^ Sp80038D.R else v >>> 1)) (0, Y)).2) =
      ι X ^ k * ι (phi Y) := by
  intro k
  induction k with
  | zero => intro; simp [polyOf, phi_zero]
  | succ k ih =>
    intro hk
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize List.foldl _ _ (List.range k) = r at ih1 ih2 ⊢
    obtain ⟨z, v⟩ := r
    simp only at ih1 ih2 ⊢
    constructor
    · rw [polyOf_succ]
      split
      · rw [phi_xor, map_add, ih1, ih2, map_add, map_pow]; ring
      · rw [ih1, add_zero]
    · have := ι_vstep v
      unfold vstep at this; rw [← Rc_eq, this, ih2]; ring

theorem ι_mul (A Y : BitVec 128) :
    ι (phi (Sp80038D.mul A Y)) = ι (phi A) * ι (phi Y) :=
  (gmul_inv A Y 128 le_rfl).1

/-! ## twist -/

theorem phi_shl (v : BitVec 128) :
    X * phi (v <<< 1) + (if v.getMsbD 0 then 1 else 0) = phi v := by
  ext j
  rcases j with _ | j
  · have e0 : (if v.getMsbD 0 = true then (1 : (ZMod 2)[X]) else 0).coeff 0 =
        if v.getMsbD 0 then 1 else 0 := by split <;> simp
    rw [coeff_add, e0, coeff_X_mul_zero, coeff_phi]; simp
  · rw [coeff_add, coeff_X_mul, coeff_phi, coeff_phi]
    have e : (if v.getMsbD 0 = true then (1 : (ZMod 2)[X]) else 0).coeff (j + 1) = 0 := by
      split <;> simp [coeff_one]
    rw [e, add_zero]
    simp only [BitVec.getMsbD_shiftLeft]

def C1 : BitVec 128 := 0xc2000000000000000000000000000001#128

theorem C1_bits : ∀ j < 128, C1.getMsbD j = (j == 0 || j == 1 || j == 6 || j == 127) := by decide

theorem phi_C1 : phi C1 = 1 + X + X ^ 6 + X ^ 127 := by
  ext j
  rw [coeff_phi]
  simp only [coeff_add, coeff_one, coeff_X, coeff_X_pow]
  by_cases h : j < 128
  · rw [C1_bits j h]
    by_cases h0 : j = 0
    · subst h0; decide
    by_cases h1 : j = 1
    · subst h1; decide
    by_cases h2 : j = 6
    · subst h2; decide
    by_cases h7 : j = 127
    · subst h7; decide
    simp [h0, h1, h2, h7, Ne.symm h1]
  · have : C1.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
    have h' : j ≠ 0 ∧ j ≠ 6 ∧ j ≠ 127 ∧ 1 ≠ j := by omega
    rw [this]; simp [h'.1, h'.2.1, h'.2.2.1, h'.2.2.2]

theorem twist_phi (H : BitVec 128) :
    X * phi (twist H) = phi H + if H.msb then Pgcm else 0 := by
  have h := phi_shl H
  have hm : H.msb = H.getMsbD 0 := rfl
  unfold twist
  rw [hm]
  cases hv : H.getMsbD 0
  · simp only [hv] at h ⊢; simpa using h
  · simp only [hv, if_true] at h ⊢
    rw [phi_xor, show (0xc2000000000000000000000000000001#128 : BitVec 128) = C1 from rfl, phi_C1, Pgcm_eq]
    generalize phi (H <<< 1) = a at h ⊢
    generalize phi H = b at h ⊢
    linear_combination h + (-1 : (ZMod 2)[X]) * two_eq_zero'


/-! ## injectivity -/

theorem natDegree_phi (v : BitVec 128) : (phi v).natDegree ≤ 127 := by
  rw [natDegree_le_iff_coeff_eq_zero]; intro j hj
  rw [coeff_phi]
  have : v.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
  simp [this]

theorem natDegree_Pgcm : Pgcm.natDegree = 128 := by
  rw [Pgcm_eq]; compute_degree!

theorem phi_inj {a b : BitVec 128} (h : phi a = phi b) : a = b := by
  apply BitVec.eq_of_getMsbD_eq; intro j hj
  have := congrArg (fun p => p.coeff j) h
  simp only [coeff_phi] at this
  cases ha : a.getMsbD j <;> cases hb : b.getMsbD j <;> simp_all

set_option maxRecDepth 20000 in
theorem eq_of_ι_phi {a b : BitVec 128} (h : ι (phi a) = ι (phi b)) : a = b := by
  apply phi_inj
  rw [AdjoinRoot.mk_eq_mk] at h
  have h128 : Pgcm.natDegree = 128 := natDegree_Pgcm
  have h1 : (phi a - phi b).natDegree ≤ max (phi a).natDegree (phi b).natDegree := natDegree_sub_le _ _
  have h2 := natDegree_phi a
  have h3 := natDegree_phi b
  have hlt : (phi a - phi b).natDegree < Pgcm.natDegree := by omega
  have h0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt h hlt
  exact sub_eq_zero.mp h0


/-! ## The code side -/


def c64 : BitVec 64 := 0xc200000000000000#64

theorem lo_xor (a b : BitVec 128) : lo (a ^^^ b) = lo a ^^^ lo b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lo, hi]
theorem hi_xor (a b : BitVec 128) : hi (a ^^^ b) = hi a ^^^ hi b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [AesGcmAllFw.hi, hi']

theorem poly_split (v : BitVec 128) : poly v = poly (lo v) + X ^ 64 * poly (hi v) := by
  ext j
  rw [coeff_add, coeff_X_pow_mul', coeff_poly, coeff_poly, coeff_poly]
  simp only [lo, hi, BitVec.getLsbD_extractLsb']
  by_cases h1 : j < 64
  · have : ¬ 64 ≤ j := by omega
    simp [h1, this]
  · have h64 : 64 ≤ j := by omega
    by_cases h3 : j < 128
    · have : j - 64 < 64 := by omega
      have e : 64 + (j - 64) = j := by omega
      simp [h1, h64, this, e]
    · have : ¬ j - 64 < 64 := by omega
      simp [h1, h64, this, BitVec.getLsbD_of_ge v j (by omega)]


end AesGcmGh

end
end

section
section
/-! # The code's Karatsuba products and reduction, in terms of `clmul`, `montReduce` and `•` -/

namespace AesGcmGh

open AesGcmDebian Polynomial AesGcmAllFw

theorem poly_inj {n : ℕ} {a b : BitVec n} (h : poly a = poly b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq; intro j _
  have := congrArg (fun p => p.coeff j) h
  simp only [coeff_poly] at this
  cases ha : a.getLsbD j <;> cases hb : b.getLsbD j <;> simp_all

/-! ## `polyMul` -/

theorem pm_comm (a b : BitVec 64) : pm a b = pm b a := by
  apply poly_inj; simp only [pm, poly_polyMul, mul_comm]

/-! ## `montReduce` is linear -/

theorem append_xor_append {n m : ℕ} (a b : BitVec n) (c d : BitVec m) :
    (a ^^^ b) ++ (c ^^^ d) = (a ++ c) ^^^ (b ++ d) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_xor]
  split <;> rfl

/-! ## The Karatsuba form of a 256-bit product -/

/-- The 256-bit value with low product `L`, high product `H` and middle product `M`. -/
def K (L H M : BitVec 128) : BitVec 256 :=
  (hi H ++ (lo H ^^^ hi (M ^^^ L ^^^ H))) ++ ((hi L ^^^ lo (M ^^^ L ^^^ H)) ++ lo L)

/-- The code's reduction of a (low, high, middle) triple, as `gcm_gmult_v8` computes it. -/
def red (L H M : BitVec 128) : BitVec 128 :=
  let v1 : BitVec 128 := M ^^^ (lo H ++ hi L) ^^^ (L ^^^ H)
  let v18 : BitVec 128 := pm (lo L) c64
  let v2 : BitVec 128 := hi H ++ hi v1
  let v1 : BitVec 128 := lo L ++ lo v1
  let v0 : BitVec 128 := v1 ^^^ v18
  let v18 : BitVec 128 := lo v0 ++ hi v0
  let v0 : BitVec 128 := pm (lo v0) c64
  v0 ^^^ (v18 ^^^ v2)

theorem red_eq (L H M : BitVec 128) : red L H M = montReduce (K L H M) := by
  have e : M ^^^ (lo H ++ hi L) ^^^ (L ^^^ H) =
      (lo H ^^^ hi (M ^^^ L ^^^ H)) ++ (hi L ^^^ lo (M ^^^ L ^^^ H)) := by
    have hN : M ^^^ (lo H ++ hi L) ^^^ (L ^^^ H) = (lo H ++ hi L) ^^^ (M ^^^ L ^^^ H) := by ac_rfl
    have hs : ∀ N : BitVec 128, N = hi N ++ lo N := fun N => by
      apply BitVec.eq_of_getLsbD_eq; intro i hi'
      simp only [hi, lo, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
      split
      · rename_i h; simp [h]
      · rename_i h; simp [show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]
    rw [hN]
    conv => lhs; arg 2; rw [hs (M ^^^ L ^^^ H)]
    rw [← append_xor_append]
  have z0 : (K L H M).extractLsb' 0 64 = lo L := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    rw [BitVec.getLsbD_extractLsb']; simp only [K, BitVec.getLsbD_append, hi', decide_true, Bool.true_and]
    rw [if_pos (by omega), if_pos (by omega), Nat.zero_add]
  have z1 : (K L H M).extractLsb' 64 64 = hi L ^^^ lo (M ^^^ L ^^^ H) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    rw [BitVec.getLsbD_extractLsb']; simp only [K, BitVec.getLsbD_append, hi', decide_true, Bool.true_and]
    rw [if_pos (by omega), if_neg (by omega), show 64 + i - 64 = i by omega]
  have z2 : (K L H M).extractLsb' 128 64 = lo H ^^^ hi (M ^^^ L ^^^ H) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    rw [BitVec.getLsbD_extractLsb']; simp only [K, BitVec.getLsbD_append, hi', decide_true, Bool.true_and]
    rw [if_neg (by omega), if_pos (by omega), show 128 + i - (64 + 64) = i by omega]
  have z3 : (K L H M).extractLsb' 192 64 = hi H := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    rw [BitVec.getLsbD_extractLsb']; simp only [K, BitVec.getLsbD_append, hi', decide_true, Bool.true_and]
    rw [if_neg (by omega), if_neg (by omega), show 192 + i - (64 + 64) - 64 = i by omega]
  unfold red montReduce
  simp only [Nat.reduceMul, z0, z1, z2, z3, e, lo_append, hi_append]
  simp only [BitVec.xor_assoc]
  rfl

theorem poly_split256 (a b c d : BitVec 64) :
    poly ((a ++ b) ++ (c ++ d)) =
      poly d + X ^ 64 * poly c + X ^ 128 * poly b + X ^ 192 * poly a := by
  have key : ∀ (n m : ℕ) (u : BitVec n) (v : BitVec m), poly (u ++ v) = poly v + X ^ m * poly u := by
    intro n m u v
    ext j
    rw [coeff_add, coeff_X_pow_mul', coeff_poly, coeff_poly]
    simp only [BitVec.getLsbD_append]
    by_cases h : j < m
    · have : ¬ m ≤ j := by omega
      simp [h, this]
    · have h' : m ≤ j := by omega
      simp [h, h', coeff_poly, BitVec.getLsbD_of_ge v j (by omega)]
  rw [key, key, key]
  ring

theorem poly_shiftL (b : BitVec 128) (i : ℕ) (hi : i < 128) :
    poly ((b.zeroExtend 256) <<< i) = X ^ i * poly b := by
  ext j
  rw [coeff_X_pow_mul', coeff_poly]
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h1 : i ≤ j
  · rw [if_pos h1, coeff_poly]
    by_cases h2 : j < 256
    · have : ¬ j < i := by omega
      have h3 : j - i < 256 := by omega
      simp [h2, this, h3]
    · have : b.getLsbD (j - i) = false := BitVec.getLsbD_of_ge b _ (by omega)
      simp [h2, this]
  · have : j < i := by omega
    simp [h1, this]

theorem poly_clmul (a b : BitVec 128) : poly (clmul a b) = poly a * poly b := by
  have key : ∀ k, k ≤ 128 → poly ((List.range k).foldl (fun acc i =>
      if a.getLsbD i then acc ^^^ (b.zeroExtend 256 <<< i) else acc) (0 : BitVec 256)) =
      polyOf a.getLsbD k * poly b := by
    intro k
    induction k with
    | zero => intro; rw [List.range_zero, List.foldl_nil, show (0 : BitVec 256) = 0#256 from rfl,
                poly_zero]; simp [polyOf]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, polyOf_succ]
      split
      · rename_i h; rw [poly_xor, ih (by omega), poly_shiftL b k (by omega)]; ring
      · rename_i h; rw [ih (by omega)]; ring
  exact key 128 le_rfl

/-- Karatsuba: the three 64-bit products of `t` and `x` make up `clmul x t`. -/
theorem K_kara (x t : BitVec 128) (a b : BitVec 64) (ha : a = lo t ^^^ hi t) (hb : b = lo x ^^^ hi x) :
    K (pm (lo t) (lo x)) (pm (hi t) (hi x)) (pm a b) = clmul x t := by
  apply poly_inj
  subst ha hb
  rw [poly_clmul, K, poly_split256, poly_split x, poly_split t]
  have h1 := congrArg poly (rfl : pm (lo t) (lo x) = pm (lo t) (lo x))
  have eA : poly (pm (lo t) (lo x)) = poly (lo t) * poly (lo x) := poly_polyMul _ _
  have eB : poly (pm (hi t) (hi x)) = poly (hi t) * poly (hi x) := poly_polyMul _ _
  have eM : poly (pm (lo t ^^^ hi t) (lo x ^^^ hi x)) =
      (poly (lo t) + poly (hi t)) * (poly (lo x) + poly (hi x)) := by
    rw [pm, poly_polyMul, poly_xor, poly_xor]
  generalize pm (lo t) (lo x) = A at *
  generalize pm (hi t) (hi x) = B at *
  generalize pm (lo t ^^^ hi t) (lo x ^^^ hi x) = M at *
  rw [poly_split A] at eA
  rw [poly_split B] at eB
  rw [poly_split M] at eM
  simp only [poly_xor, lo_xor, hi_xor]
  generalize poly (lo A) = a0 at *
  generalize poly (hi A) = a1 at *
  generalize poly (lo B) = b0 at *
  generalize poly (hi B) = b1 at *
  generalize poly (lo M) = m0 at *
  generalize poly (hi M) = m1 at *
  generalize poly (lo x) = x0 at *
  generalize poly (hi x) = x1 at *
  generalize poly (lo t) = t0 at *
  generalize poly (hi t) = t1 at *
  linear_combination (norm := skip) eA * (1 + X ^ 64) + eB * (X ^ 128 + X ^ 64) + eM * X ^ 64
  ring_nf
  simp only [two_eq_zero', mul_zero, neg_zero, sub_zero, add_zero, zero_add, zero_sub]

/-! ## The field -/

theorem gm_comm (a b : BitVec 128) : Sp80038D.mul a b = Sp80038D.mul b a :=
  eq_of_ι_phi (by rw [ι_mul, ι_mul, mul_comm])

theorem gm_assoc (a b c : BitVec 128) :
    Sp80038D.mul (Sp80038D.mul a b) c = Sp80038D.mul a (Sp80038D.mul b c) :=
  eq_of_ι_phi (by rw [ι_mul, ι_mul, ι_mul, ι_mul, mul_assoc])

set_option maxRecDepth 20000 in
theorem ι_X_cancel {a b : AdjoinRoot Pgcm} (h : ι X * a = ι X * b) : a = b := by
  have hu : ι X * ι (X ^ 127 + X ^ 6 + X + 1) = 1 := by
    rw [← map_mul, ← map_one ι, AdjoinRoot.mk_eq_mk]
    refine ⟨1, ?_⟩
    rw [mul_one, Pgcm_eq]
    linear_combination (-1 : (ZMod 2)[X]) * two_eq_zero'
  have := congrArg (fun z => ι (X ^ 127 + X ^ 6 + X + 1) * z) h
  simp only [← mul_assoc] at this
  rw [mul_comm (ι (X ^ 127 + X ^ 6 + X + 1)), hu, one_mul, one_mul] at this
  exact this

theorem X_twist (H : BitVec 128) : ι X * ι (phi (twist H)) = ι (phi H) := by
  have t := congrArg ι (twist_phi H)
  have e : ι (if H.msb = true then Pgcm else 0) = 0 := by split <;> simp [ι_P]
  rw [map_mul, map_add, e, add_zero] at t
  exact t

theorem twist_mul (A B : BitVec 128) :
    Sp80038D.mul (twist A) B = twist (Sp80038D.mul A B) := by
  apply eq_of_ι_phi
  apply ι_X_cancel
  rw [X_twist, ι_mul, ← mul_assoc, X_twist, ι_mul]

theorem hpow_succ (H : BitVec 128) (k : ℕ) (hk : 1 ≤ k) :
    hpow H (k + 1) = Sp80038D.mul (hpow H k) H := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rfl

theorem hpow_add (H : BitVec 128) (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    Sp80038D.mul (hpow H i) (hpow H j) = hpow H (i + j) := by
  induction j, hj using Nat.le_induction with
  | base => rw [show hpow H 1 = H from rfl, ← hpow_succ H i hi]
  | succ n hn ih =>
    rw [hpow_succ H n hn, ← gm_assoc, ih, ← hpow_succ H (i + n) (by omega)]
    rfl

/-! ## Products against the twisted table -/

/-- `gcm_init_v8`'s product of two twisted powers. -/
theorem red_pow (H : BitVec 128) (i j : ℕ) (hi' : 1 ≤ i) (hj : 1 ≤ j) (a b : BitVec 64)
    (ha : a = lo (twist (hpow H i)) ^^^ hi (twist (hpow H i)))
    (hb : b = lo (twist (hpow H j)) ^^^ hi (twist (hpow H j))) :
    red (pm (lo (twist (hpow H i))) (lo (twist (hpow H j))))
        (pm (hi (twist (hpow H i))) (hi (twist (hpow H j)))) (pm a b) =
      twist (hpow H (i + j)) := by
  rw [red_eq, K_kara _ _ a b ha hb, AesGcmDebian.montReduce_clmul_twist_eq_mul, twist_mul,
    gm_comm, hpow_add H i j hi' hj]

/-! ## GHASH -/

end AesGcmGh

end
end

section
section
/-! # Values of `gcm_init_v8` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmGhAllX

open Arm64 AesGcmAllFw AesGcmDebian

/-- The twisted `k`-th power of `H`. -/
def T (H : BitVec 128) (k : Nat) : BitVec 128 := twist (hpow H k)


theorem T_prod (H : BitVec 128) (i j n : Nat) (hn : i + j = n) (hi' : 1 ≤ i) (hj : 1 ≤ j)
    (a b : BitVec 64)
    (ha : a = lo (T H i) ^^^ hi (T H i)) (hb : b = lo (T H j) ^^^ hi (T H j)) :
    AesGcmGh.red (pm (lo (T H i)) (lo (T H j))) (pm (hi (T H i)) (hi (T H j))) (pm a b) =
      T H n :=
  hn ▸ AesGcmGh.red_pow H i j hi' hj a b ha hb

theorem kara_ext (y z : BitVec 128) (h : z = (lo y ++ hi y) ^^^ y) :
    lo z = lo y ^^^ hi y ∧ hi z = hi y ^^^ lo y := by
  subst h
  constructor
  · rw [AesGcmGh.lo_xor, lo_append, BitVec.xor_comm]
  · rw [AesGcmGh.hi_xor, hi_append, BitVec.xor_comm]

theorem mid_eq (l h : BitVec 128) (u v : BitVec 128) (hh : lo h = lo v ^^^ hi v)
    (hl : hi l = hi u ^^^ lo u) : lo h ++ hi l = kara v ++ kara u := by
  rw [hh, hl]
  unfold kara hi lo
  rw [BitVec.xor_comm (v.extractLsb' 0 64)]

theorem read_hNative {m : Memory} {b : BitVec 64} {H : BitVec 128}
    (hr : Readable m b (hNative H)) : m.read128 b = lo H ++ hi H := by
  have e : ∀ j (hj : j < 16), (m.read128 b).extractLsb' (8 * j) 8 =
      (lo H ++ hi H).extractLsb' (8 * j) 8 := by
    intro j hj
    have h := read128_of hr 0 (by simp [hNative, leBytes_length]) j hj
    rw [show b + BitVec.ofNat 64 0 = b by simp] at h
    rw [h]
    simp only [hNative, Nat.zero_add]
    rw [List.getElem_append]
    split
    · rename_i hlt
      rw [leBytes_length] at hlt
      rw [leBytes_getElem]
      apply BitVec.eq_of_getLsbD_eq; intro i hi'
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, lo, hi]
      simp [hi', show 8 * j + i < 64 by omega]
    · rename_i hlt
      rw [leBytes_length] at hlt
      rw [leBytes_getElem]
      apply BitVec.eq_of_getLsbD_eq; intro i hi'
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, lo, hi, leBytes_length]
      simp [hi', show ¬ 8 * j + i < 64 by omega, show 8 * j + i - 64 = 8 * (j - 8) + i by omega,
        show 8 * (j - 8) + i < 64 by omega, show 64 + (8 * j + i - 64) = 8 * j + i by omega]
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) (e (i / 8) (by omega))
  simp only [BitVec.getLsbD_extractLsb'] at this
  have e' : 8 * (i / 8) + i % 8 = i := by omega
  simpa [show i % 8 < 8 by omega, e'] using this

theorem leBytes16_append (u w : BitVec 64) : leBytes 16 (u ++ w) = leBytes 8 w ++ leBytes 8 u := by
  rw [leBytes16_split]
  have h1 : (u ++ w).extractLsb' 0 64 = w := lo_append u w
  have h2 : (u ++ w).extractLsb' 64 64 = u := hi_append u w
  rw [h1, h2, unpack64_eq_leBytes, unpack64_eq_leBytes]

theorem htable_eq (H : BitVec 128) :
    htable H = leBytes 16 (T H 1) ++ leBytes 16 (kara (T H 2) ++ kara (T H 1)) ++ leBytes 16 (T H 2) ++
      leBytes 16 (T H 3) ++ leBytes 16 (kara (T H 4) ++ kara (T H 3)) ++ leBytes 16 (T H 4) ++
      leBytes 16 (T H 5) ++ leBytes 16 (kara (T H 6) ++ kara (T H 5)) ++ leBytes 16 (T H 6) ++
      leBytes 16 (T H 7) ++ leBytes 16 (kara (T H 8) ++ kara (T H 7)) ++ leBytes 16 (T H 8) := by
  simp only [htable, T, List.range_succ, List.range_zero, List.nil_append, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, leBytes16_append, List.append_assoc,
    Nat.reduceMul, Nat.reduceAdd]

theorem splice12 (ht : List (BitVec 8)) (hl : ht.length = 192)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : BitVec 128) :
    splice (splice (splice (splice (splice (splice (splice (splice (splice (splice (splice (splice ht
      0 (leBytes 16 w0)) 16 (leBytes 16 w1)) 32 (leBytes 16 w2)) 48 (leBytes 16 w3))
      64 (leBytes 16 w4)) 80 (leBytes 16 w5)) 96 (leBytes 16 w6)) 112 (leBytes 16 w7))
      128 (leBytes 16 w8)) 144 (leBytes 16 w9)) 160 (leBytes 16 w10)) 176 (leBytes 16 w11) =
    leBytes 16 w0 ++ leBytes 16 w1 ++ leBytes 16 w2 ++ leBytes 16 w3 ++ leBytes 16 w4 ++
      leBytes 16 w5 ++ leBytes 16 w6 ++ leBytes 16 w7 ++ leBytes 16 w8 ++ leBytes 16 w9 ++
      leBytes 16 w10 ++ leBytes 16 w11 := by
  have s0 : splice ht 0 (leBytes 16 w0) = leBytes 16 w0 ++ ht.drop 16 := by
    simp [splice, leBytes_length]
  rw [s0]
  repeat rw [splice_next ht _ _ _ (by simp [leBytes_length]), leBytes_length]
  rw [show ht.drop (176 + 16) = [] from List.drop_eq_nil_of_le (by omega), List.append_nil]

/-! ## The twist -/

theorem v16_eq : lo eC2 ++ hi (ushr63 eC2) = 0xc2000000000000000000000000000001#128 := by
  decide +kernel

theorem sshr_dup (H : BitVec 128) :
    sshr31 (dup1 (lo H ++ hi H)) = if H.msb then BitVec.allOnes 128 else 0#128 := by
  have e : ∀ k, k < 4 → (dup1 (lo H ++ hi H)).getLsbD (32 * k + 31) = H.msb := by
    intro k hk
    have : H.msb = H.getLsbD 127 := by rw [BitVec.msb_eq_getLsbD_last]
    rw [this]
    have h : (lo H ++ hi H).extractLsb' 32 32 = H.extractLsb' 96 32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi'
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, lo, AesGcmAllFw.hi]
      simp [hi', show 32 + i < 64 by omega, show 64 + (32 + i) = 96 + i by omega]
    simp only [dup1, h]
    have key : ∀ w : BitVec 32, (w ++ w ++ w ++ w).getLsbD (32 * k + 31) = w.getLsbD 31 := by
      intro w
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp only [BitVec.getLsbD_append] <;> rfl
    rw [key]; simp
  unfold sshr31
  simp only [show (32 : Nat) * 3 + 31 = 32 * 3 + 31 from rfl, e 3 (by omega), e 2 (by omega),
    e 1 (by omega), e 0 (by omega)]
  cases H.msb <;> decide

theorem shl_or (H : BitVec 128) :
    shl1 H ||| (lo (ushr63 H &&& 0xc2000000000000000000000000000001#128) ++
      hi (ushr63 H &&& 0xc2000000000000000000000000000001#128)) = H <<< 1 := by
  have c1 : lo (0xc2000000000000000000000000000001#128) = 1#64 := by decide
  have c2 : hi (0xc2000000000000000000000000000001#128) = 0xc200000000000000#64 := by decide
  have a1 : lo (ushr63 H &&& 0xc2000000000000000000000000000001#128) = lo H >>> 63 := by
    have : lo (ushr63 H &&& 0xc2000000000000000000000000000001#128) = (lo H >>> 63) &&& 1#64 := by
      rw [show ∀ x y : BitVec 128, lo (x &&& y) = lo x &&& lo y from fun x y => by
        simp [lo, BitVec.extractLsb'_and], c1]
      simp [ushr63, lo_append]
    rw [this]
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    rw [BitVec.getLsbD_and, BitVec.getLsbD_one]
    by_cases h : i = 0
    · subst h; simp
    · have : (lo H >>> 63).getLsbD i = false := by
        rw [BitVec.getLsbD_ushiftRight]; exact BitVec.getLsbD_of_ge _ _ (by omega)
      simp [this]
  have a2 : hi (ushr63 H &&& 0xc2000000000000000000000000000001#128) = 0#64 := by
    have : hi (ushr63 H &&& 0xc2000000000000000000000000000001#128) =
        (hi H >>> 63) &&& 0xc200000000000000#64 := by
      rw [show ∀ x y : BitVec 128, hi (x &&& y) = hi x &&& hi y from fun x y => by
        simp [AesGcmAllFw.hi, BitVec.extractLsb'_and], c2]
      simp [ushr63, hi_append]
    rw [this]
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
    by_cases h : i = 0
    · subst h
      have : (0xc200000000000000#64 : BitVec 64).getLsbD 0 = false := by decide
      simp [this]
    · have : (hi H).getLsbD (63 + i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      simp [this]
  rw [a1, a2]
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [shl1, BitVec.getLsbD_or, BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, lo, AesGcmAllFw.hi, BitVec.getLsbD_extractLsb']
  by_cases h : i < 64
  · by_cases h0 : i = 0
    · subst h0; simp
    · have : i - 1 < 64 := by omega
      simp [h, this, hi', show ¬ i < 1 by omega]
  · by_cases h64 : i = 64
    · subst h64; simp
    · have h1 : i - 64 < 64 := by omega
      have h2 : i - 64 - 1 < 64 := by omega
      simp [h, h1, h2, hi', show ¬ i < 1 by omega, show ¬ i - 64 < 1 by omega,
        show 64 + (i - 64 - 1) = i - 1 by omega]
      omega

theorem twist_code (H : BitVec 128) :
    (shl1 (lo (lo H ++ hi H) ++ hi (lo H ++ hi H)) ||| (lo (ushr63 (lo (lo H ++ hi H) ++ hi (lo H ++ hi H)) &&&
        (lo eC2 ++ hi (ushr63 eC2))) ++
      hi (ushr63 (lo (lo H ++ hi H) ++ hi (lo H ++ hi H)) &&& (lo eC2 ++ hi (ushr63 eC2))))) ^^^
      ((lo eC2 ++ hi (ushr63 eC2)) &&& sshr31 (dup1 (lo H ++ hi H))) = twist H := by
  have e : lo (lo H ++ hi H) ++ hi (lo H ++ hi H) = H := by
    rw [lo_append, hi_append, hi_lo_self]
  rw [e, v16_eq, sshr_dup, shl_or]
  unfold twist
  cases H.msb
  · simp
  · simp only [if_true, BitVec.and_allOnes]

end AesGcmGhAllX

end
end

section
section
/-! # `gcm_init_v8` meets `initV8Spec` -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmGhAllX

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]

theorem init_ok (pl : Placement) (ex : String → Option (State → State)) (hE : AesGcmDebianAll.EnvOk pl ex)
    (x : Bool × BitVec 128 × List (BitVec 8)) (R : SepProp) (s0 : State)
    (hpc : s0.pc = pl.base + BitVec.ofNat 64 0x3550) (hrun : s0.status = .Running)
    (hpre : s0.mem ⊨ initV8Spec.pre x s0 ∗ roData pl ∗ R) (hCL : (P pl ex).CodeLoaded s0.mem) :
    Reach cpu (P pl ex) s0 (Done pl initV8Spec x R s0) := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.PMULL] cpu := HasBits.h
  have hP := placeable hE
  obtain ⟨ro, H, ht⟩ := x
  obtain ⟨a, ha⟩ : ∃ a, a = s0.regs.regs 0#5 := ⟨_, rfl⟩
  obtain ⟨b, hb'⟩ : ∃ b, b = s0.regs.regs 1#5 := ⟨_, rfl⟩
  have e0 : s0.readReg64 .x0 = a := ha.symm
  have e1 : s0.readReg64 .x1 = b := hb'.symm
  have hb : s0.regs.regs 1#5 = b := hb'.symm
  have ho0 : s0.regs.regs 0#5 = a + BitVec.ofNat 64 0 := by rw [← ha]; simp
  have hpre' : s0.mem ⊨ (⌜ht.length = 192⌝) ∗ ((a ↦ₛ ht) ∗
      (bytesIn ro b (hNative H) ∗ (roData pl ∗ R))) :=
    Satisfies.of_eq hpre (by
      show _ = _
      simp only [initV8Spec, e0, e1]; ac_rfl)
  obtain ⟨hl, hm0⟩ := sat_pure_sep.mp hpre'
  have hr : Readable s0.mem b (hNative H) :=
    readable_of_bytesIn (ro := ro) (F := (a ↦ₛ ht) ∗ (roData pl ∗ R))
      (Satisfies.of_eq hm0 (by ac_rfl))
  have hcr : s0.mem.canRead b 16 = true := by
    have := canRead_slice hr 0 16 (by simp [hNative, leBytes_length])
    simpa using this
  have hread : s0.mem.read128 b = lo H ++ hi H := read_hNative hr
  refine Reach.congr (mkS_self s0) ?_
  rw [hpc]
  have hlk0 : ht.length = 192 := hl
  -- 3550: Instr.hint 0x22#7
  refine st hrun (f_3550 hP hCL) (ex_hint _) ?_
  -- 3554: Instr.simdLdSt1Multi true true 0x3#2 1 (Reg.gpr 0x01#5) false 0x00#5 0x11#5
  refine stv hrun (f_3554 hP hCL) (ex_ld1_1 _ _ _ _ (by decide) (show s0.mem.canRead _ 16 = true by simpa only [hb] using hcr)) (fun x3554 ex3554 => ?_)
  replace ex3554 : x3554 = lo H ++ hi H := by rw [ex3554, ← hread]; simp only [hb]
  -- 3558: Instr.simdImmShift true false 0x0#4 0x7#3 0x1c#5 0x01#5 0x13#5
  refine stv' hrun (f_3558 hP hCL) (ex_movi) (x := eE1) rfl (fun x3558 ex3558 => ?_)
  -- 355c: Instr.simdImmShift true false 0xf#4 0x1#3 0x0a#5 0x13#5 0x13#5
  refine stv' hrun (f_355c hP hCL) (ex_shl57 ex3558) (x := eC2) rfl (fun x355c ex355c => ?_)
  -- 3560: Instr.simdExt true 0x11#5 0x8#4 0x11#5 0x03#5
  refine stv' hrun (f_3560 hP hCL) (ex_ext8 0x03#5 0x11#5 0x11#5) (x := lo x3554 ++ hi x3554) rfl (fun x3560 ex3560 => ?_)
  -- 3564: Instr.simdImmShift true true 0x8#4 0x1#3 0x00#5 0x13#5 0x12#5
  refine stv' hrun (f_3564 hP hCL) (ex_ushr63 0x12#5 0x13#5) (x := ushr63 x355c) rfl (fun x3564 ex3564 => ?_)
  -- 3568: Instr.simdInsDup true false 0x0c#5 0x0#4 0x11#5 0x11#5
  refine stv' hrun (f_3568 hP hCL) (ex_dup1 0x11#5 0x11#5) (x := dup1 x3554) rfl (fun x3568 ex3568 => ?_)
  -- 356c: Instr.simdExt true 0x13#5 0x8#4 0x12#5 0x10#5
  refine stv' hrun (f_356c hP hCL) (ex_ext8 0x10#5 0x12#5 0x13#5) (x := lo x355c ++ hi x3564) rfl (fun x356c ex356c => ?_)
  -- 3570: Instr.simdImmShift true true 0x8#4 0x1#3 0x00#5 0x03#5 0x12#5
  refine stv' hrun (f_3570 hP hCL) (ex_ushr63 0x12#5 0x03#5) (x := ushr63 x3560) rfl (fun x3570 ex3570 => ?_)
  -- 3574: Instr.simdImmShift true false 0x4#4 0x1#3 0x00#5 0x11#5 0x11#5
  refine stv' hrun (f_3574 hP hCL) (ex_sshr31 0x11#5 0x11#5) (x := sshr31 x3568) rfl (fun x3574 ex3574 => ?_)
  -- 3578: Instr.simdThreeSame true false 0x0#2 0x10#5 0x03#5 0x12#5 0x12#5
  refine stv' hrun (f_3578 hP hCL) (ex_and 0x12#5 0x12#5 0x10#5) (x := x3570 &&& x356c) rfl (fun x3578 ex3578 => ?_)
  -- 357c: Instr.simdImmShift true false 0x8#4 0x1#3 0x0a#5 0x03#5 0x03#5
  refine stv' hrun (f_357c hP hCL) (ex_shl1 0x03#5 0x03#5) (x := shl1 x3560) rfl (fun x357c ex357c => ?_)
  -- 3580: Instr.simdExt true 0x12#5 0x8#4 0x12#5 0x12#5
  refine stv' hrun (f_3580 hP hCL) (ex_ext8 0x12#5 0x12#5 0x12#5) (x := lo x3578 ++ hi x3578) rfl (fun x3580 ex3580 => ?_)
  -- 3584: Instr.simdThreeSame true false 0x0#2 0x11#5 0x03#5 0x10#5 0x10#5
  refine stv' hrun (f_3584 hP hCL) (ex_and 0x10#5 0x10#5 0x11#5) (x := x356c &&& x3574) rfl (fun x3584 ex3584 => ?_)
  -- 3588: Instr.simdThreeSame true false 0x2#2 0x12#5 0x03#5 0x03#5 0x03#5
  refine stv' hrun (f_3588 hP hCL) (ex_orr 0x03#5 0x03#5 0x12#5) (x := x357c ||| x3580) rfl (fun x3588 ex3588 => ?_)
  -- 358c: Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x03#5 0x14#5
  refine stv' hrun (f_358c hP hCL) (ex_veor 0x14#5 0x03#5 0x10#5) (x := x3588 ^^^ x3584) rfl (fun x358c ex358c => ?_)
  -- 3590: Instr.simdLdSt1Multi false true 0x3#2 1 (Reg.gpr 0x00#5) true 0x1f#5 0x14#5
  obtain ⟨hc0, hm1⟩ := sat_write128 hm0 0 (by omega) x358c
  have hlk1 := len_splice hlk0 0 (by decide) x358c
  have hcw3590 := canWrite_slice hm0 0 16 (by omega)
  refine stC hrun hCL (f_3590 hP hCL) (st1_1_post' _ 0x0#5 0x14#5 (by decide) (A := (a + BitVec.ofNat 64 0)) ho0 rfl  (show (a + BitVec.ofNat 64 0) + 16#64 = a + BitVec.ofNat 64 16 from off16 a 0) hcw3590) (fun hCL => ?_)
  -- 3594: Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x10#5
  refine stv' hrun (f_3594 hP hCL) (ex_ext8 0x10#5 0x14#5 0x14#5) (x := lo x358c ++ hi x358c) rfl (fun x3594 ex3594 => ?_)
  -- 3598: Instr.simdPmull false true 0x14#5 0x14#5 0x00#5
  refine stv' hrun (f_3598 hP hCL) (ex_pmull 0x00#5 0x14#5 0x14#5) (x := pm (lo x358c) (lo x358c)) rfl (fun x3598 ex3598 => ?_)
  -- 359c: Instr.simdThreeSame true true 0x0#2 0x14#5 0x03#5 0x10#5 0x10#5
  refine stv' hrun (f_359c hP hCL) (ex_veor 0x10#5 0x10#5 0x14#5) (x := x3594 ^^^ x358c) rfl (fun x359c ex359c => ?_)
  -- 35a0: Instr.simdPmull true true 0x14#5 0x14#5 0x02#5
  refine stv' hrun (f_35a0 hP hCL) (ex_pmull2 0x02#5 0x14#5 0x14#5) (x := pm (hi x358c) (hi x358c)) rfl (fun x35a0 ex35a0 => ?_)
  -- 35a4: Instr.simdPmull false true 0x10#5 0x10#5 0x01#5
  refine stv' hrun (f_35a4 hP hCL) (ex_pmull 0x01#5 0x10#5 0x10#5) (x := pm (lo x359c) (lo x359c)) rfl (fun x35a4 ex35a4 => ?_)
  -- 35a8: Instr.simdExt true 0x02#5 0x8#4 0x00#5 0x11#5
  refine stv' hrun (f_35a8 hP hCL) (ex_ext8 0x11#5 0x00#5 0x02#5) (x := lo x35a0 ++ hi x3598) rfl (fun x35a8 ex35a8 => ?_)
  -- 35ac: Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x00#5 0x12#5
  refine stv' hrun (f_35ac hP hCL) (ex_veor 0x12#5 0x00#5 0x02#5) (x := x3598 ^^^ x35a0) rfl (fun x35ac ex35ac => ?_)
  -- 35b0: Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x01#5 0x01#5
  refine stv' hrun (f_35b0 hP hCL) (ex_veor 0x01#5 0x01#5 0x11#5) (x := x35a4 ^^^ x35a8) rfl (fun x35b0 ex35b0 => ?_)
  -- 35b4: Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x01#5
  refine stv' hrun (f_35b4 hP hCL) (ex_veor 0x01#5 0x01#5 0x12#5) (x := x35b0 ^^^ x35ac) rfl (fun x35b4 ex35b4 => ?_)
  -- 35b8: Instr.simdPmull false true 0x13#5 0x00#5 0x12#5
  refine stv' hrun (f_35b8 hP hCL) (ex_pmull 0x12#5 0x00#5 0x13#5) (x := pm (lo x3598) (lo x355c)) rfl (fun x35b8 ex35b8 => ?_)
  -- 35bc: Instr.simdInsDup true true 0x08#5 0x8#4 0x01#5 0x02#5
  refine stv' hrun (f_35bc hP hCL) (ex_ins01 0x02#5 0x01#5) (x := ins01 x35a0 x35b4) rfl (fun x35bc ex35bc => ?_)
  -- 35c0: Instr.simdInsDup true true 0x18#5 0x0#4 0x00#5 0x01#5
  refine stv' hrun (f_35c0 hP hCL) (ex_ins10 0x01#5 0x00#5) (x := ins10 x35b4 x3598) rfl (fun x35c0 ex35c0 => ?_)
  -- 35c4: Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x00#5
  refine stv' hrun (f_35c4 hP hCL) (ex_veor 0x00#5 0x01#5 0x12#5) (x := x35c0 ^^^ x35b8) rfl (fun x35c4 ex35c4 => ?_)
  -- 35c8: Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x12#5
  refine stv' hrun (f_35c8 hP hCL) (ex_ext8 0x12#5 0x00#5 0x00#5) (x := lo x35c4 ++ hi x35c4) rfl (fun x35c8 ex35c8 => ?_)
  -- 35cc: Instr.simdPmull false true 0x13#5 0x00#5 0x00#5
  refine stv' hrun (f_35cc hP hCL) (ex_pmull 0x00#5 0x00#5 0x13#5) (x := pm (lo x35c4) (lo x355c)) rfl (fun x35cc ex35cc => ?_)
  -- 35d0: Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x12#5 0x12#5
  refine stv' hrun (f_35d0 hP hCL) (ex_veor 0x12#5 0x12#5 0x02#5) (x := x35c8 ^^^ x35bc) rfl (fun x35d0 ex35d0 => ?_)
  -- 35d4: Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x00#5 0x16#5
  refine stv' hrun (f_35d4 hP hCL) (ex_veor 0x16#5 0x00#5 0x12#5) (x := x35cc ^^^ x35d0) rfl (fun x35d4 ex35d4 => ?_)
  -- 35d8: Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x11#5
  refine stv' hrun (f_35d8 hP hCL) (ex_ext8 0x11#5 0x16#5 0x16#5) (x := lo x35d4 ++ hi x35d4) rfl (fun x35d8 ex35d8 => ?_)
  -- 35dc: Instr.simdThreeSame true true 0x0#2 0x16#5 0x03#5 0x11#5 0x11#5
  refine stv' hrun (f_35dc hP hCL) (ex_veor 0x11#5 0x11#5 0x16#5) (x := x35d8 ^^^ x35d4) rfl (fun x35dc ex35dc => ?_)
  -- 35e0: Instr.simdExt true 0x11#5 0x8#4 0x10#5 0x15#5
  refine stv' hrun (f_35e0 hP hCL) (ex_ext8 0x15#5 0x10#5 0x11#5) (x := lo x35dc ++ hi x359c) rfl (fun x35e0 ex35e0 => ?_)
  -- 35e4: Instr.simdLdSt1Multi false true 0x3#2 2 (Reg.gpr 0x00#5) true 0x1f#5 0x15#5
  obtain ⟨hc1, hm2⟩ := sat_write128 hm1 16 (by omega) x35e0
  have hlk2 := len_splice hlk1 16 (by decide) x35e0
  obtain ⟨hc2, hm3⟩ := sat_write128 hm2 32 (by omega) x35d4
  have hlk3 := len_splice hlk2 32 (by decide) x35d4
  have hcw35e4 := canWrite_slice hm1 16 32 (by omega)
  refine stC hrun hCL (f_35e4 hP hCL) (st1_2_post' _ 0x0#5 0x15#5 (by decide) (A := (a + BitVec.ofNat 64 16)) rfl rfl rfl (show (a + BitVec.ofNat 64 16) + 16#64 = a + BitVec.ofNat 64 32 from off16 a 16) (show (a + BitVec.ofNat 64 16) + 32#64 = a + BitVec.ofNat 64 48 from off32 a 16) hcw35e4) (fun hCL => ?_)
  -- 35e8: Instr.simdPmull false true 0x16#5 0x14#5 0x00#5
  refine stv' hrun (f_35e8 hP hCL) (ex_pmull 0x00#5 0x14#5 0x16#5) (x := pm (lo x358c) (lo x35d4)) rfl (fun x35e8 ex35e8 => ?_)
  -- 35ec: Instr.simdPmull false true 0x16#5 0x16#5 0x05#5
  refine stv' hrun (f_35ec hP hCL) (ex_pmull 0x05#5 0x16#5 0x16#5) (x := pm (lo x35d4) (lo x35d4)) rfl (fun x35ec ex35ec => ?_)
  -- 35f0: Instr.simdPmull true true 0x16#5 0x14#5 0x02#5
  refine stv' hrun (f_35f0 hP hCL) (ex_pmull2 0x02#5 0x14#5 0x16#5) (x := pm (hi x358c) (hi x35d4)) rfl (fun x35f0 ex35f0 => ?_)
  -- 35f4: Instr.simdPmull true true 0x16#5 0x16#5 0x07#5
  refine stv' hrun (f_35f4 hP hCL) (ex_pmull2 0x07#5 0x16#5 0x16#5) (x := pm (hi x35d4) (hi x35d4)) rfl (fun x35f4 ex35f4 => ?_)
  -- 35f8: Instr.simdPmull false true 0x11#5 0x10#5 0x01#5
  refine stv' hrun (f_35f8 hP hCL) (ex_pmull 0x01#5 0x10#5 0x11#5) (x := pm (lo x359c) (lo x35dc)) rfl (fun x35f8 ex35f8 => ?_)
  -- 35fc: Instr.simdPmull false true 0x11#5 0x11#5 0x06#5
  refine stv' hrun (f_35fc hP hCL) (ex_pmull 0x06#5 0x11#5 0x11#5) (x := pm (lo x35dc) (lo x35dc)) rfl (fun x35fc ex35fc => ?_)
  -- 3600: Instr.simdExt true 0x02#5 0x8#4 0x00#5 0x10#5
  refine stv' hrun (f_3600 hP hCL) (ex_ext8 0x10#5 0x00#5 0x02#5) (x := lo x35f0 ++ hi x35e8) rfl (fun x3600 ex3600 => ?_)
  -- 3604: Instr.simdExt true 0x07#5 0x8#4 0x05#5 0x11#5
  refine stv' hrun (f_3604 hP hCL) (ex_ext8 0x11#5 0x05#5 0x07#5) (x := lo x35f4 ++ hi x35ec) rfl (fun x3604 ex3604 => ?_)
  -- 3608: Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x00#5 0x12#5
  refine stv' hrun (f_3608 hP hCL) (ex_veor 0x12#5 0x00#5 0x02#5) (x := x35e8 ^^^ x35f0) rfl (fun x3608 ex3608 => ?_)
  -- 360c: Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x01#5 0x01#5
  refine stv' hrun (f_360c hP hCL) (ex_veor 0x01#5 0x01#5 0x10#5) (x := x35f8 ^^^ x3600) rfl (fun x360c ex360c => ?_)
  -- 3610: Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x05#5 0x04#5
  refine stv' hrun (f_3610 hP hCL) (ex_veor 0x04#5 0x05#5 0x07#5) (x := x35ec ^^^ x35f4) rfl (fun x3610 ex3610 => ?_)
  -- 3614: Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x06#5 0x06#5
  refine stv' hrun (f_3614 hP hCL) (ex_veor 0x06#5 0x06#5 0x11#5) (x := x35fc ^^^ x3604) rfl (fun x3614 ex3614 => ?_)
  -- 3618: Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x01#5
  refine stv' hrun (f_3618 hP hCL) (ex_veor 0x01#5 0x01#5 0x12#5) (x := x360c ^^^ x3608) rfl (fun x3618 ex3618 => ?_)
  -- 361c: Instr.simdPmull false true 0x13#5 0x00#5 0x12#5
  refine stv' hrun (f_361c hP hCL) (ex_pmull 0x12#5 0x00#5 0x13#5) (x := pm (lo x35e8) (lo x355c)) rfl (fun x361c ex361c => ?_)
  -- 3620: Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x06#5 0x06#5
  refine stv' hrun (f_3620 hP hCL) (ex_veor 0x06#5 0x06#5 0x04#5) (x := x3614 ^^^ x3610) rfl (fun x3620 ex3620 => ?_)
  -- 3624: Instr.simdPmull false true 0x13#5 0x05#5 0x04#5
  refine stv' hrun (f_3624 hP hCL) (ex_pmull 0x04#5 0x05#5 0x13#5) (x := pm (lo x35ec) (lo x355c)) rfl (fun x3624 ex3624 => ?_)
  -- 3628: Instr.simdInsDup true true 0x08#5 0x8#4 0x01#5 0x02#5
  refine stv' hrun (f_3628 hP hCL) (ex_ins01 0x02#5 0x01#5) (x := ins01 x35f0 x3618) rfl (fun x3628 ex3628 => ?_)
  -- 362c: Instr.simdInsDup true true 0x08#5 0x8#4 0x06#5 0x07#5
  refine stv' hrun (f_362c hP hCL) (ex_ins01 0x07#5 0x06#5) (x := ins01 x35f4 x3620) rfl (fun x362c ex362c => ?_)
  -- 3630: Instr.simdInsDup true true 0x18#5 0x0#4 0x00#5 0x01#5
  refine stv' hrun (f_3630 hP hCL) (ex_ins10 0x01#5 0x00#5) (x := ins10 x3618 x35e8) rfl (fun x3630 ex3630 => ?_)
  -- 3634: Instr.simdInsDup true true 0x18#5 0x0#4 0x05#5 0x06#5
  refine stv' hrun (f_3634 hP hCL) (ex_ins10 0x06#5 0x05#5) (x := ins10 x3620 x35ec) rfl (fun x3634 ex3634 => ?_)
  -- 3638: Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x00#5
  refine stv' hrun (f_3638 hP hCL) (ex_veor 0x00#5 0x01#5 0x12#5) (x := x3630 ^^^ x361c) rfl (fun x3638 ex3638 => ?_)
  -- 363c: Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x06#5 0x05#5
  refine stv' hrun (f_363c hP hCL) (ex_veor 0x05#5 0x06#5 0x04#5) (x := x3634 ^^^ x3624) rfl (fun x363c ex363c => ?_)
  -- 3640: Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x12#5
  refine stv' hrun (f_3640 hP hCL) (ex_ext8 0x12#5 0x00#5 0x00#5) (x := lo x3638 ++ hi x3638) rfl (fun x3640 ex3640 => ?_)
  -- 3644: Instr.simdExt true 0x05#5 0x8#4 0x05#5 0x04#5
  refine stv' hrun (f_3644 hP hCL) (ex_ext8 0x04#5 0x05#5 0x05#5) (x := lo x363c ++ hi x363c) rfl (fun x3644 ex3644 => ?_)
  -- 3648: Instr.simdPmull false true 0x13#5 0x00#5 0x00#5
  refine stv' hrun (f_3648 hP hCL) (ex_pmull 0x00#5 0x00#5 0x13#5) (x := pm (lo x3638) (lo x355c)) rfl (fun x3648 ex3648 => ?_)
  -- 364c: Instr.simdPmull false true 0x13#5 0x05#5 0x05#5
  refine stv' hrun (f_364c hP hCL) (ex_pmull 0x05#5 0x05#5 0x13#5) (x := pm (lo x363c) (lo x355c)) rfl (fun x364c ex364c => ?_)
  -- 3650: Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x12#5 0x12#5
  refine stv' hrun (f_3650 hP hCL) (ex_veor 0x12#5 0x12#5 0x02#5) (x := x3640 ^^^ x3628) rfl (fun x3650 ex3650 => ?_)
  -- 3654: Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x04#5 0x04#5
  refine stv' hrun (f_3654 hP hCL) (ex_veor 0x04#5 0x04#5 0x07#5) (x := x3644 ^^^ x362c) rfl (fun x3654 ex3654 => ?_)
  -- 3658: Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x00#5 0x17#5
  refine stv' hrun (f_3658 hP hCL) (ex_veor 0x17#5 0x00#5 0x12#5) (x := x3648 ^^^ x3650) rfl (fun x3658 ex3658 => ?_)
  -- 365c: Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x05#5 0x19#5
  refine stv' hrun (f_365c hP hCL) (ex_veor 0x19#5 0x05#5 0x04#5) (x := x364c ^^^ x3654) rfl (fun x365c ex365c => ?_)
  -- 3660: Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x10#5
  refine stv' hrun (f_3660 hP hCL) (ex_ext8 0x10#5 0x17#5 0x17#5) (x := lo x3658 ++ hi x3658) rfl (fun x3660 ex3660 => ?_)
  -- 3664: Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x11#5
  refine stv' hrun (f_3664 hP hCL) (ex_ext8 0x11#5 0x19#5 0x19#5) (x := lo x365c ++ hi x365c) rfl (fun x3664 ex3664 => ?_)
  -- 3668: Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x12#5
  refine stv' hrun (f_3668 hP hCL) (ex_ext8 0x12#5 0x16#5 0x16#5) (x := lo x35d4 ++ hi x35d4) rfl (fun x3668 ex3668 => ?_)
  -- 366c: Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x10#5 0x10#5
  refine stv' hrun (f_366c hP hCL) (ex_veor 0x10#5 0x10#5 0x17#5) (x := x3660 ^^^ x3658) rfl (fun x366c ex366c => ?_)
  -- 3670: Instr.simdThreeSame true true 0x0#2 0x19#5 0x03#5 0x11#5 0x11#5
  refine stv' hrun (f_3670 hP hCL) (ex_veor 0x11#5 0x11#5 0x19#5) (x := x3664 ^^^ x365c) rfl (fun x3670 ex3670 => ?_)
  -- 3674: Instr.simdThreeSame true true 0x0#2 0x16#5 0x03#5 0x12#5 0x12#5
  refine stv' hrun (f_3674 hP hCL) (ex_veor 0x12#5 0x12#5 0x16#5) (x := x3668 ^^^ x35d4) rfl (fun x3674 ex3674 => ?_)
  -- 3678: Instr.simdExt true 0x11#5 0x8#4 0x10#5 0x18#5
  refine stv' hrun (f_3678 hP hCL) (ex_ext8 0x18#5 0x10#5 0x11#5) (x := lo x3670 ++ hi x366c) rfl (fun x3678 ex3678 => ?_)
  -- 367c: Instr.simdLdSt1Multi false true 0x3#2 3 (Reg.gpr 0x00#5) true 0x1f#5 0x17#5
  obtain ⟨hc3, hm4⟩ := sat_write128 hm3 48 (by omega) x3658
  have hlk4 := len_splice hlk3 48 (by decide) x3658
  obtain ⟨hc4, hm5⟩ := sat_write128 hm4 64 (by omega) x3678
  have hlk5 := len_splice hlk4 64 (by decide) x3678
  obtain ⟨hc5, hm6⟩ := sat_write128 hm5 80 (by omega) x365c
  have hlk6 := len_splice hlk5 80 (by decide) x365c
  have hcw367c := canWrite_slice hm3 48 48 (by omega)
  refine stC hrun hCL (f_367c hP hCL) (st1_3_post' _ 0x0#5 0x17#5 (by decide) (A := (a + BitVec.ofNat 64 48)) rfl rfl rfl rfl (show (a + BitVec.ofNat 64 48) + 16#64 = a + BitVec.ofNat 64 64 from off16 a 48) (show (a + BitVec.ofNat 64 48) + 16#64 + 16#64 = a + BitVec.ofNat 64 80 from off16x2 a 48) (show (a + BitVec.ofNat 64 48) + 48#64 = a + BitVec.ofNat 64 96 from off48 a 48) hcw367c) (fun hCL => ?_)
  -- 3680: Instr.simdPmull false true 0x17#5 0x16#5 0x00#5
  refine stv' hrun (f_3680 hP hCL) (ex_pmull 0x00#5 0x16#5 0x17#5) (x := pm (lo x35d4) (lo x3658)) rfl (fun x3680 ex3680 => ?_)
  -- 3684: Instr.simdPmull false true 0x17#5 0x17#5 0x05#5
  refine stv' hrun (f_3684 hP hCL) (ex_pmull 0x05#5 0x17#5 0x17#5) (x := pm (lo x3658) (lo x3658)) rfl (fun x3684 ex3684 => ?_)
  -- 3688: Instr.simdPmull true true 0x17#5 0x16#5 0x02#5
  refine stv' hrun (f_3688 hP hCL) (ex_pmull2 0x02#5 0x16#5 0x17#5) (x := pm (hi x35d4) (hi x3658)) rfl (fun x3688 ex3688 => ?_)
  -- 368c: Instr.simdPmull true true 0x17#5 0x17#5 0x07#5
  refine stv' hrun (f_368c hP hCL) (ex_pmull2 0x07#5 0x17#5 0x17#5) (x := pm (hi x3658) (hi x3658)) rfl (fun x368c ex368c => ?_)
  -- 3690: Instr.simdPmull false true 0x12#5 0x10#5 0x01#5
  refine stv' hrun (f_3690 hP hCL) (ex_pmull 0x01#5 0x10#5 0x12#5) (x := pm (lo x366c) (lo x3674)) rfl (fun x3690 ex3690 => ?_)
  -- 3694: Instr.simdPmull false true 0x10#5 0x10#5 0x06#5
  refine stv' hrun (f_3694 hP hCL) (ex_pmull 0x06#5 0x10#5 0x10#5) (x := pm (lo x366c) (lo x366c)) rfl (fun x3694 ex3694 => ?_)
  -- 3698: Instr.simdExt true 0x02#5 0x8#4 0x00#5 0x10#5
  refine stv' hrun (f_3698 hP hCL) (ex_ext8 0x10#5 0x00#5 0x02#5) (x := lo x3688 ++ hi x3680) rfl (fun x3698 ex3698 => ?_)
  -- 369c: Instr.simdExt true 0x07#5 0x8#4 0x05#5 0x11#5
  refine stv' hrun (f_369c hP hCL) (ex_ext8 0x11#5 0x05#5 0x07#5) (x := lo x368c ++ hi x3684) rfl (fun x369c ex369c => ?_)
  -- 36a0: Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x00#5 0x12#5
  refine stv' hrun (f_36a0 hP hCL) (ex_veor 0x12#5 0x00#5 0x02#5) (x := x3680 ^^^ x3688) rfl (fun x36a0 ex36a0 => ?_)
  -- 36a4: Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x01#5 0x01#5
  refine stv' hrun (f_36a4 hP hCL) (ex_veor 0x01#5 0x01#5 0x10#5) (x := x3690 ^^^ x3698) rfl (fun x36a4 ex36a4 => ?_)
  -- 36a8: Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x05#5 0x04#5
  refine stv' hrun (f_36a8 hP hCL) (ex_veor 0x04#5 0x05#5 0x07#5) (x := x3684 ^^^ x368c) rfl (fun x36a8 ex36a8 => ?_)
  -- 36ac: Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x06#5 0x06#5
  refine stv' hrun (f_36ac hP hCL) (ex_veor 0x06#5 0x06#5 0x11#5) (x := x3694 ^^^ x369c) rfl (fun x36ac ex36ac => ?_)
  -- 36b0: Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x01#5
  refine stv' hrun (f_36b0 hP hCL) (ex_veor 0x01#5 0x01#5 0x12#5) (x := x36a4 ^^^ x36a0) rfl (fun x36b0 ex36b0 => ?_)
  -- 36b4: Instr.simdPmull false true 0x13#5 0x00#5 0x12#5
  refine stv' hrun (f_36b4 hP hCL) (ex_pmull 0x12#5 0x00#5 0x13#5) (x := pm (lo x3680) (lo x355c)) rfl (fun x36b4 ex36b4 => ?_)
  -- 36b8: Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x06#5 0x06#5
  refine stv' hrun (f_36b8 hP hCL) (ex_veor 0x06#5 0x06#5 0x04#5) (x := x36ac ^^^ x36a8) rfl (fun x36b8 ex36b8 => ?_)
  -- 36bc: Instr.simdPmull false true 0x13#5 0x05#5 0x04#5
  refine stv' hrun (f_36bc hP hCL) (ex_pmull 0x04#5 0x05#5 0x13#5) (x := pm (lo x3684) (lo x355c)) rfl (fun x36bc ex36bc => ?_)
  -- 36c0: Instr.simdInsDup true true 0x08#5 0x8#4 0x01#5 0x02#5
  refine stv' hrun (f_36c0 hP hCL) (ex_ins01 0x02#5 0x01#5) (x := ins01 x3688 x36b0) rfl (fun x36c0 ex36c0 => ?_)
  -- 36c4: Instr.simdInsDup true true 0x08#5 0x8#4 0x06#5 0x07#5
  refine stv' hrun (f_36c4 hP hCL) (ex_ins01 0x07#5 0x06#5) (x := ins01 x368c x36b8) rfl (fun x36c4 ex36c4 => ?_)
  -- 36c8: Instr.simdInsDup true true 0x18#5 0x0#4 0x00#5 0x01#5
  refine stv' hrun (f_36c8 hP hCL) (ex_ins10 0x01#5 0x00#5) (x := ins10 x36b0 x3680) rfl (fun x36c8 ex36c8 => ?_)
  -- 36cc: Instr.simdInsDup true true 0x18#5 0x0#4 0x05#5 0x06#5
  refine stv' hrun (f_36cc hP hCL) (ex_ins10 0x06#5 0x05#5) (x := ins10 x36b8 x3684) rfl (fun x36cc ex36cc => ?_)
  -- 36d0: Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x00#5
  refine stv' hrun (f_36d0 hP hCL) (ex_veor 0x00#5 0x01#5 0x12#5) (x := x36c8 ^^^ x36b4) rfl (fun x36d0 ex36d0 => ?_)
  -- 36d4: Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x06#5 0x05#5
  refine stv' hrun (f_36d4 hP hCL) (ex_veor 0x05#5 0x06#5 0x04#5) (x := x36cc ^^^ x36bc) rfl (fun x36d4 ex36d4 => ?_)
  -- 36d8: Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x12#5
  refine stv' hrun (f_36d8 hP hCL) (ex_ext8 0x12#5 0x00#5 0x00#5) (x := lo x36d0 ++ hi x36d0) rfl (fun x36d8 ex36d8 => ?_)
  -- 36dc: Instr.simdExt true 0x05#5 0x8#4 0x05#5 0x04#5
  refine stv' hrun (f_36dc hP hCL) (ex_ext8 0x04#5 0x05#5 0x05#5) (x := lo x36d4 ++ hi x36d4) rfl (fun x36dc ex36dc => ?_)
  -- 36e0: Instr.simdPmull false true 0x13#5 0x00#5 0x00#5
  refine stv' hrun (f_36e0 hP hCL) (ex_pmull 0x00#5 0x00#5 0x13#5) (x := pm (lo x36d0) (lo x355c)) rfl (fun x36e0 ex36e0 => ?_)
  -- 36e4: Instr.simdPmull false true 0x13#5 0x05#5 0x05#5
  refine stv' hrun (f_36e4 hP hCL) (ex_pmull 0x05#5 0x05#5 0x13#5) (x := pm (lo x36d4) (lo x355c)) rfl (fun x36e4 ex36e4 => ?_)
  -- 36e8: Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x12#5 0x12#5
  refine stv' hrun (f_36e8 hP hCL) (ex_veor 0x12#5 0x12#5 0x02#5) (x := x36d8 ^^^ x36c0) rfl (fun x36e8 ex36e8 => ?_)
  -- 36ec: Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x04#5 0x04#5
  refine stv' hrun (f_36ec hP hCL) (ex_veor 0x04#5 0x04#5 0x07#5) (x := x36dc ^^^ x36c4) rfl (fun x36ec ex36ec => ?_)
  -- 36f0: Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x00#5 0x1a#5
  refine stv' hrun (f_36f0 hP hCL) (ex_veor 0x1a#5 0x00#5 0x12#5) (x := x36e0 ^^^ x36e8) rfl (fun x36f0 ex36f0 => ?_)
  -- 36f4: Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x05#5 0x1c#5
  refine stv' hrun (f_36f4 hP hCL) (ex_veor 0x1c#5 0x05#5 0x04#5) (x := x36e4 ^^^ x36ec) rfl (fun x36f4 ex36f4 => ?_)
  -- 36f8: Instr.simdExt true 0x1a#5 0x8#4 0x1a#5 0x10#5
  refine stv' hrun (f_36f8 hP hCL) (ex_ext8 0x10#5 0x1a#5 0x1a#5) (x := lo x36f0 ++ hi x36f0) rfl (fun x36f8 ex36f8 => ?_)
  -- 36fc: Instr.simdExt true 0x1c#5 0x8#4 0x1c#5 0x11#5
  refine stv' hrun (f_36fc hP hCL) (ex_ext8 0x11#5 0x1c#5 0x1c#5) (x := lo x36f4 ++ hi x36f4) rfl (fun x36fc ex36fc => ?_)
  -- 3700: Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x12#5
  refine stv' hrun (f_3700 hP hCL) (ex_ext8 0x12#5 0x16#5 0x16#5) (x := lo x35d4 ++ hi x35d4) rfl (fun x3700 ex3700 => ?_)
  -- 3704: Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x10#5 0x10#5
  refine stv' hrun (f_3704 hP hCL) (ex_veor 0x10#5 0x10#5 0x1a#5) (x := x36f8 ^^^ x36f0) rfl (fun x3704 ex3704 => ?_)
  -- 3708: Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5
  refine stv' hrun (f_3708 hP hCL) (ex_veor 0x11#5 0x11#5 0x1c#5) (x := x36fc ^^^ x36f4) rfl (fun x3708 ex3708 => ?_)
  -- 370c: Instr.simdThreeSame true true 0x0#2 0x16#5 0x03#5 0x12#5 0x12#5
  refine stv' hrun (f_370c hP hCL) (ex_veor 0x12#5 0x12#5 0x16#5) (x := x3700 ^^^ x35d4) rfl (fun x370c ex370c => ?_)
  -- 3710: Instr.simdExt true 0x11#5 0x8#4 0x10#5 0x1b#5
  refine stv' hrun (f_3710 hP hCL) (ex_ext8 0x1b#5 0x10#5 0x11#5) (x := lo x3708 ++ hi x3704) rfl (fun x3710 ex3710 => ?_)
  -- 3714: Instr.simdLdSt1Multi false true 0x3#2 3 (Reg.gpr 0x00#5) true 0x1f#5 0x1a#5
  obtain ⟨hc6, hm7⟩ := sat_write128 hm6 96 (by omega) x36f0
  have hlk7 := len_splice hlk6 96 (by decide) x36f0
  obtain ⟨hc7, hm8⟩ := sat_write128 hm7 112 (by omega) x3710
  have hlk8 := len_splice hlk7 112 (by decide) x3710
  obtain ⟨hc8, hm9⟩ := sat_write128 hm8 128 (by omega) x36f4
  have hlk9 := len_splice hlk8 128 (by decide) x36f4
  have hcw3714 := canWrite_slice hm6 96 48 (by omega)
  refine stC hrun hCL (f_3714 hP hCL) (st1_3_post' _ 0x0#5 0x1a#5 (by decide) (A := (a + BitVec.ofNat 64 96)) rfl rfl rfl rfl (show (a + BitVec.ofNat 64 96) + 16#64 = a + BitVec.ofNat 64 112 from off16 a 96) (show (a + BitVec.ofNat 64 96) + 16#64 + 16#64 = a + BitVec.ofNat 64 128 from off16x2 a 96) (show (a + BitVec.ofNat 64 96) + 48#64 = a + BitVec.ofNat 64 144 from off48 a 96) hcw3714) (fun hCL => ?_)
  -- 3718: Instr.simdPmull false true 0x1a#5 0x16#5 0x00#5
  refine stv' hrun (f_3718 hP hCL) (ex_pmull 0x00#5 0x16#5 0x1a#5) (x := pm (lo x35d4) (lo x36f0)) rfl (fun x3718 ex3718 => ?_)
  -- 371c: Instr.simdPmull false true 0x1c#5 0x16#5 0x05#5
  refine stv' hrun (f_371c hP hCL) (ex_pmull 0x05#5 0x16#5 0x1c#5) (x := pm (lo x35d4) (lo x36f4)) rfl (fun x371c ex371c => ?_)
  -- 3720: Instr.simdPmull true true 0x1a#5 0x16#5 0x02#5
  refine stv' hrun (f_3720 hP hCL) (ex_pmull2 0x02#5 0x16#5 0x1a#5) (x := pm (hi x35d4) (hi x36f0)) rfl (fun x3720 ex3720 => ?_)
  -- 3724: Instr.simdPmull true true 0x1c#5 0x16#5 0x07#5
  refine stv' hrun (f_3724 hP hCL) (ex_pmull2 0x07#5 0x16#5 0x1c#5) (x := pm (hi x35d4) (hi x36f4)) rfl (fun x3724 ex3724 => ?_)
  -- 3728: Instr.simdPmull false true 0x12#5 0x10#5 0x01#5
  refine stv' hrun (f_3728 hP hCL) (ex_pmull 0x01#5 0x10#5 0x12#5) (x := pm (lo x3704) (lo x370c)) rfl (fun x3728 ex3728 => ?_)
  -- 372c: Instr.simdPmull false true 0x12#5 0x11#5 0x06#5
  refine stv' hrun (f_372c hP hCL) (ex_pmull 0x06#5 0x11#5 0x12#5) (x := pm (lo x3708) (lo x370c)) rfl (fun x372c ex372c => ?_)
  -- 3730: Instr.simdExt true 0x02#5 0x8#4 0x00#5 0x10#5
  refine stv' hrun (f_3730 hP hCL) (ex_ext8 0x10#5 0x00#5 0x02#5) (x := lo x3720 ++ hi x3718) rfl (fun x3730 ex3730 => ?_)
  -- 3734: Instr.simdExt true 0x07#5 0x8#4 0x05#5 0x11#5
  refine stv' hrun (f_3734 hP hCL) (ex_ext8 0x11#5 0x05#5 0x07#5) (x := lo x3724 ++ hi x371c) rfl (fun x3734 ex3734 => ?_)
  -- 3738: Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x00#5 0x12#5
  refine stv' hrun (f_3738 hP hCL) (ex_veor 0x12#5 0x00#5 0x02#5) (x := x3718 ^^^ x3720) rfl (fun x3738 ex3738 => ?_)
  -- 373c: Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x01#5 0x01#5
  refine stv' hrun (f_373c hP hCL) (ex_veor 0x01#5 0x01#5 0x10#5) (x := x3728 ^^^ x3730) rfl (fun x373c ex373c => ?_)
  -- 3740: Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x05#5 0x04#5
  refine stv' hrun (f_3740 hP hCL) (ex_veor 0x04#5 0x05#5 0x07#5) (x := x371c ^^^ x3724) rfl (fun x3740 ex3740 => ?_)
  -- 3744: Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x06#5 0x06#5
  refine stv' hrun (f_3744 hP hCL) (ex_veor 0x06#5 0x06#5 0x11#5) (x := x372c ^^^ x3734) rfl (fun x3744 ex3744 => ?_)
  -- 3748: Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x01#5
  refine stv' hrun (f_3748 hP hCL) (ex_veor 0x01#5 0x01#5 0x12#5) (x := x373c ^^^ x3738) rfl (fun x3748 ex3748 => ?_)
  -- 374c: Instr.simdPmull false true 0x13#5 0x00#5 0x12#5
  refine stv' hrun (f_374c hP hCL) (ex_pmull 0x12#5 0x00#5 0x13#5) (x := pm (lo x3718) (lo x355c)) rfl (fun x374c ex374c => ?_)
  -- 3750: Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x06#5 0x06#5
  refine stv' hrun (f_3750 hP hCL) (ex_veor 0x06#5 0x06#5 0x04#5) (x := x3744 ^^^ x3740) rfl (fun x3750 ex3750 => ?_)
  -- 3754: Instr.simdPmull false true 0x13#5 0x05#5 0x04#5
  refine stv' hrun (f_3754 hP hCL) (ex_pmull 0x04#5 0x05#5 0x13#5) (x := pm (lo x371c) (lo x355c)) rfl (fun x3754 ex3754 => ?_)
  -- 3758: Instr.simdInsDup true true 0x08#5 0x8#4 0x01#5 0x02#5
  refine stv' hrun (f_3758 hP hCL) (ex_ins01 0x02#5 0x01#5) (x := ins01 x3720 x3748) rfl (fun x3758 ex3758 => ?_)
  -- 375c: Instr.simdInsDup true true 0x08#5 0x8#4 0x06#5 0x07#5
  refine stv' hrun (f_375c hP hCL) (ex_ins01 0x07#5 0x06#5) (x := ins01 x3724 x3750) rfl (fun x375c ex375c => ?_)
  -- 3760: Instr.simdInsDup true true 0x18#5 0x0#4 0x00#5 0x01#5
  refine stv' hrun (f_3760 hP hCL) (ex_ins10 0x01#5 0x00#5) (x := ins10 x3748 x3718) rfl (fun x3760 ex3760 => ?_)
  -- 3764: Instr.simdInsDup true true 0x18#5 0x0#4 0x05#5 0x06#5
  refine stv' hrun (f_3764 hP hCL) (ex_ins10 0x06#5 0x05#5) (x := ins10 x3750 x371c) rfl (fun x3764 ex3764 => ?_)
  -- 3768: Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x00#5
  refine stv' hrun (f_3768 hP hCL) (ex_veor 0x00#5 0x01#5 0x12#5) (x := x3760 ^^^ x374c) rfl (fun x3768 ex3768 => ?_)
  -- 376c: Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x06#5 0x05#5
  refine stv' hrun (f_376c hP hCL) (ex_veor 0x05#5 0x06#5 0x04#5) (x := x3764 ^^^ x3754) rfl (fun x376c ex376c => ?_)
  -- 3770: Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x12#5
  refine stv' hrun (f_3770 hP hCL) (ex_ext8 0x12#5 0x00#5 0x00#5) (x := lo x3768 ++ hi x3768) rfl (fun x3770 ex3770 => ?_)
  -- 3774: Instr.simdExt true 0x05#5 0x8#4 0x05#5 0x04#5
  refine stv' hrun (f_3774 hP hCL) (ex_ext8 0x04#5 0x05#5 0x05#5) (x := lo x376c ++ hi x376c) rfl (fun x3774 ex3774 => ?_)
  -- 3778: Instr.simdPmull false true 0x13#5 0x00#5 0x00#5
  refine stv' hrun (f_3778 hP hCL) (ex_pmull 0x00#5 0x00#5 0x13#5) (x := pm (lo x3768) (lo x355c)) rfl (fun x3778 ex3778 => ?_)
  -- 377c: Instr.simdPmull false true 0x13#5 0x05#5 0x05#5
  refine stv' hrun (f_377c hP hCL) (ex_pmull 0x05#5 0x05#5 0x13#5) (x := pm (lo x376c) (lo x355c)) rfl (fun x377c ex377c => ?_)
  -- 3780: Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x12#5 0x12#5
  refine stv' hrun (f_3780 hP hCL) (ex_veor 0x12#5 0x12#5 0x02#5) (x := x3770 ^^^ x3758) rfl (fun x3780 ex3780 => ?_)
  -- 3784: Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x04#5 0x04#5
  refine stv' hrun (f_3784 hP hCL) (ex_veor 0x04#5 0x04#5 0x07#5) (x := x3774 ^^^ x375c) rfl (fun x3784 ex3784 => ?_)
  -- 3788: Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x00#5 0x1d#5
  refine stv' hrun (f_3788 hP hCL) (ex_veor 0x1d#5 0x00#5 0x12#5) (x := x3778 ^^^ x3780) rfl (fun x3788 ex3788 => ?_)
  -- 378c: Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x05#5 0x1f#5
  refine stv' hrun (f_378c hP hCL) (ex_veor 0x1f#5 0x05#5 0x04#5) (x := x377c ^^^ x3784) rfl (fun x378c ex378c => ?_)
  -- 3790: Instr.simdExt true 0x1d#5 0x8#4 0x1d#5 0x10#5
  refine stv' hrun (f_3790 hP hCL) (ex_ext8 0x10#5 0x1d#5 0x1d#5) (x := lo x3788 ++ hi x3788) rfl (fun x3790 ex3790 => ?_)
  -- 3794: Instr.simdExt true 0x1f#5 0x8#4 0x1f#5 0x11#5
  refine stv' hrun (f_3794 hP hCL) (ex_ext8 0x11#5 0x1f#5 0x1f#5) (x := lo x378c ++ hi x378c) rfl (fun x3794 ex3794 => ?_)
  -- 3798: Instr.simdThreeSame true true 0x0#2 0x1d#5 0x03#5 0x10#5 0x10#5
  refine stv' hrun (f_3798 hP hCL) (ex_veor 0x10#5 0x10#5 0x1d#5) (x := x3790 ^^^ x3788) rfl (fun x3798 ex3798 => ?_)
  -- 379c: Instr.simdThreeSame true true 0x0#2 0x1f#5 0x03#5 0x11#5 0x11#5
  refine stv' hrun (f_379c hP hCL) (ex_veor 0x11#5 0x11#5 0x1f#5) (x := x3794 ^^^ x378c) rfl (fun x379c ex379c => ?_)
  -- 37a0: Instr.simdExt true 0x11#5 0x8#4 0x10#5 0x1e#5
  refine stv' hrun (f_37a0 hP hCL) (ex_ext8 0x1e#5 0x10#5 0x11#5) (x := lo x379c ++ hi x3798) rfl (fun x37a0 ex37a0 => ?_)
  -- 37a4: Instr.simdLdSt1Multi false true 0x3#2 3 (Reg.gpr 0x00#5) false 0x00#5 0x1d#5
  obtain ⟨hc9, hm10⟩ := sat_write128 hm9 144 (by omega) x3788
  have hlk10 := len_splice hlk9 144 (by decide) x3788
  obtain ⟨hc10, hm11⟩ := sat_write128 hm10 160 (by omega) x37a0
  have hlk11 := len_splice hlk10 160 (by decide) x37a0
  obtain ⟨hc11, hm12⟩ := sat_write128 hm11 176 (by omega) x378c
  have hlk12 := len_splice hlk11 176 (by decide) x378c
  have hcw37a4 := canWrite_slice hm9 144 48 (by omega)
  refine stC hrun hCL (f_37a4 hP hCL) (st1_3' _ 0x0#5 _ 0x1d#5 (by decide) (A := (a + BitVec.ofNat 64 144)) rfl rfl rfl rfl (show (a + BitVec.ofNat 64 144) + 16#64 = a + BitVec.ofNat 64 160 from off16 a 144) (show (a + BitVec.ofNat 64 144) + 16#64 + 16#64 = a + BitVec.ofNat 64 176 from off16x2 a 144)  hcw37a4) (fun hCL => ?_)
  -- ret
  refine Reach.mk hrun (f_37a8 hP hCL) ?_
  rw [ex_ret]
  -- values
  have h1 : x358c = T H 1 := by
    simp only [ex358c, ex3588, ex357c, ex3560, ex3580, ex3578, ex3570, ex356c, ex3564, ex3584, ex3574, ex3568, ex3554, ex3558, ex355c]
    exact twist_code H
  have k : ∀ y z : BitVec 128, z = (lo y ++ hi y) ^^^ y →
      lo z = lo y ^^^ hi y ∧ hi z = hi y ^^^ lo y := fun y z h => kara_ext y z h
  have kx359c : x359c = (lo x358c ++ hi x358c) ^^^ x358c := by
    simp only [ex359c, ex3594]
  have h2 : x35d4 = T H 2 := by
    have e : x35d4 = AesGcmGh.red (pm (lo x358c) (lo x358c)) (pm (hi x358c) (hi x358c)) (pm (lo x359c) (lo x359c)) := by
      simp only [ex35d4, ex35cc, ex35c4, ex35c0, ex35b4, ex35b0, ex35a4, ex35a8, ex3598, ex35a0, ex35ac, ex35b8, ex35d0, ex35c8, ex35bc, ex355c]
      rfl
    have ka' := (k _ _ kx359c).1
    have kb' := (k _ _ kx359c).1
    rw [h1] at ka'
    rw [h1] at kb'
    rw [e]; simp only [h1, h1]
    exact T_prod H 1 1 2 rfl (by decide) (by decide) _ _ ka' kb' 
  have kx35dc : x35dc = (lo x35d4 ++ hi x35d4) ^^^ x35d4 := by
    simp only [ex35dc, ex35d8]
  have h3 : x3658 = T H 3 := by
    have e : x3658 = AesGcmGh.red (pm (lo x358c) (lo x35d4)) (pm (hi x358c) (hi x35d4)) (pm (lo x359c) (lo x35dc)) := by
      simp only [ex3658, ex3648, ex3638, ex3630, ex3618, ex360c, ex35f8, ex3600, ex35e8, ex35f0, ex3608, ex361c, ex3650, ex3640, ex3628, ex355c]
      rfl
    have ka' := (k _ _ kx359c).1
    have kb' := (k _ _ kx35dc).1
    rw [h1] at ka'
    rw [h2] at kb'
    rw [e]; simp only [h1, h2]
    exact T_prod H 1 2 3 rfl (by decide) (by decide) _ _ ka' kb' 
  have h4 : x365c = T H 4 := by
    have e : x365c = AesGcmGh.red (pm (lo x35d4) (lo x35d4)) (pm (hi x35d4) (hi x35d4)) (pm (lo x35dc) (lo x35dc)) := by
      simp only [ex365c, ex364c, ex363c, ex3634, ex3620, ex3614, ex35fc, ex3604, ex35ec, ex35f4, ex3610, ex3624, ex3654, ex3644, ex362c, ex355c]
      rfl
    have ka' := (k _ _ kx35dc).1
    have kb' := (k _ _ kx35dc).1
    rw [h2] at ka'
    rw [h2] at kb'
    rw [e]; simp only [h2, h2]
    exact T_prod H 2 2 4 rfl (by decide) (by decide) _ _ ka' kb' 
  have kx366c : x366c = (lo x3658 ++ hi x3658) ^^^ x3658 := by
    simp only [ex366c, ex3660]
  have kx3674 : x3674 = (lo x35d4 ++ hi x35d4) ^^^ x35d4 := by
    simp only [ex3674, ex3668]
  have h5 : x36f0 = T H 5 := by
    have e : x36f0 = AesGcmGh.red (pm (lo x35d4) (lo x3658)) (pm (hi x35d4) (hi x3658)) (pm (lo x366c) (lo x3674)) := by
      simp only [ex36f0, ex36e0, ex36d0, ex36c8, ex36b0, ex36a4, ex3690, ex3698, ex3680, ex3688, ex36a0, ex36b4, ex36e8, ex36d8, ex36c0, ex355c]
      rfl
    rw [AesGcmGh.pm_comm (lo x366c) (lo x3674)] at e
    have ka' := (k _ _ kx3674).1
    have kb' := (k _ _ kx366c).1
    rw [h2] at ka'
    rw [h3] at kb'
    rw [e]; simp only [h2, h3]
    exact T_prod H 2 3 5 rfl (by decide) (by decide) _ _ ka' kb' 
  have h6 : x36f4 = T H 6 := by
    have e : x36f4 = AesGcmGh.red (pm (lo x3658) (lo x3658)) (pm (hi x3658) (hi x3658)) (pm (lo x366c) (lo x366c)) := by
      simp only [ex36f4, ex36e4, ex36d4, ex36cc, ex36b8, ex36ac, ex3694, ex369c, ex3684, ex368c, ex36a8, ex36bc, ex36ec, ex36dc, ex36c4, ex355c]
      rfl
    have ka' := (k _ _ kx366c).1
    have kb' := (k _ _ kx366c).1
    rw [h3] at ka'
    rw [h3] at kb'
    rw [e]; simp only [h3, h3]
    exact T_prod H 3 3 6 rfl (by decide) (by decide) _ _ ka' kb' 
  have kx3704 : x3704 = (lo x36f0 ++ hi x36f0) ^^^ x36f0 := by
    simp only [ex3704, ex36f8]
  have kx370c : x370c = (lo x35d4 ++ hi x35d4) ^^^ x35d4 := by
    simp only [ex370c, ex3700]
  have h7 : x3788 = T H 7 := by
    have e : x3788 = AesGcmGh.red (pm (lo x35d4) (lo x36f0)) (pm (hi x35d4) (hi x36f0)) (pm (lo x3704) (lo x370c)) := by
      simp only [ex3788, ex3778, ex3768, ex3760, ex3748, ex373c, ex3728, ex3730, ex3718, ex3720, ex3738, ex374c, ex3780, ex3770, ex3758, ex355c]
      rfl
    rw [AesGcmGh.pm_comm (lo x3704) (lo x370c)] at e
    have ka' := (k _ _ kx370c).1
    have kb' := (k _ _ kx3704).1
    rw [h2] at ka'
    rw [h5] at kb'
    rw [e]; simp only [h2, h5]
    exact T_prod H 2 5 7 rfl (by decide) (by decide) _ _ ka' kb' 
  have kx3708 : x3708 = (lo x36f4 ++ hi x36f4) ^^^ x36f4 := by
    simp only [ex3708, ex36fc]
  have h8 : x378c = T H 8 := by
    have e : x378c = AesGcmGh.red (pm (lo x35d4) (lo x36f4)) (pm (hi x35d4) (hi x36f4)) (pm (lo x3708) (lo x370c)) := by
      simp only [ex378c, ex377c, ex376c, ex3764, ex3750, ex3744, ex372c, ex3734, ex371c, ex3724, ex3740, ex3754, ex3784, ex3774, ex375c, ex355c]
      rfl
    rw [AesGcmGh.pm_comm (lo x3708) (lo x370c)] at e
    have ka' := (k _ _ kx370c).1
    have kb' := (k _ _ kx3708).1
    rw [h2] at ka'
    rw [h6] at kb'
    rw [e]; simp only [h2, h6]
    exact T_prod H 2 6 8 rfl (by decide) (by decide) _ _ ka' kb' 
  have m1 : x35e0 = kara (T H 2) ++ kara (T H 1) := by
    simp only [ex35e0]
    exact mid_eq _ _ _ _ (by rw [(k _ _ kx35dc).1, h2]) (by rw [(k _ _ kx359c).2, h1])
  have kx3670 : x3670 = (lo x365c ++ hi x365c) ^^^ x365c := by
    simp only [ex3670, ex3664]
  have m3 : x3678 = kara (T H 4) ++ kara (T H 3) := by
    simp only [ex3678]
    exact mid_eq _ _ _ _ (by rw [(k _ _ kx3670).1, h4]) (by rw [(k _ _ kx366c).2, h3])
  have m5 : x3710 = kara (T H 6) ++ kara (T H 5) := by
    simp only [ex3710]
    exact mid_eq _ _ _ _ (by rw [(k _ _ kx3708).1, h6]) (by rw [(k _ _ kx3704).2, h5])
  have kx3798 : x3798 = (lo x3788 ++ hi x3788) ^^^ x3788 := by
    simp only [ex3798, ex3790]
  have kx379c : x379c = (lo x378c ++ hi x378c) ^^^ x378c := by
    simp only [ex379c, ex3794]
  have m7 : x37a0 = kara (T H 8) ++ kara (T H 7) := by
    simp only [ex37a0]
    exact mid_eq _ _ _ _ (by rw [(k _ _ kx379c).1, h8]) (by rw [(k _ _ kx3798).2, h7])
  have hlist : (splice (splice (splice (splice (splice (splice (splice (splice (splice (splice (splice (splice ht 0 (leBytes 16 x358c)) 16 (leBytes 16 x35e0)) 32 (leBytes 16 x35d4)) 48 (leBytes 16 x3658)) 64 (leBytes 16 x3678)) 80 (leBytes 16 x365c)) 96 (leBytes 16 x36f0)) 112 (leBytes 16 x3710)) 128 (leBytes 16 x36f4)) 144 (leBytes 16 x3788)) 160 (leBytes 16 x37a0)) 176 (leBytes 16 x378c)) = htable H := by
    rw [splice12 ht hl, h1, m1, h2, h3, m3, h4, h5, m5, h6, h7, m7, h8, ← htable_eq]
  rw [hlist] at hm12
  refine Reach.done ⟨⟨?_, rfl, hrun⟩, ⟨rfl, ?_⟩, ?_⟩
  · simp only [mkS_pc, upd_apply, BitVec.reduceEq, reduceIte]; rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [calleeSavedVRegs, VRegFile.calleeSaved, mkS, State.readReg64, RegFile.read, VRegFile.read,
        upd_apply, Reg.fp]
  · simp only [mkS_mem]
    exact Satisfies.of_eq hm12 (by
      show _ = _
      simp only [initV8Spec, e0, e1]; ac_rfl)

end AesGcmGhAllX

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmGhAllX

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian

theorem init_exported : "gcm_init_v8" ∈ opensslDebianAesGcmAllLib.exports := by
  unfold opensslDebianAesGcmAllLib; decide +kernel

theorem init_symbol : "gcm_init_v8" ∈ opensslDebianAesGcmAllText.symbols.map Prod.fst := by
  unfold opensslDebianAesGcmAllText; decide +kernel

theorem init_addr : lookup "gcm_init_v8" opensslDebianAesGcmAllText.symbols = some 13648 := by
  unfold opensslDebianAesGcmAllText; decide +kernel

theorem hasBits_of_reqPmull {cpu : V2.Cpu} (h : ReqPmull cpu) :
    CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.PMULL] cpu := by
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  exacts [h.1.1, h.1.2, h.2]

theorem publicOk_gcm_init_v8_dev : publicOk "gcm_init_v8" (onCpu ReqPmull initV8Spec) := by
  refine publicOk_of 13648 init_exported init_addr init_symbol ?_
  intro cpu pl ex hE x R s0 hpc hrun hpre _ hCL
  have h' : s0.mem ⊨ ⌜ReqPmull cpu⌝ ∗ (initV8Spec.pre x s0 ∗ roData pl ∗ R) :=
    Satisfies.of_eq hpre (by simp only [onCpu, withPure, sepConj_assoc])
  obtain ⟨hreq, hm⟩ := sat_pure_sep.mp h'
  haveI : HasBits cpu := ⟨hasBits_of_reqPmull hreq⟩
  exact init_ok pl ex hE x R s0 (by rw [hpc]) hrun hm hCL

end AesGcmGhAllX

end
end

section
open AesGcmDebianAll

theorem solution :
    publicOk "gcm_init_v8" (onCpu ReqPmull AesGcmDebian.initV8Spec) := by
  apply AesGcmGhAllX.publicOk_gcm_init_v8_dev <;> assumption

end
