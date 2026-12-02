-- Prove2me | solution 1 for AesGcmDebianAll.publicOk_gcm_ghash_v8
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:20:44.09426+00:00
-- url     : https://prove2.me/submissions/655e1b19-cee9-492e-86cd-681d9c15d50c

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

theorem ex_cmp_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, hn]

theorem ex_bcond (c : CondCode) (off : BitVec 64) :
    execInstWithSvc svc (.bCond c off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if ConditionHolds c ps then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : ConditionHolds c ps <;> simp [execInstWithSvc, h]

theorem ex_b (off : BitVec 64) :
    execInstWithSvc svc (.b off) (mkS s0 pc r sp ps m v) = mkS s0 (pc + off) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_hint (k : BitVec 7) :
    execInstWithSvc svc (.hint k) (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_ret :
    execInstWithSvc svc (.ret (.gpr 30#5)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r 30#5) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_movz64 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W64 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, execMoveWide, State.writeReg, hd]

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

/-- `REV64` on one doubleword, 8-bit elements (as the semantics computes it). -/
def revD (d : BitVec 64) : BitVec 64 := Id.run do
  let mut acc : BitVec 64 := 0#64
  let m64 : BitVec 64 := (1#64 <<< 8) - 1#64
  for i in [0:8] do
    let elem := (d >>> (i * 8)) &&& m64
    acc := acc ||| (elem <<< ((8 - 1 - i) * 8))
  return acc

/-- `REV64 Vd.16B`. -/
def rev64 (v : BitVec 128) : BitVec 128 := revD (v.extractLsb' 64 64) ++ revD (v.truncate 64)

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

/-- `REV64 Vd.16B, Vn.16B`. -/
theorem ex_rev64 (d n : BitVec 5) :
    execInstWithSvc svc (.simdTwoRegMisc true false 0#2 0#5 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v d (rev64 (v n))) := by
  rw [← mkS_advancePC, ← mkS_writeV]; rfl

/-! ## Loads and stores of vector registers

`LD1`/`ST1` of 1–4 `Q` registers, without and with post-increment by the transfer size
(`rm = 31`), and `LDR`/`STR`/`LDP`/`STP` of `Q` registers. -/

theorem ex_ld1_1 (sz : BitVec 2) (n k t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canRead (r n) 16 = true) :
    execInstWithSvc svc (.simdLdSt1Multi true true sz 1 (.gpr n) false k t) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v t (m.read128 (r n))) := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdLoadRegs, Memory.readSimdSized,
    hn, hc]

theorem ex_ld1_2 (sz : BitVec 2) (n k t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canRead (r n) 32 = true) :
    execInstWithSvc svc (.simdLdSt1Multi true true sz 2 (.gpr n) false k t) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m
        (upd (upd v t (m.read128 (r n))) (t + 1#5) (m.read128 (r n + 16#64))) := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdLoadRegs, Memory.readSimdSized,
    hn, hc]

theorem ex_ld1_1_post (sz : BitVec 2) (n t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canRead (r n) 16 = true) :
    execInstWithSvc svc (.simdLdSt1Multi true true sz 1 (.gpr n) true 31#5 t)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + 16#64)) sp ps m (upd v t (m.read128 (r n))) := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdLoadRegs, Memory.readSimdSized,
    hn, hc]

theorem ex_ld1_2_post (sz : BitVec 2) (n t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canRead (r n) 32 = true) :
    execInstWithSvc svc (.simdLdSt1Multi true true sz 2 (.gpr n) true 31#5 t)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + 32#64)) sp ps m
        (upd (upd v t (m.read128 (r n))) (t + 1#5) (m.read128 (r n + 16#64))) := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdLoadRegs, Memory.readSimdSized,
    hn, hc]

theorem ex_ld1_3_post (sz : BitVec 2) (n t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canRead (r n) 48 = true) :
    execInstWithSvc svc (.simdLdSt1Multi true true sz 3 (.gpr n) true 31#5 t)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + 48#64)) sp ps m
        (upd (upd (upd v t (m.read128 (r n))) (t + 1#5) (m.read128 (r n + 16#64))) (t + 1#5 + 1#5)
          (m.read128 (r n + 16#64 + 16#64))) := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdLoadRegs, Memory.readSimdSized,
    hn, hc]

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

theorem ex_st1_1 (sz : BitVec 2) (n k t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canWrite (r n) 16 = true) :
    execInstWithSvc svc (.simdLdSt1Multi false true sz 1 (.gpr n) false k t) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write128 (r n) (v t)) v := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdStoreRegs, Memory.writeSimdSized,
    hn, hc]

end exec

end AesGcmAllFw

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

theorem pm_xor_left (a b c : BitVec 64) : pm (a ^^^ b) c = pm a c ^^^ pm b c := by
  apply poly_inj; simp only [pm, poly_polyMul, poly_xor, add_mul]

/-! ## `montReduce` is linear -/

theorem extract_xor {w : ℕ} (a b : BitVec w) (s n : ℕ) :
    (a ^^^ b).extractLsb' s n = a.extractLsb' s n ^^^ b.extractLsb' s n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

theorem append_xor_append {n m : ℕ} (a b : BitVec n) (c d : BitVec m) :
    (a ^^^ b) ++ (c ^^^ d) = (a ++ c) ^^^ (b ++ d) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_xor]
  split <;> rfl

theorem montReduce_xor (P Q : BitVec 256) : montReduce (P ^^^ Q) = montReduce P ^^^ montReduce Q := by
  have p : ∀ a b c, Arm64.polyMul 64 (a ^^^ b) c = Arm64.polyMul 64 a c ^^^ Arm64.polyMul 64 b c :=
    pm_xor_left
  simp only [montReduce, extract_xor, append_xor_append, p]
  ac_rfl

/-! ## The Karatsuba form of a 256-bit product -/

/-- The 256-bit value with low product `L`, high product `H` and middle product `M`. -/
def K (L H M : BitVec 128) : BitVec 256 :=
  (hi H ++ (lo H ^^^ hi (M ^^^ L ^^^ H))) ++ ((hi L ^^^ lo (M ^^^ L ^^^ H)) ++ lo L)

theorem app_congr {n m : ℕ} {a a' : BitVec n} {b b' : BitVec m} (h : a = a') (h' : b = b') :
    a ++ b = a' ++ b' := by rw [h, h']

theorem K_xor (a b c a' b' c' : BitVec 128) :
    K (a ^^^ a') (b ^^^ b') (c ^^^ c') = K a b c ^^^ K a' b' c' := by
  unfold K
  rw [← append_xor_append, ← append_xor_append, ← append_xor_append]
  simp only [lo_xor, hi_xor]
  refine app_congr (app_congr ?_ ?_) (app_congr ?_ ?_) <;> ac_rfl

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

theorem gm_assoc (a b c : BitVec 128) :
    Sp80038D.mul (Sp80038D.mul a b) c = Sp80038D.mul a (Sp80038D.mul b c) :=
  eq_of_ι_phi (by rw [ι_mul, ι_mul, ι_mul, ι_mul, mul_assoc])

theorem gm_xor_left (a b c : BitVec 128) :
    Sp80038D.mul (a ^^^ b) c = Sp80038D.mul a c ^^^ Sp80038D.mul b c :=
  eq_of_ι_phi (by rw [phi_xor, map_add, ι_mul, ι_mul, ι_mul, phi_xor, map_add, add_mul])

/-! ## Products against the twisted table -/

/-- One block against a twisted power. -/
theorem mont_pow (x H : BitVec 128) :
    montReduce (clmul x (twist H)) = Sp80038D.mul x H :=
  AesGcmDebian.montReduce_clmul_twist_eq_mul x H

/-! ## GHASH -/

/-- `GHASH` continued from `Y` over the blocks `cs`. -/
def G (H : BitVec 128) (Y : BitVec 128) (cs : List (BitVec 128)) : BitVec 128 :=
  cs.foldl (fun Y c => Sp80038D.mul (Y ^^^ c) H) Y

theorem G_append (H Y : BitVec 128) (a b : List (BitVec 128)) : G H Y (a ++ b) = G H (G H Y a) b := by
  simp [G, List.foldl_append]

theorem G1 (H Y a : BitVec 128) : G H Y [a] = Sp80038D.mul (Y ^^^ a) (hpow H 1) := rfl

theorem G2 (H Y a b : BitVec 128) :
    G H Y [a, b] = Sp80038D.mul (Y ^^^ a) (hpow H 2) ^^^ Sp80038D.mul b (hpow H 1) := by
  show Sp80038D.mul (Sp80038D.mul (Y ^^^ a) H ^^^ b) H = _
  rw [gm_xor_left, gm_assoc]; rfl

theorem G3 (H Y a b c : BitVec 128) :
    G H Y [a, b, c] = Sp80038D.mul (Y ^^^ a) (hpow H 3) ^^^ Sp80038D.mul b (hpow H 2) ^^^
      Sp80038D.mul c (hpow H 1) := by
  show Sp80038D.mul (G H Y [a, b] ^^^ c) H = _
  rw [G2, gm_xor_left, gm_xor_left, gm_assoc, gm_assoc]; rfl

theorem G4 (H Y a b c d : BitVec 128) :
    G H Y [a, b, c, d] = Sp80038D.mul (Y ^^^ a) (hpow H 4) ^^^ Sp80038D.mul b (hpow H 3) ^^^
      Sp80038D.mul c (hpow H 2) ^^^ Sp80038D.mul d (hpow H 1) := by
  show Sp80038D.mul (G H Y [a, b, c] ^^^ d) H = _
  rw [G3, gm_xor_left, gm_xor_left, gm_xor_left, gm_assoc, gm_assoc, gm_assoc]; rfl

end AesGcmGh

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
/-- `MOV Vd.D[0], Vn.D[1]`. -/
def ins01 (old n : BitVec 128) : BitVec 128 := hi old ++ hi n
/-- `MOV Vd.D[1], Vn.D[0]`. -/
def ins10 (old n : BitVec 128) : BitVec 128 := lo n ++ lo old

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

theorem ex_ins01 (d n : BitVec 5) :
    execInstWithSvc svc (.simdInsDup true true 0x08#5 0x8#4 n d)
        (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m (upd v d (ins01 (v d) (v n))) := by
  rw [← mkS_advancePC, ← mkS_writeV, ← ins01_raw]; rfl

theorem ex_ins10 (d n : BitVec 5) :
    execInstWithSvc svc (.simdInsDup true true 0x18#5 0x0#4 n d)
        (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m (upd v d (ins10 (v d) (v n))) := by
  rw [← mkS_advancePC, ← mkS_writeV, ← ins10_raw]; rfl

theorem ex_ld1_1_postr (sz : BitVec 2) (n k t : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (hc : m.canRead (r n) 16 = true) :
    execInstWithSvc svc (.simdLdSt1Multi true true sz 1 (.gpr n) true k t)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + r k)) sp ps m (upd v t (m.read128 (r n))) := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdLoadRegs, Memory.readSimdSized,
    hn, hc, hk, Reg.fromZRBits]

theorem ex_ld1_3 (sz : BitVec 2) (n k t : BitVec 5) (hn : n ≠ 31#5)
    (hc : m.canRead (r n) 48 = true) :
    execInstWithSvc svc (.simdLdSt1Multi true true sz 3 (.gpr n) false k t)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m
        (upd (upd (upd v t (m.read128 (r n))) (t + 1#5) (m.read128 (r n + 16#64))) (t + 1#5 + 1#5)
          (m.read128 (r n + 16#64 + 16#64))) := by
  simp [execInstWithSvc, checkRegSPAligned, SimdMemSize.ofQ, simdLoadRegs, Memory.readSimdSized,
    hn, hc]

theorem ex_subs_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS (.gpr d) (.gpr n) imm false)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - imm.zeroExtend 64)) sp
        (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub, hd, hn]

theorem ex_adds_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADDS (.gpr d) (.gpr n) imm false)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + imm.zeroExtend 64)) sp
        (AddWithCarry64 (r n) (imm.zeroExtend 64) false).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd, hn]

theorem ex_csel_xzr (c : CondCode) (d k : BitVec 5) (hd : d ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.condSelect .W64 .CSEL (.gpr d) .xzr (.gpr k) c) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (if ConditionHolds c ps then 0#64 else r k)) sp ps m v := by
  by_cases h : ConditionHolds c ps <;>
    simp [execInstWithSvc, State.readReg, State.writeReg, h, hd, hk]

end exec

end AesGcmGhAllX

namespace AesGcmGhAllX
variable {cpu : Arm64.V2.Cpu}
open Arm64 Arm64.Obj AesGcmAllFw

theorem ex_csel_zero {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (c : CondCode) (d k : BitVec 5) (hd : d ≠ 31#5) (hk : k ≠ 31#5) (h : r k = 0#64) :
    execInstWithSvc svc (.condSelect .W64 .CSEL (.gpr d) .xzr (.gpr k) c) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d 0#64) sp ps m v := by
  rw [ex_csel_xzr c d k hd hk, h, ite_self]

end AesGcmGhAllX

namespace AesGcmGhAllX
variable {cpu : Arm64.V2.Cpu}
open Arm64 Arm64.Obj AesGcmAllFw

section
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_csel_true (c : CondCode) (d k : BitVec 5) (hd : d ≠ 31#5) (hk : k ≠ 31#5)
    (h : ConditionHolds c ps = true) :
    execInstWithSvc svc (.condSelect .W64 .CSEL (.gpr d) .xzr (.gpr k) c) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d 0#64) sp ps m v := by
  rw [ex_csel_xzr c d k hd hk, if_pos h]

theorem ex_bcond_false (c : CondCode) (off : BitVec 64) (h : ¬ ConditionHolds c ps = true) :
    execInstWithSvc svc (.bCond c off) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m v := by
  rw [ex_bcond, if_neg h]

theorem ex_bcond_true (c : CondCode) (off : BitVec 64) (h : ConditionHolds c ps = true) :
    execInstWithSvc svc (.bCond c off) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + off) r sp ps m v := by
  rw [ex_bcond, if_pos h]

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

theorem genv {p : Program} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {d : BitVec 5}
    {x : BitVec 128} {Q : State → Prop}
    (h : ∀ w, w = x → Reach cpu p (mkS s0 pc r sp ps m (upd v d w)) Q) :
    Reach cpu p (mkS s0 pc r sp ps m (upd v d x)) Q := h x rfl

theorem off16 (a : BitVec 64) (x : Nat) :
    a + BitVec.ofNat 64 x + 16#64 = a + BitVec.ofNat 64 (x + 16) := by
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]

end AesGcmGhAllX

namespace AesGcmGhAllX
variable {cpu : Arm64.V2.Cpu}
open AesGcmAllFw
open AesGcmDebian (leBytes)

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

/-- A branch to offset `k'`. -/
theorem stj {k' : Nat} {r' : BitVec 5 → BitVec 64} {ps' : PState}
    (hrun : s0.status = .Running) (hf : p.fetchMem m (b + BitVec.ofNat 64 k) = some i)
    (he : execInstWithSvc (evalSvc p.svc) i (mkS s0 (b + BitVec.ofNat 64 k) r sp ps m v) =
      mkS s0 (b + BitVec.ofNat 64 k') r' sp ps' m v)
    (h : Reach cpu p (mkS s0 (b + BitVec.ofNat 64 k') r' sp ps' m v) Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu p (mkS s0 (b + BitVec.ofNat 64 k) r sp ps m v) Q :=
  Reach.step hrun hf he h hg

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

end AesGcmGhAllX

namespace AesGcmGhAllX
variable {cpu : Arm64.V2.Cpu}
open Arm64 AesGcmAllFw

variable {p : Program} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}
  {d1 d2 d3 d4 : BitVec 5} {x1 x2 x3 x4 : BitVec 128}

theorem genv2 (h : ∀ w1 w2, w1 = x1 → w2 = x2 →
      Reach cpu p (mkS s0 pc r sp ps m (upd (upd v d1 w1) d2 w2)) Q) :
    Reach cpu p (mkS s0 pc r sp ps m (upd (upd v d1 x1) d2 x2)) Q := h x1 x2 rfl rfl

theorem genv3 (h : ∀ w1 w2 w3, w1 = x1 → w2 = x2 → w3 = x3 →
      Reach cpu p (mkS s0 pc r sp ps m (upd (upd (upd v d1 w1) d2 w2) d3 w3)) Q) :
    Reach cpu p (mkS s0 pc r sp ps m (upd (upd (upd v d1 x1) d2 x2) d3 x3)) Q :=
  h x1 x2 x3 rfl rfl rfl

theorem genv4 (h : ∀ w1 w2 w3 w4, w1 = x1 → w2 = x2 → w3 = x3 → w4 = x4 →
      Reach cpu p (mkS s0 pc r sp ps m (upd (upd (upd (upd v d1 w1) d2 w2) d3 w3) d4 w4)) Q) :
    Reach cpu p (mkS s0 pc r sp ps m (upd (upd (upd (upd v d1 x1) d2 x2) d3 x3) d4 x4)) Q :=
  h x1 x2 x3 x4 rfl rfl rfl rfl

end AesGcmGhAllX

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

/-! ## The twist -/

end AesGcmGhAllX

end
end

section
section
/-! # Values of `gcm_ghash_v8`: blocks, table reads, products and GHASH -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmGhAllX

open Arm64 AesGcmAllFw AesGcmDebian
open AesGcmDebian (leBytes)

/-- The block whose bytes a 128-bit load of `v` holds (byte-reversed). -/
def blk (v : BitVec 128) : BitVec 128 := lo (AesGcmAllFw.rev64 v) ++ hi (AesGcmAllFw.rev64 v)

/-- The Karatsuba halves stored between the twisted powers `2j-1` and `2j`. -/
def mid (H : BitVec 128) (j : Nat) : BitVec 128 := kara (T H (2 * j)) ++ kara (T H (2 * j - 1))

theorem kara_comm (t : BitVec 128) : kara t = lo t ^^^ hi t := by
  unfold kara lo AesGcmAllFw.hi; rw [BitVec.xor_comm]

theorem mid1_lo (H : BitVec 128) : lo (mid H 1) = lo (T H 1) ^^^ hi (T H 1) := by
  simp only [mid, lo_append, kara_comm]
theorem mid1_hi (H : BitVec 128) : hi (mid H 1) = lo (T H 2) ^^^ hi (T H 2) := by
  simp only [mid, hi_append, kara_comm]
theorem mid2_lo (H : BitVec 128) : lo (mid H 2) = lo (T H 3) ^^^ hi (T H 3) := by
  simp only [mid, lo_append, kara_comm]
theorem mid2_hi (H : BitVec 128) : hi (mid H 2) = lo (T H 4) ^^^ hi (T H 4) := by
  simp only [mid, hi_append, kara_comm]

theorem swap_swap (X : BitVec 128) : lo (lo X ++ hi X) ++ hi (lo X ++ hi X) = X := by
  rw [lo_append, hi_append, hi_lo_self]

theorem swap_xor (X Y : BitVec 128) :
    lo (X ^^^ Y) ++ hi (X ^^^ Y) = (lo X ++ hi X) ^^^ (lo Y ++ hi Y) := by
  rw [AesGcmGh.lo_xor, AesGcmGh.hi_xor, AesGcmGh.append_xor_append]

theorem dup_lo_hi (u X D : BitVec 128) (hX : X = lo u ++ hi u) (hD : D = u ^^^ X) :
    lo D = lo X ^^^ hi X ∧ hi D = lo X ^^^ hi X := by
  subst hD hX
  refine ⟨?_, ?_⟩
  · rw [AesGcmGh.lo_xor, lo_append, hi_append, BitVec.xor_comm]
  · rw [AesGcmGh.hi_xor, hi_append, lo_append]

theorem rev_eq (v : BitVec 128) : AesGcmAllFw.rev64 v = lo (blk v) ++ hi (blk v) := by
  unfold blk; rw [swap_swap]

theorem rev_swap (v : BitVec 128) : AesGcmAllFw.rev64 (lo v ++ hi v) = blk v := by
  unfold blk AesGcmAllFw.rev64
  have e1 : (lo v ++ hi v).extractLsb' 64 64 = lo v := hi_append _ _
  have e2 : (lo v ++ hi v).truncate 64 = hi v := by rw [trunc64_eq_lo, lo_append]
  have e3 : v.extractLsb' 64 64 = hi v := rfl
  have e4 : v.truncate 64 = lo v := trunc64_eq_lo v
  rw [e1, e2, e3, e4, lo_append, hi_append]

/-! ## Products and the reduction -/

theorem K_prod (H x : BitVec 128) (k : Nat) (a b : BitVec 64)
    (ha : a = lo (T H k) ^^^ hi (T H k)) (hb : b = lo x ^^^ hi x) :
    AesGcmGh.K (pm (lo (T H k)) (lo x)) (pm (hi (T H k)) (hi x)) (pm a b) = clmul x (T H k) :=
  AesGcmGh.K_kara x (T H k) a b ha hb

theorem mont_T (H x : BitVec 128) (k : Nat) :
    montReduce (clmul x (T H k)) = Sp80038D.mul x (hpow H k) :=
  AesGcmGh.mont_pow x (hpow H k)

theorem red_K (L H M : BitVec 128) : AesGcmGh.red L H M = montReduce (AesGcmGh.K L H M) :=
  AesGcmGh.red_eq L H M

theorem G1' (H Y a : BitVec 128) (L M N : BitVec 128)
    (h : AesGcmGh.K L M N = clmul (Y ^^^ a) (T H 1)) :
    AesGcmGh.red L M N = AesGcmGh.G H Y [a] := by
  rw [red_K, h, mont_T, AesGcmGh.G1]

theorem G2' (H Y a b : BitVec 128) (L M N : BitVec 128)
    (h : AesGcmGh.K L M N = clmul (Y ^^^ a) (T H 2) ^^^ clmul b (T H 1)) :
    AesGcmGh.red L M N = AesGcmGh.G H Y [a, b] := by
  rw [red_K, h, AesGcmGh.montReduce_xor, mont_T, mont_T, AesGcmGh.G2]

theorem G3' (H Y a b c : BitVec 128) (L M N : BitVec 128)
    (h : AesGcmGh.K L M N = clmul (Y ^^^ a) (T H 3) ^^^ clmul b (T H 2) ^^^ clmul c (T H 1)) :
    AesGcmGh.red L M N = AesGcmGh.G H Y [a, b, c] := by
  rw [red_K, h, AesGcmGh.montReduce_xor, AesGcmGh.montReduce_xor, mont_T, mont_T, mont_T,
    AesGcmGh.G3]

theorem G4' (H Y a b c d : BitVec 128) (L M N : BitVec 128)
    (h : AesGcmGh.K L M N = clmul (Y ^^^ a) (T H 4) ^^^ clmul b (T H 3) ^^^ clmul c (T H 2) ^^^
      clmul d (T H 1)) :
    AesGcmGh.red L M N = AesGcmGh.G H Y [a, b, c, d] := by
  rw [red_K, h, AesGcmGh.montReduce_xor, AesGcmGh.montReduce_xor, AesGcmGh.montReduce_xor, mont_T,
    mont_T, mont_T, mont_T, AesGcmGh.G4]

/-- `K` of an XOR of three triples. -/
theorem K3 {a b c a' b' c' a'' b'' c'' : BitVec 128} {x y z : BitVec 256}
    (h1 : AesGcmGh.K a b c = x) (h2 : AesGcmGh.K a' b' c' = y) (h3 : AesGcmGh.K a'' b'' c'' = z) :
    AesGcmGh.K (a ^^^ a' ^^^ a'') (b ^^^ b' ^^^ b'') (c ^^^ c' ^^^ c'') = x ^^^ y ^^^ z := by
  rw [AesGcmGh.K_xor, AesGcmGh.K_xor, h1, h2, h3]

theorem K2 {a b c a' b' c' : BitVec 128} {x y : BitVec 256}
    (h1 : AesGcmGh.K a b c = x) (h2 : AesGcmGh.K a' b' c' = y) :
    AesGcmGh.K (a ^^^ a') (b ^^^ b') (c ^^^ c') = x ^^^ y := by
  rw [AesGcmGh.K_xor, h1, h2]

/-! ## Conditions -/

theorem cc_lt (x : BitVec 64) (h : x.toNat < 32) :
    ConditionHolds .CC (AddWithCarry64 x (~~~(0x020#12).zeroExtend 64) true).2 = true := by
  show (!(AddWithCarry64 x (~~~(0x020#12).zeroExtend 64) true).2.c) = true
  rw [c_eq, show ((0x020#12).zeroExtend 64 : BitVec 64).toNat = 32 by decide]
  simp; omega

end AesGcmGhAllX

namespace AesGcmGhAllX
open Arm64 AesGcmAllFw

theorem not_cs (x : BitVec 64) (h : x.toNat < 32) :
    ¬ ConditionHolds .CS (AddWithCarry64 x (~~~(0x020#12).zeroExtend 64) true).2 = true := by
  show ¬ (AddWithCarry64 x (~~~(0x020#12).zeroExtend 64) true).2.c = true
  rw [c_eq, show ((0x020#12).zeroExtend 64 : BitVec 64).toNat = 32 by decide]
  simp; omega

theorem z_adds (x : BitVec 64) :
    (AddWithCarry64 (x - 32#64) (32#64) false).2.z = decide (x = 0#64) := by
  show ((AddWithCarry64 (x - 32#64) (32#64) false).1 == 0#64) = decide (x = 0#64)
  rw [awc_false_fst, BitVec.sub_add_cancel]
  by_cases h : x = 0#64 <;> simp [h]

end AesGcmGhAllX

namespace AesGcmGhAllX
open Arm64 AesGcmAllFw

theorem x_rev (e Y : BitVec 128) :
    lo (AesGcmAllFw.rev64 e ^^^ (lo Y ++ hi Y)) ++ hi (AesGcmAllFw.rev64 e ^^^ (lo Y ++ hi Y)) =
      blk e ^^^ Y := by
  rw [swap_xor, swap_swap]; rfl

theorem x_swap (C Y : BitVec 128) :
    lo ((lo C ++ hi C) ^^^ (lo Y ++ hi Y)) ++ hi ((lo C ++ hi C) ^^^ (lo Y ++ hi Y)) = C ^^^ Y := by
  rw [swap_xor, swap_swap, swap_swap]

theorem z_adds64 (x : BitVec 64) :
    (AddWithCarry64 x (0x040#12 |>.zeroExtend 64) false).2.z = decide (x + 64#64 = 0#64) := by
  show ((AddWithCarry64 x (0x040#12 |>.zeroExtend 64) false).1 == 0#64) = _
  rw [awc_false_fst, show ((0x040#12).zeroExtend 64 : BitVec 64) = 64#64 by decide]
  by_cases h : x + 64#64 = 0#64 <;> simp [h]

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

section
variable {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
  (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
include hP hCL

end

theorem sl_ghash : Slice 0x3820 [0xd503245f#32, 0xf101007f#32, 0x54000b42#32, 0x4c407c00#32, 0xf1008063#32, 0xd280020c#32, 0x4cdfac34#32, 0x4f07e433#32, 0x4c407c36#32, 0x9a8c03ec#32, 0x6e004000#32, 0x4cdf7c50#32, 0x4f795673#32, 0x4e200a10#32, 0x4e200800#32, 0x6e104203#32, 0x54000683#32, 0x4ccc7c51#32, 0x4e200a31#32, 0x6e114227#32, 0x6e201c63#32, 0x0ee7e284#32, 0x6e271e31#32, 0x4ee7e286#32, 0x14000004#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32, 0x6e034072#32, 0xf1008063#32, 0x0ee3e2c0#32, 0x9a8c33ec#32, 0x0ef1e2a5#32, 0x6e231e52#32, 0x4ee3e2c2#32, 0x6e241c00#32, 0x4ef2e2a1#32, 0x4ccc7c50#32, 0x6e261c42#32, 0x9a8c03ec#32, 0x6e251c21#32, 0x6e024011#32, 0x6e221c12#32, 0x6e311c21#32, 0x4ccc7c51#32, 0x4e200a10#32, 0x6e321c21#32, 0x0ef3e012#32, 0x4e200a31#32, 0x6e084422#32, 0x6e180401#32, 0x6e114227#32, 0x6e104203#32, 0x6e321c20#32, 0x0ee7e284#32, 0x6e221c63#32, 0x6e004012#32, 0x0ef3e000#32, 0x6e321c63#32, 0x6e271e31#32, 0x6e201c63#32, 0x4ee7e286#32, 0x54fffbc2#32, 0x6e321c42#32, 0x6e104203#32, 0xb1008063#32, 0x6e221c00#32, 0x54000280#32, 0x6e004012#32, 0x6e201c63#32, 0x6e321e11#32, 0x0ee3e280#32, 0x6e231e31#32, 0x4ee3e282#32, 0x0ef1e2a1#32, 0x6e024011#32, 0x6e221c12#32, 0x6e311c21#32, 0x6e321c21#32, 0x0ef3e012#32, 0x6e084422#32, 0x6e180401#32, 0x6e321c20#32, 0x6e004012#32, 0x0ef3e000#32, 0x6e221e52#32, 0x6e321c00#32, 0x4e200800#32, 0x6e004000#32, 0x4c007c00#32, 0xd65f03c0#32, 0xd503201f#32, 0x4c407c00#32, 0x4cdf6c34#32, 0x4f07e433#32, 0x4c406c3a#32, 0x4f795673#32, 0x4cdf2c44#32, 0x4e200800#32, 0x4e2008a5#32, 0x4e2008c6#32, 0x4e2008e7#32, 0x4e200884#32, 0x6e0740f9#32, 0x6e0640d8#32, 0x6e0540b7#32, 0x0ef9e29d#32, 0x6e391ce7#32, 0x4ef9e29f#32, 0x0ee7e2be#32, 0x0ef8e2d0#32, 0x6e381cc6#32, 0x4ef8e2d8#32, 0x4ee6e2a6#32, 0x6e301fbd#32, 0x6e381fff#32, 0x6e261fde#32, 0x0ef7e347#32, 0x6e371ca5#32, 0x4ef7e357#32, 0x0ee5e365#32, 0x6e271fbd#32, 0x6e371fff#32, 0x6e251fde#32, 0xf1020063#32, 0x540006a3#32, 0x14000002#32, 0xd503201f#32, 0x6e201c90#32, 0x4cdf2c44#32, 0x6e104203#32, 0x4e2008a5#32, 0x4e2008c6#32, 0x4e2008e7#32, 0x4e200884#32, 0x0ee3e380#32, 0x6e231e10#32, 0x4ee3e382#32, 0x6e0740f9#32, 0x4ef0e361#32, 0x6e3d1c00#32, 0x6e3f1c42#32, 0x6e0640d8#32, 0x6e3e1c21#32, 0x6e0540b7#32, 0x6e024011#32, 0x6e221c12#32, 0x0ef9e29d#32, 0x6e391ce7#32, 0x6e311c21#32, 0x4ef9e29f#32, 0x6e321c21#32, 0x0ee7e2be#32, 0x0ef3e012#32, 0x6e084422#32, 0x6e180401#32, 0x0ef8e2d0#32, 0x6e381cc6#32, 0x4ef8e2d8#32, 0x6e321c20#32, 0x4ee6e2a6#32, 0x6e301fbd#32, 0x6e381fff#32, 0x6e261fde#32, 0x6e004012#32, 0x0ef3e000#32, 0x0ef7e347#32, 0x6e371ca5#32, 0x6e221e52#32, 0x4ef7e357#32, 0x0ee5e365#32, 0x6e321c00#32, 0x6e271fbd#32, 0x6e371fff#32, 0x6e004000#32, 0x6e251fde#32, 0xf1010063#32, 0x54fff9e2#32, 0x6e201c90#32, 0x6e104203#32, 0x0ee3e380#32, 0x6e231e10#32, 0x4ee3e382#32, 0x4ef0e361#32, 0x6e3d1c00#32, 0x6e3f1c42#32, 0x6e3e1c21#32, 0xb1010063#32, 0x54000c20#32, 0xf100807f#32, 0x54000943#32, 0x54000520#32, 0x6e024011#32, 0x6e221c12#32, 0x6e311c21#32, 0x4c406c44#32, 0x6e321c21#32, 0x4e2008a5#32, 0x4e2008c6#32, 0x4e200884#32, 0x0ef3e012#32, 0x6e084422#32, 0x6e180401#32, 0x6e0640d8#32, 0x6e0540b7#32, 0x6e321c20#32, 0x0ef8e29d#32, 0x6e381cc6#32, 0x6e004012#32, 0x0ef3e000#32, 0x6e221e52#32, 0x4ef8e29f#32, 0x0ee6e2be#32, 0x6e321c00#32, 0x0ef7e2c7#32, 0x6e371ca5#32, 0x6e004000#32, 0x4ef7e2d7#32, 0x6e201c90#32, 0x4ee5e2a5#32, 0x6e104203#32, 0x6e271fbd#32, 0x6e371fff#32, 0x6e251fde#32, 0x0ee3e340#32, 0x6e231e10#32, 0x4ee3e342#32, 0x0ef0e361#32, 0x6e3d1c00#32, 0x6e3f1c42#32, 0x6e3e1c21#32, 0x14000036#32, 0x6e024011#32, 0x6e221c12#32, 0x6e311c21#32, 0x4c40ac44#32, 0x6e321c21#32, 0x4e2008a5#32, 0x4e200884#32, 0x0ef3e012#32, 0x6e084422#32, 0x6e180401#32, 0x6e0540b7#32, 0x6e321c20#32, 0x6e004012#32, 0x0ef3e000#32, 0x6e221e52#32, 0x6e321c00#32, 0x6e004000#32, 0x0ef7e29d#32, 0x6e371ca5#32, 0x6e201c90#32, 0x6e104203#32, 0x4ef7e29f#32, 0x0ee5e2be#32, 0x0ee3e2c0#32, 0x6e231e10#32, 0x4ee3e2c2#32, 0x4ef0e2a1#32, 0x6e3d1c00#32, 0x6e3f1c42#32, 0x6e3e1c21#32, 0x14000017#32, 0xd503201f#32, 0x6e024011#32, 0x6e221c12#32, 0x6e311c21#32, 0x4c407c44#32, 0x6e321c21#32, 0x4e200884#32, 0x0ef3e012#32, 0x6e084422#32, 0x6e180401#32, 0x6e321c20#32, 0x6e004012#32, 0x0ef3e000#32, 0x6e221e52#32, 0x6e321c00#32, 0x6e004000#32, 0x6e201c90#32, 0x6e104203#32, 0x0ee3e280#32, 0x6e231e10#32, 0x4ee3e282#32, 0x0ef0e2a1#32, 0x6e024011#32, 0x6e221c12#32, 0x6e311c21#32, 0x6e321c21#32, 0x0ef3e012#32, 0x6e084422#32, 0x6e180401#32, 0x6e321c20#32, 0x6e004012#32, 0x0ef3e000#32, 0x6e221e52#32, 0x6e321c00#32, 0x6e004000#32, 0x4e200800#32, 0x4c007c00#32, 0xd65f03c0#32] := by
  unfold Slice; decide +kernel

theorem nr_ghash : (opensslDebianAesGcmAllText.relocs.all fun r => decide (r.off < 0x3820 ∨ 0x3820 + 1204 ≤ r.off)) = true := by
  unfold opensslDebianAesGcmAllText; decide +kernel

section
variable {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
  (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
include hP hCL

theorem f_3820 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3820) =
    some (Arm64.Instr.hint 0x22#7) :=
  fetch_slice hP hCL sl_ghash 0 0x3820 (w := 0xd503245f#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3824 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3824) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x03#5) 0x040#12 false) :=
  fetch_slice hP hCL sl_ghash 1 0x3824 (w := 0xf101007f#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3828 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3828) =
    some (Arm64.Instr.bCond (Arm64.CondCode.CS) 0x0000000000000168#64) :=
  fetch_slice hP hCL sl_ghash 2 0x3828 (w := 0x54000b42#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_382c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x382c) =
    some (Arm64.Instr.simdLdSt1Multi true true 0x3#2 1 (Arm64.Reg.gpr 0x00#5) false 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 3 0x382c (w := 0x4c407c00#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3830 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3830) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x03#5) 0x020#12 false) :=
  fetch_slice hP hCL sl_ghash 4 0x3830 (w := 0xf1008063#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3834 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3834) =
    some (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0c#5) 0x0010#16 0) :=
  fetch_slice hP hCL sl_ghash 5 0x3834 (w := 0xd280020c#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3838 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3838) =
    some (Arm64.Instr.simdLdSt1Multi true true 0x3#2 2 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x14#5) :=
  fetch_slice hP hCL sl_ghash 6 0x3838 (w := 0x4cdfac34#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_383c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x383c) =
    some (Arm64.Instr.simdImmShift true false 0x0#4 0x7#3 0x1c#5 0x01#5 0x13#5) :=
  fetch_slice hP hCL sl_ghash 7 0x383c (w := 0x4f07e433#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3840 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3840) =
    some (Arm64.Instr.simdLdSt1Multi true true 0x3#2 1 (Arm64.Reg.gpr 0x01#5) false 0x00#5 0x16#5) :=
  fetch_slice hP hCL sl_ghash 8 0x3840 (w := 0x4c407c36#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3844 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3844) =
    some (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x0c#5) (Arm64.CondCode.EQ)) :=
  fetch_slice hP hCL sl_ghash 9 0x3844 (w := 0x9a8c03ec#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3848 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3848) =
    some (Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 10 0x3848 (w := 0x6e004000#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_384c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x384c) =
    some (Arm64.Instr.simdLdSt1Multi true true 0x3#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x10#5) :=
  fetch_slice hP hCL sl_ghash 11 0x384c (w := 0x4cdf7c50#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3850 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3850) =
    some (Arm64.Instr.simdImmShift true false 0xf#4 0x1#3 0x0a#5 0x13#5 0x13#5) :=
  fetch_slice hP hCL sl_ghash 12 0x3850 (w := 0x4f795673#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3854 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3854) =
    some (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x10#5 0x10#5) :=
  fetch_slice hP hCL sl_ghash 13 0x3854 (w := 0x4e200a10#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3858 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3858) =
    some (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 14 0x3858 (w := 0x4e200800#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_385c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x385c) =
    some (Arm64.Instr.simdExt true 0x10#5 0x8#4 0x10#5 0x03#5) :=
  fetch_slice hP hCL sl_ghash 15 0x385c (w := 0x6e104203#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3860 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3860) =
    some (Arm64.Instr.bCond (Arm64.CondCode.CC) 0x00000000000000d0#64) :=
  fetch_slice hP hCL sl_ghash 16 0x3860 (w := 0x54000683#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3864 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3864) =
    some (Arm64.Instr.simdLdSt1Multi true true 0x3#2 1 (Arm64.Reg.gpr 0x02#5) true 0x0c#5 0x11#5) :=
  fetch_slice hP hCL sl_ghash 17 0x3864 (w := 0x4ccc7c51#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3868 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3868) =
    some (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x11#5 0x11#5) :=
  fetch_slice hP hCL sl_ghash 18 0x3868 (w := 0x4e200a31#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_386c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x386c) =
    some (Arm64.Instr.simdExt true 0x11#5 0x8#4 0x11#5 0x07#5) :=
  fetch_slice hP hCL sl_ghash 19 0x386c (w := 0x6e114227#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3870 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3870) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x03#5 0x03#5) :=
  fetch_slice hP hCL sl_ghash 20 0x3870 (w := 0x6e201c63#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3874 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3874) =
    some (Arm64.Instr.simdPmull false true 0x07#5 0x14#5 0x04#5) :=
  fetch_slice hP hCL sl_ghash 21 0x3874 (w := 0x0ee7e284#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3878 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3878) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x11#5 0x11#5) :=
  fetch_slice hP hCL sl_ghash 22 0x3878 (w := 0x6e271e31#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_387c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x387c) =
    some (Arm64.Instr.simdPmull true true 0x07#5 0x14#5 0x06#5) :=
  fetch_slice hP hCL sl_ghash 23 0x387c (w := 0x4ee7e286#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3880 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3880) =
    some (Arm64.Instr.b 0x0000000000000010#64) :=
  fetch_slice hP hCL sl_ghash 24 0x3880 (w := 0x14000004#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3890 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3890) =
    some (Arm64.Instr.simdExt true 0x03#5 0x8#4 0x03#5 0x12#5) :=
  fetch_slice hP hCL sl_ghash 28 0x3890 (w := 0x6e034072#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3894 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3894) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x03#5) 0x020#12 false) :=
  fetch_slice hP hCL sl_ghash 29 0x3894 (w := 0xf1008063#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3898 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3898) =
    some (Arm64.Instr.simdPmull false true 0x03#5 0x16#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 30 0x3898 (w := 0x0ee3e2c0#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_389c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x389c) =
    some (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x0c#5) (Arm64.CondCode.CC)) :=
  fetch_slice hP hCL sl_ghash 31 0x389c (w := 0x9a8c33ec#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_38a0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x38a0) =
    some (Arm64.Instr.simdPmull false true 0x11#5 0x15#5 0x05#5) :=
  fetch_slice hP hCL sl_ghash 32 0x38a0 (w := 0x0ef1e2a5#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_38a4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x38a4) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x12#5 0x12#5) :=
  fetch_slice hP hCL sl_ghash 33 0x38a4 (w := 0x6e231e52#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_38a8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x38a8) =
    some (Arm64.Instr.simdPmull true true 0x03#5 0x16#5 0x02#5) :=
  fetch_slice hP hCL sl_ghash 34 0x38a8 (w := 0x4ee3e2c2#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_38ac : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x38ac) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 35 0x38ac (w := 0x6e241c00#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_38b0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x38b0) =
    some (Arm64.Instr.simdPmull true true 0x12#5 0x15#5 0x01#5) :=
  fetch_slice hP hCL sl_ghash 36 0x38b0 (w := 0x4ef2e2a1#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_38b4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x38b4) =
    some (Arm64.Instr.simdLdSt1Multi true true 0x3#2 1 (Arm64.Reg.gpr 0x02#5) true 0x0c#5 0x10#5) :=
  fetch_slice hP hCL sl_ghash 37 0x38b4 (w := 0x4ccc7c50#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_38b8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x38b8) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x02#5 0x02#5) :=
  fetch_slice hP hCL sl_ghash 38 0x38b8 (w := 0x6e261c42#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_38bc : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x38bc) =
    some (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x0c#5) (Arm64.CondCode.EQ)) :=
  fetch_slice hP hCL sl_ghash 39 0x38bc (w := 0x9a8c03ec#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_38c0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x38c0) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl_ghash 40 0x38c0 (w := 0x6e251c21#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_38c4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x38c4) =
    some (Arm64.Instr.simdExt true 0x02#5 0x8#4 0x00#5 0x11#5) :=
  fetch_slice hP hCL sl_ghash 41 0x38c4 (w := 0x6e024011#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_38c8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x38c8) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl_ghash 42 0x38c8 (w := 0x6e221c12#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_38cc : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x38cc) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl_ghash 43 0x38cc (w := 0x6e311c21#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_38d0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x38d0) =
    some (Arm64.Instr.simdLdSt1Multi true true 0x3#2 1 (Arm64.Reg.gpr 0x02#5) true 0x0c#5 0x11#5) :=
  fetch_slice hP hCL sl_ghash 44 0x38d0 (w := 0x4ccc7c51#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_38d4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x38d4) =
    some (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x10#5 0x10#5) :=
  fetch_slice hP hCL sl_ghash 45 0x38d4 (w := 0x4e200a10#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_38d8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x38d8) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl_ghash 46 0x38d8 (w := 0x6e321c21#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_38dc : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x38dc) =
    some (Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl_ghash 47 0x38dc (w := 0x0ef3e012#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_38e0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x38e0) =
    some (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x11#5 0x11#5) :=
  fetch_slice hP hCL sl_ghash 48 0x38e0 (w := 0x4e200a31#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_38e4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x38e4) =
    some (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x01#5 0x02#5) :=
  fetch_slice hP hCL sl_ghash 49 0x38e4 (w := 0x6e084422#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_38e8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x38e8) =
    some (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x00#5 0x01#5) :=
  fetch_slice hP hCL sl_ghash 50 0x38e8 (w := 0x6e180401#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_38ec : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x38ec) =
    some (Arm64.Instr.simdExt true 0x11#5 0x8#4 0x11#5 0x07#5) :=
  fetch_slice hP hCL sl_ghash 51 0x38ec (w := 0x6e114227#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_38f0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x38f0) =
    some (Arm64.Instr.simdExt true 0x10#5 0x8#4 0x10#5 0x03#5) :=
  fetch_slice hP hCL sl_ghash 52 0x38f0 (w := 0x6e104203#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_38f4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x38f4) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 53 0x38f4 (w := 0x6e321c20#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_38f8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x38f8) =
    some (Arm64.Instr.simdPmull false true 0x07#5 0x14#5 0x04#5) :=
  fetch_slice hP hCL sl_ghash 54 0x38f8 (w := 0x0ee7e284#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_38fc : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x38fc) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x03#5 0x03#5) :=
  fetch_slice hP hCL sl_ghash 55 0x38fc (w := 0x6e221c63#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3900 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3900) =
    some (Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl_ghash 56 0x3900 (w := 0x6e004012#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3904 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3904) =
    some (Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 57 0x3904 (w := 0x0ef3e000#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3908 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3908) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x03#5 0x03#5) :=
  fetch_slice hP hCL sl_ghash 58 0x3908 (w := 0x6e321c63#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_390c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x390c) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x11#5 0x11#5) :=
  fetch_slice hP hCL sl_ghash 59 0x390c (w := 0x6e271e31#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3910 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3910) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x03#5 0x03#5) :=
  fetch_slice hP hCL sl_ghash 60 0x3910 (w := 0x6e201c63#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3914 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3914) =
    some (Arm64.Instr.simdPmull true true 0x07#5 0x14#5 0x06#5) :=
  fetch_slice hP hCL sl_ghash 61 0x3914 (w := 0x4ee7e286#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3918 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3918) =
    some (Arm64.Instr.bCond (Arm64.CondCode.CS) 0xffffffffffffff78#64) :=
  fetch_slice hP hCL sl_ghash 62 0x3918 (w := 0x54fffbc2#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_391c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x391c) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x02#5 0x02#5) :=
  fetch_slice hP hCL sl_ghash 63 0x391c (w := 0x6e321c42#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3920 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3920) =
    some (Arm64.Instr.simdExt true 0x10#5 0x8#4 0x10#5 0x03#5) :=
  fetch_slice hP hCL sl_ghash 64 0x3920 (w := 0x6e104203#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3924 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3924) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x03#5) 0x020#12 false) :=
  fetch_slice hP hCL sl_ghash 65 0x3924 (w := 0xb1008063#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3928 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3928) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 66 0x3928 (w := 0x6e221c00#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_392c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x392c) =
    some (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x0000000000000050#64) :=
  fetch_slice hP hCL sl_ghash 67 0x392c (w := 0x54000280#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3930 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3930) =
    some (Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl_ghash 68 0x3930 (w := 0x6e004012#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3934 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3934) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x03#5 0x03#5) :=
  fetch_slice hP hCL sl_ghash 69 0x3934 (w := 0x6e201c63#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3938 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3938) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x10#5 0x11#5) :=
  fetch_slice hP hCL sl_ghash 70 0x3938 (w := 0x6e321e11#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_393c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x393c) =
    some (Arm64.Instr.simdPmull false true 0x03#5 0x14#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 71 0x393c (w := 0x0ee3e280#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3940 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3940) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x11#5 0x11#5) :=
  fetch_slice hP hCL sl_ghash 72 0x3940 (w := 0x6e231e31#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3944 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3944) =
    some (Arm64.Instr.simdPmull true true 0x03#5 0x14#5 0x02#5) :=
  fetch_slice hP hCL sl_ghash 73 0x3944 (w := 0x4ee3e282#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3948 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3948) =
    some (Arm64.Instr.simdPmull false true 0x11#5 0x15#5 0x01#5) :=
  fetch_slice hP hCL sl_ghash 74 0x3948 (w := 0x0ef1e2a1#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_394c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x394c) =
    some (Arm64.Instr.simdExt true 0x02#5 0x8#4 0x00#5 0x11#5) :=
  fetch_slice hP hCL sl_ghash 75 0x394c (w := 0x6e024011#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3950 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3950) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl_ghash 76 0x3950 (w := 0x6e221c12#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3954 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3954) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl_ghash 77 0x3954 (w := 0x6e311c21#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3958 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3958) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl_ghash 78 0x3958 (w := 0x6e321c21#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_395c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x395c) =
    some (Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl_ghash 79 0x395c (w := 0x0ef3e012#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3960 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3960) =
    some (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x01#5 0x02#5) :=
  fetch_slice hP hCL sl_ghash 80 0x3960 (w := 0x6e084422#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3964 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3964) =
    some (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x00#5 0x01#5) :=
  fetch_slice hP hCL sl_ghash 81 0x3964 (w := 0x6e180401#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3968 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3968) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 82 0x3968 (w := 0x6e321c20#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_396c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x396c) =
    some (Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl_ghash 83 0x396c (w := 0x6e004012#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3970 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3970) =
    some (Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 84 0x3970 (w := 0x0ef3e000#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3974 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3974) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x12#5 0x12#5) :=
  fetch_slice hP hCL sl_ghash 85 0x3974 (w := 0x6e221e52#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3978 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3978) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 86 0x3978 (w := 0x6e321c00#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_397c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x397c) =
    some (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 87 0x397c (w := 0x4e200800#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3980 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3980) =
    some (Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 88 0x3980 (w := 0x6e004000#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3984 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3984) =
    some (Arm64.Instr.simdLdSt1Multi false true 0x3#2 1 (Arm64.Reg.gpr 0x00#5) false 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 89 0x3984 (w := 0x4c007c00#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3988 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3988) =
    some (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) :=
  fetch_slice hP hCL sl_ghash 90 0x3988 (w := 0xd65f03c0#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3990 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3990) =
    some (Arm64.Instr.simdLdSt1Multi true true 0x3#2 1 (Arm64.Reg.gpr 0x00#5) false 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 92 0x3990 (w := 0x4c407c00#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3994 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3994) =
    some (Arm64.Instr.simdLdSt1Multi true true 0x3#2 3 (Arm64.Reg.gpr 0x01#5) true 0x1f#5 0x14#5) :=
  fetch_slice hP hCL sl_ghash 93 0x3994 (w := 0x4cdf6c34#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3998 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3998) =
    some (Arm64.Instr.simdImmShift true false 0x0#4 0x7#3 0x1c#5 0x01#5 0x13#5) :=
  fetch_slice hP hCL sl_ghash 94 0x3998 (w := 0x4f07e433#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_399c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x399c) =
    some (Arm64.Instr.simdLdSt1Multi true true 0x3#2 3 (Arm64.Reg.gpr 0x01#5) false 0x00#5 0x1a#5) :=
  fetch_slice hP hCL sl_ghash 95 0x399c (w := 0x4c406c3a#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_39a0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x39a0) =
    some (Arm64.Instr.simdImmShift true false 0xf#4 0x1#3 0x0a#5 0x13#5 0x13#5) :=
  fetch_slice hP hCL sl_ghash 96 0x39a0 (w := 0x4f795673#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_39a4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x39a4) =
    some (Arm64.Instr.simdLdSt1Multi true true 0x3#2 4 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x04#5) :=
  fetch_slice hP hCL sl_ghash 97 0x39a4 (w := 0x4cdf2c44#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_39a8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x39a8) =
    some (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 98 0x39a8 (w := 0x4e200800#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_39ac : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x39ac) =
    some (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x05#5 0x05#5) :=
  fetch_slice hP hCL sl_ghash 99 0x39ac (w := 0x4e2008a5#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_39b0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x39b0) =
    some (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x06#5 0x06#5) :=
  fetch_slice hP hCL sl_ghash 100 0x39b0 (w := 0x4e2008c6#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_39b4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x39b4) =
    some (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x07#5 0x07#5) :=
  fetch_slice hP hCL sl_ghash 101 0x39b4 (w := 0x4e2008e7#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_39b8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x39b8) =
    some (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x04#5 0x04#5) :=
  fetch_slice hP hCL sl_ghash 102 0x39b8 (w := 0x4e200884#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_39bc : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x39bc) =
    some (Arm64.Instr.simdExt true 0x07#5 0x8#4 0x07#5 0x19#5) :=
  fetch_slice hP hCL sl_ghash 103 0x39bc (w := 0x6e0740f9#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_39c0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x39c0) =
    some (Arm64.Instr.simdExt true 0x06#5 0x8#4 0x06#5 0x18#5) :=
  fetch_slice hP hCL sl_ghash 104 0x39c0 (w := 0x6e0640d8#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_39c4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x39c4) =
    some (Arm64.Instr.simdExt true 0x05#5 0x8#4 0x05#5 0x17#5) :=
  fetch_slice hP hCL sl_ghash 105 0x39c4 (w := 0x6e0540b7#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_39c8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x39c8) =
    some (Arm64.Instr.simdPmull false true 0x19#5 0x14#5 0x1d#5) :=
  fetch_slice hP hCL sl_ghash 106 0x39c8 (w := 0x0ef9e29d#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_39cc : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x39cc) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x19#5 0x03#5 0x07#5 0x07#5) :=
  fetch_slice hP hCL sl_ghash 107 0x39cc (w := 0x6e391ce7#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_39d0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x39d0) =
    some (Arm64.Instr.simdPmull true true 0x19#5 0x14#5 0x1f#5) :=
  fetch_slice hP hCL sl_ghash 108 0x39d0 (w := 0x4ef9e29f#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_39d4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x39d4) =
    some (Arm64.Instr.simdPmull false true 0x07#5 0x15#5 0x1e#5) :=
  fetch_slice hP hCL sl_ghash 109 0x39d4 (w := 0x0ee7e2be#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_39d8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x39d8) =
    some (Arm64.Instr.simdPmull false true 0x18#5 0x16#5 0x10#5) :=
  fetch_slice hP hCL sl_ghash 110 0x39d8 (w := 0x0ef8e2d0#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_39dc : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x39dc) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x18#5 0x03#5 0x06#5 0x06#5) :=
  fetch_slice hP hCL sl_ghash 111 0x39dc (w := 0x6e381cc6#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_39e0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x39e0) =
    some (Arm64.Instr.simdPmull true true 0x18#5 0x16#5 0x18#5) :=
  fetch_slice hP hCL sl_ghash 112 0x39e0 (w := 0x4ef8e2d8#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_39e4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x39e4) =
    some (Arm64.Instr.simdPmull true true 0x06#5 0x15#5 0x06#5) :=
  fetch_slice hP hCL sl_ghash 113 0x39e4 (w := 0x4ee6e2a6#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_39e8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x39e8) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x1d#5 0x1d#5) :=
  fetch_slice hP hCL sl_ghash 114 0x39e8 (w := 0x6e301fbd#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_39ec : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x39ec) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x18#5 0x03#5 0x1f#5 0x1f#5) :=
  fetch_slice hP hCL sl_ghash 115 0x39ec (w := 0x6e381fff#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_39f0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x39f0) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x1e#5 0x1e#5) :=
  fetch_slice hP hCL sl_ghash 116 0x39f0 (w := 0x6e261fde#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_39f4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x39f4) =
    some (Arm64.Instr.simdPmull false true 0x17#5 0x1a#5 0x07#5) :=
  fetch_slice hP hCL sl_ghash 117 0x39f4 (w := 0x0ef7e347#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_39f8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x39f8) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x05#5 0x05#5) :=
  fetch_slice hP hCL sl_ghash 118 0x39f8 (w := 0x6e371ca5#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_39fc : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x39fc) =
    some (Arm64.Instr.simdPmull true true 0x17#5 0x1a#5 0x17#5) :=
  fetch_slice hP hCL sl_ghash 119 0x39fc (w := 0x4ef7e357#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a00 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a00) =
    some (Arm64.Instr.simdPmull false true 0x05#5 0x1b#5 0x05#5) :=
  fetch_slice hP hCL sl_ghash 120 0x3a00 (w := 0x0ee5e365#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a04 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a04) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x1d#5 0x1d#5) :=
  fetch_slice hP hCL sl_ghash 121 0x3a04 (w := 0x6e271fbd#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a08 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a08) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x1f#5 0x1f#5) :=
  fetch_slice hP hCL sl_ghash 122 0x3a08 (w := 0x6e371fff#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a0c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a0c) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x1e#5 0x1e#5) :=
  fetch_slice hP hCL sl_ghash 123 0x3a0c (w := 0x6e251fde#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a10 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a10) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x03#5) 0x080#12 false) :=
  fetch_slice hP hCL sl_ghash 124 0x3a10 (w := 0xf1020063#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a14 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a14) =
    some (Arm64.Instr.bCond (Arm64.CondCode.CC) 0x00000000000000d4#64) :=
  fetch_slice hP hCL sl_ghash 125 0x3a14 (w := 0x540006a3#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a18 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a18) =
    some (Arm64.Instr.b 0x0000000000000008#64) :=
  fetch_slice hP hCL sl_ghash 126 0x3a18 (w := 0x14000002#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a20 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a20) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x04#5 0x10#5) :=
  fetch_slice hP hCL sl_ghash 128 0x3a20 (w := 0x6e201c90#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a24 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a24) =
    some (Arm64.Instr.simdLdSt1Multi true true 0x3#2 4 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x04#5) :=
  fetch_slice hP hCL sl_ghash 129 0x3a24 (w := 0x4cdf2c44#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a28 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a28) =
    some (Arm64.Instr.simdExt true 0x10#5 0x8#4 0x10#5 0x03#5) :=
  fetch_slice hP hCL sl_ghash 130 0x3a28 (w := 0x6e104203#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a2c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a2c) =
    some (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x05#5 0x05#5) :=
  fetch_slice hP hCL sl_ghash 131 0x3a2c (w := 0x4e2008a5#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a30 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a30) =
    some (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x06#5 0x06#5) :=
  fetch_slice hP hCL sl_ghash 132 0x3a30 (w := 0x4e2008c6#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a34 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a34) =
    some (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x07#5 0x07#5) :=
  fetch_slice hP hCL sl_ghash 133 0x3a34 (w := 0x4e2008e7#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a38 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a38) =
    some (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x04#5 0x04#5) :=
  fetch_slice hP hCL sl_ghash 134 0x3a38 (w := 0x4e200884#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a3c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a3c) =
    some (Arm64.Instr.simdPmull false true 0x03#5 0x1c#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 135 0x3a3c (w := 0x0ee3e380#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a40 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a40) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x10#5 0x10#5) :=
  fetch_slice hP hCL sl_ghash 136 0x3a40 (w := 0x6e231e10#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a44 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a44) =
    some (Arm64.Instr.simdPmull true true 0x03#5 0x1c#5 0x02#5) :=
  fetch_slice hP hCL sl_ghash 137 0x3a44 (w := 0x4ee3e382#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a48 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a48) =
    some (Arm64.Instr.simdExt true 0x07#5 0x8#4 0x07#5 0x19#5) :=
  fetch_slice hP hCL sl_ghash 138 0x3a48 (w := 0x6e0740f9#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a4c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a4c) =
    some (Arm64.Instr.simdPmull true true 0x10#5 0x1b#5 0x01#5) :=
  fetch_slice hP hCL sl_ghash 139 0x3a4c (w := 0x4ef0e361#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a50 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a50) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x1d#5 0x03#5 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 140 0x3a50 (w := 0x6e3d1c00#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a54 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a54) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x1f#5 0x03#5 0x02#5 0x02#5) :=
  fetch_slice hP hCL sl_ghash 141 0x3a54 (w := 0x6e3f1c42#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a58 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a58) =
    some (Arm64.Instr.simdExt true 0x06#5 0x8#4 0x06#5 0x18#5) :=
  fetch_slice hP hCL sl_ghash 142 0x3a58 (w := 0x6e0640d8#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a5c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a5c) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x1e#5 0x03#5 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl_ghash 143 0x3a5c (w := 0x6e3e1c21#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a60 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a60) =
    some (Arm64.Instr.simdExt true 0x05#5 0x8#4 0x05#5 0x17#5) :=
  fetch_slice hP hCL sl_ghash 144 0x3a60 (w := 0x6e0540b7#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a64 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a64) =
    some (Arm64.Instr.simdExt true 0x02#5 0x8#4 0x00#5 0x11#5) :=
  fetch_slice hP hCL sl_ghash 145 0x3a64 (w := 0x6e024011#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a68 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a68) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl_ghash 146 0x3a68 (w := 0x6e221c12#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a6c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a6c) =
    some (Arm64.Instr.simdPmull false true 0x19#5 0x14#5 0x1d#5) :=
  fetch_slice hP hCL sl_ghash 147 0x3a6c (w := 0x0ef9e29d#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a70 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a70) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x19#5 0x03#5 0x07#5 0x07#5) :=
  fetch_slice hP hCL sl_ghash 148 0x3a70 (w := 0x6e391ce7#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a74 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a74) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl_ghash 149 0x3a74 (w := 0x6e311c21#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a78 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a78) =
    some (Arm64.Instr.simdPmull true true 0x19#5 0x14#5 0x1f#5) :=
  fetch_slice hP hCL sl_ghash 150 0x3a78 (w := 0x4ef9e29f#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a7c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a7c) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl_ghash 151 0x3a7c (w := 0x6e321c21#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a80 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a80) =
    some (Arm64.Instr.simdPmull false true 0x07#5 0x15#5 0x1e#5) :=
  fetch_slice hP hCL sl_ghash 152 0x3a80 (w := 0x0ee7e2be#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a84 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a84) =
    some (Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl_ghash 153 0x3a84 (w := 0x0ef3e012#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a88 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a88) =
    some (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x01#5 0x02#5) :=
  fetch_slice hP hCL sl_ghash 154 0x3a88 (w := 0x6e084422#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a8c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a8c) =
    some (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x00#5 0x01#5) :=
  fetch_slice hP hCL sl_ghash 155 0x3a8c (w := 0x6e180401#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a90 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a90) =
    some (Arm64.Instr.simdPmull false true 0x18#5 0x16#5 0x10#5) :=
  fetch_slice hP hCL sl_ghash 156 0x3a90 (w := 0x0ef8e2d0#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a94 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a94) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x18#5 0x03#5 0x06#5 0x06#5) :=
  fetch_slice hP hCL sl_ghash 157 0x3a94 (w := 0x6e381cc6#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a98 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a98) =
    some (Arm64.Instr.simdPmull true true 0x18#5 0x16#5 0x18#5) :=
  fetch_slice hP hCL sl_ghash 158 0x3a98 (w := 0x4ef8e2d8#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3a9c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3a9c) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 159 0x3a9c (w := 0x6e321c20#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3aa0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3aa0) =
    some (Arm64.Instr.simdPmull true true 0x06#5 0x15#5 0x06#5) :=
  fetch_slice hP hCL sl_ghash 160 0x3aa0 (w := 0x4ee6e2a6#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3aa4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3aa4) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x1d#5 0x1d#5) :=
  fetch_slice hP hCL sl_ghash 161 0x3aa4 (w := 0x6e301fbd#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3aa8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3aa8) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x18#5 0x03#5 0x1f#5 0x1f#5) :=
  fetch_slice hP hCL sl_ghash 162 0x3aa8 (w := 0x6e381fff#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3aac : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3aac) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x1e#5 0x1e#5) :=
  fetch_slice hP hCL sl_ghash 163 0x3aac (w := 0x6e261fde#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3ab0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3ab0) =
    some (Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl_ghash 164 0x3ab0 (w := 0x6e004012#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3ab4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3ab4) =
    some (Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 165 0x3ab4 (w := 0x0ef3e000#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3ab8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3ab8) =
    some (Arm64.Instr.simdPmull false true 0x17#5 0x1a#5 0x07#5) :=
  fetch_slice hP hCL sl_ghash 166 0x3ab8 (w := 0x0ef7e347#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3abc : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3abc) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x05#5 0x05#5) :=
  fetch_slice hP hCL sl_ghash 167 0x3abc (w := 0x6e371ca5#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3ac0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3ac0) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x12#5 0x12#5) :=
  fetch_slice hP hCL sl_ghash 168 0x3ac0 (w := 0x6e221e52#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3ac4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3ac4) =
    some (Arm64.Instr.simdPmull true true 0x17#5 0x1a#5 0x17#5) :=
  fetch_slice hP hCL sl_ghash 169 0x3ac4 (w := 0x4ef7e357#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3ac8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3ac8) =
    some (Arm64.Instr.simdPmull false true 0x05#5 0x1b#5 0x05#5) :=
  fetch_slice hP hCL sl_ghash 170 0x3ac8 (w := 0x0ee5e365#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3acc : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3acc) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 171 0x3acc (w := 0x6e321c00#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3ad0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3ad0) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x1d#5 0x1d#5) :=
  fetch_slice hP hCL sl_ghash 172 0x3ad0 (w := 0x6e271fbd#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3ad4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3ad4) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x1f#5 0x1f#5) :=
  fetch_slice hP hCL sl_ghash 173 0x3ad4 (w := 0x6e371fff#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3ad8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3ad8) =
    some (Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 174 0x3ad8 (w := 0x6e004000#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3adc : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3adc) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x1e#5 0x1e#5) :=
  fetch_slice hP hCL sl_ghash 175 0x3adc (w := 0x6e251fde#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3ae0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3ae0) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x03#5) 0x040#12 false) :=
  fetch_slice hP hCL sl_ghash 176 0x3ae0 (w := 0xf1010063#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3ae4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3ae4) =
    some (Arm64.Instr.bCond (Arm64.CondCode.CS) 0xffffffffffffff3c#64) :=
  fetch_slice hP hCL sl_ghash 177 0x3ae4 (w := 0x54fff9e2#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3ae8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3ae8) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x04#5 0x10#5) :=
  fetch_slice hP hCL sl_ghash 178 0x3ae8 (w := 0x6e201c90#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3aec : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3aec) =
    some (Arm64.Instr.simdExt true 0x10#5 0x8#4 0x10#5 0x03#5) :=
  fetch_slice hP hCL sl_ghash 179 0x3aec (w := 0x6e104203#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3af0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3af0) =
    some (Arm64.Instr.simdPmull false true 0x03#5 0x1c#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 180 0x3af0 (w := 0x0ee3e380#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3af4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3af4) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x10#5 0x10#5) :=
  fetch_slice hP hCL sl_ghash 181 0x3af4 (w := 0x6e231e10#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3af8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3af8) =
    some (Arm64.Instr.simdPmull true true 0x03#5 0x1c#5 0x02#5) :=
  fetch_slice hP hCL sl_ghash 182 0x3af8 (w := 0x4ee3e382#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3afc : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3afc) =
    some (Arm64.Instr.simdPmull true true 0x10#5 0x1b#5 0x01#5) :=
  fetch_slice hP hCL sl_ghash 183 0x3afc (w := 0x4ef0e361#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b00 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b00) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x1d#5 0x03#5 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 184 0x3b00 (w := 0x6e3d1c00#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b04 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b04) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x1f#5 0x03#5 0x02#5 0x02#5) :=
  fetch_slice hP hCL sl_ghash 185 0x3b04 (w := 0x6e3f1c42#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b08 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b08) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x1e#5 0x03#5 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl_ghash 186 0x3b08 (w := 0x6e3e1c21#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b0c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b0c) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x03#5) 0x040#12 false) :=
  fetch_slice hP hCL sl_ghash 187 0x3b0c (w := 0xb1010063#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b10 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b10) =
    some (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x0000000000000184#64) :=
  fetch_slice hP hCL sl_ghash 188 0x3b10 (w := 0x54000c20#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b14 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b14) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x03#5) 0x020#12 false) :=
  fetch_slice hP hCL sl_ghash 189 0x3b14 (w := 0xf100807f#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b18 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b18) =
    some (Arm64.Instr.bCond (Arm64.CondCode.CC) 0x0000000000000128#64) :=
  fetch_slice hP hCL sl_ghash 190 0x3b18 (w := 0x54000943#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b1c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b1c) =
    some (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x00000000000000a4#64) :=
  fetch_slice hP hCL sl_ghash 191 0x3b1c (w := 0x54000520#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b20 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b20) =
    some (Arm64.Instr.simdExt true 0x02#5 0x8#4 0x00#5 0x11#5) :=
  fetch_slice hP hCL sl_ghash 192 0x3b20 (w := 0x6e024011#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b24 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b24) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl_ghash 193 0x3b24 (w := 0x6e221c12#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b28 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b28) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl_ghash 194 0x3b28 (w := 0x6e311c21#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b2c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b2c) =
    some (Arm64.Instr.simdLdSt1Multi true true 0x3#2 3 (Arm64.Reg.gpr 0x02#5) false 0x00#5 0x04#5) :=
  fetch_slice hP hCL sl_ghash 195 0x3b2c (w := 0x4c406c44#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b30 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b30) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl_ghash 196 0x3b30 (w := 0x6e321c21#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b34 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b34) =
    some (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x05#5 0x05#5) :=
  fetch_slice hP hCL sl_ghash 197 0x3b34 (w := 0x4e2008a5#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b38 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b38) =
    some (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x06#5 0x06#5) :=
  fetch_slice hP hCL sl_ghash 198 0x3b38 (w := 0x4e2008c6#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b3c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b3c) =
    some (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x04#5 0x04#5) :=
  fetch_slice hP hCL sl_ghash 199 0x3b3c (w := 0x4e200884#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b40 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b40) =
    some (Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl_ghash 200 0x3b40 (w := 0x0ef3e012#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b44 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b44) =
    some (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x01#5 0x02#5) :=
  fetch_slice hP hCL sl_ghash 201 0x3b44 (w := 0x6e084422#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b48 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b48) =
    some (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x00#5 0x01#5) :=
  fetch_slice hP hCL sl_ghash 202 0x3b48 (w := 0x6e180401#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b4c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b4c) =
    some (Arm64.Instr.simdExt true 0x06#5 0x8#4 0x06#5 0x18#5) :=
  fetch_slice hP hCL sl_ghash 203 0x3b4c (w := 0x6e0640d8#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b50 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b50) =
    some (Arm64.Instr.simdExt true 0x05#5 0x8#4 0x05#5 0x17#5) :=
  fetch_slice hP hCL sl_ghash 204 0x3b50 (w := 0x6e0540b7#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b54 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b54) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 205 0x3b54 (w := 0x6e321c20#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b58 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b58) =
    some (Arm64.Instr.simdPmull false true 0x18#5 0x14#5 0x1d#5) :=
  fetch_slice hP hCL sl_ghash 206 0x3b58 (w := 0x0ef8e29d#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b5c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b5c) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x18#5 0x03#5 0x06#5 0x06#5) :=
  fetch_slice hP hCL sl_ghash 207 0x3b5c (w := 0x6e381cc6#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b60 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b60) =
    some (Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl_ghash 208 0x3b60 (w := 0x6e004012#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b64 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b64) =
    some (Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 209 0x3b64 (w := 0x0ef3e000#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b68 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b68) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x12#5 0x12#5) :=
  fetch_slice hP hCL sl_ghash 210 0x3b68 (w := 0x6e221e52#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b6c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b6c) =
    some (Arm64.Instr.simdPmull true true 0x18#5 0x14#5 0x1f#5) :=
  fetch_slice hP hCL sl_ghash 211 0x3b6c (w := 0x4ef8e29f#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b70 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b70) =
    some (Arm64.Instr.simdPmull false true 0x06#5 0x15#5 0x1e#5) :=
  fetch_slice hP hCL sl_ghash 212 0x3b70 (w := 0x0ee6e2be#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b74 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b74) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 213 0x3b74 (w := 0x6e321c00#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b78 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b78) =
    some (Arm64.Instr.simdPmull false true 0x17#5 0x16#5 0x07#5) :=
  fetch_slice hP hCL sl_ghash 214 0x3b78 (w := 0x0ef7e2c7#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b7c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b7c) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x05#5 0x05#5) :=
  fetch_slice hP hCL sl_ghash 215 0x3b7c (w := 0x6e371ca5#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b80 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b80) =
    some (Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 216 0x3b80 (w := 0x6e004000#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b84 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b84) =
    some (Arm64.Instr.simdPmull true true 0x17#5 0x16#5 0x17#5) :=
  fetch_slice hP hCL sl_ghash 217 0x3b84 (w := 0x4ef7e2d7#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b88 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b88) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x04#5 0x10#5) :=
  fetch_slice hP hCL sl_ghash 218 0x3b88 (w := 0x6e201c90#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b8c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b8c) =
    some (Arm64.Instr.simdPmull true true 0x05#5 0x15#5 0x05#5) :=
  fetch_slice hP hCL sl_ghash 219 0x3b8c (w := 0x4ee5e2a5#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b90 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b90) =
    some (Arm64.Instr.simdExt true 0x10#5 0x8#4 0x10#5 0x03#5) :=
  fetch_slice hP hCL sl_ghash 220 0x3b90 (w := 0x6e104203#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b94 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b94) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x1d#5 0x1d#5) :=
  fetch_slice hP hCL sl_ghash 221 0x3b94 (w := 0x6e271fbd#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b98 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b98) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x1f#5 0x1f#5) :=
  fetch_slice hP hCL sl_ghash 222 0x3b98 (w := 0x6e371fff#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3b9c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3b9c) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x1e#5 0x1e#5) :=
  fetch_slice hP hCL sl_ghash 223 0x3b9c (w := 0x6e251fde#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3ba0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3ba0) =
    some (Arm64.Instr.simdPmull false true 0x03#5 0x1a#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 224 0x3ba0 (w := 0x0ee3e340#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3ba4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3ba4) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x10#5 0x10#5) :=
  fetch_slice hP hCL sl_ghash 225 0x3ba4 (w := 0x6e231e10#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3ba8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3ba8) =
    some (Arm64.Instr.simdPmull true true 0x03#5 0x1a#5 0x02#5) :=
  fetch_slice hP hCL sl_ghash 226 0x3ba8 (w := 0x4ee3e342#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3bac : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3bac) =
    some (Arm64.Instr.simdPmull false true 0x10#5 0x1b#5 0x01#5) :=
  fetch_slice hP hCL sl_ghash 227 0x3bac (w := 0x0ef0e361#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3bb0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3bb0) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x1d#5 0x03#5 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 228 0x3bb0 (w := 0x6e3d1c00#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3bb4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3bb4) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x1f#5 0x03#5 0x02#5 0x02#5) :=
  fetch_slice hP hCL sl_ghash 229 0x3bb4 (w := 0x6e3f1c42#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3bb8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3bb8) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x1e#5 0x03#5 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl_ghash 230 0x3bb8 (w := 0x6e3e1c21#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3bbc : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3bbc) =
    some (Arm64.Instr.b 0x00000000000000d8#64) :=
  fetch_slice hP hCL sl_ghash 231 0x3bbc (w := 0x14000036#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3bc0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3bc0) =
    some (Arm64.Instr.simdExt true 0x02#5 0x8#4 0x00#5 0x11#5) :=
  fetch_slice hP hCL sl_ghash 232 0x3bc0 (w := 0x6e024011#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3bc4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3bc4) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl_ghash 233 0x3bc4 (w := 0x6e221c12#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3bc8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3bc8) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl_ghash 234 0x3bc8 (w := 0x6e311c21#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3bcc : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3bcc) =
    some (Arm64.Instr.simdLdSt1Multi true true 0x3#2 2 (Arm64.Reg.gpr 0x02#5) false 0x00#5 0x04#5) :=
  fetch_slice hP hCL sl_ghash 235 0x3bcc (w := 0x4c40ac44#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3bd0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3bd0) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl_ghash 236 0x3bd0 (w := 0x6e321c21#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3bd4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3bd4) =
    some (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x05#5 0x05#5) :=
  fetch_slice hP hCL sl_ghash 237 0x3bd4 (w := 0x4e2008a5#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3bd8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3bd8) =
    some (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x04#5 0x04#5) :=
  fetch_slice hP hCL sl_ghash 238 0x3bd8 (w := 0x4e200884#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3bdc : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3bdc) =
    some (Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl_ghash 239 0x3bdc (w := 0x0ef3e012#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3be0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3be0) =
    some (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x01#5 0x02#5) :=
  fetch_slice hP hCL sl_ghash 240 0x3be0 (w := 0x6e084422#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3be4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3be4) =
    some (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x00#5 0x01#5) :=
  fetch_slice hP hCL sl_ghash 241 0x3be4 (w := 0x6e180401#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3be8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3be8) =
    some (Arm64.Instr.simdExt true 0x05#5 0x8#4 0x05#5 0x17#5) :=
  fetch_slice hP hCL sl_ghash 242 0x3be8 (w := 0x6e0540b7#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3bec : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3bec) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 243 0x3bec (w := 0x6e321c20#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3bf0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3bf0) =
    some (Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl_ghash 244 0x3bf0 (w := 0x6e004012#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3bf4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3bf4) =
    some (Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 245 0x3bf4 (w := 0x0ef3e000#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3bf8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3bf8) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x12#5 0x12#5) :=
  fetch_slice hP hCL sl_ghash 246 0x3bf8 (w := 0x6e221e52#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3bfc : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3bfc) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 247 0x3bfc (w := 0x6e321c00#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c00 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c00) =
    some (Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 248 0x3c00 (w := 0x6e004000#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c04 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c04) =
    some (Arm64.Instr.simdPmull false true 0x17#5 0x14#5 0x1d#5) :=
  fetch_slice hP hCL sl_ghash 249 0x3c04 (w := 0x0ef7e29d#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c08 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c08) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x05#5 0x05#5) :=
  fetch_slice hP hCL sl_ghash 250 0x3c08 (w := 0x6e371ca5#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c0c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c0c) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x04#5 0x10#5) :=
  fetch_slice hP hCL sl_ghash 251 0x3c0c (w := 0x6e201c90#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c10 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c10) =
    some (Arm64.Instr.simdExt true 0x10#5 0x8#4 0x10#5 0x03#5) :=
  fetch_slice hP hCL sl_ghash 252 0x3c10 (w := 0x6e104203#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c14 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c14) =
    some (Arm64.Instr.simdPmull true true 0x17#5 0x14#5 0x1f#5) :=
  fetch_slice hP hCL sl_ghash 253 0x3c14 (w := 0x4ef7e29f#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c18 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c18) =
    some (Arm64.Instr.simdPmull false true 0x05#5 0x15#5 0x1e#5) :=
  fetch_slice hP hCL sl_ghash 254 0x3c18 (w := 0x0ee5e2be#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c1c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c1c) =
    some (Arm64.Instr.simdPmull false true 0x03#5 0x16#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 255 0x3c1c (w := 0x0ee3e2c0#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c20 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c20) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x10#5 0x10#5) :=
  fetch_slice hP hCL sl_ghash 256 0x3c20 (w := 0x6e231e10#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c24 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c24) =
    some (Arm64.Instr.simdPmull true true 0x03#5 0x16#5 0x02#5) :=
  fetch_slice hP hCL sl_ghash 257 0x3c24 (w := 0x4ee3e2c2#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c28 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c28) =
    some (Arm64.Instr.simdPmull true true 0x10#5 0x15#5 0x01#5) :=
  fetch_slice hP hCL sl_ghash 258 0x3c28 (w := 0x4ef0e2a1#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c2c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c2c) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x1d#5 0x03#5 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 259 0x3c2c (w := 0x6e3d1c00#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c30 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c30) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x1f#5 0x03#5 0x02#5 0x02#5) :=
  fetch_slice hP hCL sl_ghash 260 0x3c30 (w := 0x6e3f1c42#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c34 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c34) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x1e#5 0x03#5 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl_ghash 261 0x3c34 (w := 0x6e3e1c21#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c38 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c38) =
    some (Arm64.Instr.b 0x000000000000005c#64) :=
  fetch_slice hP hCL sl_ghash 262 0x3c38 (w := 0x14000017#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c40 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c40) =
    some (Arm64.Instr.simdExt true 0x02#5 0x8#4 0x00#5 0x11#5) :=
  fetch_slice hP hCL sl_ghash 264 0x3c40 (w := 0x6e024011#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c44 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c44) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl_ghash 265 0x3c44 (w := 0x6e221c12#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c48 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c48) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl_ghash 266 0x3c48 (w := 0x6e311c21#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c4c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c4c) =
    some (Arm64.Instr.simdLdSt1Multi true true 0x3#2 1 (Arm64.Reg.gpr 0x02#5) false 0x00#5 0x04#5) :=
  fetch_slice hP hCL sl_ghash 267 0x3c4c (w := 0x4c407c44#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c50 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c50) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl_ghash 268 0x3c50 (w := 0x6e321c21#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c54 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c54) =
    some (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x04#5 0x04#5) :=
  fetch_slice hP hCL sl_ghash 269 0x3c54 (w := 0x4e200884#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c58 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c58) =
    some (Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl_ghash 270 0x3c58 (w := 0x0ef3e012#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c5c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c5c) =
    some (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x01#5 0x02#5) :=
  fetch_slice hP hCL sl_ghash 271 0x3c5c (w := 0x6e084422#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c60 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c60) =
    some (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x00#5 0x01#5) :=
  fetch_slice hP hCL sl_ghash 272 0x3c60 (w := 0x6e180401#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c64 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c64) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 273 0x3c64 (w := 0x6e321c20#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c68 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c68) =
    some (Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl_ghash 274 0x3c68 (w := 0x6e004012#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c6c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c6c) =
    some (Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 275 0x3c6c (w := 0x0ef3e000#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c70 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c70) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x12#5 0x12#5) :=
  fetch_slice hP hCL sl_ghash 276 0x3c70 (w := 0x6e221e52#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c74 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c74) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 277 0x3c74 (w := 0x6e321c00#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c78 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c78) =
    some (Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 278 0x3c78 (w := 0x6e004000#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c7c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c7c) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x04#5 0x10#5) :=
  fetch_slice hP hCL sl_ghash 279 0x3c7c (w := 0x6e201c90#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c80 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c80) =
    some (Arm64.Instr.simdExt true 0x10#5 0x8#4 0x10#5 0x03#5) :=
  fetch_slice hP hCL sl_ghash 280 0x3c80 (w := 0x6e104203#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c84 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c84) =
    some (Arm64.Instr.simdPmull false true 0x03#5 0x14#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 281 0x3c84 (w := 0x0ee3e280#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c88 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c88) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x10#5 0x10#5) :=
  fetch_slice hP hCL sl_ghash 282 0x3c88 (w := 0x6e231e10#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c8c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c8c) =
    some (Arm64.Instr.simdPmull true true 0x03#5 0x14#5 0x02#5) :=
  fetch_slice hP hCL sl_ghash 283 0x3c8c (w := 0x4ee3e282#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c90 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c90) =
    some (Arm64.Instr.simdPmull false true 0x10#5 0x15#5 0x01#5) :=
  fetch_slice hP hCL sl_ghash 284 0x3c90 (w := 0x0ef0e2a1#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c94 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c94) =
    some (Arm64.Instr.simdExt true 0x02#5 0x8#4 0x00#5 0x11#5) :=
  fetch_slice hP hCL sl_ghash 285 0x3c94 (w := 0x6e024011#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c98 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c98) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl_ghash 286 0x3c98 (w := 0x6e221c12#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3c9c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3c9c) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl_ghash 287 0x3c9c (w := 0x6e311c21#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3ca0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3ca0) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl_ghash 288 0x3ca0 (w := 0x6e321c21#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3ca4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3ca4) =
    some (Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl_ghash 289 0x3ca4 (w := 0x0ef3e012#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3ca8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3ca8) =
    some (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x01#5 0x02#5) :=
  fetch_slice hP hCL sl_ghash 290 0x3ca8 (w := 0x6e084422#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3cac : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3cac) =
    some (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x00#5 0x01#5) :=
  fetch_slice hP hCL sl_ghash 291 0x3cac (w := 0x6e180401#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3cb0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3cb0) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 292 0x3cb0 (w := 0x6e321c20#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3cb4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3cb4) =
    some (Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl_ghash 293 0x3cb4 (w := 0x6e004012#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3cb8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3cb8) =
    some (Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 294 0x3cb8 (w := 0x0ef3e000#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3cbc : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3cbc) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x12#5 0x12#5) :=
  fetch_slice hP hCL sl_ghash 295 0x3cbc (w := 0x6e221e52#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3cc0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3cc0) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 296 0x3cc0 (w := 0x6e321c00#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3cc4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3cc4) =
    some (Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 297 0x3cc4 (w := 0x6e004000#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3cc8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3cc8) =
    some (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 298 0x3cc8 (w := 0x4e200800#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3ccc : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3ccc) =
    some (Arm64.Instr.simdLdSt1Multi false true 0x3#2 1 (Arm64.Reg.gpr 0x00#5) false 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl_ghash 299 0x3ccc (w := 0x4c007c00#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

theorem f_3cd0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3cd0) =
    some (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) :=
  fetch_slice hP hCL sl_ghash 300 0x3cd0 (w := 0xd65f03c0#32) (by rfl) (by decide)
    (relocAt_none_of_range nr_ghash (by decide) (by decide)) (by rfl)

end

end AesGcmGhAllX

end
end

section
section
/-! # The straight-line segments of `gcm_ghash_v8` (generated) -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmGhAllX

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]
open AesGcmDebian (leBytes)

theorem seg_s0 (pl : Placement) (ex : String → Option (State → State))
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (hCL : (P pl ex).CodeLoaded m)
    (c0 : m.canRead (r 0#5) 16 = true) (c1 : m.canRead (r 1#5) 32 = true)
    (c2 : m.canRead (r 1#5 + 32#64) 16 = true) (c3 : m.canRead (r 2#5) 16 = true)
    {Q : State → Prop}
    (h : ∀ (r' : BitVec 5 → BitVec 64) (v' : BitVec 5 → BitVec 128) (ps' : PState),
      v' 0#5 = blk (m.read128 (r 0#5)) ∧ v' 16#5 = AesGcmAllFw.rev64 (m.read128 (r 2#5)) ∧
      v' 3#5 = blk (m.read128 (r 2#5)) ∧ v' 19#5 = eC2 ∧ v' 20#5 = m.read128 (r 1#5) ∧
      v' 21#5 = m.read128 (r 1#5 + 16#64) ∧ v' 22#5 = m.read128 (r 1#5 + 32#64) ∧
      r' 2#5 = r 2#5 + 16#64 ∧ r' 3#5 = r 3#5 - 32#64 ∧
      r' 12#5 = (if ps'.z = true then 0#64 else 16#64) ∧ ps'.c = decide (32 ≤ (r 3#5).toNat) ∧
      ps'.z = decide (r 3#5 = 32#64) ∧
      (∀ j ∈ ([0x00#5, 0x13#5, 0x14#5, 0x15#5, 0x16#5, 0x17#5, 0x18#5, 0x19#5, 0x1a#5, 0x1b#5, 0x1c#5, 0x1d#5, 0x1e#5] : List (BitVec 5)), r' j = r j) ∧
      (∀ j ∈ ([0x08#5, 0x09#5, 0x0a#5, 0x0b#5, 0x0c#5, 0x0d#5, 0x0e#5, 0x0f#5] : List (BitVec 5)), v' j = v j) →
      Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 0x3860) r' sp ps' m v') Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 0x382c) r sp ps m v) Q := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.PMULL] cpu := HasBits.h
  -- 382c: Instr.simdLdSt1Multi true true 0x3#2 1 (Reg.gpr 0x00#5) false 0x00#5 0x00#5
  refine st hrun (f_382c hP hCL) (ex_ld1_1 _ 0x00#5 _ 0x0#5 (by decide) (show m.canRead _ 16 = true from c0)) ?_
  refine genv (fun x382c_0 ex382c_0 => ?_)
  replace ex382c_0 : x382c_0 = m.read128 (r 0#5) := ex382c_0
  -- 3830: Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.gpr 0x03#5) (Reg.gpr 0x03#5) 0x020#12 false
  refine st hrun (f_3830 hP hCL) (ex_subs_imm 0x03#5 0x03#5 (by decide) (by decide) 0x020#12) ?_
  -- 3834: Instr.moveWide (RegWidth.W64) (MoveWideOp.MOVZ) (Reg.gpr 0x0c#5) 0x0010#16 0
  refine st hrun (f_3834 hP hCL) (ex_movz64 0x0c#5 (by decide) 0x0010#16) ?_
  -- 3838: Instr.simdLdSt1Multi true true 0x3#2 2 (Reg.gpr 0x01#5) true 0x1f#5 0x14#5
  refine st hrun (f_3838 hP hCL) (ex_ld1_2_post _ 0x01#5 0x14#5 (by decide) (show m.canRead _ 32 = true from c1)) ?_
  refine genv2 (fun x3838_0 x3838_1 ex3838_0 ex3838_1 => ?_)
  replace ex3838_0 : x3838_0 = m.read128 (r 1#5) := ex3838_0
  replace ex3838_1 : x3838_1 = m.read128 (r 1#5 + 16#64) := ex3838_1
  -- 383c: Instr.simdImmShift true false 0x0#4 0x7#3 0x1c#5 0x01#5 0x13#5
  refine stv' hrun (f_383c hP hCL) (ex_movi) (x := eE1) rfl (fun x383c ex383c => ?_)
  -- 3840: Instr.simdLdSt1Multi true true 0x3#2 1 (Reg.gpr 0x01#5) false 0x00#5 0x16#5
  refine st hrun (f_3840 hP hCL) (ex_ld1_1 _ 0x01#5 _ 0x16#5 (by decide) (show m.canRead _ 16 = true from c2)) ?_
  refine genv (fun x3840_0 ex3840_0 => ?_)
  replace ex3840_0 : x3840_0 = m.read128 (r 1#5 + 32#64) := ex3840_0
  -- 3844: Instr.condSelect (RegWidth.W64) (CondSelectOp.CSEL) (Reg.gpr 0x0c#5) (Reg.xzr) (Reg.gpr 0x0c#5) (CondCode.EQ)
  refine st hrun (f_3844 hP hCL) (ex_csel_xzr .EQ 0x0c#5 0x0c#5 (by decide) (by decide)) ?_
  -- 3848: Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x00#5
  refine stv' hrun (f_3848 hP hCL) (ex_ext8 0x00#5 0x00#5 0x00#5) (x := lo x382c_0 ++ hi x382c_0) rfl (fun x3848 ex3848 => ?_)
  -- 384c: Instr.simdLdSt1Multi true true 0x3#2 1 (Reg.gpr 0x02#5) true 0x1f#5 0x10#5
  refine st hrun (f_384c hP hCL) (ex_ld1_1_post _ 0x02#5 0x10#5 (by decide) (show m.canRead _ 16 = true from c3)) ?_
  refine genv (fun x384c_0 ex384c_0 => ?_)
  replace ex384c_0 : x384c_0 = m.read128 (r 2#5) := ex384c_0
  -- 3850: Instr.simdImmShift true false 0xf#4 0x1#3 0x0a#5 0x13#5 0x13#5
  refine stv' hrun (f_3850 hP hCL) (ex_shl57 ex383c) (x := eC2) rfl (fun x3850 ex3850 => ?_)
  -- 3854: Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x10#5 0x10#5
  refine stv' hrun (f_3854 hP hCL) (ex_rev64 0x10#5 0x10#5) (x := AesGcmAllFw.rev64 x384c_0) rfl (fun x3854 ex3854 => ?_)
  -- 3858: Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x00#5 0x00#5
  refine stv' hrun (f_3858 hP hCL) (ex_rev64 0x00#5 0x00#5) (x := AesGcmAllFw.rev64 x3848) rfl (fun x3858 ex3858 => ?_)
  -- 385c: Instr.simdExt true 0x10#5 0x8#4 0x10#5 0x03#5
  refine stv' hrun (f_385c hP hCL) (ex_ext8 0x03#5 0x10#5 0x10#5) (x := lo x3854 ++ hi x3854) rfl (fun x385c ex385c => ?_)
  refine h _ _ _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl), (fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)⟩
  · show x3858 = _
    simp only [ex3858, ex3848, ex382c_0, rev_swap]
  · show x3854 = _
    simp only [ex3854, ex384c_0]
  · show x385c = _
    simp only [ex385c, ex3854, ex384c_0, blk]
  · show x3850 = _
    simp only [ex3850]
  · exact ex3838_0
  · exact ex3838_1
  · exact ex3840_0
  · rfl
  · rfl
  · rfl
  · show _ = decide (32 ≤ (r 3#5).toNat)
    exact c_eq _ _
  · show _ = decide (r 3#5 = 32#64)
    exact res_eq _ _

theorem seg_pl (pl : Placement) (ex : String → Option (State → State))
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (hCL : (P pl ex).CodeLoaded m)
    (H : BitVec 128) (h19 : v 19#5 = eC2) (h20 : v 20#5 = T H 1) (h21 : v 21#5 = mid H 1) (h22 : v 22#5 = T H 2)
    (h3 : (r 3#5).toNat < 32) (c0 : m.canRead (r 2#5) 16 = true)
    (c1 : m.canRead (r 2#5 + r 12#5) 16 = true)
    {Q : State → Prop}
    (h : ∀ (r' : BitVec 5 → BitVec 64) (v' : BitVec 5 → BitVec 128) (ps' : PState),
      v' 0#5 = AesGcmGh.G H (v 0#5) [v 3#5, blk (m.read128 (r 2#5))] ∧
      v' 16#5 = AesGcmAllFw.rev64 (m.read128 (r 2#5 + r 12#5)) ∧ v' 3#5 = blk (m.read128 (r 2#5 + r 12#5)) ∧
      v' 19#5 = v 19#5 ∧ r' 3#5 = r 3#5 ∧ ps'.z = decide (r 3#5 = 0#64) ∧
      r' 0#5 = r 0#5 ∧ (∀ j ∈ ([0x00#5, 0x13#5, 0x14#5, 0x15#5, 0x16#5, 0x17#5, 0x18#5, 0x19#5, 0x1a#5, 0x1b#5, 0x1c#5, 0x1d#5, 0x1e#5] : List (BitVec 5)), r' j = r j) ∧ (∀ j ∈ ([0x08#5, 0x09#5, 0x0a#5, 0x0b#5, 0x0c#5, 0x0d#5, 0x0e#5, 0x0f#5, 0x13#5, 0x14#5, 0x15#5] : List (BitVec 5)), v' j = v j) →
      Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 0x392c) r' sp ps' m v') Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 0x3864) r sp ps m v) Q := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.PMULL] cpu := HasBits.h
  -- 3864: Instr.simdLdSt1Multi true true 0x3#2 1 (Reg.gpr 0x02#5) true 0x0c#5 0x11#5
  refine st hrun (f_3864 hP hCL) (ex_ld1_1_postr _ 0x02#5 0x0c#5 0x11#5 (by decide) (by decide) (show m.canRead _ 16 = true from c0)) ?_
  refine genv (fun x3864_0 ex3864_0 => ?_)
  replace ex3864_0 : x3864_0 = m.read128 (r 2#5) := ex3864_0
  -- 3868: Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x11#5 0x11#5
  refine stv' hrun (f_3868 hP hCL) (ex_rev64 0x11#5 0x11#5) (x := AesGcmAllFw.rev64 x3864_0) rfl (fun x3868 ex3868 => ?_)
  -- 386c: Instr.simdExt true 0x11#5 0x8#4 0x11#5 0x07#5
  refine stv' hrun (f_386c hP hCL) (ex_ext8 0x07#5 0x11#5 0x11#5) (x := lo x3868 ++ hi x3868) rfl (fun x386c ex386c => ?_)
  -- 3870: Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x03#5 0x03#5
  refine stv' hrun (f_3870 hP hCL) (ex_veor 0x03#5 0x03#5 0x00#5) (x := (v 0x03#5) ^^^ (v 0x00#5)) rfl (fun x3870 ex3870 => ?_)
  -- 3874: Instr.simdPmull false true 0x07#5 0x14#5 0x04#5
  refine stv' hrun (f_3874 hP hCL) (ex_pmull 0x04#5 0x14#5 0x07#5) (x := pm (lo (v 0x14#5)) (lo x386c)) rfl (fun x3874 ex3874 => ?_)
  -- 3878: Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x11#5 0x11#5
  refine stv' hrun (f_3878 hP hCL) (ex_veor 0x11#5 0x11#5 0x07#5) (x := x3868 ^^^ x386c) rfl (fun x3878 ex3878 => ?_)
  -- 387c: Instr.simdPmull true true 0x07#5 0x14#5 0x06#5
  refine stv' hrun (f_387c hP hCL) (ex_pmull2 0x06#5 0x14#5 0x07#5) (x := pm (hi (v 0x14#5)) (hi x386c)) rfl (fun x387c ex387c => ?_)
  -- 3880: Instr.b 0x0000000000000010#64
  refine stj (k' := 0x3890) hrun (f_3880 hP hCL) ((ex_b _).trans (by rw [show (0x0000000000000010#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, pc_add])) ?_
  -- 3884: Instr.nop

  -- 3888: Instr.nop

  -- 388c: Instr.nop

  -- 3890: Instr.simdExt true 0x03#5 0x8#4 0x03#5 0x12#5
  refine stv' hrun (f_3890 hP hCL) (ex_ext8 0x12#5 0x03#5 0x03#5) (x := lo x3870 ++ hi x3870) rfl (fun x3890 ex3890 => ?_)
  -- 3894: Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.gpr 0x03#5) (Reg.gpr 0x03#5) 0x020#12 false
  refine st hrun (f_3894 hP hCL) (ex_subs_imm 0x03#5 0x03#5 (by decide) (by decide) 0x020#12) ?_
  -- 3898: Instr.simdPmull false true 0x03#5 0x16#5 0x00#5
  refine stv' hrun (f_3898 hP hCL) (ex_pmull 0x00#5 0x16#5 0x03#5) (x := pm (lo (v 0x16#5)) (lo x3870)) rfl (fun x3898 ex3898 => ?_)
  -- 389c: Instr.condSelect (RegWidth.W64) (CondSelectOp.CSEL) (Reg.gpr 0x0c#5) (Reg.xzr) (Reg.gpr 0x0c#5) (CondCode.CC)
  refine st hrun (f_389c hP hCL) (ex_csel_true .CC 0x0c#5 0x0c#5 (by decide) (by decide) (cc_lt _ h3)) ?_
  -- 38a0: Instr.simdPmull false true 0x11#5 0x15#5 0x05#5
  refine stv' hrun (f_38a0 hP hCL) (ex_pmull 0x05#5 0x15#5 0x11#5) (x := pm (lo (v 0x15#5)) (lo x3878)) rfl (fun x38a0 ex38a0 => ?_)
  -- 38a4: Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x12#5 0x12#5
  refine stv' hrun (f_38a4 hP hCL) (ex_veor 0x12#5 0x12#5 0x03#5) (x := x3890 ^^^ x3870) rfl (fun x38a4 ex38a4 => ?_)
  -- 38a8: Instr.simdPmull true true 0x03#5 0x16#5 0x02#5
  refine stv' hrun (f_38a8 hP hCL) (ex_pmull2 0x02#5 0x16#5 0x03#5) (x := pm (hi (v 0x16#5)) (hi x3870)) rfl (fun x38a8 ex38a8 => ?_)
  -- 38ac: Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x00#5 0x00#5
  refine stv' hrun (f_38ac hP hCL) (ex_veor 0x00#5 0x00#5 0x04#5) (x := x3898 ^^^ x3874) rfl (fun x38ac ex38ac => ?_)
  -- 38b0: Instr.simdPmull true true 0x12#5 0x15#5 0x01#5
  refine stv' hrun (f_38b0 hP hCL) (ex_pmull2 0x01#5 0x15#5 0x12#5) (x := pm (hi (v 0x15#5)) (hi x38a4)) rfl (fun x38b0 ex38b0 => ?_)
  -- 38b4: Instr.simdLdSt1Multi true true 0x3#2 1 (Reg.gpr 0x02#5) true 0x0c#5 0x10#5
  refine st hrun (f_38b4 hP hCL) (ex_ld1_1_postr _ 0x02#5 0x0c#5 0x10#5 (by decide) (by decide) (show m.canRead _ 16 = true from c1)) ?_
  refine genv (fun x38b4_0 ex38b4_0 => ?_)
  replace ex38b4_0 : x38b4_0 = m.read128 (r 2#5 + r 12#5) := ex38b4_0
  -- 38b8: Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x02#5 0x02#5
  refine stv' hrun (f_38b8 hP hCL) (ex_veor 0x02#5 0x02#5 0x06#5) (x := x38a8 ^^^ x387c) rfl (fun x38b8 ex38b8 => ?_)
  -- 38bc: Instr.condSelect (RegWidth.W64) (CondSelectOp.CSEL) (Reg.gpr 0x0c#5) (Reg.xzr) (Reg.gpr 0x0c#5) (CondCode.EQ)
  refine st hrun (f_38bc hP hCL) (ex_csel_zero .EQ 0x0c#5 0x0c#5 (by decide) (by decide) rfl) ?_
  -- 38c0: Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x01#5 0x01#5
  refine stv' hrun (f_38c0 hP hCL) (ex_veor 0x01#5 0x01#5 0x05#5) (x := x38b0 ^^^ x38a0) rfl (fun x38c0 ex38c0 => ?_)
  -- 38c4: Instr.simdExt true 0x02#5 0x8#4 0x00#5 0x11#5
  refine stv' hrun (f_38c4 hP hCL) (ex_ext8 0x11#5 0x00#5 0x02#5) (x := lo x38b8 ++ hi x38ac) rfl (fun x38c4 ex38c4 => ?_)
  -- 38c8: Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x00#5 0x12#5
  refine stv' hrun (f_38c8 hP hCL) (ex_veor 0x12#5 0x00#5 0x02#5) (x := x38ac ^^^ x38b8) rfl (fun x38c8 ex38c8 => ?_)
  -- 38cc: Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x01#5 0x01#5
  refine stv' hrun (f_38cc hP hCL) (ex_veor 0x01#5 0x01#5 0x11#5) (x := x38c0 ^^^ x38c4) rfl (fun x38cc ex38cc => ?_)
  -- 38d0: Instr.simdLdSt1Multi true true 0x3#2 1 (Reg.gpr 0x02#5) true 0x0c#5 0x11#5
  refine st hrun (f_38d0 hP hCL) (ex_ld1_1_postr _ 0x02#5 0x0c#5 0x11#5 (by decide) (by decide) (show m.canRead _ 16 = true from (show m.canRead (r 2#5 + r 12#5 + 0#64) 16 = true by rw [BitVec.add_zero]; exact c1))) ?_
  refine genv (fun x38d0_0 ex38d0_0 => ?_)
  replace ex38d0_0 : x38d0_0 = m.read128 (r 2#5 + r 12#5 + 0#64) := ex38d0_0
  -- 38d4: Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x10#5 0x10#5
  refine stv' hrun (f_38d4 hP hCL) (ex_rev64 0x10#5 0x10#5) (x := AesGcmAllFw.rev64 x38b4_0) rfl (fun x38d4 ex38d4 => ?_)
  -- 38d8: Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x01#5
  refine stv' hrun (f_38d8 hP hCL) (ex_veor 0x01#5 0x01#5 0x12#5) (x := x38cc ^^^ x38c8) rfl (fun x38d8 ex38d8 => ?_)
  -- 38dc: Instr.simdPmull false true 0x13#5 0x00#5 0x12#5
  refine stv' hrun (f_38dc hP hCL) (ex_pmull 0x12#5 0x00#5 0x13#5) (x := pm (lo x38ac) (lo (v 0x13#5))) rfl (fun x38dc ex38dc => ?_)
  -- 38e0: Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x11#5 0x11#5
  refine stv' hrun (f_38e0 hP hCL) (ex_rev64 0x11#5 0x11#5) (x := AesGcmAllFw.rev64 x38d0_0) rfl (fun x38e0 ex38e0 => ?_)
  -- 38e4: Instr.simdInsDup true true 0x08#5 0x8#4 0x01#5 0x02#5
  refine stv' hrun (f_38e4 hP hCL) (ex_ins01 0x02#5 0x01#5) (x := ins01 x38b8 x38d8) rfl (fun x38e4 ex38e4 => ?_)
  -- 38e8: Instr.simdInsDup true true 0x18#5 0x0#4 0x00#5 0x01#5
  refine stv' hrun (f_38e8 hP hCL) (ex_ins10 0x01#5 0x00#5) (x := ins10 x38d8 x38ac) rfl (fun x38e8 ex38e8 => ?_)
  -- 38ec: Instr.simdExt true 0x11#5 0x8#4 0x11#5 0x07#5
  refine stv' hrun (f_38ec hP hCL) (ex_ext8 0x07#5 0x11#5 0x11#5) (x := lo x38e0 ++ hi x38e0) rfl (fun x38ec ex38ec => ?_)
  -- 38f0: Instr.simdExt true 0x10#5 0x8#4 0x10#5 0x03#5
  refine stv' hrun (f_38f0 hP hCL) (ex_ext8 0x03#5 0x10#5 0x10#5) (x := lo x38d4 ++ hi x38d4) rfl (fun x38f0 ex38f0 => ?_)
  -- 38f4: Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x00#5
  refine stv' hrun (f_38f4 hP hCL) (ex_veor 0x00#5 0x01#5 0x12#5) (x := x38e8 ^^^ x38dc) rfl (fun x38f4 ex38f4 => ?_)
  -- 38f8: Instr.simdPmull false true 0x07#5 0x14#5 0x04#5
  refine stv' hrun (f_38f8 hP hCL) (ex_pmull 0x04#5 0x14#5 0x07#5) (x := pm (lo (v 0x14#5)) (lo x38ec)) rfl (fun x38f8 ex38f8 => ?_)
  -- 38fc: Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x03#5 0x03#5
  refine stv' hrun (f_38fc hP hCL) (ex_veor 0x03#5 0x03#5 0x02#5) (x := x38f0 ^^^ x38e4) rfl (fun x38fc ex38fc => ?_)
  -- 3900: Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x12#5
  refine stv' hrun (f_3900 hP hCL) (ex_ext8 0x12#5 0x00#5 0x00#5) (x := lo x38f4 ++ hi x38f4) rfl (fun x3900 ex3900 => ?_)
  -- 3904: Instr.simdPmull false true 0x13#5 0x00#5 0x00#5
  refine stv' hrun (f_3904 hP hCL) (ex_pmull 0x00#5 0x00#5 0x13#5) (x := pm (lo x38f4) (lo (v 0x13#5))) rfl (fun x3904 ex3904 => ?_)
  -- 3908: Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x03#5 0x03#5
  refine stv' hrun (f_3908 hP hCL) (ex_veor 0x03#5 0x03#5 0x12#5) (x := x38fc ^^^ x3900) rfl (fun x3908 ex3908 => ?_)
  -- 390c: Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x11#5 0x11#5
  refine stv' hrun (f_390c hP hCL) (ex_veor 0x11#5 0x11#5 0x07#5) (x := x38e0 ^^^ x38ec) rfl (fun x390c ex390c => ?_)
  -- 3910: Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x03#5 0x03#5
  refine stv' hrun (f_3910 hP hCL) (ex_veor 0x03#5 0x03#5 0x00#5) (x := x3908 ^^^ x3904) rfl (fun x3910 ex3910 => ?_)
  -- 3914: Instr.simdPmull true true 0x07#5 0x14#5 0x06#5
  refine stv' hrun (f_3914 hP hCL) (ex_pmull2 0x06#5 0x14#5 0x07#5) (x := pm (hi (v 0x14#5)) (hi x38ec)) rfl (fun x3914 ex3914 => ?_)
  -- 3918: Instr.bCond (CondCode.CS) 0xffffffffffffff78#64
  refine stj (k' := 0x391c) hrun (f_3918 hP hCL) ((ex_bcond_false _ _ (not_cs _ h3)).trans (by rw [pc4])) ?_
  -- 391c: Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x02#5 0x02#5
  refine stv' hrun (f_391c hP hCL) (ex_veor 0x02#5 0x02#5 0x12#5) (x := x38e4 ^^^ x3900) rfl (fun x391c ex391c => ?_)
  -- 3920: Instr.simdExt true 0x10#5 0x8#4 0x10#5 0x03#5
  refine stv' hrun (f_3920 hP hCL) (ex_ext8 0x03#5 0x10#5 0x10#5) (x := lo x38d4 ++ hi x38d4) rfl (fun x3920 ex3920 => ?_)
  -- 3924: Instr.addSubImm (RegWidth.W64) (AddSubOp.ADDS) (Reg.gpr 0x03#5) (Reg.gpr 0x03#5) 0x020#12 false
  refine st hrun (f_3924 hP hCL) (ex_adds_imm 0x03#5 0x03#5 (by decide) (by decide) 0x020#12) ?_
  -- 3928: Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x00#5 0x00#5
  refine stv' hrun (f_3928 hP hCL) (ex_veor 0x00#5 0x00#5 0x02#5) (x := x3904 ^^^ x391c) rfl (fun x3928 ex3928 => ?_)
  have eC1 : x386c = blk (m.read128 (r 2#5)) := by
    simp only [ex386c, ex3868, ex3864_0, blk]
  have d1 := dup_lo_hi x3868 x386c x3878 (by rw [ex386c]) (by rw [ex3878])
  have d0 := dup_lo_hi x3870 (lo x3870 ++ hi x3870) x38a4 (rfl) (by rw [ex38a4, ex3890, BitVec.xor_comm])
  have d0' : lo x38a4 = lo x3870 ^^^ hi x3870 ∧ hi x38a4 = lo x3870 ^^^ hi x3870 := by
    rw [d0.1, d0.2, lo_append, hi_append, BitVec.xor_comm]; exact ⟨rfl, rfl⟩
  have pA : AesGcmGh.K x3898 x38a8 x38b0 = clmul x3870 (T H 2) := by
    rw [ex3898, ex38a8, ex38b0, h22, h21]
    exact K_prod H x3870 2 _ _ (mid1_hi H) d0'.2
  have pB : AesGcmGh.K x3874 x387c x38a0 = clmul x386c (T H 1) := by
    rw [ex3874, ex387c, ex38a0, h20, h21]
    exact K_prod H x386c 1 _ _ (mid1_lo H) d1.1
  have eR : x3928 = AesGcmGh.red x38ac x38b8 x38c0 := by
    simp only [ex3928, ex3904, ex38f4, ex38e8, ex38d8, ex38cc, ex38c4, ex38c8, ex38dc, ex391c, ex38e4, ex3900, h19, ins01, ins10]
    unfold AesGcmGh.red
    rw [show lo eC2 = AesGcmGh.c64 by decide]
    dsimp only
    ac_rfl
  have e3 : x3870 = v 3#5 ^^^ v 0#5 := ex3870
  have eG : x3928 = AesGcmGh.G H (v 0#5) [v 3#5, blk (m.read128 (r 2#5))] := by
    rw [eR]
    refine G2' H _ _ _ _ _ _ ?_
    rw [ex38ac, ex38b8, ex38c0, K2 pA pB, e3, eC1, BitVec.xor_comm (v 3#5)]
  refine h _ _ _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, (fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl), (fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)⟩
  · exact eG
  · show x38d4 = _
    simp only [ex38d4, ex38b4_0]
  · show x3920 = _
    simp only [ex3920, ex38d4, ex38b4_0, blk]
  · exact (rfl : v 19#5 = v 19#5)
  · show r 3#5 - 32#64 + 32#64 = r 3#5
    exact BitVec.sub_add_cancel _ _
  · show (AddWithCarry64 (r 3#5 - 32#64) (32#64) false).2.z = decide (r 3#5 = 0#64)
    exact z_adds _
  · rfl

theorem seg_t (pl : Placement) (ex : String → Option (State → State))
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (hCL : (P pl ex).CodeLoaded m)
    (H C : BitVec 128) (h19 : v 19#5 = eC2) (h20 : v 20#5 = T H 1) (h21 : v 21#5 = mid H 1)
    (h3 : v 3#5 = C) (h16 : v 16#5 = lo C ++ hi C)
    {Q : State → Prop}
    (h : ∀ (r' : BitVec 5 → BitVec 64) (v' : BitVec 5 → BitVec 128) (ps' : PState),
      v' 0#5 = AesGcmGh.G H (v 0#5) [C] ∧
      (∀ j ∈ ([0x00#5, 0x13#5, 0x14#5, 0x15#5, 0x16#5, 0x17#5, 0x18#5, 0x19#5, 0x1a#5, 0x1b#5, 0x1c#5, 0x1d#5, 0x1e#5] : List (BitVec 5)), r' j = r j) ∧ (∀ j ∈ ([0x08#5, 0x09#5, 0x0a#5, 0x0b#5, 0x0c#5, 0x0d#5, 0x0e#5, 0x0f#5, 0x13#5, 0x14#5, 0x15#5] : List (BitVec 5)), v' j = v j) →
      Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 0x397c) r' sp ps' m v') Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 0x3930) r sp ps m v) Q := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.PMULL] cpu := HasBits.h
  -- 3930: Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x12#5
  refine stv' hrun (f_3930 hP hCL) (ex_ext8 0x12#5 0x00#5 0x00#5) (x := lo (v 0x00#5) ++ hi (v 0x00#5)) rfl (fun x3930 ex3930 => ?_)
  -- 3934: Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x03#5 0x03#5
  refine stv' hrun (f_3934 hP hCL) (ex_veor 0x03#5 0x03#5 0x00#5) (x := (v 0x03#5) ^^^ (v 0x00#5)) rfl (fun x3934 ex3934 => ?_)
  -- 3938: Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x10#5 0x11#5
  refine stv' hrun (f_3938 hP hCL) (ex_veor 0x11#5 0x10#5 0x12#5) (x := (v 0x10#5) ^^^ x3930) rfl (fun x3938 ex3938 => ?_)
  -- 393c: Instr.simdPmull false true 0x03#5 0x14#5 0x00#5
  refine stv' hrun (f_393c hP hCL) (ex_pmull 0x00#5 0x14#5 0x03#5) (x := pm (lo (v 0x14#5)) (lo x3934)) rfl (fun x393c ex393c => ?_)
  -- 3940: Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x11#5 0x11#5
  refine stv' hrun (f_3940 hP hCL) (ex_veor 0x11#5 0x11#5 0x03#5) (x := x3938 ^^^ x3934) rfl (fun x3940 ex3940 => ?_)
  -- 3944: Instr.simdPmull true true 0x03#5 0x14#5 0x02#5
  refine stv' hrun (f_3944 hP hCL) (ex_pmull2 0x02#5 0x14#5 0x03#5) (x := pm (hi (v 0x14#5)) (hi x3934)) rfl (fun x3944 ex3944 => ?_)
  -- 3948: Instr.simdPmull false true 0x11#5 0x15#5 0x01#5
  refine stv' hrun (f_3948 hP hCL) (ex_pmull 0x01#5 0x15#5 0x11#5) (x := pm (lo (v 0x15#5)) (lo x3940)) rfl (fun x3948 ex3948 => ?_)
  -- 394c: Instr.simdExt true 0x02#5 0x8#4 0x00#5 0x11#5
  refine stv' hrun (f_394c hP hCL) (ex_ext8 0x11#5 0x00#5 0x02#5) (x := lo x3944 ++ hi x393c) rfl (fun x394c ex394c => ?_)
  -- 3950: Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x00#5 0x12#5
  refine stv' hrun (f_3950 hP hCL) (ex_veor 0x12#5 0x00#5 0x02#5) (x := x393c ^^^ x3944) rfl (fun x3950 ex3950 => ?_)
  -- 3954: Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x01#5 0x01#5
  refine stv' hrun (f_3954 hP hCL) (ex_veor 0x01#5 0x01#5 0x11#5) (x := x3948 ^^^ x394c) rfl (fun x3954 ex3954 => ?_)
  -- 3958: Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x01#5
  refine stv' hrun (f_3958 hP hCL) (ex_veor 0x01#5 0x01#5 0x12#5) (x := x3954 ^^^ x3950) rfl (fun x3958 ex3958 => ?_)
  -- 395c: Instr.simdPmull false true 0x13#5 0x00#5 0x12#5
  refine stv' hrun (f_395c hP hCL) (ex_pmull 0x12#5 0x00#5 0x13#5) (x := pm (lo x393c) (lo (v 0x13#5))) rfl (fun x395c ex395c => ?_)
  -- 3960: Instr.simdInsDup true true 0x08#5 0x8#4 0x01#5 0x02#5
  refine stv' hrun (f_3960 hP hCL) (ex_ins01 0x02#5 0x01#5) (x := ins01 x3944 x3958) rfl (fun x3960 ex3960 => ?_)
  -- 3964: Instr.simdInsDup true true 0x18#5 0x0#4 0x00#5 0x01#5
  refine stv' hrun (f_3964 hP hCL) (ex_ins10 0x01#5 0x00#5) (x := ins10 x3958 x393c) rfl (fun x3964 ex3964 => ?_)
  -- 3968: Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x00#5
  refine stv' hrun (f_3968 hP hCL) (ex_veor 0x00#5 0x01#5 0x12#5) (x := x3964 ^^^ x395c) rfl (fun x3968 ex3968 => ?_)
  -- 396c: Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x12#5
  refine stv' hrun (f_396c hP hCL) (ex_ext8 0x12#5 0x00#5 0x00#5) (x := lo x3968 ++ hi x3968) rfl (fun x396c ex396c => ?_)
  -- 3970: Instr.simdPmull false true 0x13#5 0x00#5 0x00#5
  refine stv' hrun (f_3970 hP hCL) (ex_pmull 0x00#5 0x00#5 0x13#5) (x := pm (lo x3968) (lo (v 0x13#5))) rfl (fun x3970 ex3970 => ?_)
  -- 3974: Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x12#5 0x12#5
  refine stv' hrun (f_3974 hP hCL) (ex_veor 0x12#5 0x12#5 0x02#5) (x := x396c ^^^ x3960) rfl (fun x3974 ex3974 => ?_)
  -- 3978: Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x00#5 0x00#5
  refine stv' hrun (f_3978 hP hCL) (ex_veor 0x00#5 0x00#5 0x12#5) (x := x3970 ^^^ x3974) rfl (fun x3978 ex3978 => ?_)
  have e3 : x3934 = C ^^^ v 0#5 := by rw [ex3934, h3]
  have d := dup_lo_hi x3934 (lo x3934 ++ hi x3934) x3940 rfl (by
    rw [ex3940, ex3938, ex3930, h16, e3, swap_xor]
    ac_rfl)
  have d' : lo x3940 = lo x3934 ^^^ hi x3934 := by
    rw [d.1, lo_append, hi_append, BitVec.xor_comm]
  have p : AesGcmGh.K x393c x3944 x3948 = clmul x3934 (T H 1) := by
    rw [ex393c, ex3944, ex3948, h20, h21]
    exact K_prod H x3934 1 _ _ (mid1_lo H) d'
  have eR : x3978 = AesGcmGh.red x393c x3944 x3948 := by
    simp only [ex3978, ex3970, ex3968, ex3964, ex3958, ex3954, ex394c, ex3950, ex395c, ex3974, ex396c, ex3960, h19, ins01, ins10]
    unfold AesGcmGh.red
    rw [show lo eC2 = AesGcmGh.c64 by decide]
  refine h _ _ _ ⟨?_, (fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl), (fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)⟩
  show x3978 = _
  rw [eR]
  refine G1' H _ _ _ _ _ ?_
  rw [p, e3, BitVec.xor_comm C]

theorem seg_f (pl : Placement) (ex : String → Option (State → State))
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (hCL : (P pl ex).CodeLoaded m)

    {Q : State → Prop}
    (h : ∀ (r' : BitVec 5 → BitVec 64) (v' : BitVec 5 → BitVec 128) (ps' : PState),
      v' 0#5 = blk (v 0#5) ∧ (∀ j ∈ ([0x00#5, 0x13#5, 0x14#5, 0x15#5, 0x16#5, 0x17#5, 0x18#5, 0x19#5, 0x1a#5, 0x1b#5, 0x1c#5, 0x1d#5, 0x1e#5] : List (BitVec 5)), r' j = r j) ∧ (∀ j ∈ ([0x08#5, 0x09#5, 0x0a#5, 0x0b#5, 0x0c#5, 0x0d#5, 0x0e#5, 0x0f#5] : List (BitVec 5)), v' j = v j) →
      Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 0x3984) r' sp ps' m v') Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 0x397c) r sp ps m v) Q := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.PMULL] cpu := HasBits.h
  -- 397c: Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x00#5 0x00#5
  refine stv' hrun (f_397c hP hCL) (ex_rev64 0x00#5 0x00#5) (x := AesGcmAllFw.rev64 (v 0x00#5)) rfl (fun x397c ex397c => ?_)
  -- 3980: Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x00#5
  refine stv' hrun (f_3980 hP hCL) (ex_ext8 0x00#5 0x00#5 0x00#5) (x := lo x397c ++ hi x397c) rfl (fun x3980 ex3980 => ?_)
  refine h _ _ _ ⟨?_, (fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl), (fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)⟩
  show x3980 = blk (v 0#5)
  rw [ex3980, ex397c]; rfl

theorem seg_r (pl : Placement) (ex : String → Option (State → State))
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (hCL : (P pl ex).CodeLoaded m)
    (h19 : v 19#5 = eC2)
    {Q : State → Prop}
    (h : ∀ (r' : BitVec 5 → BitVec 64) (v' : BitVec 5 → BitVec 128) (ps' : PState),
      v' 0#5 = blk (AesGcmGh.red (v 0#5) (v 2#5) (v 1#5)) ∧
      (∀ j ∈ ([0x00#5, 0x13#5, 0x14#5, 0x15#5, 0x16#5, 0x17#5, 0x18#5, 0x19#5, 0x1a#5, 0x1b#5, 0x1c#5, 0x1d#5, 0x1e#5] : List (BitVec 5)), r' j = r j) ∧ (∀ j ∈ ([0x08#5, 0x09#5, 0x0a#5, 0x0b#5, 0x0c#5, 0x0d#5, 0x0e#5, 0x0f#5] : List (BitVec 5)), v' j = v j) →
      Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 0x3ccc) r' sp ps' m v') Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 0x3c94) r sp ps m v) Q := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.PMULL] cpu := HasBits.h
  -- 3c94: Instr.simdExt true 0x02#5 0x8#4 0x00#5 0x11#5
  refine stv' hrun (f_3c94 hP hCL) (ex_ext8 0x11#5 0x00#5 0x02#5) (x := lo (v 0x02#5) ++ hi (v 0x00#5)) rfl (fun x3c94 ex3c94 => ?_)
  -- 3c98: Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x00#5 0x12#5
  refine stv' hrun (f_3c98 hP hCL) (ex_veor 0x12#5 0x00#5 0x02#5) (x := (v 0x00#5) ^^^ (v 0x02#5)) rfl (fun x3c98 ex3c98 => ?_)
  -- 3c9c: Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x01#5 0x01#5
  refine stv' hrun (f_3c9c hP hCL) (ex_veor 0x01#5 0x01#5 0x11#5) (x := (v 0x01#5) ^^^ x3c94) rfl (fun x3c9c ex3c9c => ?_)
  -- 3ca0: Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x01#5
  refine stv' hrun (f_3ca0 hP hCL) (ex_veor 0x01#5 0x01#5 0x12#5) (x := x3c9c ^^^ x3c98) rfl (fun x3ca0 ex3ca0 => ?_)
  -- 3ca4: Instr.simdPmull false true 0x13#5 0x00#5 0x12#5
  refine stv' hrun (f_3ca4 hP hCL) (ex_pmull 0x12#5 0x00#5 0x13#5) (x := pm (lo (v 0x00#5)) (lo (v 0x13#5))) rfl (fun x3ca4 ex3ca4 => ?_)
  -- 3ca8: Instr.simdInsDup true true 0x08#5 0x8#4 0x01#5 0x02#5
  refine stv' hrun (f_3ca8 hP hCL) (ex_ins01 0x02#5 0x01#5) (x := ins01 (v 0x02#5) x3ca0) rfl (fun x3ca8 ex3ca8 => ?_)
  -- 3cac: Instr.simdInsDup true true 0x18#5 0x0#4 0x00#5 0x01#5
  refine stv' hrun (f_3cac hP hCL) (ex_ins10 0x01#5 0x00#5) (x := ins10 x3ca0 (v 0x00#5)) rfl (fun x3cac ex3cac => ?_)
  -- 3cb0: Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x00#5
  refine stv' hrun (f_3cb0 hP hCL) (ex_veor 0x00#5 0x01#5 0x12#5) (x := x3cac ^^^ x3ca4) rfl (fun x3cb0 ex3cb0 => ?_)
  -- 3cb4: Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x12#5
  refine stv' hrun (f_3cb4 hP hCL) (ex_ext8 0x12#5 0x00#5 0x00#5) (x := lo x3cb0 ++ hi x3cb0) rfl (fun x3cb4 ex3cb4 => ?_)
  -- 3cb8: Instr.simdPmull false true 0x13#5 0x00#5 0x00#5
  refine stv' hrun (f_3cb8 hP hCL) (ex_pmull 0x00#5 0x00#5 0x13#5) (x := pm (lo x3cb0) (lo (v 0x13#5))) rfl (fun x3cb8 ex3cb8 => ?_)
  -- 3cbc: Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x12#5 0x12#5
  refine stv' hrun (f_3cbc hP hCL) (ex_veor 0x12#5 0x12#5 0x02#5) (x := x3cb4 ^^^ x3ca8) rfl (fun x3cbc ex3cbc => ?_)
  -- 3cc0: Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x00#5 0x00#5
  refine stv' hrun (f_3cc0 hP hCL) (ex_veor 0x00#5 0x00#5 0x12#5) (x := x3cb8 ^^^ x3cbc) rfl (fun x3cc0 ex3cc0 => ?_)
  -- 3cc4: Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x00#5
  refine stv' hrun (f_3cc4 hP hCL) (ex_ext8 0x00#5 0x00#5 0x00#5) (x := lo x3cc0 ++ hi x3cc0) rfl (fun x3cc4 ex3cc4 => ?_)
  -- 3cc8: Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x00#5 0x00#5
  refine stv' hrun (f_3cc8 hP hCL) (ex_rev64 0x00#5 0x00#5) (x := AesGcmAllFw.rev64 x3cc4) rfl (fun x3cc8 ex3cc8 => ?_)
  have eR : x3cc0 = AesGcmGh.red (v 0#5) (v 2#5) (v 1#5) := by
    simp only [ex3cc0, ex3cb8, ex3cb0, ex3cac, ex3ca0, ex3c9c, ex3c94, ex3c98, ex3ca4, ex3cbc, ex3cb4, ex3ca8, h19, ins01, ins10]
    unfold AesGcmGh.red
    rw [show lo eC2 = AesGcmGh.c64 by decide]
  refine h _ _ _ ⟨?_, (fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl), (fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)⟩
  show x3cc8 = _
  rw [ex3cc8, ex3cc4, rev_swap, eR]

theorem seg_a (pl : Placement) (ex : String → Option (State → State))
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (hCL : (P pl ex).CodeLoaded m)
    (H : BitVec 128) (c0 : m.canRead (r 0#5) 16 = true) (c1 : m.canRead (r 1#5) 48 = true)
    (c2 : m.canRead (r 1#5 + 48#64) 48 = true) (c3 : m.canRead (r 2#5) 64 = true)
    (t1 : m.read128 (r 1#5) = T H 1) (t2 : m.read128 (r 1#5 + 16#64) = mid H 1)
    (t3 : m.read128 (r 1#5 + 16#64 + 16#64) = T H 2) (t4 : m.read128 (r 1#5 + 48#64) = T H 3)
    (t5 : m.read128 (r 1#5 + 48#64 + 16#64) = mid H 2)
    (t6 : m.read128 (r 1#5 + 48#64 + 16#64 + 16#64) = T H 4)
    {Q : State → Prop}
    (h : ∀ (r' : BitVec 5 → BitVec 64) (v' : BitVec 5 → BitVec 128) (ps' : PState),
      v' 0#5 = AesGcmAllFw.rev64 (m.read128 (r 0#5)) ∧ v' 4#5 = AesGcmAllFw.rev64 (m.read128 (r 2#5)) ∧
      v' 19#5 = eC2 ∧ v' 20#5 = T H 1 ∧ v' 21#5 = mid H 1 ∧ v' 22#5 = T H 2 ∧ v' 26#5 = T H 3 ∧
      v' 27#5 = mid H 2 ∧ v' 28#5 = T H 4 ∧
      AesGcmGh.K (v' 29#5) (v' 31#5) (v' 30#5) =
        clmul (blk (m.read128 (r 2#5 + 16#64))) (T H 3) ^^^
        clmul (blk (m.read128 (r 2#5 + 16#64 + 16#64))) (T H 2) ^^^
        clmul (blk (m.read128 (r 2#5 + 16#64 + 16#64 + 16#64))) (T H 1) ∧
      r' 2#5 = r 2#5 + 64#64 ∧ r' 3#5 = r 3#5 - 128#64 ∧ ps'.c = decide (128 ≤ (r 3#5).toNat) ∧
      r' 0#5 = r 0#5 ∧ (∀ j ∈ ([0x00#5, 0x13#5, 0x14#5, 0x15#5, 0x16#5, 0x17#5, 0x18#5, 0x19#5, 0x1a#5, 0x1b#5, 0x1c#5, 0x1d#5, 0x1e#5] : List (BitVec 5)), r' j = r j) ∧ (∀ j ∈ ([0x08#5, 0x09#5, 0x0a#5, 0x0b#5, 0x0c#5, 0x0d#5, 0x0e#5, 0x0f#5] : List (BitVec 5)), v' j = v j) →
      Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 0x3a14) r' sp ps' m v') Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 0x3990) r sp ps m v) Q := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.PMULL] cpu := HasBits.h
  -- 3990: Instr.simdLdSt1Multi true true 0x3#2 1 (Reg.gpr 0x00#5) false 0x00#5 0x00#5
  refine st hrun (f_3990 hP hCL) (ex_ld1_1 _ 0x00#5 _ 0x0#5 (by decide) (show m.canRead _ 16 = true from c0)) ?_
  refine genv (fun x3990_0 ex3990_0 => ?_)
  replace ex3990_0 : x3990_0 = m.read128 (r 0#5) := ex3990_0
  -- 3994: Instr.simdLdSt1Multi true true 0x3#2 3 (Reg.gpr 0x01#5) true 0x1f#5 0x14#5
  refine st hrun (f_3994 hP hCL) (ex_ld1_3_post _ 0x01#5 0x14#5 (by decide) (show m.canRead _ 48 = true from c1)) ?_
  refine genv3 (fun x3994_0 x3994_1 x3994_2 ex3994_0 ex3994_1 ex3994_2 => ?_)
  replace ex3994_0 : x3994_0 = m.read128 (r 1#5) := ex3994_0
  replace ex3994_1 : x3994_1 = m.read128 (r 1#5 + 16#64) := ex3994_1
  replace ex3994_2 : x3994_2 = m.read128 (r 1#5 + 16#64 + 16#64) := ex3994_2
  -- 3998: Instr.simdImmShift true false 0x0#4 0x7#3 0x1c#5 0x01#5 0x13#5
  refine stv' hrun (f_3998 hP hCL) (ex_movi) (x := eE1) rfl (fun x3998 ex3998 => ?_)
  -- 399c: Instr.simdLdSt1Multi true true 0x3#2 3 (Reg.gpr 0x01#5) false 0x00#5 0x1a#5
  refine st hrun (f_399c hP hCL) (ex_ld1_3 _ 0x01#5 _ 0x1a#5 (by decide) (show m.canRead _ 48 = true from c2)) ?_
  refine genv3 (fun x399c_0 x399c_1 x399c_2 ex399c_0 ex399c_1 ex399c_2 => ?_)
  replace ex399c_0 : x399c_0 = m.read128 (r 1#5 + 48#64) := ex399c_0
  replace ex399c_1 : x399c_1 = m.read128 (r 1#5 + 48#64 + 16#64) := ex399c_1
  replace ex399c_2 : x399c_2 = m.read128 (r 1#5 + 48#64 + 16#64 + 16#64) := ex399c_2
  -- 39a0: Instr.simdImmShift true false 0xf#4 0x1#3 0x0a#5 0x13#5 0x13#5
  refine stv' hrun (f_39a0 hP hCL) (ex_shl57 ex3998) (x := eC2) rfl (fun x39a0 ex39a0 => ?_)
  -- 39a4: Instr.simdLdSt1Multi true true 0x3#2 4 (Reg.gpr 0x02#5) true 0x1f#5 0x04#5
  refine st hrun (f_39a4 hP hCL) (ex_ld1_4_post _ 0x02#5 0x4#5 (by decide) (show m.canRead _ 64 = true from c3)) ?_
  refine genv4 (fun x39a4_0 x39a4_1 x39a4_2 x39a4_3 ex39a4_0 ex39a4_1 ex39a4_2 ex39a4_3 => ?_)
  replace ex39a4_0 : x39a4_0 = m.read128 (r 2#5) := ex39a4_0
  replace ex39a4_1 : x39a4_1 = m.read128 (r 2#5 + 16#64) := ex39a4_1
  replace ex39a4_2 : x39a4_2 = m.read128 (r 2#5 + 16#64 + 16#64) := ex39a4_2
  replace ex39a4_3 : x39a4_3 = m.read128 (r 2#5 + 16#64 + 16#64 + 16#64) := ex39a4_3
  -- 39a8: Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x00#5 0x00#5
  refine stv' hrun (f_39a8 hP hCL) (ex_rev64 0x00#5 0x00#5) (x := AesGcmAllFw.rev64 x3990_0) rfl (fun x39a8 ex39a8 => ?_)
  -- 39ac: Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x05#5 0x05#5
  refine stv' hrun (f_39ac hP hCL) (ex_rev64 0x05#5 0x05#5) (x := AesGcmAllFw.rev64 x39a4_1) rfl (fun x39ac ex39ac => ?_)
  -- 39b0: Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x06#5 0x06#5
  refine stv' hrun (f_39b0 hP hCL) (ex_rev64 0x06#5 0x06#5) (x := AesGcmAllFw.rev64 x39a4_2) rfl (fun x39b0 ex39b0 => ?_)
  -- 39b4: Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x07#5 0x07#5
  refine stv' hrun (f_39b4 hP hCL) (ex_rev64 0x07#5 0x07#5) (x := AesGcmAllFw.rev64 x39a4_3) rfl (fun x39b4 ex39b4 => ?_)
  -- 39b8: Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x04#5 0x04#5
  refine stv' hrun (f_39b8 hP hCL) (ex_rev64 0x04#5 0x04#5) (x := AesGcmAllFw.rev64 x39a4_0) rfl (fun x39b8 ex39b8 => ?_)
  -- 39bc: Instr.simdExt true 0x07#5 0x8#4 0x07#5 0x19#5
  refine stv' hrun (f_39bc hP hCL) (ex_ext8 0x19#5 0x07#5 0x07#5) (x := lo x39b4 ++ hi x39b4) rfl (fun x39bc ex39bc => ?_)
  -- 39c0: Instr.simdExt true 0x06#5 0x8#4 0x06#5 0x18#5
  refine stv' hrun (f_39c0 hP hCL) (ex_ext8 0x18#5 0x06#5 0x06#5) (x := lo x39b0 ++ hi x39b0) rfl (fun x39c0 ex39c0 => ?_)
  -- 39c4: Instr.simdExt true 0x05#5 0x8#4 0x05#5 0x17#5
  refine stv' hrun (f_39c4 hP hCL) (ex_ext8 0x17#5 0x05#5 0x05#5) (x := lo x39ac ++ hi x39ac) rfl (fun x39c4 ex39c4 => ?_)
  -- 39c8: Instr.simdPmull false true 0x19#5 0x14#5 0x1d#5
  refine stv' hrun (f_39c8 hP hCL) (ex_pmull 0x1d#5 0x14#5 0x19#5) (x := pm (lo x3994_0) (lo x39bc)) rfl (fun x39c8 ex39c8 => ?_)
  -- 39cc: Instr.simdThreeSame true true 0x0#2 0x19#5 0x03#5 0x07#5 0x07#5
  refine stv' hrun (f_39cc hP hCL) (ex_veor 0x07#5 0x07#5 0x19#5) (x := x39b4 ^^^ x39bc) rfl (fun x39cc ex39cc => ?_)
  -- 39d0: Instr.simdPmull true true 0x19#5 0x14#5 0x1f#5
  refine stv' hrun (f_39d0 hP hCL) (ex_pmull2 0x1f#5 0x14#5 0x19#5) (x := pm (hi x3994_0) (hi x39bc)) rfl (fun x39d0 ex39d0 => ?_)
  -- 39d4: Instr.simdPmull false true 0x07#5 0x15#5 0x1e#5
  refine stv' hrun (f_39d4 hP hCL) (ex_pmull 0x1e#5 0x15#5 0x07#5) (x := pm (lo x3994_1) (lo x39cc)) rfl (fun x39d4 ex39d4 => ?_)
  -- 39d8: Instr.simdPmull false true 0x18#5 0x16#5 0x10#5
  refine stv' hrun (f_39d8 hP hCL) (ex_pmull 0x10#5 0x16#5 0x18#5) (x := pm (lo x3994_2) (lo x39c0)) rfl (fun x39d8 ex39d8 => ?_)
  -- 39dc: Instr.simdThreeSame true true 0x0#2 0x18#5 0x03#5 0x06#5 0x06#5
  refine stv' hrun (f_39dc hP hCL) (ex_veor 0x06#5 0x06#5 0x18#5) (x := x39b0 ^^^ x39c0) rfl (fun x39dc ex39dc => ?_)
  -- 39e0: Instr.simdPmull true true 0x18#5 0x16#5 0x18#5
  refine stv' hrun (f_39e0 hP hCL) (ex_pmull2 0x18#5 0x16#5 0x18#5) (x := pm (hi x3994_2) (hi x39c0)) rfl (fun x39e0 ex39e0 => ?_)
  -- 39e4: Instr.simdPmull true true 0x06#5 0x15#5 0x06#5
  refine stv' hrun (f_39e4 hP hCL) (ex_pmull2 0x06#5 0x15#5 0x06#5) (x := pm (hi x3994_1) (hi x39dc)) rfl (fun x39e4 ex39e4 => ?_)
  -- 39e8: Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x1d#5 0x1d#5
  refine stv' hrun (f_39e8 hP hCL) (ex_veor 0x1d#5 0x1d#5 0x10#5) (x := x39c8 ^^^ x39d8) rfl (fun x39e8 ex39e8 => ?_)
  -- 39ec: Instr.simdThreeSame true true 0x0#2 0x18#5 0x03#5 0x1f#5 0x1f#5
  refine stv' hrun (f_39ec hP hCL) (ex_veor 0x1f#5 0x1f#5 0x18#5) (x := x39d0 ^^^ x39e0) rfl (fun x39ec ex39ec => ?_)
  -- 39f0: Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x1e#5 0x1e#5
  refine stv' hrun (f_39f0 hP hCL) (ex_veor 0x1e#5 0x1e#5 0x06#5) (x := x39d4 ^^^ x39e4) rfl (fun x39f0 ex39f0 => ?_)
  -- 39f4: Instr.simdPmull false true 0x17#5 0x1a#5 0x07#5
  refine stv' hrun (f_39f4 hP hCL) (ex_pmull 0x07#5 0x1a#5 0x17#5) (x := pm (lo x399c_0) (lo x39c4)) rfl (fun x39f4 ex39f4 => ?_)
  -- 39f8: Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x05#5 0x05#5
  refine stv' hrun (f_39f8 hP hCL) (ex_veor 0x05#5 0x05#5 0x17#5) (x := x39ac ^^^ x39c4) rfl (fun x39f8 ex39f8 => ?_)
  -- 39fc: Instr.simdPmull true true 0x17#5 0x1a#5 0x17#5
  refine stv' hrun (f_39fc hP hCL) (ex_pmull2 0x17#5 0x1a#5 0x17#5) (x := pm (hi x399c_0) (hi x39c4)) rfl (fun x39fc ex39fc => ?_)
  -- 3a00: Instr.simdPmull false true 0x05#5 0x1b#5 0x05#5
  refine stv' hrun (f_3a00 hP hCL) (ex_pmull 0x05#5 0x1b#5 0x05#5) (x := pm (lo x399c_1) (lo x39f8)) rfl (fun x3a00 ex3a00 => ?_)
  -- 3a04: Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x1d#5 0x1d#5
  refine stv' hrun (f_3a04 hP hCL) (ex_veor 0x1d#5 0x1d#5 0x07#5) (x := x39e8 ^^^ x39f4) rfl (fun x3a04 ex3a04 => ?_)
  -- 3a08: Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x1f#5 0x1f#5
  refine stv' hrun (f_3a08 hP hCL) (ex_veor 0x1f#5 0x1f#5 0x17#5) (x := x39ec ^^^ x39fc) rfl (fun x3a08 ex3a08 => ?_)
  -- 3a0c: Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x1e#5 0x1e#5
  refine stv' hrun (f_3a0c hP hCL) (ex_veor 0x1e#5 0x1e#5 0x05#5) (x := x39f0 ^^^ x3a00) rfl (fun x3a0c ex3a0c => ?_)
  -- 3a10: Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.gpr 0x03#5) (Reg.gpr 0x03#5) 0x080#12 false
  refine st hrun (f_3a10 hP hCL) (ex_subs_imm 0x03#5 0x03#5 (by decide) (by decide) 0x080#12) ?_
  have eC1 : x39c4 = blk (m.read128 (r 2#5 + 16#64)) := by
    simp only [ex39c4, ex39ac, ex39a4_1, blk]
  have eC2 : x39c0 = blk (m.read128 (r 2#5 + 16#64 + 16#64)) := by
    simp only [ex39c0, ex39b0, ex39a4_2, blk]
  have eC3 : x39bc = blk (m.read128 (r 2#5 + 16#64 + 16#64 + 16#64)) := by
    simp only [ex39bc, ex39b4, ex39a4_3, blk]
  have d1 := dup_lo_hi x39ac x39c4 x39f8 (by rw [ex39c4]) (by rw [ex39f8])
  have d2 := dup_lo_hi x39b0 x39c0 x39dc (by rw [ex39c0]) (by rw [ex39dc])
  have d3 := dup_lo_hi x39b4 x39bc x39cc (by rw [ex39bc]) (by rw [ex39cc])
  have p3 : AesGcmGh.K x39c8 x39d0 x39d4 = clmul x39bc (T H 1) := by
    simp only [ex39c8, ex39d0, ex39d4, ex3994_0, ex3994_1, t1, t2]
    exact K_prod H x39bc 1 _ _ (mid1_lo H) d3.1
  have p2 : AesGcmGh.K x39d8 x39e0 x39e4 = clmul x39c0 (T H 2) := by
    simp only [ex39d8, ex39e0, ex39e4, ex3994_1, ex3994_2, t2, t3]
    exact K_prod H x39c0 2 _ _ (mid1_hi H) d2.2
  have p1 : AesGcmGh.K x39f4 x39fc x3a00 = clmul x39c4 (T H 3) := by
    simp only [ex39f4, ex39fc, ex3a00, ex399c_0, ex399c_1, t4, t5]
    exact K_prod H x39c4 3 _ _ (mid2_lo H) d1.1
  refine h _ _ _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl), (fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)⟩
  · show x39a8 = _
    simp only [ex39a8, ex3990_0]
  · show x39b8 = _
    simp only [ex39b8, ex39a4_0]
  · show x39a0 = _
    simp only [ex39a0]
  · show x3994_0 = _
    simp only [ex3994_0, t1]
  · show x3994_1 = _
    simp only [ex3994_1, t2]
  · show x3994_2 = _
    simp only [ex3994_2, t3]
  · show x399c_0 = _
    simp only [ex399c_0, t4]
  · show x399c_1 = _
    simp only [ex399c_1, t5]
  · show x399c_2 = _
    simp only [ex399c_2, t6]
  · show AesGcmGh.K x3a04 x3a08 x3a0c = _
    rw [ex3a04, ex39e8, ex3a08, ex39ec, ex3a0c, ex39f0, K3 p3 p2 p1, eC1, eC2, eC3]
    ac_rfl
  · rfl
  · rfl
  · show _ = decide (128 ≤ (r 3#5).toNat)
    exact c_eq _ _
  · rfl

theorem seg_b (pl : Placement) (ex : String → Option (State → State))
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (hCL : (P pl ex).CodeLoaded m)
    (H : BitVec 128) (h19 : v 19#5 = eC2) (h20 : v 20#5 = T H 1) (h21 : v 21#5 = mid H 1) (h22 : v 22#5 = T H 2)
    (h26 : v 26#5 = T H 3) (h27 : v 27#5 = mid H 2) (h28 : v 28#5 = T H 4)
    (Y C0 C1 C2 C3 : BitVec 128) (h0 : v 0#5 = lo Y ++ hi Y) (h4 : v 4#5 = lo C0 ++ hi C0)
    (hacc : AesGcmGh.K (v 29#5) (v 31#5) (v 30#5) =
      clmul C1 (T H 3) ^^^ clmul C2 (T H 2) ^^^ clmul C3 (T H 1))
    (c3 : m.canRead (r 2#5) 64 = true)
    {Q : State → Prop}
    (h : ∀ (r' : BitVec 5 → BitVec 64) (v' : BitVec 5 → BitVec 128) (ps' : PState),
      v' 0#5 = lo (AesGcmGh.G H Y [C0, C1, C2, C3]) ++ hi (AesGcmGh.G H Y [C0, C1, C2, C3]) ∧
      v' 4#5 = AesGcmAllFw.rev64 (m.read128 (r 2#5)) ∧
      AesGcmGh.K (v' 29#5) (v' 31#5) (v' 30#5) =
        clmul (blk (m.read128 (r 2#5 + 16#64))) (T H 3) ^^^
        clmul (blk (m.read128 (r 2#5 + 16#64 + 16#64))) (T H 2) ^^^
        clmul (blk (m.read128 (r 2#5 + 16#64 + 16#64 + 16#64))) (T H 1) ∧
      r' 2#5 = r 2#5 + 64#64 ∧ r' 3#5 = r 3#5 - 64#64 ∧ ps'.c = decide (64 ≤ (r 3#5).toNat) ∧
      r' 0#5 = r 0#5 ∧ (∀ j ∈ ([0x00#5, 0x13#5, 0x14#5, 0x15#5, 0x16#5, 0x17#5, 0x18#5, 0x19#5, 0x1a#5, 0x1b#5, 0x1c#5, 0x1d#5, 0x1e#5] : List (BitVec 5)), r' j = r j) ∧ (∀ j ∈ ([0x08#5, 0x09#5, 0x0a#5, 0x0b#5, 0x0c#5, 0x0d#5, 0x0e#5, 0x0f#5, 0x13#5, 0x14#5, 0x15#5, 0x16#5, 0x1a#5, 0x1b#5, 0x1c#5] : List (BitVec 5)), v' j = v j) →
      Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 0x3ae4) r' sp ps' m v') Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 0x3a20) r sp ps m v) Q := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.PMULL] cpu := HasBits.h
  -- 3a20: Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x04#5 0x10#5
  refine stv' hrun (f_3a20 hP hCL) (ex_veor 0x10#5 0x04#5 0x00#5) (x := (v 0x04#5) ^^^ (v 0x00#5)) rfl (fun x3a20 ex3a20 => ?_)
  -- 3a24: Instr.simdLdSt1Multi true true 0x3#2 4 (Reg.gpr 0x02#5) true 0x1f#5 0x04#5
  refine st hrun (f_3a24 hP hCL) (ex_ld1_4_post _ 0x02#5 0x4#5 (by decide) (show m.canRead _ 64 = true from c3)) ?_
  refine genv4 (fun x3a24_0 x3a24_1 x3a24_2 x3a24_3 ex3a24_0 ex3a24_1 ex3a24_2 ex3a24_3 => ?_)
  replace ex3a24_0 : x3a24_0 = m.read128 (r 2#5) := ex3a24_0
  replace ex3a24_1 : x3a24_1 = m.read128 (r 2#5 + 16#64) := ex3a24_1
  replace ex3a24_2 : x3a24_2 = m.read128 (r 2#5 + 16#64 + 16#64) := ex3a24_2
  replace ex3a24_3 : x3a24_3 = m.read128 (r 2#5 + 16#64 + 16#64 + 16#64) := ex3a24_3
  -- 3a28: Instr.simdExt true 0x10#5 0x8#4 0x10#5 0x03#5
  refine stv' hrun (f_3a28 hP hCL) (ex_ext8 0x03#5 0x10#5 0x10#5) (x := lo x3a20 ++ hi x3a20) rfl (fun x3a28 ex3a28 => ?_)
  -- 3a2c: Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x05#5 0x05#5
  refine stv' hrun (f_3a2c hP hCL) (ex_rev64 0x05#5 0x05#5) (x := AesGcmAllFw.rev64 x3a24_1) rfl (fun x3a2c ex3a2c => ?_)
  -- 3a30: Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x06#5 0x06#5
  refine stv' hrun (f_3a30 hP hCL) (ex_rev64 0x06#5 0x06#5) (x := AesGcmAllFw.rev64 x3a24_2) rfl (fun x3a30 ex3a30 => ?_)
  -- 3a34: Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x07#5 0x07#5
  refine stv' hrun (f_3a34 hP hCL) (ex_rev64 0x07#5 0x07#5) (x := AesGcmAllFw.rev64 x3a24_3) rfl (fun x3a34 ex3a34 => ?_)
  -- 3a38: Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x04#5 0x04#5
  refine stv' hrun (f_3a38 hP hCL) (ex_rev64 0x04#5 0x04#5) (x := AesGcmAllFw.rev64 x3a24_0) rfl (fun x3a38 ex3a38 => ?_)
  -- 3a3c: Instr.simdPmull false true 0x03#5 0x1c#5 0x00#5
  refine stv' hrun (f_3a3c hP hCL) (ex_pmull 0x00#5 0x1c#5 0x03#5) (x := pm (lo (v 0x1c#5)) (lo x3a28)) rfl (fun x3a3c ex3a3c => ?_)
  -- 3a40: Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x10#5 0x10#5
  refine stv' hrun (f_3a40 hP hCL) (ex_veor 0x10#5 0x10#5 0x03#5) (x := x3a20 ^^^ x3a28) rfl (fun x3a40 ex3a40 => ?_)
  -- 3a44: Instr.simdPmull true true 0x03#5 0x1c#5 0x02#5
  refine stv' hrun (f_3a44 hP hCL) (ex_pmull2 0x02#5 0x1c#5 0x03#5) (x := pm (hi (v 0x1c#5)) (hi x3a28)) rfl (fun x3a44 ex3a44 => ?_)
  -- 3a48: Instr.simdExt true 0x07#5 0x8#4 0x07#5 0x19#5
  refine stv' hrun (f_3a48 hP hCL) (ex_ext8 0x19#5 0x07#5 0x07#5) (x := lo x3a34 ++ hi x3a34) rfl (fun x3a48 ex3a48 => ?_)
  -- 3a4c: Instr.simdPmull true true 0x10#5 0x1b#5 0x01#5
  refine stv' hrun (f_3a4c hP hCL) (ex_pmull2 0x01#5 0x1b#5 0x10#5) (x := pm (hi (v 0x1b#5)) (hi x3a40)) rfl (fun x3a4c ex3a4c => ?_)
  -- 3a50: Instr.simdThreeSame true true 0x0#2 0x1d#5 0x03#5 0x00#5 0x00#5
  refine stv' hrun (f_3a50 hP hCL) (ex_veor 0x00#5 0x00#5 0x1d#5) (x := x3a3c ^^^ (v 0x1d#5)) rfl (fun x3a50 ex3a50 => ?_)
  -- 3a54: Instr.simdThreeSame true true 0x0#2 0x1f#5 0x03#5 0x02#5 0x02#5
  refine stv' hrun (f_3a54 hP hCL) (ex_veor 0x02#5 0x02#5 0x1f#5) (x := x3a44 ^^^ (v 0x1f#5)) rfl (fun x3a54 ex3a54 => ?_)
  -- 3a58: Instr.simdExt true 0x06#5 0x8#4 0x06#5 0x18#5
  refine stv' hrun (f_3a58 hP hCL) (ex_ext8 0x18#5 0x06#5 0x06#5) (x := lo x3a30 ++ hi x3a30) rfl (fun x3a58 ex3a58 => ?_)
  -- 3a5c: Instr.simdThreeSame true true 0x0#2 0x1e#5 0x03#5 0x01#5 0x01#5
  refine stv' hrun (f_3a5c hP hCL) (ex_veor 0x01#5 0x01#5 0x1e#5) (x := x3a4c ^^^ (v 0x1e#5)) rfl (fun x3a5c ex3a5c => ?_)
  -- 3a60: Instr.simdExt true 0x05#5 0x8#4 0x05#5 0x17#5
  refine stv' hrun (f_3a60 hP hCL) (ex_ext8 0x17#5 0x05#5 0x05#5) (x := lo x3a2c ++ hi x3a2c) rfl (fun x3a60 ex3a60 => ?_)
  -- 3a64: Instr.simdExt true 0x02#5 0x8#4 0x00#5 0x11#5
  refine stv' hrun (f_3a64 hP hCL) (ex_ext8 0x11#5 0x00#5 0x02#5) (x := lo x3a54 ++ hi x3a50) rfl (fun x3a64 ex3a64 => ?_)
  -- 3a68: Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x00#5 0x12#5
  refine stv' hrun (f_3a68 hP hCL) (ex_veor 0x12#5 0x00#5 0x02#5) (x := x3a50 ^^^ x3a54) rfl (fun x3a68 ex3a68 => ?_)
  -- 3a6c: Instr.simdPmull false true 0x19#5 0x14#5 0x1d#5
  refine stv' hrun (f_3a6c hP hCL) (ex_pmull 0x1d#5 0x14#5 0x19#5) (x := pm (lo (v 0x14#5)) (lo x3a48)) rfl (fun x3a6c ex3a6c => ?_)
  -- 3a70: Instr.simdThreeSame true true 0x0#2 0x19#5 0x03#5 0x07#5 0x07#5
  refine stv' hrun (f_3a70 hP hCL) (ex_veor 0x07#5 0x07#5 0x19#5) (x := x3a34 ^^^ x3a48) rfl (fun x3a70 ex3a70 => ?_)
  -- 3a74: Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x01#5 0x01#5
  refine stv' hrun (f_3a74 hP hCL) (ex_veor 0x01#5 0x01#5 0x11#5) (x := x3a5c ^^^ x3a64) rfl (fun x3a74 ex3a74 => ?_)
  -- 3a78: Instr.simdPmull true true 0x19#5 0x14#5 0x1f#5
  refine stv' hrun (f_3a78 hP hCL) (ex_pmull2 0x1f#5 0x14#5 0x19#5) (x := pm (hi (v 0x14#5)) (hi x3a48)) rfl (fun x3a78 ex3a78 => ?_)
  -- 3a7c: Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x01#5
  refine stv' hrun (f_3a7c hP hCL) (ex_veor 0x01#5 0x01#5 0x12#5) (x := x3a74 ^^^ x3a68) rfl (fun x3a7c ex3a7c => ?_)
  -- 3a80: Instr.simdPmull false true 0x07#5 0x15#5 0x1e#5
  refine stv' hrun (f_3a80 hP hCL) (ex_pmull 0x1e#5 0x15#5 0x07#5) (x := pm (lo (v 0x15#5)) (lo x3a70)) rfl (fun x3a80 ex3a80 => ?_)
  -- 3a84: Instr.simdPmull false true 0x13#5 0x00#5 0x12#5
  refine stv' hrun (f_3a84 hP hCL) (ex_pmull 0x12#5 0x00#5 0x13#5) (x := pm (lo x3a50) (lo (v 0x13#5))) rfl (fun x3a84 ex3a84 => ?_)
  -- 3a88: Instr.simdInsDup true true 0x08#5 0x8#4 0x01#5 0x02#5
  refine stv' hrun (f_3a88 hP hCL) (ex_ins01 0x02#5 0x01#5) (x := ins01 x3a54 x3a7c) rfl (fun x3a88 ex3a88 => ?_)
  -- 3a8c: Instr.simdInsDup true true 0x18#5 0x0#4 0x00#5 0x01#5
  refine stv' hrun (f_3a8c hP hCL) (ex_ins10 0x01#5 0x00#5) (x := ins10 x3a7c x3a50) rfl (fun x3a8c ex3a8c => ?_)
  -- 3a90: Instr.simdPmull false true 0x18#5 0x16#5 0x10#5
  refine stv' hrun (f_3a90 hP hCL) (ex_pmull 0x10#5 0x16#5 0x18#5) (x := pm (lo (v 0x16#5)) (lo x3a58)) rfl (fun x3a90 ex3a90 => ?_)
  -- 3a94: Instr.simdThreeSame true true 0x0#2 0x18#5 0x03#5 0x06#5 0x06#5
  refine stv' hrun (f_3a94 hP hCL) (ex_veor 0x06#5 0x06#5 0x18#5) (x := x3a30 ^^^ x3a58) rfl (fun x3a94 ex3a94 => ?_)
  -- 3a98: Instr.simdPmull true true 0x18#5 0x16#5 0x18#5
  refine stv' hrun (f_3a98 hP hCL) (ex_pmull2 0x18#5 0x16#5 0x18#5) (x := pm (hi (v 0x16#5)) (hi x3a58)) rfl (fun x3a98 ex3a98 => ?_)
  -- 3a9c: Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x00#5
  refine stv' hrun (f_3a9c hP hCL) (ex_veor 0x00#5 0x01#5 0x12#5) (x := x3a8c ^^^ x3a84) rfl (fun x3a9c ex3a9c => ?_)
  -- 3aa0: Instr.simdPmull true true 0x06#5 0x15#5 0x06#5
  refine stv' hrun (f_3aa0 hP hCL) (ex_pmull2 0x06#5 0x15#5 0x06#5) (x := pm (hi (v 0x15#5)) (hi x3a94)) rfl (fun x3aa0 ex3aa0 => ?_)
  -- 3aa4: Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x1d#5 0x1d#5
  refine stv' hrun (f_3aa4 hP hCL) (ex_veor 0x1d#5 0x1d#5 0x10#5) (x := x3a6c ^^^ x3a90) rfl (fun x3aa4 ex3aa4 => ?_)
  -- 3aa8: Instr.simdThreeSame true true 0x0#2 0x18#5 0x03#5 0x1f#5 0x1f#5
  refine stv' hrun (f_3aa8 hP hCL) (ex_veor 0x1f#5 0x1f#5 0x18#5) (x := x3a78 ^^^ x3a98) rfl (fun x3aa8 ex3aa8 => ?_)
  -- 3aac: Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x1e#5 0x1e#5
  refine stv' hrun (f_3aac hP hCL) (ex_veor 0x1e#5 0x1e#5 0x06#5) (x := x3a80 ^^^ x3aa0) rfl (fun x3aac ex3aac => ?_)
  -- 3ab0: Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x12#5
  refine stv' hrun (f_3ab0 hP hCL) (ex_ext8 0x12#5 0x00#5 0x00#5) (x := lo x3a9c ++ hi x3a9c) rfl (fun x3ab0 ex3ab0 => ?_)
  -- 3ab4: Instr.simdPmull false true 0x13#5 0x00#5 0x00#5
  refine stv' hrun (f_3ab4 hP hCL) (ex_pmull 0x00#5 0x00#5 0x13#5) (x := pm (lo x3a9c) (lo (v 0x13#5))) rfl (fun x3ab4 ex3ab4 => ?_)
  -- 3ab8: Instr.simdPmull false true 0x17#5 0x1a#5 0x07#5
  refine stv' hrun (f_3ab8 hP hCL) (ex_pmull 0x07#5 0x1a#5 0x17#5) (x := pm (lo (v 0x1a#5)) (lo x3a60)) rfl (fun x3ab8 ex3ab8 => ?_)
  -- 3abc: Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x05#5 0x05#5
  refine stv' hrun (f_3abc hP hCL) (ex_veor 0x05#5 0x05#5 0x17#5) (x := x3a2c ^^^ x3a60) rfl (fun x3abc ex3abc => ?_)
  -- 3ac0: Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x12#5 0x12#5
  refine stv' hrun (f_3ac0 hP hCL) (ex_veor 0x12#5 0x12#5 0x02#5) (x := x3ab0 ^^^ x3a88) rfl (fun x3ac0 ex3ac0 => ?_)
  -- 3ac4: Instr.simdPmull true true 0x17#5 0x1a#5 0x17#5
  refine stv' hrun (f_3ac4 hP hCL) (ex_pmull2 0x17#5 0x1a#5 0x17#5) (x := pm (hi (v 0x1a#5)) (hi x3a60)) rfl (fun x3ac4 ex3ac4 => ?_)
  -- 3ac8: Instr.simdPmull false true 0x05#5 0x1b#5 0x05#5
  refine stv' hrun (f_3ac8 hP hCL) (ex_pmull 0x05#5 0x1b#5 0x05#5) (x := pm (lo (v 0x1b#5)) (lo x3abc)) rfl (fun x3ac8 ex3ac8 => ?_)
  -- 3acc: Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x00#5 0x00#5
  refine stv' hrun (f_3acc hP hCL) (ex_veor 0x00#5 0x00#5 0x12#5) (x := x3ab4 ^^^ x3ac0) rfl (fun x3acc ex3acc => ?_)
  -- 3ad0: Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x1d#5 0x1d#5
  refine stv' hrun (f_3ad0 hP hCL) (ex_veor 0x1d#5 0x1d#5 0x07#5) (x := x3aa4 ^^^ x3ab8) rfl (fun x3ad0 ex3ad0 => ?_)
  -- 3ad4: Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x1f#5 0x1f#5
  refine stv' hrun (f_3ad4 hP hCL) (ex_veor 0x1f#5 0x1f#5 0x17#5) (x := x3aa8 ^^^ x3ac4) rfl (fun x3ad4 ex3ad4 => ?_)
  -- 3ad8: Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x00#5
  refine stv' hrun (f_3ad8 hP hCL) (ex_ext8 0x00#5 0x00#5 0x00#5) (x := lo x3acc ++ hi x3acc) rfl (fun x3ad8 ex3ad8 => ?_)
  -- 3adc: Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x1e#5 0x1e#5
  refine stv' hrun (f_3adc hP hCL) (ex_veor 0x1e#5 0x1e#5 0x05#5) (x := x3aac ^^^ x3ac8) rfl (fun x3adc ex3adc => ?_)
  -- 3ae0: Instr.addSubImm (RegWidth.W64) (AddSubOp.SUBS) (Reg.gpr 0x03#5) (Reg.gpr 0x03#5) 0x040#12 false
  refine st hrun (f_3ae0 hP hCL) (ex_subs_imm 0x03#5 0x03#5 (by decide) (by decide) 0x040#12) ?_
  have eX : x3a28 = C0 ^^^ Y := by
    rw [ex3a28, ex3a20, h4, h0, x_swap]
  have d0 := dup_lo_hi x3a20 x3a28 x3a40 (by rw [ex3a28]) (by rw [ex3a40])
  have pA : AesGcmGh.K x3a3c x3a44 x3a4c = clmul x3a28 (T H 4) := by
    simp only [ex3a3c, ex3a44, ex3a4c, h28, h27]
    exact K_prod H x3a28 4 _ _ (mid2_hi H) d0.2
  have eR : x3acc = AesGcmGh.red x3a50 x3a54 x3a5c := by
    simp only [ex3acc, ex3ab4, ex3a9c, ex3a8c, ex3a7c, ex3a74, ex3a64, ex3a68, ex3a84, ex3ac0, ex3ab0, ex3a88, h19, ins01, ins10]
    unfold AesGcmGh.red
    rw [show lo eC2 = AesGcmGh.c64 by decide]
  have eY : x3acc = AesGcmGh.G H Y [C0, C1, C2, C3] := by
    rw [eR]
    refine G4' H _ _ _ _ _ _ _ _ ?_
    rw [ex3a50, ex3a54, ex3a5c, K2 pA hacc, eX, BitVec.xor_comm C0]
    ac_rfl
  have eD1 : x3a60 = blk (m.read128 (r 2#5 + 16#64)) := by
    simp only [ex3a60, ex3a2c, ex3a24_1, blk]
  have eD2 : x3a58 = blk (m.read128 (r 2#5 + 16#64 + 16#64)) := by
    simp only [ex3a58, ex3a30, ex3a24_2, blk]
  have eD3 : x3a48 = blk (m.read128 (r 2#5 + 16#64 + 16#64 + 16#64)) := by
    simp only [ex3a48, ex3a34, ex3a24_3, blk]
  have d1 := dup_lo_hi x3a2c x3a60 x3abc (by rw [ex3a60]) (by rw [ex3abc])
  have d2 := dup_lo_hi x3a30 x3a58 x3a94 (by rw [ex3a58]) (by rw [ex3a94])
  have d3 := dup_lo_hi x3a34 x3a48 x3a70 (by rw [ex3a48]) (by rw [ex3a70])
  have q3 : AesGcmGh.K x3a6c x3a78 x3a80 = clmul x3a48 (T H 1) := by
    simp only [ex3a6c, ex3a78, ex3a80, h20, h21]
    exact K_prod H x3a48 1 _ _ (mid1_lo H) d3.1
  have q2 : AesGcmGh.K x3a90 x3a98 x3aa0 = clmul x3a58 (T H 2) := by
    simp only [ex3a90, ex3a98, ex3aa0, h22, h21]
    exact K_prod H x3a58 2 _ _ (mid1_hi H) d2.2
  have q1 : AesGcmGh.K x3ab8 x3ac4 x3ac8 = clmul x3a60 (T H 3) := by
    simp only [ex3ab8, ex3ac4, ex3ac8, h26, h27]
    exact K_prod H x3a60 3 _ _ (mid2_lo H) d1.1
  refine h _ _ _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, (fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl), (fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)⟩
  · show x3ad8 = _
    rw [ex3ad8, eY]
  · show x3a38 = _
    simp only [ex3a38, ex3a24_0]
  · show AesGcmGh.K x3ad0 x3ad4 x3adc = _
    rw [ex3ad0, ex3aa4, ex3ad4, ex3aa8, ex3adc, ex3aac, K3 q3 q2 q1, eD1, eD2, eD3]
    ac_rfl
  · rfl
  · rfl
  · show _ = decide (64 ≤ (r 3#5).toNat)
    exact c_eq _ _
  · rfl

theorem seg_c (pl : Placement) (ex : String → Option (State → State))
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (hCL : (P pl ex).CodeLoaded m)
    (H : BitVec 128) (h19 : v 19#5 = eC2) (h20 : v 20#5 = T H 1) (h21 : v 21#5 = mid H 1) (h22 : v 22#5 = T H 2)
    (h26 : v 26#5 = T H 3) (h27 : v 27#5 = mid H 2) (h28 : v 28#5 = T H 4)
    (Y C0 C1 C2 C3 : BitVec 128) (h0 : v 0#5 = lo Y ++ hi Y) (h4 : v 4#5 = lo C0 ++ hi C0)
    (hacc : AesGcmGh.K (v 29#5) (v 31#5) (v 30#5) =
      clmul C1 (T H 3) ^^^ clmul C2 (T H 2) ^^^ clmul C3 (T H 1))
    {Q : State → Prop}
    (h : ∀ (r' : BitVec 5 → BitVec 64) (v' : BitVec 5 → BitVec 128) (ps' : PState),
      AesGcmGh.red (v' 0#5) (v' 2#5) (v' 1#5) = AesGcmGh.G H Y [C0, C1, C2, C3] ∧
      r' 2#5 = r 2#5 ∧ r' 3#5 = r 3#5 + 64#64 ∧ ps'.z = decide (r 3#5 + 64#64 = 0#64) ∧
      r' 0#5 = r 0#5 ∧ (∀ j ∈ ([0x00#5, 0x13#5, 0x14#5, 0x15#5, 0x16#5, 0x17#5, 0x18#5, 0x19#5, 0x1a#5, 0x1b#5, 0x1c#5, 0x1d#5, 0x1e#5] : List (BitVec 5)), r' j = r j) ∧ (∀ j ∈ ([0x08#5, 0x09#5, 0x0a#5, 0x0b#5, 0x0c#5, 0x0d#5, 0x0e#5, 0x0f#5, 0x13#5, 0x14#5, 0x15#5, 0x16#5, 0x1a#5, 0x1b#5] : List (BitVec 5)), v' j = v j) →
      Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 0x3b10) r' sp ps' m v') Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 0x3ae8) r sp ps m v) Q := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.PMULL] cpu := HasBits.h
  -- 3ae8: Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x04#5 0x10#5
  refine stv' hrun (f_3ae8 hP hCL) (ex_veor 0x10#5 0x04#5 0x00#5) (x := (v 0x04#5) ^^^ (v 0x00#5)) rfl (fun x3ae8 ex3ae8 => ?_)
  -- 3aec: Instr.simdExt true 0x10#5 0x8#4 0x10#5 0x03#5
  refine stv' hrun (f_3aec hP hCL) (ex_ext8 0x03#5 0x10#5 0x10#5) (x := lo x3ae8 ++ hi x3ae8) rfl (fun x3aec ex3aec => ?_)
  -- 3af0: Instr.simdPmull false true 0x03#5 0x1c#5 0x00#5
  refine stv' hrun (f_3af0 hP hCL) (ex_pmull 0x00#5 0x1c#5 0x03#5) (x := pm (lo (v 0x1c#5)) (lo x3aec)) rfl (fun x3af0 ex3af0 => ?_)
  -- 3af4: Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x10#5 0x10#5
  refine stv' hrun (f_3af4 hP hCL) (ex_veor 0x10#5 0x10#5 0x03#5) (x := x3ae8 ^^^ x3aec) rfl (fun x3af4 ex3af4 => ?_)
  -- 3af8: Instr.simdPmull true true 0x03#5 0x1c#5 0x02#5
  refine stv' hrun (f_3af8 hP hCL) (ex_pmull2 0x02#5 0x1c#5 0x03#5) (x := pm (hi (v 0x1c#5)) (hi x3aec)) rfl (fun x3af8 ex3af8 => ?_)
  -- 3afc: Instr.simdPmull true true 0x10#5 0x1b#5 0x01#5
  refine stv' hrun (f_3afc hP hCL) (ex_pmull2 0x01#5 0x1b#5 0x10#5) (x := pm (hi (v 0x1b#5)) (hi x3af4)) rfl (fun x3afc ex3afc => ?_)
  -- 3b00: Instr.simdThreeSame true true 0x0#2 0x1d#5 0x03#5 0x00#5 0x00#5
  refine stv' hrun (f_3b00 hP hCL) (ex_veor 0x00#5 0x00#5 0x1d#5) (x := x3af0 ^^^ (v 0x1d#5)) rfl (fun x3b00 ex3b00 => ?_)
  -- 3b04: Instr.simdThreeSame true true 0x0#2 0x1f#5 0x03#5 0x02#5 0x02#5
  refine stv' hrun (f_3b04 hP hCL) (ex_veor 0x02#5 0x02#5 0x1f#5) (x := x3af8 ^^^ (v 0x1f#5)) rfl (fun x3b04 ex3b04 => ?_)
  -- 3b08: Instr.simdThreeSame true true 0x0#2 0x1e#5 0x03#5 0x01#5 0x01#5
  refine stv' hrun (f_3b08 hP hCL) (ex_veor 0x01#5 0x01#5 0x1e#5) (x := x3afc ^^^ (v 0x1e#5)) rfl (fun x3b08 ex3b08 => ?_)
  -- 3b0c: Instr.addSubImm (RegWidth.W64) (AddSubOp.ADDS) (Reg.gpr 0x03#5) (Reg.gpr 0x03#5) 0x040#12 false
  refine st hrun (f_3b0c hP hCL) (ex_adds_imm 0x03#5 0x03#5 (by decide) (by decide) 0x040#12) ?_
  have eX : x3aec = C0 ^^^ Y := by
    rw [ex3aec, ex3ae8, h4, h0, x_swap]
  have d0 := dup_lo_hi x3ae8 x3aec x3af4 (by rw [ex3aec]) (by rw [ex3af4])
  have pA : AesGcmGh.K x3af0 x3af8 x3afc = clmul x3aec (T H 4) := by
    simp only [ex3af0, ex3af8, ex3afc, h28, h27]
    exact K_prod H x3aec 4 _ _ (mid2_hi H) d0.2
  have eY : AesGcmGh.red x3b00 x3b04 x3b08 = AesGcmGh.G H Y [C0, C1, C2, C3] := by
    refine G4' H _ _ _ _ _ _ _ _ ?_
    rw [ex3b00, ex3b04, ex3b08, K2 pA hacc, eX, BitVec.xor_comm C0]
    ac_rfl
  refine h _ _ _ ⟨?_, ?_, ?_, ?_, ?_, (fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl), (fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)⟩
  · exact eY
  · rfl
  · rfl
  · show _ = decide (r 3#5 + 64#64 = 0#64)
    exact z_adds64 _
  · rfl

theorem seg_d1 (pl : Placement) (ex : String → Option (State → State))
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (hCL : (P pl ex).CodeLoaded m)
    (H : BitVec 128) (h19 : v 19#5 = eC2) (h20 : v 20#5 = T H 1) (h21 : v 21#5 = mid H 1) (h22 : v 22#5 = T H 2)
    (h26 : v 26#5 = T H 3) (h27 : v 27#5 = mid H 2)
    (Y : BitVec 128) (hY : AesGcmGh.red (v 0#5) (v 2#5) (v 1#5) = Y)
    (c3 : m.canRead (r 2#5) 16 = true)
    {Q : State → Prop}
    (h : ∀ (r' : BitVec 5 → BitVec 64) (v' : BitVec 5 → BitVec 128) (ps' : PState),
      AesGcmGh.red (v' 0#5) (v' 2#5) (v' 1#5) = AesGcmGh.G H Y [blk (m.read128 (r 2#5))] ∧
      (∀ j ∈ ([0x00#5, 0x13#5, 0x14#5, 0x15#5, 0x16#5, 0x17#5, 0x18#5, 0x19#5, 0x1a#5, 0x1b#5, 0x1c#5, 0x1d#5, 0x1e#5] : List (BitVec 5)), r' j = r j) ∧ (∀ j ∈ ([0x08#5, 0x09#5, 0x0a#5, 0x0b#5, 0x0c#5, 0x0d#5, 0x0e#5, 0x0f#5, 0x13#5, 0x14#5, 0x15#5, 0x16#5, 0x1a#5, 0x1b#5] : List (BitVec 5)), v' j = v j) →
      Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 0x3c94) r' sp ps' m v') Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 0x3c40) r sp ps m v) Q := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.PMULL] cpu := HasBits.h
  -- 3c40: Instr.simdExt true 0x02#5 0x8#4 0x00#5 0x11#5
  refine stv' hrun (f_3c40 hP hCL) (ex_ext8 0x11#5 0x00#5 0x02#5) (x := lo (v 0x02#5) ++ hi (v 0x00#5)) rfl (fun x3c40 ex3c40 => ?_)
  -- 3c44: Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x00#5 0x12#5
  refine stv' hrun (f_3c44 hP hCL) (ex_veor 0x12#5 0x00#5 0x02#5) (x := (v 0x00#5) ^^^ (v 0x02#5)) rfl (fun x3c44 ex3c44 => ?_)
  -- 3c48: Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x01#5 0x01#5
  refine stv' hrun (f_3c48 hP hCL) (ex_veor 0x01#5 0x01#5 0x11#5) (x := (v 0x01#5) ^^^ x3c40) rfl (fun x3c48 ex3c48 => ?_)
  -- 3c4c: Instr.simdLdSt1Multi true true 0x3#2 1 (Reg.gpr 0x02#5) false 0x00#5 0x04#5
  refine st hrun (f_3c4c hP hCL) (ex_ld1_1 _ 0x02#5 _ 0x4#5 (by decide) (show m.canRead _ 16 = true from c3)) ?_
  refine genv (fun x3c4c_0 ex3c4c_0 => ?_)
  replace ex3c4c_0 : x3c4c_0 = m.read128 (r 2#5) := ex3c4c_0
  -- 3c50: Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x01#5
  refine stv' hrun (f_3c50 hP hCL) (ex_veor 0x01#5 0x01#5 0x12#5) (x := x3c48 ^^^ x3c44) rfl (fun x3c50 ex3c50 => ?_)
  -- 3c54: Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x04#5 0x04#5
  refine stv' hrun (f_3c54 hP hCL) (ex_rev64 0x04#5 0x04#5) (x := AesGcmAllFw.rev64 x3c4c_0) rfl (fun x3c54 ex3c54 => ?_)
  -- 3c58: Instr.simdPmull false true 0x13#5 0x00#5 0x12#5
  refine stv' hrun (f_3c58 hP hCL) (ex_pmull 0x12#5 0x00#5 0x13#5) (x := pm (lo (v 0x00#5)) (lo (v 0x13#5))) rfl (fun x3c58 ex3c58 => ?_)
  -- 3c5c: Instr.simdInsDup true true 0x08#5 0x8#4 0x01#5 0x02#5
  refine stv' hrun (f_3c5c hP hCL) (ex_ins01 0x02#5 0x01#5) (x := ins01 (v 0x02#5) x3c50) rfl (fun x3c5c ex3c5c => ?_)
  -- 3c60: Instr.simdInsDup true true 0x18#5 0x0#4 0x00#5 0x01#5
  refine stv' hrun (f_3c60 hP hCL) (ex_ins10 0x01#5 0x00#5) (x := ins10 x3c50 (v 0x00#5)) rfl (fun x3c60 ex3c60 => ?_)
  -- 3c64: Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x00#5
  refine stv' hrun (f_3c64 hP hCL) (ex_veor 0x00#5 0x01#5 0x12#5) (x := x3c60 ^^^ x3c58) rfl (fun x3c64 ex3c64 => ?_)
  -- 3c68: Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x12#5
  refine stv' hrun (f_3c68 hP hCL) (ex_ext8 0x12#5 0x00#5 0x00#5) (x := lo x3c64 ++ hi x3c64) rfl (fun x3c68 ex3c68 => ?_)
  -- 3c6c: Instr.simdPmull false true 0x13#5 0x00#5 0x00#5
  refine stv' hrun (f_3c6c hP hCL) (ex_pmull 0x00#5 0x00#5 0x13#5) (x := pm (lo x3c64) (lo (v 0x13#5))) rfl (fun x3c6c ex3c6c => ?_)
  -- 3c70: Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x12#5 0x12#5
  refine stv' hrun (f_3c70 hP hCL) (ex_veor 0x12#5 0x12#5 0x02#5) (x := x3c68 ^^^ x3c5c) rfl (fun x3c70 ex3c70 => ?_)
  -- 3c74: Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x00#5 0x00#5
  refine stv' hrun (f_3c74 hP hCL) (ex_veor 0x00#5 0x00#5 0x12#5) (x := x3c6c ^^^ x3c70) rfl (fun x3c74 ex3c74 => ?_)
  -- 3c78: Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x00#5
  refine stv' hrun (f_3c78 hP hCL) (ex_ext8 0x00#5 0x00#5 0x00#5) (x := lo x3c74 ++ hi x3c74) rfl (fun x3c78 ex3c78 => ?_)
  -- 3c7c: Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x04#5 0x10#5
  refine stv' hrun (f_3c7c hP hCL) (ex_veor 0x10#5 0x04#5 0x00#5) (x := x3c54 ^^^ x3c78) rfl (fun x3c7c ex3c7c => ?_)
  -- 3c80: Instr.simdExt true 0x10#5 0x8#4 0x10#5 0x03#5
  refine stv' hrun (f_3c80 hP hCL) (ex_ext8 0x03#5 0x10#5 0x10#5) (x := lo x3c7c ++ hi x3c7c) rfl (fun x3c80 ex3c80 => ?_)
  -- 3c84: Instr.simdPmull false true 0x03#5 0x14#5 0x00#5
  refine stv' hrun (f_3c84 hP hCL) (ex_pmull 0x00#5 0x14#5 0x03#5) (x := pm (lo (v 0x14#5)) (lo x3c80)) rfl (fun x3c84 ex3c84 => ?_)
  -- 3c88: Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x10#5 0x10#5
  refine stv' hrun (f_3c88 hP hCL) (ex_veor 0x10#5 0x10#5 0x03#5) (x := x3c7c ^^^ x3c80) rfl (fun x3c88 ex3c88 => ?_)
  -- 3c8c: Instr.simdPmull true true 0x03#5 0x14#5 0x02#5
  refine stv' hrun (f_3c8c hP hCL) (ex_pmull2 0x02#5 0x14#5 0x03#5) (x := pm (hi (v 0x14#5)) (hi x3c80)) rfl (fun x3c8c ex3c8c => ?_)
  -- 3c90: Instr.simdPmull false true 0x10#5 0x15#5 0x01#5
  refine stv' hrun (f_3c90 hP hCL) (ex_pmull 0x01#5 0x15#5 0x10#5) (x := pm (lo (v 0x15#5)) (lo x3c88)) rfl (fun x3c90 ex3c90 => ?_)
  have eR : x3c74 = Y := by
    rw [← hY]
    simp only [ex3c74, ex3c6c, ex3c64, ex3c60, ex3c50, ex3c48, ex3c40, ex3c44, ex3c58, ex3c70, ex3c68, ex3c5c, h19, ins01, ins10]
    unfold AesGcmGh.red
    rw [show lo eC2 = AesGcmGh.c64 by decide]
  have eX : x3c80 = blk (m.read128 (r 2#5)) ^^^ Y := by
    rw [ex3c80, ex3c7c, ex3c54, ex3c78, ex3c4c_0, eR, x_rev]
  have d0 := dup_lo_hi x3c7c x3c80 x3c88 (by rw [ex3c80]) (by rw [ex3c88])
  have pA : AesGcmGh.K x3c84 x3c8c x3c90 = clmul x3c80 (T H 1) := by
    simp only [ex3c84, ex3c8c, ex3c90, h20, h21]
    exact K_prod H x3c80 1 _ _ (mid1_lo H) d0.1
  refine h _ _ _ ⟨?_, (fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl), (fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)⟩
  show AesGcmGh.red x3c84 x3c8c x3c90 = _
  refine G1' H _ _ _ _ _ ?_
  rw [pA, eX, BitVec.xor_comm (blk _)]

theorem seg_d2 (pl : Placement) (ex : String → Option (State → State))
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (hCL : (P pl ex).CodeLoaded m)
    (H : BitVec 128) (h19 : v 19#5 = eC2) (h20 : v 20#5 = T H 1) (h21 : v 21#5 = mid H 1) (h22 : v 22#5 = T H 2)
    (h26 : v 26#5 = T H 3) (h27 : v 27#5 = mid H 2)
    (Y : BitVec 128) (hY : AesGcmGh.red (v 0#5) (v 2#5) (v 1#5) = Y)
    (c3 : m.canRead (r 2#5) 32 = true)
    {Q : State → Prop}
    (h : ∀ (r' : BitVec 5 → BitVec 64) (v' : BitVec 5 → BitVec 128) (ps' : PState),
      AesGcmGh.red (v' 0#5) (v' 2#5) (v' 1#5) =
        AesGcmGh.G H Y [blk (m.read128 (r 2#5)), blk (m.read128 (r 2#5 + 16#64))] ∧
      (∀ j ∈ ([0x00#5, 0x13#5, 0x14#5, 0x15#5, 0x16#5, 0x17#5, 0x18#5, 0x19#5, 0x1a#5, 0x1b#5, 0x1c#5, 0x1d#5, 0x1e#5] : List (BitVec 5)), r' j = r j) ∧ (∀ j ∈ ([0x08#5, 0x09#5, 0x0a#5, 0x0b#5, 0x0c#5, 0x0d#5, 0x0e#5, 0x0f#5, 0x13#5, 0x14#5, 0x15#5, 0x16#5, 0x1a#5, 0x1b#5] : List (BitVec 5)), v' j = v j) →
      Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 0x3c94) r' sp ps' m v') Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 0x3bc0) r sp ps m v) Q := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.PMULL] cpu := HasBits.h
  -- 3bc0: Instr.simdExt true 0x02#5 0x8#4 0x00#5 0x11#5
  refine stv' hrun (f_3bc0 hP hCL) (ex_ext8 0x11#5 0x00#5 0x02#5) (x := lo (v 0x02#5) ++ hi (v 0x00#5)) rfl (fun x3bc0 ex3bc0 => ?_)
  -- 3bc4: Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x00#5 0x12#5
  refine stv' hrun (f_3bc4 hP hCL) (ex_veor 0x12#5 0x00#5 0x02#5) (x := (v 0x00#5) ^^^ (v 0x02#5)) rfl (fun x3bc4 ex3bc4 => ?_)
  -- 3bc8: Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x01#5 0x01#5
  refine stv' hrun (f_3bc8 hP hCL) (ex_veor 0x01#5 0x01#5 0x11#5) (x := (v 0x01#5) ^^^ x3bc0) rfl (fun x3bc8 ex3bc8 => ?_)
  -- 3bcc: Instr.simdLdSt1Multi true true 0x3#2 2 (Reg.gpr 0x02#5) false 0x00#5 0x04#5
  refine st hrun (f_3bcc hP hCL) (ex_ld1_2 _ 0x02#5 _ 0x4#5 (by decide) (show m.canRead _ 32 = true from c3)) ?_
  refine genv2 (fun x3bcc_0 x3bcc_1 ex3bcc_0 ex3bcc_1 => ?_)
  replace ex3bcc_0 : x3bcc_0 = m.read128 (r 2#5) := ex3bcc_0
  replace ex3bcc_1 : x3bcc_1 = m.read128 (r 2#5 + 16#64) := ex3bcc_1
  -- 3bd0: Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x01#5
  refine stv' hrun (f_3bd0 hP hCL) (ex_veor 0x01#5 0x01#5 0x12#5) (x := x3bc8 ^^^ x3bc4) rfl (fun x3bd0 ex3bd0 => ?_)
  -- 3bd4: Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x05#5 0x05#5
  refine stv' hrun (f_3bd4 hP hCL) (ex_rev64 0x05#5 0x05#5) (x := AesGcmAllFw.rev64 x3bcc_1) rfl (fun x3bd4 ex3bd4 => ?_)
  -- 3bd8: Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x04#5 0x04#5
  refine stv' hrun (f_3bd8 hP hCL) (ex_rev64 0x04#5 0x04#5) (x := AesGcmAllFw.rev64 x3bcc_0) rfl (fun x3bd8 ex3bd8 => ?_)
  -- 3bdc: Instr.simdPmull false true 0x13#5 0x00#5 0x12#5
  refine stv' hrun (f_3bdc hP hCL) (ex_pmull 0x12#5 0x00#5 0x13#5) (x := pm (lo (v 0x00#5)) (lo (v 0x13#5))) rfl (fun x3bdc ex3bdc => ?_)
  -- 3be0: Instr.simdInsDup true true 0x08#5 0x8#4 0x01#5 0x02#5
  refine stv' hrun (f_3be0 hP hCL) (ex_ins01 0x02#5 0x01#5) (x := ins01 (v 0x02#5) x3bd0) rfl (fun x3be0 ex3be0 => ?_)
  -- 3be4: Instr.simdInsDup true true 0x18#5 0x0#4 0x00#5 0x01#5
  refine stv' hrun (f_3be4 hP hCL) (ex_ins10 0x01#5 0x00#5) (x := ins10 x3bd0 (v 0x00#5)) rfl (fun x3be4 ex3be4 => ?_)
  -- 3be8: Instr.simdExt true 0x05#5 0x8#4 0x05#5 0x17#5
  refine stv' hrun (f_3be8 hP hCL) (ex_ext8 0x17#5 0x05#5 0x05#5) (x := lo x3bd4 ++ hi x3bd4) rfl (fun x3be8 ex3be8 => ?_)
  -- 3bec: Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x00#5
  refine stv' hrun (f_3bec hP hCL) (ex_veor 0x00#5 0x01#5 0x12#5) (x := x3be4 ^^^ x3bdc) rfl (fun x3bec ex3bec => ?_)
  -- 3bf0: Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x12#5
  refine stv' hrun (f_3bf0 hP hCL) (ex_ext8 0x12#5 0x00#5 0x00#5) (x := lo x3bec ++ hi x3bec) rfl (fun x3bf0 ex3bf0 => ?_)
  -- 3bf4: Instr.simdPmull false true 0x13#5 0x00#5 0x00#5
  refine stv' hrun (f_3bf4 hP hCL) (ex_pmull 0x00#5 0x00#5 0x13#5) (x := pm (lo x3bec) (lo (v 0x13#5))) rfl (fun x3bf4 ex3bf4 => ?_)
  -- 3bf8: Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x12#5 0x12#5
  refine stv' hrun (f_3bf8 hP hCL) (ex_veor 0x12#5 0x12#5 0x02#5) (x := x3bf0 ^^^ x3be0) rfl (fun x3bf8 ex3bf8 => ?_)
  -- 3bfc: Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x00#5 0x00#5
  refine stv' hrun (f_3bfc hP hCL) (ex_veor 0x00#5 0x00#5 0x12#5) (x := x3bf4 ^^^ x3bf8) rfl (fun x3bfc ex3bfc => ?_)
  -- 3c00: Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x00#5
  refine stv' hrun (f_3c00 hP hCL) (ex_ext8 0x00#5 0x00#5 0x00#5) (x := lo x3bfc ++ hi x3bfc) rfl (fun x3c00 ex3c00 => ?_)
  -- 3c04: Instr.simdPmull false true 0x17#5 0x14#5 0x1d#5
  refine stv' hrun (f_3c04 hP hCL) (ex_pmull 0x1d#5 0x14#5 0x17#5) (x := pm (lo (v 0x14#5)) (lo x3be8)) rfl (fun x3c04 ex3c04 => ?_)
  -- 3c08: Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x05#5 0x05#5
  refine stv' hrun (f_3c08 hP hCL) (ex_veor 0x05#5 0x05#5 0x17#5) (x := x3bd4 ^^^ x3be8) rfl (fun x3c08 ex3c08 => ?_)
  -- 3c0c: Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x04#5 0x10#5
  refine stv' hrun (f_3c0c hP hCL) (ex_veor 0x10#5 0x04#5 0x00#5) (x := x3bd8 ^^^ x3c00) rfl (fun x3c0c ex3c0c => ?_)
  -- 3c10: Instr.simdExt true 0x10#5 0x8#4 0x10#5 0x03#5
  refine stv' hrun (f_3c10 hP hCL) (ex_ext8 0x03#5 0x10#5 0x10#5) (x := lo x3c0c ++ hi x3c0c) rfl (fun x3c10 ex3c10 => ?_)
  -- 3c14: Instr.simdPmull true true 0x17#5 0x14#5 0x1f#5
  refine stv' hrun (f_3c14 hP hCL) (ex_pmull2 0x1f#5 0x14#5 0x17#5) (x := pm (hi (v 0x14#5)) (hi x3be8)) rfl (fun x3c14 ex3c14 => ?_)
  -- 3c18: Instr.simdPmull false true 0x05#5 0x15#5 0x1e#5
  refine stv' hrun (f_3c18 hP hCL) (ex_pmull 0x1e#5 0x15#5 0x05#5) (x := pm (lo (v 0x15#5)) (lo x3c08)) rfl (fun x3c18 ex3c18 => ?_)
  -- 3c1c: Instr.simdPmull false true 0x03#5 0x16#5 0x00#5
  refine stv' hrun (f_3c1c hP hCL) (ex_pmull 0x00#5 0x16#5 0x03#5) (x := pm (lo (v 0x16#5)) (lo x3c10)) rfl (fun x3c1c ex3c1c => ?_)
  -- 3c20: Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x10#5 0x10#5
  refine stv' hrun (f_3c20 hP hCL) (ex_veor 0x10#5 0x10#5 0x03#5) (x := x3c0c ^^^ x3c10) rfl (fun x3c20 ex3c20 => ?_)
  -- 3c24: Instr.simdPmull true true 0x03#5 0x16#5 0x02#5
  refine stv' hrun (f_3c24 hP hCL) (ex_pmull2 0x02#5 0x16#5 0x03#5) (x := pm (hi (v 0x16#5)) (hi x3c10)) rfl (fun x3c24 ex3c24 => ?_)
  -- 3c28: Instr.simdPmull true true 0x10#5 0x15#5 0x01#5
  refine stv' hrun (f_3c28 hP hCL) (ex_pmull2 0x01#5 0x15#5 0x10#5) (x := pm (hi (v 0x15#5)) (hi x3c20)) rfl (fun x3c28 ex3c28 => ?_)
  -- 3c2c: Instr.simdThreeSame true true 0x0#2 0x1d#5 0x03#5 0x00#5 0x00#5
  refine stv' hrun (f_3c2c hP hCL) (ex_veor 0x00#5 0x00#5 0x1d#5) (x := x3c1c ^^^ x3c04) rfl (fun x3c2c ex3c2c => ?_)
  -- 3c30: Instr.simdThreeSame true true 0x0#2 0x1f#5 0x03#5 0x02#5 0x02#5
  refine stv' hrun (f_3c30 hP hCL) (ex_veor 0x02#5 0x02#5 0x1f#5) (x := x3c24 ^^^ x3c14) rfl (fun x3c30 ex3c30 => ?_)
  -- 3c34: Instr.simdThreeSame true true 0x0#2 0x1e#5 0x03#5 0x01#5 0x01#5
  refine stv' hrun (f_3c34 hP hCL) (ex_veor 0x01#5 0x01#5 0x1e#5) (x := x3c28 ^^^ x3c18) rfl (fun x3c34 ex3c34 => ?_)
  -- 3c38: Instr.b 0x000000000000005c#64
  refine stj (k' := 0x3c94) hrun (f_3c38 hP hCL) ((ex_b _).trans (by rw [show (0x000000000000005c#64 : BitVec 64) = BitVec.ofNat 64 92 from rfl, pc_add])) ?_
  have eR : x3bfc = Y := by
    rw [← hY]
    simp only [ex3bfc, ex3bf4, ex3bec, ex3be4, ex3bd0, ex3bc8, ex3bc0, ex3bc4, ex3bdc, ex3bf8, ex3bf0, ex3be0, h19, ins01, ins10]
    unfold AesGcmGh.red
    rw [show lo eC2 = AesGcmGh.c64 by decide]
  have eX : x3c10 = blk (m.read128 (r 2#5)) ^^^ Y := by
    rw [ex3c10, ex3c0c, ex3bd8, ex3c00, ex3bcc_0, eR, x_rev]
  have eE1 : x3be8 = blk (m.read128 (r 2#5 + 16#64)) := by
    simp only [ex3be8, ex3bd4, ex3bcc_1, blk]
  have d0 := dup_lo_hi x3c0c x3c10 x3c20 (by rw [ex3c10]) (by rw [ex3c20])
  have d1 := dup_lo_hi x3bd4 x3be8 x3c08 (by rw [ex3be8]) (by rw [ex3c08])
  have pA : AesGcmGh.K x3c1c x3c24 x3c28 = clmul x3c10 (T H 2) := by
    simp only [ex3c1c, ex3c24, ex3c28, h22, h21]
    exact K_prod H x3c10 2 _ _ (mid1_hi H) d0.2
  have pB : AesGcmGh.K x3c04 x3c14 x3c18 = clmul x3be8 (T H 1) := by
    simp only [ex3c04, ex3c14, ex3c18, h20, h21]
    exact K_prod H x3be8 1 _ _ (mid1_lo H) d1.1
  refine h _ _ _ ⟨?_, (fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl), (fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)⟩
  show AesGcmGh.red x3c2c x3c30 x3c34 = _
  refine G2' H _ _ _ _ _ _ ?_
  rw [ex3c2c, ex3c30, ex3c34, K2 pA pB, eX, eE1, BitVec.xor_comm (blk (m.read128 (r 2#5)))]

theorem seg_d3 (pl : Placement) (ex : String → Option (State → State))
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (hCL : (P pl ex).CodeLoaded m)
    (H : BitVec 128) (h19 : v 19#5 = eC2) (h20 : v 20#5 = T H 1) (h21 : v 21#5 = mid H 1) (h22 : v 22#5 = T H 2)
    (h26 : v 26#5 = T H 3) (h27 : v 27#5 = mid H 2)
    (Y : BitVec 128) (hY : AesGcmGh.red (v 0#5) (v 2#5) (v 1#5) = Y)
    (c3 : m.canRead (r 2#5) 48 = true)
    {Q : State → Prop}
    (h : ∀ (r' : BitVec 5 → BitVec 64) (v' : BitVec 5 → BitVec 128) (ps' : PState),
      AesGcmGh.red (v' 0#5) (v' 2#5) (v' 1#5) =
        AesGcmGh.G H Y [blk (m.read128 (r 2#5)), blk (m.read128 (r 2#5 + 16#64)),
          blk (m.read128 (r 2#5 + 16#64 + 16#64))] ∧
      (∀ j ∈ ([0x00#5, 0x13#5, 0x14#5, 0x15#5, 0x16#5, 0x17#5, 0x18#5, 0x19#5, 0x1a#5, 0x1b#5, 0x1c#5, 0x1d#5, 0x1e#5] : List (BitVec 5)), r' j = r j) ∧ (∀ j ∈ ([0x08#5, 0x09#5, 0x0a#5, 0x0b#5, 0x0c#5, 0x0d#5, 0x0e#5, 0x0f#5, 0x13#5, 0x14#5, 0x15#5, 0x16#5, 0x1a#5, 0x1b#5] : List (BitVec 5)), v' j = v j) →
      Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 0x3c94) r' sp ps' m v') Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 0x3b20) r sp ps m v) Q := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.PMULL] cpu := HasBits.h
  -- 3b20: Instr.simdExt true 0x02#5 0x8#4 0x00#5 0x11#5
  refine stv' hrun (f_3b20 hP hCL) (ex_ext8 0x11#5 0x00#5 0x02#5) (x := lo (v 0x02#5) ++ hi (v 0x00#5)) rfl (fun x3b20 ex3b20 => ?_)
  -- 3b24: Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x00#5 0x12#5
  refine stv' hrun (f_3b24 hP hCL) (ex_veor 0x12#5 0x00#5 0x02#5) (x := (v 0x00#5) ^^^ (v 0x02#5)) rfl (fun x3b24 ex3b24 => ?_)
  -- 3b28: Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x01#5 0x01#5
  refine stv' hrun (f_3b28 hP hCL) (ex_veor 0x01#5 0x01#5 0x11#5) (x := (v 0x01#5) ^^^ x3b20) rfl (fun x3b28 ex3b28 => ?_)
  -- 3b2c: Instr.simdLdSt1Multi true true 0x3#2 3 (Reg.gpr 0x02#5) false 0x00#5 0x04#5
  refine st hrun (f_3b2c hP hCL) (ex_ld1_3 _ 0x02#5 _ 0x4#5 (by decide) (show m.canRead _ 48 = true from c3)) ?_
  refine genv3 (fun x3b2c_0 x3b2c_1 x3b2c_2 ex3b2c_0 ex3b2c_1 ex3b2c_2 => ?_)
  replace ex3b2c_0 : x3b2c_0 = m.read128 (r 2#5) := ex3b2c_0
  replace ex3b2c_1 : x3b2c_1 = m.read128 (r 2#5 + 16#64) := ex3b2c_1
  replace ex3b2c_2 : x3b2c_2 = m.read128 (r 2#5 + 16#64 + 16#64) := ex3b2c_2
  -- 3b30: Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x01#5
  refine stv' hrun (f_3b30 hP hCL) (ex_veor 0x01#5 0x01#5 0x12#5) (x := x3b28 ^^^ x3b24) rfl (fun x3b30 ex3b30 => ?_)
  -- 3b34: Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x05#5 0x05#5
  refine stv' hrun (f_3b34 hP hCL) (ex_rev64 0x05#5 0x05#5) (x := AesGcmAllFw.rev64 x3b2c_1) rfl (fun x3b34 ex3b34 => ?_)
  -- 3b38: Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x06#5 0x06#5
  refine stv' hrun (f_3b38 hP hCL) (ex_rev64 0x06#5 0x06#5) (x := AesGcmAllFw.rev64 x3b2c_2) rfl (fun x3b38 ex3b38 => ?_)
  -- 3b3c: Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x04#5 0x04#5
  refine stv' hrun (f_3b3c hP hCL) (ex_rev64 0x04#5 0x04#5) (x := AesGcmAllFw.rev64 x3b2c_0) rfl (fun x3b3c ex3b3c => ?_)
  -- 3b40: Instr.simdPmull false true 0x13#5 0x00#5 0x12#5
  refine stv' hrun (f_3b40 hP hCL) (ex_pmull 0x12#5 0x00#5 0x13#5) (x := pm (lo (v 0x00#5)) (lo (v 0x13#5))) rfl (fun x3b40 ex3b40 => ?_)
  -- 3b44: Instr.simdInsDup true true 0x08#5 0x8#4 0x01#5 0x02#5
  refine stv' hrun (f_3b44 hP hCL) (ex_ins01 0x02#5 0x01#5) (x := ins01 (v 0x02#5) x3b30) rfl (fun x3b44 ex3b44 => ?_)
  -- 3b48: Instr.simdInsDup true true 0x18#5 0x0#4 0x00#5 0x01#5
  refine stv' hrun (f_3b48 hP hCL) (ex_ins10 0x01#5 0x00#5) (x := ins10 x3b30 (v 0x00#5)) rfl (fun x3b48 ex3b48 => ?_)
  -- 3b4c: Instr.simdExt true 0x06#5 0x8#4 0x06#5 0x18#5
  refine stv' hrun (f_3b4c hP hCL) (ex_ext8 0x18#5 0x06#5 0x06#5) (x := lo x3b38 ++ hi x3b38) rfl (fun x3b4c ex3b4c => ?_)
  -- 3b50: Instr.simdExt true 0x05#5 0x8#4 0x05#5 0x17#5
  refine stv' hrun (f_3b50 hP hCL) (ex_ext8 0x17#5 0x05#5 0x05#5) (x := lo x3b34 ++ hi x3b34) rfl (fun x3b50 ex3b50 => ?_)
  -- 3b54: Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x00#5
  refine stv' hrun (f_3b54 hP hCL) (ex_veor 0x00#5 0x01#5 0x12#5) (x := x3b48 ^^^ x3b40) rfl (fun x3b54 ex3b54 => ?_)
  -- 3b58: Instr.simdPmull false true 0x18#5 0x14#5 0x1d#5
  refine stv' hrun (f_3b58 hP hCL) (ex_pmull 0x1d#5 0x14#5 0x18#5) (x := pm (lo (v 0x14#5)) (lo x3b4c)) rfl (fun x3b58 ex3b58 => ?_)
  -- 3b5c: Instr.simdThreeSame true true 0x0#2 0x18#5 0x03#5 0x06#5 0x06#5
  refine stv' hrun (f_3b5c hP hCL) (ex_veor 0x06#5 0x06#5 0x18#5) (x := x3b38 ^^^ x3b4c) rfl (fun x3b5c ex3b5c => ?_)
  -- 3b60: Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x12#5
  refine stv' hrun (f_3b60 hP hCL) (ex_ext8 0x12#5 0x00#5 0x00#5) (x := lo x3b54 ++ hi x3b54) rfl (fun x3b60 ex3b60 => ?_)
  -- 3b64: Instr.simdPmull false true 0x13#5 0x00#5 0x00#5
  refine stv' hrun (f_3b64 hP hCL) (ex_pmull 0x00#5 0x00#5 0x13#5) (x := pm (lo x3b54) (lo (v 0x13#5))) rfl (fun x3b64 ex3b64 => ?_)
  -- 3b68: Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x12#5 0x12#5
  refine stv' hrun (f_3b68 hP hCL) (ex_veor 0x12#5 0x12#5 0x02#5) (x := x3b60 ^^^ x3b44) rfl (fun x3b68 ex3b68 => ?_)
  -- 3b6c: Instr.simdPmull true true 0x18#5 0x14#5 0x1f#5
  refine stv' hrun (f_3b6c hP hCL) (ex_pmull2 0x1f#5 0x14#5 0x18#5) (x := pm (hi (v 0x14#5)) (hi x3b4c)) rfl (fun x3b6c ex3b6c => ?_)
  -- 3b70: Instr.simdPmull false true 0x06#5 0x15#5 0x1e#5
  refine stv' hrun (f_3b70 hP hCL) (ex_pmull 0x1e#5 0x15#5 0x06#5) (x := pm (lo (v 0x15#5)) (lo x3b5c)) rfl (fun x3b70 ex3b70 => ?_)
  -- 3b74: Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x00#5 0x00#5
  refine stv' hrun (f_3b74 hP hCL) (ex_veor 0x00#5 0x00#5 0x12#5) (x := x3b64 ^^^ x3b68) rfl (fun x3b74 ex3b74 => ?_)
  -- 3b78: Instr.simdPmull false true 0x17#5 0x16#5 0x07#5
  refine stv' hrun (f_3b78 hP hCL) (ex_pmull 0x07#5 0x16#5 0x17#5) (x := pm (lo (v 0x16#5)) (lo x3b50)) rfl (fun x3b78 ex3b78 => ?_)
  -- 3b7c: Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x05#5 0x05#5
  refine stv' hrun (f_3b7c hP hCL) (ex_veor 0x05#5 0x05#5 0x17#5) (x := x3b34 ^^^ x3b50) rfl (fun x3b7c ex3b7c => ?_)
  -- 3b80: Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x00#5
  refine stv' hrun (f_3b80 hP hCL) (ex_ext8 0x00#5 0x00#5 0x00#5) (x := lo x3b74 ++ hi x3b74) rfl (fun x3b80 ex3b80 => ?_)
  -- 3b84: Instr.simdPmull true true 0x17#5 0x16#5 0x17#5
  refine stv' hrun (f_3b84 hP hCL) (ex_pmull2 0x17#5 0x16#5 0x17#5) (x := pm (hi (v 0x16#5)) (hi x3b50)) rfl (fun x3b84 ex3b84 => ?_)
  -- 3b88: Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x04#5 0x10#5
  refine stv' hrun (f_3b88 hP hCL) (ex_veor 0x10#5 0x04#5 0x00#5) (x := x3b3c ^^^ x3b80) rfl (fun x3b88 ex3b88 => ?_)
  -- 3b8c: Instr.simdPmull true true 0x05#5 0x15#5 0x05#5
  refine stv' hrun (f_3b8c hP hCL) (ex_pmull2 0x05#5 0x15#5 0x05#5) (x := pm (hi (v 0x15#5)) (hi x3b7c)) rfl (fun x3b8c ex3b8c => ?_)
  -- 3b90: Instr.simdExt true 0x10#5 0x8#4 0x10#5 0x03#5
  refine stv' hrun (f_3b90 hP hCL) (ex_ext8 0x03#5 0x10#5 0x10#5) (x := lo x3b88 ++ hi x3b88) rfl (fun x3b90 ex3b90 => ?_)
  -- 3b94: Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x1d#5 0x1d#5
  refine stv' hrun (f_3b94 hP hCL) (ex_veor 0x1d#5 0x1d#5 0x07#5) (x := x3b58 ^^^ x3b78) rfl (fun x3b94 ex3b94 => ?_)
  -- 3b98: Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x1f#5 0x1f#5
  refine stv' hrun (f_3b98 hP hCL) (ex_veor 0x1f#5 0x1f#5 0x17#5) (x := x3b6c ^^^ x3b84) rfl (fun x3b98 ex3b98 => ?_)
  -- 3b9c: Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x1e#5 0x1e#5
  refine stv' hrun (f_3b9c hP hCL) (ex_veor 0x1e#5 0x1e#5 0x05#5) (x := x3b70 ^^^ x3b8c) rfl (fun x3b9c ex3b9c => ?_)
  -- 3ba0: Instr.simdPmull false true 0x03#5 0x1a#5 0x00#5
  refine stv' hrun (f_3ba0 hP hCL) (ex_pmull 0x00#5 0x1a#5 0x03#5) (x := pm (lo (v 0x1a#5)) (lo x3b90)) rfl (fun x3ba0 ex3ba0 => ?_)
  -- 3ba4: Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x10#5 0x10#5
  refine stv' hrun (f_3ba4 hP hCL) (ex_veor 0x10#5 0x10#5 0x03#5) (x := x3b88 ^^^ x3b90) rfl (fun x3ba4 ex3ba4 => ?_)
  -- 3ba8: Instr.simdPmull true true 0x03#5 0x1a#5 0x02#5
  refine stv' hrun (f_3ba8 hP hCL) (ex_pmull2 0x02#5 0x1a#5 0x03#5) (x := pm (hi (v 0x1a#5)) (hi x3b90)) rfl (fun x3ba8 ex3ba8 => ?_)
  -- 3bac: Instr.simdPmull false true 0x10#5 0x1b#5 0x01#5
  refine stv' hrun (f_3bac hP hCL) (ex_pmull 0x01#5 0x1b#5 0x10#5) (x := pm (lo (v 0x1b#5)) (lo x3ba4)) rfl (fun x3bac ex3bac => ?_)
  -- 3bb0: Instr.simdThreeSame true true 0x0#2 0x1d#5 0x03#5 0x00#5 0x00#5
  refine stv' hrun (f_3bb0 hP hCL) (ex_veor 0x00#5 0x00#5 0x1d#5) (x := x3ba0 ^^^ x3b94) rfl (fun x3bb0 ex3bb0 => ?_)
  -- 3bb4: Instr.simdThreeSame true true 0x0#2 0x1f#5 0x03#5 0x02#5 0x02#5
  refine stv' hrun (f_3bb4 hP hCL) (ex_veor 0x02#5 0x02#5 0x1f#5) (x := x3ba8 ^^^ x3b98) rfl (fun x3bb4 ex3bb4 => ?_)
  -- 3bb8: Instr.simdThreeSame true true 0x0#2 0x1e#5 0x03#5 0x01#5 0x01#5
  refine stv' hrun (f_3bb8 hP hCL) (ex_veor 0x01#5 0x01#5 0x1e#5) (x := x3bac ^^^ x3b9c) rfl (fun x3bb8 ex3bb8 => ?_)
  -- 3bbc: Instr.b 0x00000000000000d8#64
  refine stj (k' := 0x3c94) hrun (f_3bbc hP hCL) ((ex_b _).trans (by rw [show (0x00000000000000d8#64 : BitVec 64) = BitVec.ofNat 64 216 from rfl, pc_add])) ?_
  have eR : x3b74 = Y := by
    rw [← hY]
    simp only [ex3b74, ex3b64, ex3b54, ex3b48, ex3b30, ex3b28, ex3b20, ex3b24, ex3b40, ex3b68, ex3b60, ex3b44, h19, ins01, ins10]
    unfold AesGcmGh.red
    rw [show lo eC2 = AesGcmGh.c64 by decide]
  have eX : x3b90 = blk (m.read128 (r 2#5)) ^^^ Y := by
    rw [ex3b90, ex3b88, ex3b3c, ex3b80, ex3b2c_0, eR, x_rev]
  have eE1 : x3b50 = blk (m.read128 (r 2#5 + 16#64)) := by
    simp only [ex3b50, ex3b34, ex3b2c_1, blk]
  have eE2 : x3b4c = blk (m.read128 (r 2#5 + 16#64 + 16#64)) := by
    simp only [ex3b4c, ex3b38, ex3b2c_2, blk]
  have d0 := dup_lo_hi x3b88 x3b90 x3ba4 (by rw [ex3b90]) (by rw [ex3ba4])
  have d1 := dup_lo_hi x3b34 x3b50 x3b7c (by rw [ex3b50]) (by rw [ex3b7c])
  have d2 := dup_lo_hi x3b38 x3b4c x3b5c (by rw [ex3b4c]) (by rw [ex3b5c])
  have pA : AesGcmGh.K x3ba0 x3ba8 x3bac = clmul x3b90 (T H 3) := by
    simp only [ex3ba0, ex3ba8, ex3bac, h26, h27]
    exact K_prod H x3b90 3 _ _ (mid2_lo H) d0.1
  have pB : AesGcmGh.K x3b78 x3b84 x3b8c = clmul x3b50 (T H 2) := by
    simp only [ex3b78, ex3b84, ex3b8c, h22, h21]
    exact K_prod H x3b50 2 _ _ (mid1_hi H) d1.2
  have pC : AesGcmGh.K x3b58 x3b6c x3b70 = clmul x3b4c (T H 1) := by
    simp only [ex3b58, ex3b6c, ex3b70, h20, h21]
    exact K_prod H x3b4c 1 _ _ (mid1_lo H) d2.1
  refine h _ _ _ ⟨?_, (fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl), (fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)⟩
  show AesGcmGh.red x3bb0 x3bb4 x3bb8 = _
  refine G3' H _ _ _ _ _ _ _ ?_
  rw [ex3bb0, ex3b94, ex3bb4, ex3b98, ex3bb8, ex3b9c, K2 pA (K2 pC pB), eX, eE1, eE2,
    BitVec.xor_comm (blk (m.read128 (r 2#5)))]
  ac_rfl

end AesGcmGhAllX

end
end

section
section
/-! # `gcm_ghash_v8` meets `ghashSpec` -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmGhAllX

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]
open AesGcmDebian (leBytes)

/-! ## Bytes -/

theorem revD_byte (d : BitVec 64) (j : Nat) (hj : j < 8) :
    (AesGcmAllFw.revD d).extractLsb' (8 * j) 8 = d.extractLsb' (8 * (7 - j)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', AesGcmAllFw.revD]
  interval_cases j <;> interval_cases i <;> simp [List.range']

theorem byte_append_lo {n k : Nat} (x : BitVec n) (y : BitVec k) (s : Nat) (h : s + 8 ≤ k) :
    (x ++ y).extractLsb' s 8 = y.extractLsb' s 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi, show s + i < k by omega]

theorem byte_append_hi {n k : Nat} (x : BitVec n) (y : BitVec k) (s : Nat) (h : k ≤ s) :
    (x ++ y).extractLsb' s 8 = x.extractLsb' (s - k) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi, show ¬ s + i < k by omega, show s + i - k = s - k + i by omega]

theorem extract_extract' {w : Nat} (v : BitVec w) (s n t k : Nat) (h : t + k ≤ n) :
    (v.extractLsb' s n).extractLsb' t k = v.extractLsb' (s + t) k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  have : i < n - t := by omega
  simp [hi, show t + i < n by omega, Nat.add_assoc]

theorem blk_byte (v : BitVec 128) (j : Nat) (hj : j < 16) :
    (blk v).extractLsb' (8 * j) 8 = v.extractLsb' (8 * (15 - j)) 8 := by
  simp only [blk, AesGcmAllFw.rev64, lo_append, hi_append]
  by_cases h : j < 8
  · rw [byte_append_lo _ _ _ (by omega), revD_byte _ j h, extract_extract' _ _ _ _ _ (by omega)]
    congr 1; omega
  · rw [byte_append_hi _ _ _ (by omega), show 8 * j - 64 = 8 * (j - 8) by omega,
      revD_byte _ (j - 8) (by omega), BitVec.truncate_eq_setWidth,
      BitVec.setWidth_eq_extractLsb' (by omega), extract_extract' _ _ _ _ _ (by omega)]
    congr 1; omega

theorem foldl_block_byte : ∀ (l : List (BitVec 8)) (j : Nat), j < 16 →
    (l.foldl (fun (acc : BitVec 128) (b : BitVec 8) => (acc <<< 8) ||| b.setWidth 128) 0).extractLsb' (8 * j) 8 =
      l.reverse.getD j 0 := by
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    intro j hj; simp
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
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_setWidth]
      have h1 : 8 * (j + 1) + i < 128 := by omega
      have h2 : ¬ 8 * (j + 1) + i < 8 := by omega
      have h3 : b.getLsbD (8 * (j + 1) + i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      simp [hi, h1, h2, h3, show 8 * (j + 1) + i - 8 = 8 * j + i by omega,
        show 8 * j + i < 128 by omega]

theorem blockOfBytes_byte (bs : List (BitVec 8)) (hl : bs.length = 16) (j : Nat) (hj : j < 16) :
    (Sp80038D.blockOfBytes bs).extractLsb' (8 * j) 8 = bs[15 - j]'(by omega) := by
  rw [Sp80038D.blockOfBytes, foldl_block_byte bs j hj, List.getD_eq_getElem?_getD,
    List.getElem?_reverse (by omega)]
  simp only [hl, show 16 - 1 - j = 15 - j by omega]
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem eq_of_bytes16 {v u : BitVec 128}
    (h : ∀ j, j < 16 → v.extractLsb' (8 * j) 8 = u.extractLsb' (8 * j) 8) : v = u := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) (h (i / 8) (by omega))
  simp only [BitVec.getLsbD_extractLsb'] at this
  have e : 8 * (i / 8) + i % 8 = i := by omega
  simpa [show i % 8 < 8 by omega, e] using this

/-- A loaded block, byte-reversed, is the block of its bytes. -/
theorem blk_read {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length) :
    blk (m.read128 (a + BitVec.ofNat 64 off)) = Sp80038D.blockOfBytes ((bs.drop off).take 16) := by
  have hl : ((bs.drop off).take 16).length = 16 := by simp; omega
  refine eq_of_bytes16 fun j hj => ?_
  rw [blk_byte _ j hj, read128_of h off hn (15 - j) (by omega), blockOfBytes_byte _ hl j hj]
  simp

/-- The stored bytes of the byte-reversed block are `bytesOfBlock`. -/
theorem leBytes_blk (Y : BitVec 128) : leBytes 16 (blk Y) = Sp80038D.bytesOfBlock Y := by
  apply List.ext_getElem (by simp [leBytes_length, Sp80038D.bytesOfBlock])
  intro j h1 h2
  rw [leBytes_getElem, blk_byte _ j (by rwa [leBytes_length] at h1)]
  simp [Sp80038D.bytesOfBlock]

theorem read_vec {m : Memory} {a : BitVec 64} {A B : List (BitVec 8)} {w : BitVec 128}
    (h : Readable m a (A ++ leBytes 16 w ++ B)) (n : Nat) (hA : A.length = n) :
    m.read128 (a + BitVec.ofNat 64 n) = w := by
  refine eq_of_bytes16 fun j hj => ?_
  rw [read128_of h n (by simp [leBytes_length]; omega) j hj]
  rw [List.getElem_append_left (by simp [leBytes_length]; omega),
    List.getElem_append_right (by omega), leBytes_getElem]
  congr 2; omega

/-! ## The table -/

structure Tab (m : Memory) (Tb : BitVec 64) (H : BitVec 128) : Prop where
  t0 : m.read128 Tb = T H 1
  t1 : m.read128 (Tb + 16#64) = mid H 1
  t2 : m.read128 (Tb + 32#64) = T H 2
  t3 : m.read128 (Tb + 48#64) = T H 3
  t4 : m.read128 (Tb + 64#64) = mid H 2
  t5 : m.read128 (Tb + 80#64) = T H 4
  c : ∀ off n : Nat, off + n ≤ 192 → m.canRead (Tb + BitVec.ofNat 64 off) n = true

theorem tab_of {m : Memory} {Tb : BitVec 64} {H : BitVec 128}
    (h : Readable m Tb (htable H)) : Tab m Tb H := by
  have hl : (htable H).length = 192 := by rw [htable_eq]; simp [leBytes_length]
  have e := h
  rw [htable_eq] at e
  have m1 : kara (T H 2) ++ kara (T H 1) = mid H 1 := rfl
  have m2 : kara (T H 4) ++ kara (T H 3) = mid H 2 := rfl
  rw [m1, m2] at e
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := read_vec (A := []) (w := T H 1) (B := _) (by simpa only [List.append_assoc, List.nil_append] using e) 0 rfl
    simpa using this
  · exact read_vec (A := leBytes 16 (T H 1)) (w := mid H 1) (B := _)
      (by simpa only [List.append_assoc] using e) 16 (by simp [leBytes_length])
  · exact read_vec (A := leBytes 16 (T H 1) ++ leBytes 16 (mid H 1)) (w := T H 2) (B := _)
      (by simpa only [List.append_assoc] using e) 32 (by simp [leBytes_length])
  · exact read_vec (A := leBytes 16 (T H 1) ++ leBytes 16 (mid H 1) ++ leBytes 16 (T H 2))
      (w := T H 3) (B := _) (by simpa only [List.append_assoc] using e) 48 (by simp [leBytes_length])
  · exact read_vec (A := leBytes 16 (T H 1) ++ leBytes 16 (mid H 1) ++ leBytes 16 (T H 2) ++
        leBytes 16 (T H 3)) (w := mid H 2) (B := _)
      (by simpa only [List.append_assoc] using e) 64 (by simp [leBytes_length])
  · exact read_vec (A := leBytes 16 (T H 1) ++ leBytes 16 (mid H 1) ++ leBytes 16 (T H 2) ++
        leBytes 16 (T H 3) ++ leBytes 16 (mid H 2)) (w := T H 4) (B := _)
      (by simpa only [List.append_assoc] using e) 80 (by simp [leBytes_length])
  · intro off n hn; exact canRead_slice h off n (by omega)

/-! ## What stays the same -/

def Keep (s0 : State) (X : BitVec 64) (r : BitVec 5 → BitVec 64) (v : BitVec 5 → BitVec 128) :
    Prop :=
  r 0#5 = X ∧
  (∀ j ∈ ([19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5] :
    List (BitVec 5)), r j = s0.regs.regs j) ∧
  (∀ j ∈ ([8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5] : List (BitVec 5)), v j = s0.vregs.regs j)

theorem Keep.trans {s0 : State} {X : BitVec 64} {r r' : BitVec 5 → BitVec 64}
    {v v' : BitVec 5 → BitVec 128} {L : List (BitVec 5)} (h : Keep s0 X r v)
    (hr : ∀ j ∈ ([0#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5] :
      List (BitVec 5)), r' j = r j)
    (hv : ∀ j ∈ L, v' j = v j)
    (hL : ∀ j ∈ ([8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5] : List (BitVec 5)), j ∈ L) :
    Keep s0 X r' v' := by
  refine ⟨?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [hr 0#5 (by simp)]; exact h.1
  · rw [hr j (List.mem_cons_of_mem _ hj)]; exact h.2.1 j hj
  · rw [hv j (hL j hj)]; exact h.2.2 j hj

/-! ## The end -/

section
variable (pl : Placement) (ex : String → Option (State → State))
  (x : Bool × Bool × BitVec 128 × List (BitVec 8) × List (BitVec 8)) (R : SepProp) (s0 : State)

abbrev Goal : State → Prop := fun sf => Done pl ghashSpec x R s0 sf

theorem finish (hrun : s0.status = .Running) {k : Nat} {r : BitVec 5 → BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} (hCL : (P pl ex).CodeLoaded s0.mem) {X : BitVec 64}
    (hX : X = s0.regs.regs 0#5) (hk : Keep s0 X r v) (Y : BitVec 128) (h0 : v 0#5 = blk Y)
    (hY : Sp80038D.bytesOfBlock Y = ghashFrom x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (hxl : x.2.2.2.1.length = 16)
    (hm : s0.mem ⊨ (X ↦ₛ x.2.2.2.1) ∗ (bytesIn x.1 (s0.regs.regs 1#5) (htable x.2.2.1) ∗
      (bytesIn x.2.1 (s0.regs.regs 2#5) x.2.2.2.2 ∗ (roData pl ∗ R))))
    (f1 : (P pl ex).fetchMem s0.mem (pl.base + BitVec.ofNat 64 k) =
      some (.simdLdSt1Multi false true 0x3#2 1 (.gpr 0x00#5) false 0x00#5 0x00#5))
    (f2 : ∀ m, (P pl ex).CodeLoaded m → (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (k + 4)) =
      some (.ret (.gpr 0x1e#5))) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 k) r s0.sp ps s0.mem v)
      (Goal pl x R s0) := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.PMULL] cpu := HasBits.h
  obtain ⟨h1, h2⟩ := sat_write128 hm 0 (by omega) (blk Y)
  have hc : s0.mem.canWrite (r 0#5) 16 = true := by rw [hk.1]; simpa using h1
  have e : s0.mem.write128 (r 0#5) (v 0#5) = s0.mem.write128 (X + BitVec.ofNat 64 0) (blk Y) := by
    rw [hk.1, h0]; simp
  refine stC hrun hCL f1 (r' := r) (m' := s0.mem.write128 (X + BitVec.ofNat 64 0) (blk Y))
    (by rw [ex_st1_1 _ _ _ _ (by decide) hc, e]) (fun hCL' => ?_)
  refine Reach.mk hrun (f2 _ hCL') ?_
  rw [ex_ret]
  refine Reach.done ⟨⟨?_, rfl, hrun⟩, ⟨rfl, ?_⟩, ?_⟩
  · simp only [mkS_pc]
    rw [hk.2.1 30#5 (by simp)]; rfl
  · have g : ∀ j ∈ ([19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5] :
        List (BitVec 5)), r j = s0.regs.regs j := hk.2.1
    have gv := hk.2.2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      simp [calleeSavedVRegs, VRegFile.calleeSaved, mkS, State.readReg64, RegFile.read,
        VRegFile.read, Reg.fp, g, gv]
  · have hs : splice x.2.2.2.1 0 (leBytes 16 (blk Y)) = ghashFrom x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
      rw [← hY, ← leBytes_blk]
      simp [splice, leBytes_length, hxl]
    rw [hs] at h2
    simp only [mkS_mem]
    exact Satisfies.of_eq h2 (by
      show _ = _
      obtain ⟨roH, roI, H, xi, msg⟩ := x
      simp only [ghashSpec, show s0.readReg64 .x0 = s0.regs.regs 0#5 from rfl,
        show s0.readReg64 .x1 = s0.regs.regs 1#5 from rfl,
        show s0.readReg64 .x2 = s0.regs.regs 2#5 from rfl, ← hX]
      ac_rfl)

end

end AesGcmGhAllX

end
end

section
section
/-! # The paths of `gcm_ghash_v8` -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmGhAllX

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]
open AesGcmDebian (leBytes)

/-- Block `i` of the message. -/
def Cb (msg : List (BitVec 8)) (i : Nat) : BitVec 128 :=
  Sp80038D.blockOfBytes ((msg.drop (16 * i)).take 16)

/-- `GHASH` after the first `k` blocks. -/
def Yk (H Y0 : BitVec 128) (msg : List (BitVec 8)) (k : Nat) : BitVec 128 :=
  AesGcmGh.G H Y0 ((List.range k).map (Cb msg))

theorem Yk_add (H Y0 : BitVec 128) (msg : List (BitVec 8)) (k j : Nat) :
    Yk H Y0 msg (k + j) =
      AesGcmGh.G H (Yk H Y0 msg k) ((List.range j).map fun i => Cb msg (k + i)) := by
  unfold Yk
  rw [List.range_add, List.map_append, AesGcmGh.G_append, List.map_map]
  rfl

theorem Yk_1 (H Y0 : BitVec 128) (msg : List (BitVec 8)) (k : Nat) :
    Yk H Y0 msg (k + 1) = AesGcmGh.G H (Yk H Y0 msg k) [Cb msg k] := by
  rw [Yk_add]; rfl
theorem Yk_2 (H Y0 : BitVec 128) (msg : List (BitVec 8)) (k : Nat) :
    Yk H Y0 msg (k + 2) = AesGcmGh.G H (Yk H Y0 msg k) [Cb msg k, Cb msg (k + 1)] := by
  rw [Yk_add]; rfl
theorem Yk_3 (H Y0 : BitVec 128) (msg : List (BitVec 8)) (k : Nat) :
    Yk H Y0 msg (k + 3) =
      AesGcmGh.G H (Yk H Y0 msg k) [Cb msg k, Cb msg (k + 1), Cb msg (k + 2)] := by
  rw [Yk_add]; rfl
theorem Yk_4 (H Y0 : BitVec 128) (msg : List (BitVec 8)) (k : Nat) :
    Yk H Y0 msg (k + 4) = AesGcmGh.G H (Yk H Y0 msg k)
      [Cb msg k, Cb msg (k + 1), Cb msg (k + 2), Cb msg (k + 3)] := by
  rw [Yk_add]; rfl

theorem ghashFrom_eq (H : BitVec 128) (xi msg : List (BitVec 8)) (n : Nat)
    (hn : msg.length = 16 * n) :
    Sp80038D.bytesOfBlock (Yk H (Sp80038D.blockOfBytes xi) msg n) = ghashFrom H xi msg := by
  have e : Sp80038D.chunks16 msg = (List.range n).map fun i => (msg.drop (16 * i)).take 16 := by
    unfold Sp80038D.chunks16
    rw [show (msg.length + 15) / 16 = n by omega]
  unfold ghashFrom Yk AesGcmGh.G
  rw [e, List.map_map]
  rfl

/-- A loaded block of the message. -/
theorem blk_msg {m : Memory} {p : BitVec 64} {msg : List (BitVec 8)} (h : Readable m p msg)
    (i : Nat) (hi : 16 * i + 16 ≤ msg.length) :
    blk (m.read128 (p + BitVec.ofNat 64 (16 * i))) = Cb msg i :=
  blk_read h _ hi

theorem blk_msg' {m : Memory} {p a : BitVec 64} {msg : List (BitVec 8)} (h : Readable m p msg)
    (i : Nat) (hi : 16 * i + 16 ≤ msg.length) (ha : a = p + BitVec.ofNat 64 (16 * i)) :
    blk (m.read128 a) = Cb msg i := ha ▸ blk_msg h i hi

theorem read_msg {m : Memory} {p a : BitVec 64} {msg : List (BitVec 8)} (h : Readable m p msg)
    (off n : Nat) (hi : off + n ≤ msg.length) (ha : a = p + BitVec.ofNat 64 off) :
    m.canRead a n = true := ha ▸ canRead_slice h off n hi

/-- The facts of one call. -/
structure Call (pl : Placement) (ex : String → Option (State → State))
    (x : Bool × Bool × BitVec 128 × List (BitVec 8) × List (BitVec 8)) (R : SepProp)
    (s0 : State) : Prop where
  hP : opensslDebianAesGcmAllLib.Placeable pl
  hrun : s0.status = .Running
  hCL : (P pl ex).CodeLoaded s0.mem
  hxl : x.2.2.2.1.length = 16
  hlen : (s0.regs.regs 3#5).toNat = x.2.2.2.2.length
  h16 : 16 ≤ x.2.2.2.2.length
  hmod : x.2.2.2.2.length % 16 = 0
  hX : Readable s0.mem (s0.regs.regs 0#5) x.2.2.2.1
  hT : Readable s0.mem (s0.regs.regs 1#5) (htable x.2.2.1)
  hM : Readable s0.mem (s0.regs.regs 2#5) x.2.2.2.2
  hm : s0.mem ⊨ (s0.regs.regs 0#5 ↦ₛ x.2.2.2.1) ∗
    (bytesIn x.1 (s0.regs.regs 1#5) (htable x.2.2.1) ∗
      (bytesIn x.2.1 (s0.regs.regs 2#5) x.2.2.2.2 ∗ (roData pl ∗ R)))

section
variable {pl : Placement} {ex : String → Option (State → State)}
  {x : Bool × Bool × BitVec 128 × List (BitVec 8) × List (BitVec 8)} {R : SepProp} {s0 : State}

theorem finish_at (c : Call pl ex x R s0) {r : BitVec 5 → BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} (hk : Keep s0 (s0.regs.regs 0#5) r v) (n : Nat)
    (hn : x.2.2.2.2.length = 16 * n)
    (h0 : v 0#5 = blk (Yk x.2.2.1 (Sp80038D.blockOfBytes x.2.2.2.1) x.2.2.2.2 n))
    (k : Nat) (f1 : (P pl ex).fetchMem s0.mem (pl.base + BitVec.ofNat 64 k) =
      some (.simdLdSt1Multi false true 0x3#2 1 (.gpr 0x00#5) false 0x00#5 0x00#5))
    (f2 : ∀ m, (P pl ex).CodeLoaded m → (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (k + 4)) =
      some (.ret (.gpr 0x1e#5))) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 k) r s0.sp ps s0.mem v)
      (Goal pl x R s0) :=
  finish pl ex x R s0 c.hrun c.hCL rfl hk _ h0 (ghashFrom_eq _ _ _ n hn) c.hxl c.hm f1 f2

theorem finishF (c : Call pl ex x R s0) {r : BitVec 5 → BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} (hk : Keep s0 (s0.regs.regs 0#5) r v) (n : Nat)
    (hn : x.2.2.2.2.length = 16 * n)
    (h0 : v 0#5 = Yk x.2.2.1 (Sp80038D.blockOfBytes x.2.2.2.1) x.2.2.2.2 n) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 0x397c) r s0.sp ps s0.mem v)
      (Goal pl x R s0) := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.PMULL] cpu := HasBits.h
  refine seg_f pl ex c.hP c.hrun c.hCL (fun r' v' ps' h => ?_)
  obtain ⟨e0, er, ev⟩ := h
  refine finish_at c (hk.trans er ev (fun j hj => hj)) n hn (e0.trans (by rw [h0]))
    0x3984 (f_3984 c.hP c.hCL) (fun m hm => f_3988 c.hP hm)

theorem finishR (c : Call pl ex x R s0) {r : BitVec 5 → BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} (hk : Keep s0 (s0.regs.regs 0#5) r v) (n : Nat)
    (hn : x.2.2.2.2.length = 16 * n) (h19 : v 19#5 = eC2)
    (h0 : AesGcmGh.red (v 0#5) (v 2#5) (v 1#5) =
      Yk x.2.2.1 (Sp80038D.blockOfBytes x.2.2.2.1) x.2.2.2.2 n) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 0x3c94) r s0.sp ps s0.mem v)
      (Goal pl x R s0) := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.PMULL] cpu := HasBits.h
  refine seg_r pl ex c.hP c.hrun c.hCL h19 (fun r' v' ps' h => ?_)
  obtain ⟨e0, er, ev⟩ := h
  refine finish_at c (hk.trans er ev (fun j hj => hj)) n hn (e0.trans (by rw [h0]))
    0x3ccc (f_3ccc c.hP c.hCL) (fun m hm => f_3cd0 c.hP hm)

end

end AesGcmGhAllX

end
end

section
section
/-! # `gcm_ghash_v8`: the two-block path and the four-block loop -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmGhAllX

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]
open AesGcmDebian (leBytes)

section
variable {pl : Placement} {ex : String → Option (State → State)}
  {x : Bool × Bool × BitVec 128 × List (BitVec 8) × List (BitVec 8)} {R : SepProp} {s0 : State}

theorem ad32 (a : BitVec 64) : a + 16#64 + 16#64 = a + 32#64 := by
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
theorem ad64' (a : BitVec 64) : a + 48#64 + 16#64 = a + 64#64 := by
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
theorem ad80 (a : BitVec 64) : a + 48#64 + 16#64 + 16#64 = a + 80#64 := by
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem bback (b : BitVec 64) :
    b + BitVec.ofNat 64 15076 + 0xffffffffffffff3c#64 = b + BitVec.ofNat 64 14880 := by
  rw [BitVec.add_assoc, show BitVec.ofNat 64 15076 + (0xffffffffffffff3c#64 : BitVec 64) =
    BitVec.ofNat 64 14880 by decide]

theorem xi_read (c : Call pl ex x R s0) : blk (s0.mem.read128 (s0.regs.regs 0#5)) = (Sp80038D.blockOfBytes x.2.2.2.1) := by
  have h := blk_read c.hX 0 (by have := c.hxl; omega)
  rw [show (s0.regs.regs 0#5) + BitVec.ofNat 64 0 = (s0.regs.regs 0#5) by simp] at h
  rw [h, List.drop_zero, List.take_of_length_le (by have := c.hxl; omega)]

theorem start_short (c : Call pl ex x R s0) (hshort : x.2.2.2.2.length < 64)
    (Q : State → Prop)
    (h : ∀ ps, Reach cpu (P pl ex)
      (mkS s0 (pl.base + BitVec.ofNat 64 0x382c) s0.regs.regs s0.sp ps s0.mem s0.vregs.regs) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 0x3820) s0.regs.regs s0.sp s0.pstate
      s0.mem s0.vregs.regs) Q := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.PMULL] cpu := HasBits.h
  refine st c.hrun (f_3820 c.hP c.hCL) (ex_hint _) ?_
  refine st c.hrun (f_3824 c.hP c.hCL) (ex_cmp_imm 0x03#5 (by decide) 0x040#12) ?_
  refine stj (k' := 0x382c) c.hrun (f_3828 c.hP c.hCL)
    ((ex_bcond_false _ _ (by
      show ¬ (AddWithCarry64 (s0.regs.regs 3#5) (~~~(0x040#12).zeroExtend 64) true).2.c = true
      rw [c_eq, show ((0x040#12).zeroExtend 64 : BitVec 64).toNat = 64 by decide]
      have := c.hlen; simp; omega)).trans (by rw [pc4])) (h _)

theorem short_ok (c : Call pl ex x R s0) (hshort : x.2.2.2.2.length < 64) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 0x3820) s0.regs.regs s0.sp s0.pstate
      s0.mem s0.vregs.regs) (Goal pl x R s0) := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.PMULL] cpu := HasBits.h
  have tab := tab_of c.hT
  have h16 := c.h16
  have hmod := c.hmod
  obtain ⟨n, hn⟩ : ∃ n, x.2.2.2.2.length = 16 * n := ⟨x.2.2.2.2.length / 16, by omega⟩
  have hn3 : (s0.regs.regs 3#5) = BitVec.ofNat 64 (16 * n) := by
    apply BitVec.eq_of_toNat_eq
    rw [c.hlen, hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have keep0 : Keep s0 (s0.regs.regs 0#5) s0.regs.regs s0.vregs.regs := ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  refine start_short c hshort _ (fun ps => ?_)
  refine seg_s0 pl ex c.hP c.hrun c.hCL (by simpa using canRead_slice c.hX 0 16 (by have := c.hxl; omega))
    (by simpa using tab.c 0 32 (by omega)) (tab.c 32 16 (by omega))
    (by simpa using canRead_slice c.hM 0 16 (by omega)) (fun r v ps h => ?_)
  obtain ⟨v0, v16, v3, v19, v20, v21, v22, r2, r3, r12, hc, hz, rk, vk⟩ := h
  have k1 : Keep s0 (s0.regs.regs 0#5) r v := keep0.trans rk vk (fun j hj => hj)
  have e0 : v 0#5 = (Sp80038D.blockOfBytes x.2.2.2.1) := v0.trans (xi_read c)
  have C0 : blk (s0.mem.read128 (s0.regs.regs 2#5)) = Cb x.2.2.2.2 0 :=
    blk_msg' c.hM 0 (by omega) (by simp)
  have e20 : v 20#5 = T x.2.2.1 1 := v20.trans tab.t0
  have e21 : v 21#5 = mid x.2.2.1 1 := v21.trans tab.t1
  have e22 : v 22#5 = T x.2.2.1 2 := v22.trans tab.t2
  have hn14 : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hn14 with h1 | h1 | h1
  · -- one block
    subst h1
    have hr3 : r 3#5 = 16#64 - 32#64 := by rw [r3, hn3]
    refine stj (k' := 0x3930) c.hrun (f_3860 c.hP c.hCL)
      ((ex_bcond_true _ _ (by
        show (!ps.c) = true
        rw [hc, hn3]; decide)).trans
        (by rw [show (0x00000000000000d0#64 : BitVec 64) = BitVec.ofNat 64 208 from rfl, pc_add])) ?_
    refine seg_t pl ex c.hP c.hrun c.hCL x.2.2.1 (Cb x.2.2.2.2 0) v19 e20 e21 (v3.trans C0)
      (by rw [v16, rev_eq, C0]) (fun r' v' ps' h => ?_)
    obtain ⟨o0, rk', vk'⟩ := h
    refine finishF c (k1.trans rk' vk' (fun j hj => List.mem_append_left _ hj)) 1 hn ?_
    rw [o0, e0, Yk_1]; rfl
  all_goals
    refine st c.hrun (f_3860 c.hP c.hCL)
      (ex_bcond_false _ _ (by
        show ¬ (!ps.c) = true
        rw [hc, hn3, h1]; decide)) ?_
    have hlt : (r 3#5).toNat < 32 := by rw [r3, hn3, h1]; decide
    have a2 : r 2#5 = (s0.regs.regs 2#5) + BitVec.ofNat 64 16 := r2
  · -- two blocks
    have a12 : r 12#5 = 0#64 := by rw [r12, hz, hn3, h1]; rfl
    have a2' : r 2#5 + r 12#5 = (s0.regs.regs 2#5) + BitVec.ofNat 64 16 := by rw [a12, BitVec.add_zero, a2]
    refine seg_pl pl ex c.hP c.hrun c.hCL x.2.2.1 v19 e20 e21 e22 hlt
      (read_msg c.hM 16 16 (by omega) a2) (read_msg c.hM 16 16 (by omega) a2')
      (fun r' v' ps' h => ?_)
    obtain ⟨o0, o16, o3, o19, o3r, oz, o0r, rk', vk'⟩ := h
    have k2 : Keep s0 (s0.regs.regs 0#5) r' v' := k1.trans rk' vk' (fun j hj => List.mem_append_left _ hj)
    have C1 : blk (s0.mem.read128 (r 2#5)) = Cb x.2.2.2.2 1 := blk_msg' c.hM 1 (by omega) a2
    refine stj (k' := 0x397c) c.hrun (f_392c c.hP c.hCL)
      ((ex_bcond_true _ _ (by
        show ps'.z = true
        rw [oz, r3, hn3, h1]; decide)).trans
        (by rw [show (0x0000000000000050#64 : BitVec 64) = BitVec.ofNat 64 80 from rfl, pc_add])) ?_
    refine finishF c k2 2 (h1 ▸ hn) ?_
    rw [o0, e0, v3, C0, C1, Yk_2]; rfl
  · -- three blocks
    have a12 : r 12#5 = 16#64 := by rw [r12, hz, hn3, h1]; rfl
    have a2' : r 2#5 + r 12#5 = (s0.regs.regs 2#5) + BitVec.ofNat 64 32 := by rw [a12, a2, off16]
    refine seg_pl pl ex c.hP c.hrun c.hCL x.2.2.1 v19 e20 e21 e22 hlt
      (read_msg c.hM 16 16 (by omega) a2) (read_msg c.hM 32 16 (by omega) a2')
      (fun r' v' ps' h => ?_)
    obtain ⟨o0, o16, o3, o19, o3r, oz, o0r, rk', vk'⟩ := h
    have k2 : Keep s0 (s0.regs.regs 0#5) r' v' := k1.trans rk' vk' (fun j hj => List.mem_append_left _ hj)
    have C1 : blk (s0.mem.read128 (r 2#5)) = Cb x.2.2.2.2 1 := blk_msg' c.hM 1 (by omega) a2
    have C2 : blk (s0.mem.read128 (r 2#5 + r 12#5)) = Cb x.2.2.2.2 2 := blk_msg' c.hM 2 (by omega) a2'
    refine st c.hrun (f_392c c.hP c.hCL)
      (ex_bcond_false _ _ (by
        show ¬ ps'.z = true
        rw [oz, r3, hn3, h1]; decide)) ?_
    have w19 : v' 19#5 = eC2 := o19.trans v19
    have w20 : v' 20#5 = T x.2.2.1 1 := (vk' 20#5 (by simp)).trans e20
    have w21 : v' 21#5 = mid x.2.2.1 1 := (vk' 21#5 (by simp)).trans e21
    refine seg_t pl ex c.hP c.hrun c.hCL x.2.2.1 (Cb x.2.2.2.2 2) w19 w20 w21 (o3.trans C2)
      (by rw [o16, rev_eq, C2]) (fun r'' v'' ps'' h => ?_)
    obtain ⟨q0, rk'', vk''⟩ := h
    refine finishF c (k2.trans rk'' vk'' (fun j hj => List.mem_append_left _ hj)) 3 (h1 ▸ hn) ?_
    rw [q0, o0, e0, v3, C0, C1, Yk_3]
    rfl

/-! ## The four-block loop -/

structure LoopInv (x : Bool × Bool × BitVec 128 × List (BitVec 8) × List (BitVec 8)) (s0 : State)
    (k : Nat) (r : BitVec 5 → BitVec 64) (v : BitVec 5 → BitVec 128) : Prop where
  keep : Keep s0 (s0.regs.regs 0#5) r v
  r2 : r 2#5 = s0.regs.regs 2#5 + BitVec.ofNat 64 (16 * (k + 4))
  r3 : r 3#5 = s0.regs.regs 3#5 - BitVec.ofNat 64 (16 * (k + 8))
  v19 : v 19#5 = eC2
  v20 : v 20#5 = T x.2.2.1 1
  v21 : v 21#5 = mid x.2.2.1 1
  v22 : v 22#5 = T x.2.2.1 2
  v26 : v 26#5 = T x.2.2.1 3
  v27 : v 27#5 = mid x.2.2.1 2
  v28 : v 28#5 = T x.2.2.1 4
  v0 : v 0#5 = lo (Yk x.2.2.1 (Sp80038D.blockOfBytes x.2.2.2.1) x.2.2.2.2 k) ++
    hi (Yk x.2.2.1 (Sp80038D.blockOfBytes x.2.2.2.1) x.2.2.2.2 k)
  v4 : v 4#5 = lo (Cb x.2.2.2.2 k) ++ hi (Cb x.2.2.2.2 k)
  acc : AesGcmGh.K (v 29#5) (v 31#5) (v 30#5) =
    clmul (Cb x.2.2.2.2 (k + 1)) (T x.2.2.1 3) ^^^ clmul (Cb x.2.2.2.2 (k + 2)) (T x.2.2.1 2) ^^^
      clmul (Cb x.2.2.2.2 (k + 3)) (T x.2.2.1 1)

theorem sub_toNat {a : BitVec 64} {y : Nat} (h : y ≤ a.toNat) :
    (a - BitVec.ofNat 64 y).toNat = a.toNat - y := by
  have := a.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show y < 2 ^ 64 by omega)]
  omega

theorem exit_ok (c : Call pl ex x R s0) (n k : Nat) (hn : x.2.2.2.2.length = 16 * n)
    (hk4 : k + 4 ≤ n) (hk8 : n < k + 8) {r : BitVec 5 → BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} (I : LoopInv x s0 k r v) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 0x3ae8) r s0.sp ps s0.mem v)
      (Goal pl x R s0) := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.PMULL] cpu := HasBits.h
  refine seg_c pl ex c.hP c.hrun c.hCL x.2.2.1 I.v19 I.v20 I.v21 I.v22 I.v26 I.v27 I.v28
    _ _ _ _ _ I.v0 I.v4 I.acc (fun r' v' ps' h => ?_)
  obtain ⟨o, o2, o3, oz, o0r, rk, vk⟩ := h
  rw [← Yk_4] at o
  have k1 : Keep s0 (s0.regs.regs 0#5) r' v' := I.keep.trans rk vk (fun j hj => List.mem_append_left _ hj)
  have hlt : x.2.2.2.2.length < 2 ^ 64 := c.hlen ▸ (s0.regs.regs 3#5).isLt
  have e3 : r' 3#5 = BitVec.ofNat 64 (16 * (n - k - 4)) := by
    rw [o3, I.r3]
    have : (s0.regs.regs 3#5) = BitVec.ofNat 64 (16 * n) := by
      apply BitVec.eq_of_toNat_eq
      rw [c.hlen, hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [this, show 16 * n = 16 * (n - k - 4) + (16 * (k + 4)) by omega,
      show 16 * (k + 8) = 16 * (k + 4) + 64 by omega, BitVec.ofNat_add, BitVec.ofNat_add,
      show BitVec.ofNat 64 64 = (64#64 : BitVec 64) from rfl]
    generalize BitVec.ofNat 64 (16 * (n - k - 4)) = a
    generalize BitVec.ofNat 64 (16 * (k + 4)) = b
    have : ∀ a b c : BitVec 64, a + b - (b + c) + c = a := by
      intro a b c
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub]
      have := a.isLt; have := b.isLt; have := c.isLt
      omega
    exact this a b 64#64
  have w19 : v' 19#5 = eC2 := (vk 19#5 (by simp)).trans I.v19
  have w20 : v' 20#5 = T x.2.2.1 1 := (vk 20#5 (by simp)).trans I.v20
  have w21 : v' 21#5 = mid x.2.2.1 1 := (vk 21#5 (by simp)).trans I.v21
  have w22 : v' 22#5 = T x.2.2.1 2 := (vk 22#5 (by simp)).trans I.v22
  have w26 : v' 26#5 = T x.2.2.1 3 := (vk 26#5 (by simp)).trans I.v26
  have w27 : v' 27#5 = mid x.2.2.1 2 := (vk 27#5 (by simp)).trans I.v27
  have a2 : r' 2#5 = (s0.regs.regs 2#5) + BitVec.ofNat 64 (16 * (k + 4)) := o2.trans I.r2
  have hnk : n - k - 4 = 0 ∨ n - k - 4 = 1 ∨ n - k - 4 = 2 ∨ n - k - 4 = 3 := by omega
  rcases hnk with h0 | h0
  · refine stj (k' := 0x3c94) c.hrun (f_3b10 c.hP c.hCL)
      ((ex_bcond_true _ _ (by
        show ps'.z = true
        rw [oz, ← o3, e3, h0]; decide)).trans
        (by rw [show (0x0000000000000184#64 : BitVec 64) = BitVec.ofNat 64 388 from rfl, pc_add])) ?_
    refine finishR c k1 n hn w19 ?_
    rw [o, show k + 4 = n by omega]
  refine st c.hrun (f_3b10 c.hP c.hCL)
    (ex_bcond_false _ _ (by
      show ¬ ps'.z = true
      rw [oz, ← o3, e3]
      rcases h0 with h | h | h <;> rw [h] <;> decide)) ?_
  refine st c.hrun (f_3b14 c.hP c.hCL) (ex_cmp_imm 0x03#5 (by decide) 0x020#12) ?_
  have z32 : ((0x020#12).zeroExtend 64 : BitVec 64) = 32#64 := by decide
  rcases h0 with h1 | h1 | h1
  · refine stj (k' := 0x3c40) c.hrun (f_3b18 c.hP c.hCL)
      ((ex_bcond_true _ _ (by
        show (!(AddWithCarry64 (r' 3#5) (~~~(0x020#12).zeroExtend 64) true).2.c) = true
        rw [c_eq, e3, h1]; decide)).trans
        (by rw [show (0x0000000000000128#64 : BitVec 64) = BitVec.ofNat 64 296 from rfl, pc_add])) ?_
    refine seg_d1 pl ex c.hP c.hrun c.hCL x.2.2.1 w19 w20 w21 w22 w26 w27 _ o
      (read_msg c.hM _ 16 (by omega) a2) (fun r'' v'' ps'' h => ?_)
    obtain ⟨q, rk', vk'⟩ := h
    refine finishR c (k1.trans rk' vk' (fun j hj => List.mem_append_left _ hj)) n hn
      ((vk' 19#5 (by simp)).trans w19) ?_
    rw [q, blk_msg' c.hM (k + 4) (by omega) a2, ← Yk_1, show k + 4 + 1 = n by omega]
  all_goals
    refine st c.hrun (f_3b18 c.hP c.hCL)
      (ex_bcond_false _ _ (by
        show ¬ (!(AddWithCarry64 (r' 3#5) (~~~(0x020#12).zeroExtend 64) true).2.c) = true
        rw [c_eq, e3, h1]; decide)) ?_
    have a16 : r' 2#5 + 16#64 = (s0.regs.regs 2#5) + BitVec.ofNat 64 (16 * (k + 4 + 1)) := by
      rw [a2, off16]; congr 2
  · refine stj (k' := 0x3bc0) c.hrun (f_3b1c c.hP c.hCL)
      ((ex_bcond_true _ _ (by
        show (AddWithCarry64 (r' 3#5) (~~~(0x020#12).zeroExtend 64) true).2.z = true
        rw [res_eq, e3, h1]; decide)).trans
        (by rw [show (0x00000000000000a4#64 : BitVec 64) = BitVec.ofNat 64 164 from rfl, pc_add])) ?_
    refine seg_d2 pl ex c.hP c.hrun c.hCL x.2.2.1 w19 w20 w21 w22 w26 w27 _ o
      (read_msg c.hM _ 32 (by omega) a2) (fun r'' v'' ps'' h => ?_)
    obtain ⟨q, rk', vk'⟩ := h
    refine finishR c (k1.trans rk' vk' (fun j hj => List.mem_append_left _ hj)) n hn
      ((vk' 19#5 (by simp)).trans w19) ?_
    rw [q, blk_msg' c.hM (k + 4) (by omega) a2, blk_msg' c.hM (k + 4 + 1) (by omega) a16,
      ← Yk_2, show k + 4 + 2 = n by omega]
  · refine st c.hrun (f_3b1c c.hP c.hCL)
      (ex_bcond_false _ _ (by
        show ¬ (AddWithCarry64 (r' 3#5) (~~~(0x020#12).zeroExtend 64) true).2.z = true
        rw [res_eq, e3, h1]; decide)) ?_
    have a32 : r' 2#5 + 16#64 + 16#64 = (s0.regs.regs 2#5) + BitVec.ofNat 64 (16 * (k + 4 + 2)) := by
      rw [a16, off16]; congr 2
    refine seg_d3 pl ex c.hP c.hrun c.hCL x.2.2.1 w19 w20 w21 w22 w26 w27 _ o
      (read_msg c.hM _ 48 (by omega) a2) (fun r'' v'' ps'' h => ?_)
    obtain ⟨q, rk', vk'⟩ := h
    refine finishR c (k1.trans rk' vk' (fun j hj => List.mem_append_left _ hj)) n hn
      ((vk' 19#5 (by simp)).trans w19) ?_
    rw [q, blk_msg' c.hM (k + 4) (by omega) a2, blk_msg' c.hM (k + 4 + 1) (by omega) a16,
      blk_msg' c.hM (k + 4 + 2) (by omega) a32, ← Yk_3, show k + 4 + 3 = n by omega]

theorem msg_regs (c : Call pl ex x R s0) {a : BitVec 64} {k : Nat}
    (ha : a = (s0.regs.regs 2#5) + BitVec.ofNat 64 (16 * (k + 4))) (j : Nat) (hj : 16 * (k + 4 + j) + 16 ≤ x.2.2.2.2.length)
    {a' : BitVec 64} (ha' : a' = a + BitVec.ofNat 64 (16 * j)) :
    blk (s0.mem.read128 a') = Cb x.2.2.2.2 (k + 4 + j) := by
  refine blk_msg' c.hM _ hj ?_
  rw [ha', ha, add_add_ofNat]; congr 2; omega

theorem loop_ok (c : Call pl ex x R s0) (n : Nat) (hn : x.2.2.2.2.length = 16 * n) :
    ∀ d k, n - k = d → k + 8 ≤ n → ∀ (r : BitVec 5 → BitVec 64) (ps : PState)
      (v : BitVec 5 → BitVec 128), LoopInv x s0 k r v →
      Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 0x3a20) r s0.sp ps s0.mem v)
        (Goal pl x R s0) := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.PMULL] cpu := HasBits.h
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro k hd hk r ps v I
    refine seg_b pl ex c.hP c.hrun c.hCL x.2.2.1 I.v19 I.v20 I.v21 I.v22 I.v26 I.v27 I.v28
      _ _ _ _ _ I.v0 I.v4 I.acc (read_msg c.hM _ 64 (by omega) I.r2) (fun r' v' ps' h => ?_)
    obtain ⟨o0, o4, oacc, o2, o3, oc, o0r, rk, vk⟩ := h
    rw [← Yk_4] at o0
    have hlt : x.2.2.2.2.length < 2 ^ 64 := c.hlen ▸ (s0.regs.regs 3#5).isLt
    have hl3 : ((s0.regs.regs 3#5)).toNat = 16 * n := c.hlen.trans hn
    have b1 : blk (s0.mem.read128 (r 2#5)) = Cb x.2.2.2.2 (k + 4) :=
      blk_msg' c.hM (k + 4) (by omega) I.r2
    have b2 : blk (s0.mem.read128 (r 2#5 + 16#64)) = Cb x.2.2.2.2 (k + 4 + 1) :=
      msg_regs c I.r2 1 (by omega) rfl
    have b3 : blk (s0.mem.read128 (r 2#5 + 16#64 + 16#64)) = Cb x.2.2.2.2 (k + 4 + 2) :=
      msg_regs c I.r2 2 (by omega) (by simp only [BitVec.add_assoc]; rfl)
    have b4 : blk (s0.mem.read128 (r 2#5 + 16#64 + 16#64 + 16#64)) = Cb x.2.2.2.2 (k + 4 + 3) :=
      msg_regs c I.r2 3 (by omega) (by simp only [BitVec.add_assoc]; rfl)
    have I' : LoopInv x s0 (k + 4) r' v' := by
      refine ⟨I.keep.trans rk vk (fun j hj => List.mem_append_left _ hj), ?_, ?_,
        (vk 19#5 (by simp)).trans I.v19, (vk 20#5 (by simp)).trans I.v20,
        (vk 21#5 (by simp)).trans I.v21, (vk 22#5 (by simp)).trans I.v22,
        (vk 26#5 (by simp)).trans I.v26, (vk 27#5 (by simp)).trans I.v27,
        (vk 28#5 (by simp)).trans I.v28, o0, by rw [o4, rev_eq, b1], by rw [oacc, b2, b3, b4]⟩
      · rw [o2, I.r2, show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, add_add_ofNat]
        congr 2
      · rw [o3, I.r3, show 16 * (k + 4 + 8) = 16 * (k + 8) + 64 by omega, BitVec.ofNat_add]
        exact BitVec.sub_sub _ _ _
    have e3 : (r 3#5).toNat = 16 * n - 16 * (k + 8) := by
      rw [I.r3, sub_toNat (by omega), hl3]
    have cs : ps'.c = decide (k + 12 ≤ n) := by
      rw [oc, e3]; congr 1; apply propext; omega
    by_cases hmore : k + 12 ≤ n
    · refine stj (k' := 0x3a20) c.hrun (f_3ae4 c.hP c.hCL)
        ((ex_bcond_true _ _ (by
          show ps'.c = true
          rw [cs]; exact decide_eq_true hmore)).trans (by rw [bback])) ?_
      exact ih (n - (k + 4)) (by omega) (k + 4) rfl (by omega) r' ps' v' I'
    · refine st c.hrun (f_3ae4 c.hP c.hCL)
        (ex_bcond_false _ _ (by
          show ¬ ps'.c = true
          rw [cs]; simpa using hmore)) ?_
      exact exit_ok c n (k + 4) hn (by omega) (by omega) I'

theorem long_ok (c : Call pl ex x R s0) (hlong : 64 ≤ x.2.2.2.2.length) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 0x3820) s0.regs.regs s0.sp s0.pstate
      s0.mem s0.vregs.regs) (Goal pl x R s0) := by
  have _hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.PMULL] cpu := HasBits.h
  have tab := tab_of c.hT
  have hmod := c.hmod
  obtain ⟨n, hn⟩ : ∃ n, x.2.2.2.2.length = 16 * n := ⟨x.2.2.2.2.length / 16, by omega⟩
  have hl3 : ((s0.regs.regs 3#5)).toNat = 16 * n := c.hlen.trans hn
  have keep0 : Keep s0 (s0.regs.regs 0#5) s0.regs.regs s0.vregs.regs := ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  refine st c.hrun (f_3820 c.hP c.hCL) (ex_hint _) ?_
  refine st c.hrun (f_3824 c.hP c.hCL) (ex_cmp_imm 0x03#5 (by decide) 0x040#12) ?_
  refine stj (k' := 0x3990) c.hrun (f_3828 c.hP c.hCL)
    ((ex_bcond_true _ _ (by
      show (AddWithCarry64 (s0.regs.regs 3#5) (~~~(0x040#12).zeroExtend 64) true).2.c = true
      rw [c_eq, show ((0x040#12).zeroExtend 64 : BitVec 64).toNat = 64 by decide]
      simp; omega)).trans
      (by rw [show (0x0000000000000168#64 : BitVec 64) = BitVec.ofNat 64 360 from rfl, pc_add])) ?_
  refine seg_a pl ex c.hP c.hrun c.hCL x.2.2.1
    (by simpa using canRead_slice c.hX 0 16 (by have := c.hxl; omega))
    (by simpa using tab.c 0 48 (by omega)) (tab.c 48 48 (by omega))
    (by simpa using canRead_slice c.hM 0 64 (by omega))
    tab.t0 tab.t1 (by rw [ad32]; exact tab.t2) tab.t3 (by rw [ad64']; exact tab.t4)
    (by rw [ad80]; exact tab.t5) (fun r v ps h => ?_)
  obtain ⟨o0, o4, o19, o20, o21, o22, o26, o27, o28, oacc, o2, o3, oc, o0r, rk, vk⟩ := h
  have b0 : blk (s0.mem.read128 (s0.regs.regs 2#5)) = Cb x.2.2.2.2 0 := blk_msg' c.hM 0 (by omega) (by simp)
  have b1 : blk (s0.mem.read128 ((s0.regs.regs 2#5) + 16#64)) = Cb x.2.2.2.2 1 := blk_msg' c.hM 1 (by omega) rfl
  have b2 : blk (s0.mem.read128 ((s0.regs.regs 2#5) + 16#64 + 16#64)) = Cb x.2.2.2.2 2 :=
    blk_msg' c.hM 2 (by omega) (by rw [ad32])
  have b3 : blk (s0.mem.read128 ((s0.regs.regs 2#5) + 16#64 + 16#64 + 16#64)) = Cb x.2.2.2.2 3 :=
    blk_msg' c.hM 3 (by omega) (by rw [ad32, BitVec.add_assoc]; rfl)
  have I : LoopInv x s0 0 r v := by
    refine ⟨keep0.trans rk vk (fun j hj => hj), o2, o3, o19, o20, o21, o22, o26, o27, o28, ?_,
      by rw [o4, rev_eq, b0], by rw [oacc, b1, b2, b3]⟩
    rw [o0, rev_eq, xi_read c]; rfl
  have cs : ps.c = decide (8 ≤ n) := by
    rw [oc, hl3]; congr 1; apply propext; omega
  by_cases h8 : 8 ≤ n
  · refine st c.hrun (f_3a14 c.hP c.hCL)
      (ex_bcond_false _ _ (by
        show ¬ (!ps.c) = true
        rw [cs, decide_eq_true h8]; decide)) ?_
    refine stj (k' := 0x3a20) c.hrun (f_3a18 c.hP c.hCL)
      ((ex_b _).trans
        (by rw [show (0x0000000000000008#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, pc_add])) ?_
    exact loop_ok c n hn n 0 rfl (by omega) _ _ _ I
  · refine stj (k' := 0x3ae8) c.hrun (f_3a14 c.hP c.hCL)
      ((ex_bcond_true _ _ (by
        show (!ps.c) = true
        rw [cs, decide_eq_false h8]; decide)).trans
        (by rw [show (0x00000000000000d4#64 : BitVec 64) = BitVec.ofNat 64 212 from rfl, pc_add])) ?_
    exact exit_ok c n 0 hn (by omega) (by omega) I

end

end AesGcmGhAllX

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmGhAllX

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]

theorem ghash_exported : "gcm_ghash_v8" ∈ opensslDebianAesGcmAllLib.exports := by
  unfold opensslDebianAesGcmAllLib; decide +kernel

theorem ghash_symbol : "gcm_ghash_v8" ∈ opensslDebianAesGcmAllText.symbols.map Prod.fst := by
  unfold opensslDebianAesGcmAllText; decide +kernel

theorem ghash_addr : lookup "gcm_ghash_v8" opensslDebianAesGcmAllText.symbols = some 14368 := by
  unfold opensslDebianAesGcmAllText; decide +kernel

theorem hasBits_of_reqPmull {cpu : V2.Cpu} (h : ReqPmull cpu) :
    CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.PMULL] cpu := by
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  exacts [h.1.1, h.1.2, h.2]

omit [HasBits cpu] in
theorem publicOk_gcm_ghash_v8_dev : publicOk "gcm_ghash_v8" (onCpu ReqPmull ghashSpec) := by
  refine publicOk_of 14368 ghash_exported ghash_addr ghash_symbol ?_
  intro cpu pl ex hE x R s0 hpc hrun hpre0 _ hCL
  have h0 : s0.mem ⊨ ⌜ReqPmull cpu⌝ ∗ (ghashSpec.pre x s0 ∗ roData pl ∗ R) :=
    Satisfies.of_eq hpre0 (by simp only [onCpu, withPure, sepConj_assoc])
  obtain ⟨hreq, hpre⟩ := sat_pure_sep.mp h0
  haveI : HasBits cpu := ⟨hasBits_of_reqPmull hreq⟩
  have hP := placeable hE
  obtain ⟨roH, roI, H, xi, msg⟩ := x
  have hpre' : s0.mem ⊨ ⌜xi.length = 16 ∧ (s0.regs.regs 3#5).toNat = msg.length ∧
      16 ≤ msg.length ∧ msg.length % 16 = 0⌝ ∗ ((s0.regs.regs 0#5 ↦ₛ xi) ∗
      (bytesIn roH (s0.regs.regs 1#5) (htable H) ∗
        (bytesIn roI (s0.regs.regs 2#5) msg ∗ (roData pl ∗ R)))) :=
    Satisfies.of_eq hpre (by
      show _ = _
      simp only [ghashSpec, show s0.readReg64 .x0 = s0.regs.regs 0#5 from rfl,
        show s0.readReg64 .x1 = s0.regs.regs 1#5 from rfl,
        show s0.readReg64 .x2 = s0.regs.regs 2#5 from rfl,
        show s0.readReg64 .x3 = s0.regs.regs 3#5 from rfl]
      ac_rfl)
  obtain ⟨⟨hxl, hlen, h16, hmod⟩, hm⟩ := sat_pure_sep.mp hpre'
  have hX : Readable s0.mem (s0.regs.regs 0#5) xi :=
    readable_of_rw (F := bytesIn roH (s0.regs.regs 1#5) (htable H) ∗
      (bytesIn roI (s0.regs.regs 2#5) msg ∗ (roData pl ∗ R))) hm
  have hT : Readable s0.mem (s0.regs.regs 1#5) (htable H) :=
    readable_of_bytesIn (ro := roH) (F := (s0.regs.regs 0#5 ↦ₛ xi) ∗
      (bytesIn roI (s0.regs.regs 2#5) msg ∗ (roData pl ∗ R)))
      (Satisfies.of_eq hm (by ac_rfl))
  have hM : Readable s0.mem (s0.regs.regs 2#5) msg :=
    readable_of_bytesIn (ro := roI) (F := (s0.regs.regs 0#5 ↦ₛ xi) ∗
      (bytesIn roH (s0.regs.regs 1#5) (htable H) ∗ (roData pl ∗ R)))
      (Satisfies.of_eq hm (by ac_rfl))
  have c : Call pl ex (roH, roI, H, xi, msg) R s0 :=
    ⟨hP, hrun, hCL, hxl, hlen, h16, hmod, hX, hT, hM, hm⟩
  show Reach cpu (P pl ex) s0 (Goal pl (roH, roI, H, xi, msg) R s0)
  refine Reach.congr (mkS_self s0) ?_
  rw [hpc]
  by_cases hs : msg.length < 64
  · exact short_ok c hs
  · exact long_ok c (by show 64 ≤ msg.length; omega)

end AesGcmGhAllX

end
end

section
open AesGcmDebianAll

theorem solution :
    publicOk "gcm_ghash_v8" (onCpu ReqPmull AesGcmDebian.ghashSpec) := by
  apply AesGcmGhAllX.publicOk_gcm_ghash_v8_dev <;> assumption

end
