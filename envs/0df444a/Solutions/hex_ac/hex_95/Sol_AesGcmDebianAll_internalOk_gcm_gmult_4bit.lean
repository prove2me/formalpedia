-- Prove2me | solution 1 for AesGcmDebianAll.internalOk_gcm_gmult_4bit
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:31:40.64609+00:00
-- url     : https://prove2.me/submissions/6bdc147e-573e-42e0-bd0f-74a8ce3693a1

import Definitions.hex_6f.hex_9e.Def_AesGcmDebianAll_Math
import Definitions.hex_20.hex_68.Def_AesGcmDebianAll_PlacedObj
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Conv
import Mathlib.Data.List.Induction
import Theorems.hex_3c.hex_dc.Thm_AesGcmDebianAll_gmult4Ref_table4_eq_mul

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

/-- Register reads of the entry state, as `mkS` sees them. -/
theorem readGpr_eq (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.regs i := by
  simp [State.readReg64, RegFile.read, h]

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

theorem cpuHas_nil (cpu : V2.Cpu) : CpuHas [] cpu := fun _ h => nomatch h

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

theorem V2steps_trans' {cpu : V2.Cpu} {p : Program} {a b c : State}
    (h1 : V2.Steps V2.isa cpu p a b) (h2 : V2.Steps V2.isa cpu p b c) : V2.Steps V2.isa cpu p a c := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact V2.Steps.step h (ih h2)

theorem Reach.done {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} (h : Q s) :
    Reach cpu p s Q :=
  ⟨s, V2.Steps.refl s, h⟩

theorem Reach.exec {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i) (hg : Gate cpu i)
    (h : Reach cpu p (execInstWithSvc (evalSvc p.svc) i s) Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, hq⟩ := h
  exact ⟨sf, V2.Steps.step (v2_step_of_gate hrun hf hg) hst2, hq⟩

theorem Reach.steps {cpu : V2.Cpu} {p : Program} {s s' : State} {Q : State → Prop}
    (h2 : V2.Steps V2.isa cpu p s s')
    (h : Reach cpu p s' Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, hq⟩ := h
  exact ⟨sf, V2steps_trans' h2 hst2, hq⟩

theorem Reach.mono {cpu : V2.Cpu} {p : Program} {s : State} {Q Q' : State → Prop}
    (h : Reach cpu p s Q) (hq : ∀ s, Q s → Q' s) : Reach cpu p s Q' := by
  obtain ⟨sf, hst2, h⟩ := h; exact ⟨sf, hst2, hq _ h⟩

theorem Reach.trans {cpu : V2.Cpu} {p : Program} {s : State} {M Q : State → Prop}
    (h : Reach cpu p s M) (hq : ∀ s, M s → Reach cpu p s Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, h⟩ := h; exact Reach.steps hst2 (hq _ h)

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

abbrev T : CodeBlock := opensslDebianAesGcmAllText

theorem lib_text : opensslDebianAesGcmAllLib.text = opensslDebianAesGcmAllText := by
  unfold opensslDebianAesGcmAllLib; rfl

theorem text_code : opensslDebianAesGcmAllText.code = opensslDebianAesGcmAllPlacedCode := by
  unfold opensslDebianAesGcmAllText; rfl

theorem code_length : opensslDebianAesGcmAllPlacedCode.length = 79792 := by decide +kernel

theorem text_length : opensslDebianAesGcmAllLib.text.code.length = 79792 := by
  rw [lib_text, text_code, code_length]

theorem text_align : opensslDebianAesGcmAllText.align = 32 := by unfold opensslDebianAesGcmAllText; rfl

theorem text_weak : opensslDebianAesGcmAllText.weakRefs = [] := by unfold opensslDebianAesGcmAllText; rfl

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

theorem ex_stp64_gpr (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5)
    (off : BitVec 64) (hw1 : m.canWrite (r n + off) 8 = true)
    (hw2 : m.canWrite (r n + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 (.gpr a) (.gpr b) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps
        ((m.write64 (r n + off) (r a)).write64 (r n + off + 8#64) (r b)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw1, hw2, ha, hb, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_ldr64_gpr (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 8 = true) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr a) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r a (m.read64 (r n + off))) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ha, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_mov (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr n) .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n)) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift64, hd, hn]

theorem ex_add_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd, hn]

theorem ex_sub_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub, hd, hn]

theorem ex_and_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .AND (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n &&& mask)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd, hn]

theorem ex_bitfield (op : BitfieldOp) (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (immr imms : Nat) :
    execInstWithSvc svc (.bitfield .W64 op (.gpr d) (.gpr n) immr imms) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (evalBitfield .W64 op (r d) (r n) immr imms)) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn]

theorem ex_extr (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) (lsb : Nat) :
    execInstWithSvc svc (.extr .W64 (.gpr d) (.gpr n) (.gpr k) lsb) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n ++ r k) >>> (lsb % 64)).truncate 64)) sp ps m v := by
  simp [execInstWithSvc, State.writeReg, hd, hn, hk]

theorem ex_bcond (c : CondCode) (off : BitVec 64) :
    execInstWithSvc svc (.bCond c off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if ConditionHolds c ps then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : ConditionHolds c ps <;> simp [execInstWithSvc, h]

theorem ex_hint (k : BitVec 7) :
    execInstWithSvc svc (.hint k) (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_nop :
    execInstWithSvc svc .nop (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_ret :
    execInstWithSvc svc (.ret (.gpr 30#5)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r 30#5) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_movz64 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W64 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, execMoveWide, State.writeReg, hd]

theorem ex_add_shift0 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + r k)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64,
    awc_false_fst, hd, hn, hk]

theorem ex_cmp_reg (n k : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(r k)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, hn, hk]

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

theorem beq_false_of_mask {w K A M C : BitVec 32} (hK : w &&& K = A) (h : C &&& K ≠ A &&& M) :
    (w &&& M == C) = false := by
  simp only [beq_eq_false_iff_ne]
  intro he; apply h; rw [← he, ← hK, BitVec.and_assoc, BitVec.and_comm M K, ← BitVec.and_assoc]

theorem beq_false_of_mask' {w K A C : BitVec 32} (hK : w &&& K = A) (h : C &&& K ≠ A) :
    (w == C) = false := by
  simp only [beq_eq_false_iff_ne]
  intro he; apply h; rw [← he, hK]

theorem decode_adr_class (w : BitVec 32) (hK : w &&& 0x1f000000#32 = 0x10000000#32) :
    decode w = some (.adr (w.getLsbD 31) (Reg.fromZRBits (w.extractLsb' 0 5))
      (if w.getLsbD 31 then ((w.extractLsb' 5 19 ++ w.extractLsb' 29 2).signExtend 64) <<< 12
       else (w.extractLsb' 5 19 ++ w.extractLsb' 29 2).signExtend 64)) := by
  rw [decode]
  simp only [beq_false_of_mask' hK (C := 0xd503201f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4000001#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4200000#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd503201f#32) (M := 0xfffff01f#32) (by decide),
    beq_false_of_mask hK (C := 0#32) (M := 0xffff0000#32) (by decide),
    beq_false_of_mask hK (C := 0xd50b7420#32) (M := 0xffffffe0#32) (by decide), hK]
  simp

theorem decode_addimm_class (w : BitVec 32) (hK : w &&& 0x1f800000#32 = 0x11000000#32) :
    decode w = some (
      let op := AddSubOp.ofBits (w.getLsbD 30) (w.getLsbD 29)
      .addSubImm (RegWidth.ofBool (w.getLsbD 31)) op
        (if op.setsFlags then Reg.fromZRBits (w.extractLsb' 0 5) else Reg.fromSPBits (w.extractLsb' 0 5))
        (Reg.fromSPBits (w.extractLsb' 5 5)) (w.extractLsb' 10 12) (w.getLsbD 22)) := by
  rw [decode]
  simp only [beq_false_of_mask' hK (C := 0xd503201f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4000001#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4200000#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd503201f#32) (M := 0xfffff01f#32) (by decide),
    beq_false_of_mask hK (C := 0#32) (M := 0xffff0000#32) (by decide),
    beq_false_of_mask hK (C := 0xd50b7420#32) (M := 0xffffffe0#32) (by decide),
    beq_false_of_mask hK (C := 0x10000000#32) (M := 0x1f000000#32) (by decide), hK]
  simp

/-! ## Page arithmetic -/

theorem hi_bits32 (D : BitVec 64) (h1 : -(2^32:Int) ≤ D.toInt) (h2 : D.toInt < 2^32) :
    ∀ i, 32 ≤ i → i < 64 → D.getLsbD i = D.getLsbD 32 := by
  intro i hi1 hi2
  rw [BitVec.toInt_eq_toNat_cond] at h1 h2
  have hlt := D.isLt
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  interval_cases i <;> (try simp only [decide_eq_decide]) <;> (try split at h1) <;> omega

theorem hi_bits20 (D : BitVec 64) (h1 : -(2^20:Int) ≤ D.toInt) (h2 : D.toInt < 2^20) :
    ∀ i, 20 ≤ i → i < 64 → D.getLsbD i = D.getLsbD 20 := by
  intro i hi1 hi2
  rw [BitVec.toInt_eq_toNat_cond] at h1 h2
  have hlt := D.isLt
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  interval_cases i <;> (try simp only [decide_eq_decide]) <;> (try split at h1) <;> omega

theorem pageOf_eq (x : BitVec 64) : pageOf x = (x >>> 12) <<< 12 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [pageOf, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  interval_cases i <;> simp

theorem pageOf_toNat (x : BitVec 64) : (pageOf x).toNat = x.toNat / 4096 * 4096 := by
  rw [pageOf_eq]; simp [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]; omega

theorem lo_bits (a b : BitVec 64) : ∀ i, i < 12 → (pageOf a - pageOf b).getLsbD i = false := by
  intro i hi
  have h : (pageOf a - pageOf b).toNat % 4096 = 0 := by
    rw [BitVec.toNat_sub, pageOf_toNat, pageOf_toNat]
    have := a.isLt; have := b.isLt; omega
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  generalize (pageOf a - pageOf b).toNat = n at h ⊢
  interval_cases i <;> simp <;> omega

theorem page_add_lo (T : BitVec 64) : pageOf T + (T.extractLsb' 0 12).setWidth 64 = T := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, pageOf_toNat]
  simp [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat]
  have := T.isLt; omega

/-! ## The patched words decode -/

theorem decode_adrp {W : BitVec 32} (hW : W &&& 0x9f000000#32 = 0x90000000#32) {Pl Tg : BitVec 64}
    (hr : AdrpInRange Pl Tg) :
    decode (adrpWord W Pl Tg) =
      some (.adr true (Reg.fromZRBits (W.extractLsb' 0 5)) (pageOf Tg - pageOf Pl)) := by
  unfold adrpWord
  have hlo := lo_bits Tg Pl
  have hhi := hi_bits32 _ hr.1 hr.2
  generalize pageOf Tg - pageOf Pl = D at hlo hhi
  have hb := fun i => (show (W.getLsbD i && (0x9f000000#32 : BitVec 32).getLsbD i) = _ by
    rw [← BitVec.getLsbD_and, hW])
  have hm : adrpWordOff W D &&& 0x1f000000#32 = 0x10000000#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb i
    simp only [adrpWordOff, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp_all
  have b31 : (adrpWordOff W D).getLsbD 31 = true := by
    have := hb 31
    simp only [adrpWordOff, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    simp_all
  have rd : (adrpWordOff W D).extractLsb' 0 5 = W.extractLsb' 0 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrpWordOff, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have off : ((adrpWordOff W D).extractLsb' 5 19 ++
      (adrpWordOff W D).extractLsb' 29 2).signExtend 64 <<< 12 = D := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrpWordOff, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend,
      BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.msb_append, BitVec.getMsbD]
    interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;>
      first | exact hlo _ (by omega) | exact hhi _ (by omega) (by omega) |
        exact (hhi _ (by omega) (by omega)).symm
  rw [decode_adr_class _ hm, b31, rd, if_pos rfl, off]

theorem decode_adrRelaxed (A : BitVec 32) {Pl Tg : BitVec 64} (hr : AdrInRange Pl Tg) :
    decode (adrWord (adrTemplate A) Pl Tg) =
      some (.adr false (Reg.fromZRBits (A.extractLsb' 0 5)) (Tg - Pl)) := by
  have hhi := hi_bits20 _ hr.1 hr.2
  unfold adrWord
  generalize Tg - Pl = D at hhi
  have hm : adrWordOff (adrTemplate A) D &&& 0x1f000000#32 = 0x10000000#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrWordOff, adrTemplate, BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have b31 : (adrWordOff (adrTemplate A) D).getLsbD 31 = false := by
    simp [adrWordOff, adrTemplate]
  have rd : (adrWordOff (adrTemplate A) D).extractLsb' 0 5 = A.extractLsb' 0 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrWordOff, adrTemplate, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have hoff : ((adrWordOff (adrTemplate A) D).extractLsb' 5 19 ++
      (adrWordOff (adrTemplate A) D).extractLsb' 29 2).signExtend 64 = D := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrWordOff, adrTemplate, BitVec.getLsbD_signExtend, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_setWidth, BitVec.msb_append, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;>
      first | rfl | exact hhi _ (by omega) (by omega) |
        exact (hhi _ (by omega) (by omega)).symm
  rw [decode_adr_class _ hm, b31, rd, if_neg (by decide), hoff]

theorem decode_addLo12 {W : BitVec 32} (hW : W &&& 0xffc00000#32 = 0x91000000#32) (Tg : BitVec 64) :
    decode (lo12Word 0 W Tg) =
      some (.addSubImm .W64 .ADD (Reg.fromSPBits (W.extractLsb' 0 5))
        (Reg.fromSPBits (W.extractLsb' 5 5)) (Tg.extractLsb' 0 12) false) := by
  have hb := fun i => (show (W.getLsbD i && (0xffc00000#32 : BitVec 32).getLsbD i) = _ by
    rw [← BitVec.getLsbD_and, hW])
  have hm : lo12Word 0 W Tg &&& 0x1f800000#32 = 0x11000000#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb i
    simp only [lo12Word, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp_all
  have b : ∀ i, 22 ≤ i → i < 32 → (lo12Word 0 W Tg).getLsbD i =
      (0x91000000#32 : BitVec 32).getLsbD i := by
    intro i h1 h2
    have := hb i
    simp only [lo12Word, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp_all
  have imm : (lo12Word 0 W Tg).extractLsb' 10 12 = Tg.extractLsb' 0 12 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
    interval_cases i <;> simp
  have r0 : (lo12Word 0 W Tg).extractLsb' 0 5 = W.extractLsb' 0 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have r5 : (lo12Word 0 W Tg).extractLsb' 5 5 = W.extractLsb' 5 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  rw [decode_addimm_class _ hm, b 31 (by omega) (by omega), b 30 (by omega) (by omega),
    b 29 (by omega) (by omega), b 22 (by omega) (by omega), imm, r0, r5]
  rfl

theorem decode_nopWord : decode nopWord = some .nop := by decide

/-! ## Relocation entries of the block -/

theorem reloc_mem {off : Nat} {r : RelocEntry} (h : T.relocAt? off = some r) : r ∈ T.relocs :=
  List.mem_of_find?_eq_some h

theorem reloc_off {off : Nat} {r : RelocEntry} (h : T.relocAt? off = some r) : r.off = off := by
  have := List.find?_some h
  simpa using this

theorem reloc_range {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) :
    off % 4 = 0 ∧ off + 4 ≤ 79792 ∧
      T.relocInRange pl r.kind off (pl.base + BitVec.ofNat 64 off) (T.relocTarget pl off r) := by
  have := (textPlaceable hP).relocs_ok r (reloc_mem h)
  rw [reloc_off h, show T.code = opensslDebianAesGcmAllPlacedCode from text_code, code_length] at this
  exact this

theorem relocTarget_nonbranch (pl : Placement) (off : Nat) (r : RelocEntry)
    (h1 : r.kind ≠ .call26) (h2 : r.kind ≠ .jump26) : T.relocTarget pl off r = T.target pl r := by
  have : T.b2bNext? r = none := by
    unfold CodeBlock.b2bNext?
    rw [if_neg (by simp [h1, h2])]
  unfold CodeBlock.relocTarget
  rw [this]; split <;> simp_all

/-! ## Branches -/

/-! ## `ADRP` and `ADD :lo12:`, not adjacent -/

/-! ## The adjacent `ADRP`+`ADD` pair -/

theorem fromZR_ne {n : BitVec 5} (hn : n ≠ 31#5) : Reg.fromZRBits n = .gpr n := by
  simp [Reg.fromZRBits, hn]

theorem fromSP_ne {n : BitVec 5} (hn : n ≠ 31#5) : Reg.fromSPBits n = .gpr n := by
  simp [Reg.fromSPBits, hn]

theorem upd_upd {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (x y : α) :
    upd (upd r i x) i y = upd r i y := by
  funext j; simp only [upd]; split <;> rfl

theorem pageOf_pc (x : BitVec 64) : x &&& 0xfffffffffffff000#64 = pageOf x := rfl

theorem ex_adr (svc : State → State) (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64)
    (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (page : Bool)
    (d : BitVec 5) (hd : d ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.adr page (.gpr d) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((if page then pageOf pc else pc) + off)) sp ps m v := by
  cases page <;> simp [execInstWithSvc, hd, pageOf_pc]

theorem and_1f (w : BitVec 32) : w &&& 0x1f#32 = (w.extractLsb' 0 5).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem shr5_and_1f (w : BitVec 32) :
    (w >>> 5) &&& 0x1f#32 = (w.extractLsb' 5 5).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_ushiftRight]
  interval_cases i <;> simp

theorem setWidth5_inj {a b : BitVec 5} (h : a.setWidth 32 = b.setWidth 32) : a = b := by
  have := congrArg (BitVec.setWidth 5) h
  simpa using this

theorem adrp_regs {w1 w2 : BitVec 32} {n : BitVec 5} (e12 : w1 &&& 0x1f#32 = w2 &&& 0x1f#32)
    (e51 : (w2 >>> 5) &&& 0x1f#32 = w1 &&& 0x1f#32) (ne31 : ¬ w1 &&& 0x1f#32 = 0x1f#32)
    (hrd : w1.extractLsb' 0 5 = n) :
    n ≠ 31#5 ∧ w2.extractLsb' 0 5 = n ∧ w2.extractLsb' 5 5 = n := by
  rw [and_1f, and_1f] at e12
  rw [shr5_and_1f, and_1f] at e51
  rw [and_1f, hrd] at ne31
  refine ⟨fun e => ne31 (by rw [e]; rfl), ?_, ?_⟩
  · rw [← hrd]; exact (setWidth5_inj e12).symm
  · rw [← hrd]; exact setWidth5_inj e51

/-- `adrp xN, sym; add xN, xN, :lo12:sym` (adjacent, relaxed by the linker or not) puts
`sym + addend` into `xN`. -/
theorem adrp_add {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {off : Nat} {r1 r2 : RelocEntry}
    (h1 : T.relocAt? off = some r1) (h2 : T.relocAt? (off + 4) = some r2)
    (hg : T.relaxableAt off = true) {n : BitVec 5} {w1 w2 : BitVec 32}
    (hw1 : T.wordAt off = w1) (hw2 : T.wordAt (off + 4) = w2) (hrd : w1.extractLsb' 0 5 = n)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (off + 8))
      (upd r n (T.target pl r1)) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  have hg' := hg
  unfold CodeBlock.relaxableAt at hg'
  rw [h1, h2] at hg'
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, hw1, hw2] at hg'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, es⟩, ea⟩, hA⟩, hB⟩, e12⟩, e51⟩, ne31⟩ := hg'
  obtain ⟨hn, rd2, rn2⟩ := adrp_regs e12 e51 ne31 hrd
  have cA : w1 &&& 0x9f000000#32 = 0x90000000#32 := by simpa [isAdrpWord] using hA
  have cB : w2 &&& 0xffc00000#32 = 0x91000000#32 := by simpa [isAddImm64Word] using hB
  obtain ⟨hal1, hlen1, hr1⟩ := reloc_range hP h1
  obtain ⟨hal2, hlen2, _⟩ := reloc_range hP h2
  have ht1 := relocTarget_nonbranch pl off r1 (by rw [k1]; decide) (by rw [k1]; decide)
  have ht2 := relocTarget_nonbranch pl (off + 4) r2 (by rw [k2]; decide) (by rw [k2]; decide)
  have tt : T.target pl r2 = T.target pl r1 := by unfold CodeBlock.target; rw [es, ea]
  have hnu : ∀ r', T.undefWeakBranch pl r' = false := by
    intro r'; unfold CodeBlock.undefWeakBranch; rw [text_weak]; rfl
  have hprev : (decide (4 ≤ off) && T.relaxedAt pl (off - 4)) = false := by
    by_cases h4 : 4 ≤ off
    · unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
      rw [show off - 4 + 4 = off by omega, h1]
      split
      · rename_i q1 q2 e1 e2
        cases e2
        simp [k1]
      · simp
    · simp [h4]
  have hnr2 : T.relaxedAt pl (off + 4) = false := by
    unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
    rw [h2]
    split
    · rename_i q1 q2 e1 e2
      cases e1
      simp [k2]
    · rfl
  have hrx : T.relaxedAt pl off = pl.relax off := by
    unfold CodeBlock.relaxedAt; rw [hg]; rfl
  have g1 : r1.kind.isGotOrTlsIe = false := by rw [k1]; rfl
  have g2 : r2.kind.isGotOrTlsIe = false := by rw [k2]; rfl
  have pw1 : T.patchedWord pl off = if pl.relax off then nopWord
      else adrpWord w1 (pl.base + BitVec.ofNat 64 off) (T.target pl r1) := by
    unfold CodeBlock.patchedWord
    rw [h1]
    simp only [hrx, hprev, g1, hnu, ht1, hw1, Bool.false_and, Bool.false_eq_true, if_false]
    rw [k1]; rfl
  have pw2 : T.patchedWord pl (off + 4) = if pl.relax off then
        adrWord (adrTemplate w2) (pl.base + BitVec.ofNat 64 (off + 4)) (T.target pl r1)
      else lo12Word 0 w2 (T.target pl r1) := by
    unfold CodeBlock.patchedWord
    rw [h2]
    have e4 : off + 4 - 4 = off := by omega
    have d4 : decide (4 ≤ off + 4) = true := by simp
    simp only [hnr2, e4, d4, hrx, g2, hnu, ht2, tt, hw2, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, if_false]
    rw [k2]; rfl
  have f1 := fetch_word hP hCL hal1 hlen1
  have f2 := fetch_word hP hCL hal2 hlen2
  rw [pw1] at f1
  rw [pw2] at f2
  cases hx : pl.relax off
  · simp only [hx, Bool.false_eq_true, if_false] at f1 f2
    rw [ht1, k1] at hr1
    rw [decode_adrp cA hr1, hrd, fromZR_ne hn] at f1
    rw [decode_addLo12 cB, rd2, rn2, fromSP_ne hn] at f2
    refine Reach.mk hrun f1 ?_
    rw [ex_adr _ _ _ _ _ _ _ _ _ _ hn, if_pos rfl, pc4]
    refine Reach.mk hrun f2 ?_
    rw [ex_add_imm _ _ hn hn, upd_upd, upd_same, pc4]
    have e : pageOf (pl.base + BitVec.ofNat 64 off) +
        (pageOf (T.target pl r1) - pageOf (pl.base + BitVec.ofNat 64 off)) +
        ((T.target pl r1).extractLsb' 0 12).zeroExtend 64 = T.target pl r1 := by
      rw [BitVec.add_comm (pageOf _), BitVec.sub_add_cancel]
      exact page_add_lo _
    rw [e]
    exact h
  · simp only [hx, if_true] at f1 f2
    have hr2 : AdrInRange (pl.base + BitVec.ofNat 64 (off + 4)) (T.target pl r1) := by
      have := (textPlaceable hP).relaxed_ok off r2 (by rw [← hrx] at hx; exact hx) h2
      rwa [tt] at this
    rw [decode_nopWord] at f1
    rw [decode_adrRelaxed _ hr2, rd2, fromZR_ne hn] at f2
    refine Reach.mk hrun f1 ?_
    rw [ex_nop, pc4]
    refine Reach.mk hrun f2 ?_
    rw [ex_adr _ _ _ _ _ _ _ _ _ _ hn, if_neg (by decide), pc4,
      BitVec.add_comm (pl.base + _), BitVec.sub_add_cancel]
    exact h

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

theorem read8_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (j : Nat) (hj : j < bs.length) : m.read8 (a + BitVec.ofNat 64 j) = bs[j] := (h j hj).1

/-- Byte `j` of a `read64` is the memory byte at `a + j`. -/
theorem read64_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 8) :
    (m.read64 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  simp only [Memory.read64]
  rw [show a + 0#64 = a + BitVec.ofNat 64 0 by rfl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  interval_cases j <;> interval_cases i <;> simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append] <;> simp

theorem read64_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) (j : Nat) (hj : j < 8) :
    (m.read64 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 = bs[off + j]'(by omega) := by
  rw [read64_byte _ _ _ hj, add_add_ofNat]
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

/-- A return from an abstract state: `pc` the entry `x30`, `sp` and the callee-saved registers
those of entry, and the postcondition in memory. -/
theorem done_of_mkS {α : Type} {pl : Placement} {spec : Spec α} {x : α} {R : SepProp}
    {s0 s1 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hrun : s1.status = .Running)
    (hpc : pc = s0.regs.regs 30#5) (hsp : sp = s0.sp)
    (hr : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hpost : m ⊨ spec.post x s0 (mkS s1 pc r sp ps m v) ∗ roData pl ∗ R) :
    Done pl spec x R s0 (mkS s1 pc r sp ps m v) := by
  refine ⟨⟨?_, hsp, hrun⟩, ⟨hsp, ?_⟩, hpost⟩
  · rw [mkS_pc, hpc]; rfl
  · have g : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 →
        (mkS s1 pc r sp ps m v).readReg64 (.gpr k) = s0.readReg64 (.gpr k) := by
      intro k h1 h2
      have hk : k ≠ 31#5 := by intro e; subst e; simp at h2
      rw [mkS_readGpr, if_neg hk, readGpr_eq s0 k hk, hr k h1 h2]
    have w : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
        ((mkS s1 pc r sp ps m v).vregs.read k).truncate 64 = (s0.vregs.read k).truncate 64 :=
      fun k h1 h2 => hv k h1 h2
    refine ⟨g _ (by decide) (by decide), g _ (by decide) (by decide), g _ (by decide) (by decide),
      g _ (by decide) (by decide), g _ (by decide) (by decide), g _ (by decide) (by decide),
      g _ (by decide) (by decide), g _ (by decide) (by decide), g _ (by decide) (by decide),
      g _ (by decide) (by decide), g 29#5 (by decide) (by decide), ?_⟩
    simp only [calleeSavedVRegs, VRegFile.calleeSaved]
    rw [w 8#5 (by decide) (by decide), w 9#5 (by decide) (by decide),
      w 10#5 (by decide) (by decide), w 11#5 (by decide) (by decide),
      w 12#5 (by decide) (by decide), w 13#5 (by decide) (by decide),
      w 14#5 (by decide) (by decide), w 15#5 (by decide) (by decide)]

/-! ## Calls -/

/-! ## Hooks -/

end AesGcmAllFw

end
end

section
section
/-! # Instruction lemmas for the 4-bit GHASH functions of `gcm128.c` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.C4

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_ldrb_off (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 1 = true) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.Offset (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read8 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldr64_reg (t n k : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (sh : Nat) (hr : m.canRead (r n + (r k <<< sh)) 8 = true) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr t) (.RegOffset (.gpr n) (.gpr k) .UXTX sh))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t (m.read64 (r n + (r k <<< sh)))) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, extendVal, hr, ht,
    hn, hk, Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_eor_shift (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (sh : ShiftType) (amt : Nat) :
    execInstWithSvc svc (.logicalShift .W64 .EOR (.gpr d) (.gpr n) (.gpr k) sh amt)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n ^^^ shift64 (r k) sh amt)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, shiftVal, hd, hn, hk]

theorem ex_rev64g (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.dataProc1 .W64 .REV (.gpr d) (.gpr n)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (Arm64.rev64 (r n))) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn]

end exec

theorem ubfiz_eval (d s : BitVec 64) : evalBitfield .W64 .UBFM d s 60 3 = (s &&& 15#64) <<< 4 := by
  simp [evalBitfield]

end AesGcmDebianAll.C4

end
end

section
section
/-! # Code slice of `gcm_gmult_4bit` and the stepping lemma -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.C4.Gm

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

def words : List (BitVec 32) :=
  [0xd503245f#32, 0x39403c02#32, 0x90000008#32, 0x91000108#32, 0x91003805#32, 0x927c0c43#32, 0xd37c0c42#32, 0x8b030026#32, 0x8b020024#32, 0xf8636827#32, 0xf9400483#32, 0xf8626822#32, 0x92400c64#32, 0xf94004c6#32, 0xf8647904#32, 0x93c31043#32, 0xca4210e2#32, 0xca060063#32, 0xca040042#32, 0x394000a4#32, 0x92400c69#32, 0xaa0503e6#32, 0x93c31043#32, 0x927c0c87#32, 0xd10004a5#32, 0xd37c0c84#32, 0x8b07002a#32, 0x8b04002b#32, 0xf8697909#32, 0xf940056c#32, 0xf864682b#32, 0xca0c0063#32, 0x92400c64#32, 0xca421122#32, 0xf8676829#32, 0xca0b0042#32, 0xf8647907#32, 0x93c31043#32, 0xf9400544#32, 0xca421122#32, 0xca070042#32, 0xca040063#32, 0xeb0000df#32, 0x54fffd01#32, 0xdac00c42#32, 0xdac00c63#32, 0xa9000c02#32, 0xd2800000#32, 0xd2800001#32, 0xd2800002#32, 0xd2800003#32, 0xd2800004#32, 0xd2800005#32, 0xd2800006#32, 0xd2800007#32, 0xd2800008#32, 0xd2800009#32, 0xd280000a#32, 0xd280000b#32, 0xd280000c#32, 0xd65f03c0#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32]

abbrev F : Nat := 0xe340

theorem sl : Slice F words := by
  unfold Slice words F
  decide +kernel

theorem nr : ∀ k, k < 64 → k ≠ 2 → k ≠ 3 → opensslDebianAesGcmAllText.relocAt? (F + 4 * k) = none := by
  unfold F opensslDebianAesGcmAllText CodeBlock.relocAt?
  decide +kernel

section
variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

theorem ft (hE : EnvOk pl ex) {m : Memory} (hC : (P pl ex).CodeLoaded m) (k : Nat) (hk : k < 64)
    (h2 : k ≠ 2) (h3 : k ≠ 3)
    (ins : Instr) (hd : words[k]?.bind decode = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (F + 4 * k)) = some ins := by
  have hk' : k < words.length := hk
  have hw : words[k]? = some words[k] := List.getElem?_eq_getElem hk'
  rw [hw] at hd
  exact fetch_slice (AesGcmAllFw.placeable hE) hC sl k _ hw
    ⟨rfl, by unfold F; omega, by unfold F; omega⟩ (nr k hk h2 h3) hd

/-- `pc` at instruction `k` of the function. -/
def A (pl : Placement) (k : Nat) : BitVec 64 := pl.base + BitVec.ofNat 64 (F + 4 * k)

theorem A4 (k : Nat) : A pl k + 4#64 = A pl (k + 1) := by
  unfold A
  rw [show F + 4 * (k + 1) = F + 4 * k + 4 by omega, BitVec.ofNat_add (F + 4 * k) 4,
    BitVec.add_assoc]

theorem br (k k' : Nat) (off : BitVec 64) (h : BitVec.ofNat 64 (F + 4 * k) + off =
    BitVec.ofNat 64 (F + 4 * k')) : A pl k + off = A pl k' := by
  unfold A; rw [BitVec.add_assoc, h]

abbrev St (pl : Placement) (s0 : State) (k : Nat) (r : BitVec 5 → BitVec 64) (ps : PState) : State :=
  mkS s0 (A pl k) r s0.sp ps s0.mem s0.vregs.regs

theorem go (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (hC : (P pl ex).CodeLoaded s0.mem) {k : Nat} (hk : k < 64) (h2 : k ≠ 2) (h3 : k ≠ 3)
    {r : BitVec 5 → BitVec 64}
    {ps : PState} {Q : State → Prop} (ins : Instr) (hd : words[k]?.bind decode = some ins)
    {s' : State}
    (he : execInstWithSvc (evalSvc (P pl ex).svc) ins (St pl s0 k r ps) = s')
    (h : Reach cpu (P pl ex) s' Q)
    (hg : Gate cpu ins := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (St pl s0 k r ps) Q :=
  Reach.step hrun (ft hE hC k hk h2 h3 ins hd) he h hg

theorem go4 (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (hC : (P pl ex).CodeLoaded s0.mem) {k : Nat} (hk : k < 64) (h2 : k ≠ 2) (h3 : k ≠ 3)
    {r r' : BitVec 5 → BitVec 64} {ps ps' : PState} {Q : State → Prop} (ins : Instr)
    (hd : words[k]?.bind decode = some ins)
    (he : execInstWithSvc (evalSvc (P pl ex).svc) ins (St pl s0 k r ps) =
      mkS s0 (A pl k + 4#64) r' s0.sp ps' s0.mem s0.vregs.regs)
    (h : Reach cpu (P pl ex) (St pl s0 (k + 1) r' ps') Q)
    (hg : Gate cpu ins := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (St pl s0 k r ps) Q :=
  go hE hrun hC hk h2 h3 ins hd (by rw [he, A4]) h hg

theorem goM4 (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running) {m : Memory}
    (hC : (P pl ex).CodeLoaded m) {k : Nat} (hk : k < 64) (h2 : k ≠ 2) (h3 : k ≠ 3)
    {r r' : BitVec 5 → BitVec 64} {ps ps' : PState} {v v' : BitVec 5 → BitVec 128}
    {Q : State → Prop} (ins : Instr) (hd : words[k]?.bind decode = some ins)
    (he : execInstWithSvc (evalSvc (P pl ex).svc) ins (mkS s0 (A pl k) r s0.sp ps m v) =
      mkS s0 (A pl k + 4#64) r' s0.sp ps' m v')
    (h : Reach cpu (P pl ex) (mkS s0 (A pl (k + 1)) r' s0.sp ps' m v') Q)
    (hg : Gate cpu ins := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (mkS s0 (A pl k) r s0.sp ps m v) Q :=
  Reach.step hrun (ft hE hC k hk h2 h3 ins hd) (by rw [he, A4]) h hg

end

end AesGcmDebianAll.C4.Gm

end
end

section
section
set_option autoImplicit false
namespace AesGcmDebianAll
open AesGcmDebian Sp80038D

end AesGcmDebianAll

end
end

section
section
set_option autoImplicit false
namespace AesGcmDebianAll
open AesGcmDebian Sp80038D

end AesGcmDebianAll

end
end

section
section
set_option autoImplicit false
namespace AesGcmDebianAll
open AesGcmDebian Sp80038D

def pack (Z : BitVec 64 × BitVec 64) : BitVec 128 := Z.1 ++ Z.2

theorem pack_shift (hi lo : BitVec 64) :
    ((hi >>> 4) ++ ((hi <<< 60) ||| (lo >>> 4)) : BitVec 128) = (hi ++ lo) >>> 4 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft]
  by_cases h1 : i < 64
  · by_cases h2 : 4 + i < 64
    · simp only [h1, h2, if_true]
      have : ¬ (60 ≤ i) := by omega
      simp [this, h1]
    · have e1 : lo.getLsbD (4 + i) = false := BitVec.getLsbD_of_ge lo _ (by omega)
      have e2 : i - 60 = 4 + i - 64 := by omega
      have : ¬ (i < 60) := by omega
      simp [h1, h2, e1, e2, this]
  · have : ¬ (4 + i < 64) := by omega
    have e : 4 + (i - 64) = 4 + i - 64 := by omega
    simp [h1, this, e]

end AesGcmDebianAll

end
end

section
section
set_option autoImplicit false
namespace AesGcmDebianAll
open AesGcmDebian Sp80038D

end AesGcmDebianAll

end
end

section
section
set_option autoImplicit false
namespace AesGcmDebianAll
open AesGcmDebian Sp80038D

def nsOf (xi : List (BitVec 8)) : List Nat :=
  (List.range 16).reverse.flatMap fun i => [(xi.getD i 0).toNat % 16, (xi.getD i 0).toNat / 16]

theorem ss0 (T : Nat → BitVec 64 × BitVec 64) (n : Nat) : shoupStep T (0, 0) n = T n := by
  have h0 : rem4bit.getD 0 0 = 0 := by decide
  have e : ((0 : BitVec 64) &&& 0xf#64).toNat = 0 := by simp
  unfold shoupStep
  simp only [e, h0]
  simp

theorem nsOf_length (xi : List (BitVec 8)) : (nsOf xi).length = 32 := by
  simp [nsOf, List.length_flatMap]
  decide

theorem gmult_eq_pack (T : Nat → BitVec 64 × BitVec 64) (xi : List (BitVec 8)) :
    gmult4Ref T xi = pack ((nsOf xi).foldl (shoupStep T) (0, 0)) := by
  have hl := nsOf_length xi
  have e : gmult4Ref T xi = (((nsOf xi).drop 1).foldl (shoupStep T) (T ((nsOf xi).headD 0))).1 ++
      (((nsOf xi).drop 1).foldl (shoupStep T) (T ((nsOf xi).headD 0))).2 := rfl
  rw [e]
  unfold pack
  generalize nsOf xi = ns at hl
  rcases ns with _ | ⟨n0, rest⟩
  · simp at hl
  · simp only [List.drop_succ_cons, List.drop_zero, List.headD_cons, List.foldl_cons, ss0]

end AesGcmDebianAll

end
end

section
section
/-! # The values the 4-bit GHASH code computes, and the tables it reads -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.C4

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian Sp80038D

theorem xor_c (a b c : BitVec 64) : (a ^^^ b) ^^^ c = (c ^^^ a) ^^^ b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

theorem xor_d (a b c : BitVec 64) : (a ^^^ b) ^^^ c = (b ^^^ a) ^^^ c := by
  rw [BitVec.xor_comm a b]

/-- `extr x, hi, lo, #4` -/
theorem trunc_append (a b : BitVec 64) : (a ++ b : BitVec 128).truncate 64 = b :=
  BitVec.setWidth_append_eq_right

theorem extr4 (hi lo : BitVec 64) :
    ((hi ++ lo : BitVec 128) >>> 4).truncate 64 = (hi <<< 60) ||| (lo >>> 4) := by
  rw [← pack_shift, trunc_append]

/-- the byte `i` of `xi` as a nibble pair, low and high -/
def lo4 (xi : List (BitVec 8)) (i : Nat) : Nat := (xi.getD i 0).toNat % 16
def hi4 (xi : List (BitVec 8)) (i : Nat) : Nat := (xi.getD i 0).toNat / 16

/-- state after bytes 15, 14, …, `14 - j` -/
def ZB (T : Nat → BitVec 64 × BitVec 64) (xi : List (BitVec 8)) : Nat → BitVec 64 × BitVec 64
  | 0 => shoupStep T (T (lo4 xi 15)) (hi4 xi 15)
  | j + 1 => shoupStep T (shoupStep T (ZB T xi j) (lo4 xi (14 - j))) (hi4 xi (14 - j))

theorem ZB_15 (T : Nat → BitVec 64 × BitVec 64) (xi : List (BitVec 8)) (hxi : xi.length = 16) :
    pack (ZB T xi 15) = gmult4Ref T xi := by
  rw [gmult_eq_pack]
  rcases xi with _ | ⟨x0, xi⟩
  · simp at hxi
  rcases xi with _ | ⟨x1, xi⟩
  · simp at hxi
  rcases xi with _ | ⟨x2, xi⟩
  · simp at hxi
  rcases xi with _ | ⟨x3, xi⟩
  · simp at hxi
  rcases xi with _ | ⟨x4, xi⟩
  · simp at hxi
  rcases xi with _ | ⟨x5, xi⟩
  · simp at hxi
  rcases xi with _ | ⟨x6, xi⟩
  · simp at hxi
  rcases xi with _ | ⟨x7, xi⟩
  · simp at hxi
  rcases xi with _ | ⟨x8, xi⟩
  · simp at hxi
  rcases xi with _ | ⟨x9, xi⟩
  · simp at hxi
  rcases xi with _ | ⟨x10, xi⟩
  · simp at hxi
  rcases xi with _ | ⟨x11, xi⟩
  · simp at hxi
  rcases xi with _ | ⟨x12, xi⟩
  · simp at hxi
  rcases xi with _ | ⟨x13, xi⟩
  · simp at hxi
  rcases xi with _ | ⟨x14, xi⟩
  · simp at hxi
  rcases xi with _ | ⟨x15, xi⟩
  · simp at hxi
  have : xi = [] := List.length_eq_zero_iff.mp (by simpa using hxi)
  subst this
  simp [nsOf, ZB, lo4, hi4, List.range, List.range.loop]
  have h : shoupStep T (0#64, 0#64) (x15.toNat % 16) = T (x15.toNat % 16) := ss0 T _
  rw [h]

end AesGcmDebianAll.C4

end
end

section
section
/-! # One pass of the byte loop of `gcm_gmult_4bit` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.C4.Gm

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian Sp80038D

/-- What the loop reads from the multiples table at `X1` and the reduction table at `RA`. -/
structure TblOk (m : Memory) (X1 RA : BitVec 64) (T : Nat → BitVec 64 × BitVec 64) : Prop where
  hc : ∀ n < 16, m.canRead (X1 + (BitVec.ofNat 64 n <<< 4)) 8 = true
  lc : ∀ n < 16, m.canRead (X1 + (BitVec.ofNat 64 n <<< 4) + 8#64) 8 = true
  hv : ∀ n < 16, m.read64 (X1 + (BitVec.ofNat 64 n <<< 4)) = (T n).1
  lv : ∀ n < 16, m.read64 (X1 + (BitVec.ofNat 64 n <<< 4) + 8#64) = (T n).2
  rc : ∀ n < 16, m.canRead (RA + (BitVec.ofNat 64 n <<< 3)) 8 = true
  rv : ∀ n < 16, m.read64 (RA + (BitVec.ofNat 64 n <<< 3)) = rem4bit.getD n 0

theorem nib_hi : ∀ b : BitVec 8,
    (b.zeroExtend 64 &&& 0xf0#64) = BitVec.ofNat 64 (b.toNat / 16) <<< 4 := by decide +kernel
theorem nib_lo : ∀ b : BitVec 8,
    ((b.zeroExtend 64 &&& 15#64) <<< 4) = BitVec.ofNat 64 (b.toNat % 16) <<< 4 := by decide +kernel

theorem and15 (z : BitVec 64) : z &&& 0xf#64 = BitVec.ofNat 64 (z &&& 0xf#64).toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem and15_lt (z : BitVec 64) : (z &&& 0xf#64).toNat < 16 := by
  rw [BitVec.toNat_and]
  have := Nat.and_le_right (n := z.toNat) (m := (0xf#64 : BitVec 64).toNat)
  have h : (0xf#64 : BitVec 64).toNat = 15 := rfl
  omega


theorem cmp64_z (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).2.z = decide (x = y) := by
  have : (AddWithCarry64 x (~~~y) true).2.z =
      ((1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).truncate 64 == 0#64) := rfl
  rw [this, Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.truncate_eq_setWidth,
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not,
    BitVec.toNat_ofNat]
  have hx := x.isLt; have hy := y.isLt
  omega


theorem byte_lt (b : BitVec 8) : b.toNat / 16 < 16 := by have := b.isLt; omega
theorem byte_lt' (b : BitVec 8) : b.toNat % 16 < 16 := Nat.mod_lt _ (by omega)

section tbl
variable {m : Memory} {X1 RA : BitVec 64} {T : Nat → BitVec 64 × BitVec 64}

theorem rem_can (tb : TblOk m X1 RA T) (z : BitVec 64) :
    m.canRead (RA + ((z &&& 0xf#64) <<< 3)) 8 = true := by
  have := tb.rc _ (and15_lt z)
  rw [← and15 z] at this
  exact this
theorem rem_val (tb : TblOk m X1 RA T) (z : BitVec 64) :
    m.read64 (RA + ((z &&& 0xf#64) <<< 3)) = rem4bit.getD (z &&& 0xf#64).toNat 0 := by
  have := tb.rv _ (and15_lt z)
  rw [← and15 z] at this
  exact this
theorem th_can (tb : TblOk m X1 RA T) (b : BitVec 8) :
    m.canRead (X1 + (b.zeroExtend 64 &&& 0xf0#64)) 8 = true := by
  rw [nib_hi]; exact tb.hc _ (byte_lt b)
theorem th_val (tb : TblOk m X1 RA T) (b : BitVec 8) :
    m.read64 (X1 + (b.zeroExtend 64 &&& 0xf0#64)) = (T (b.toNat / 16)).1 := by
  rw [nib_hi]; exact tb.hv _ (byte_lt b)
theorem thl_can (tb : TblOk m X1 RA T) (b : BitVec 8) :
    m.canRead (X1 + (b.zeroExtend 64 &&& 0xf0#64) + 8#64) 8 = true := by
  rw [nib_hi]; exact tb.lc _ (byte_lt b)
theorem thl_val (tb : TblOk m X1 RA T) (b : BitVec 8) :
    m.read64 (X1 + (b.zeroExtend 64 &&& 0xf0#64) + 8#64) = (T (b.toNat / 16)).2 := by
  rw [nib_hi]; exact tb.lv _ (byte_lt b)
theorem tl_can (tb : TblOk m X1 RA T) (b : BitVec 8) :
    m.canRead (X1 + ((b.zeroExtend 64 &&& 15#64) <<< 4)) 8 = true := by
  rw [nib_lo]; exact tb.hc _ (byte_lt' b)
theorem tl_val (tb : TblOk m X1 RA T) (b : BitVec 8) :
    m.read64 (X1 + ((b.zeroExtend 64 &&& 15#64) <<< 4)) = (T (b.toNat % 16)).1 := by
  rw [nib_lo]; exact tb.hv _ (byte_lt' b)
theorem tll_can (tb : TblOk m X1 RA T) (b : BitVec 8) :
    m.canRead (X1 + ((b.zeroExtend 64 &&& 15#64) <<< 4) + 8#64) 8 = true := by
  rw [nib_lo]; exact tb.lc _ (byte_lt' b)
theorem tll_val (tb : TblOk m X1 RA T) (b : BitVec 8) :
    m.read64 (X1 + ((b.zeroExtend 64 &&& 15#64) <<< 4) + 8#64) = (T (b.toNat % 16)).2 := by
  rw [nib_lo]; exact tb.lv _ (byte_lt' b)

end tbl

/-- `shoupStep` as the code computes it (second step of a pass). -/
theorem ss_code (T : Nat → BitVec 64 × BitVec 64) (Z : BitVec 64 × BitVec 64) (n : Nat)
    (t1 t2 rm : BitVec 64) (h1 : t1 = (T n).1) (h2 : t2 = (T n).2)
    (hrm : rm = rem4bit.getD (Z.2 &&& 0xf#64).toNat 0) :
    shoupStep T Z n =
      ((t1 ^^^ (Z.1 >>> 4)) ^^^ rm, (((Z.1 ++ Z.2 : BitVec 128) >>> 4).truncate 64) ^^^ t2) := by
  subst h1 h2 hrm
  unfold shoupStep
  dsimp only
  rw [extr4]
  generalize rem4bit.getD (Z.2 &&& 0xf#64).toNat 0 = q
  generalize T n = p
  exact Prod.ext (xor_c _ _ _) rfl

/-- The first step of a pass. -/
theorem ss_codeA (T : Nat → BitVec 64 × BitVec 64) (Z : BitVec 64 × BitVec 64) (n : Nat)
    (t1 t2 rm : BitVec 64) (h1 : t1 = (T n).1) (h2 : t2 = (T n).2)
    (hrm : rm = rem4bit.getD (Z.2 &&& 0xf#64).toNat 0) :
    shoupStep T Z n =
      ((rm ^^^ (Z.1 >>> 4)) ^^^ t1, (((Z.1 ++ Z.2 : BitVec 128) >>> 4).truncate 64) ^^^ t2) := by
  subst h1 h2 hrm
  unfold shoupStep
  dsimp only
  rw [extr4]
  generalize rem4bit.getD (Z.2 &&& 0xf#64).toNat 0 = q
  generalize T n = p
  exact Prod.ext (xor_d _ _ _) rfl

section run
variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

set_option maxHeartbeats 4000000 in
/-- One pass of the byte loop (words 19 to 42): the two `shoupStep`s for the nibbles of byte `b`. -/
theorem body (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (hC : (P pl ex).CodeLoaded s0.mem) (r : BitVec 5 → BitVec 64) (ps : PState)
    (T : Nat → BitVec 64 × BitVec 64) (a l Pp X1 RA : BitVec 64) (b : BitVec 8)
    (h1 : r 1#5 = X1) (h2 : r 2#5 = a) (h3 : r 3#5 = l) (h5 : r 5#5 = Pp) (h8 : r 8#5 = RA)
    (rb : s0.mem.canRead (Pp + 0#64) 1 = true) (vb : s0.mem.read8 (Pp + 0#64) = b)
    (tb : TblOk s0.mem X1 RA T) :
    Reach cpu (P pl ex) (St pl s0 19 r ps) (fun s => ∃ r' ps', s = St pl s0 43 r' ps' ∧
      (r' 2#5, r' 3#5) = shoupStep T (shoupStep T (a, l) (b.toNat % 16)) (b.toNat / 16) ∧
      r' 5#5 = Pp - 1#64 ∧ r' 6#5 = Pp ∧ r' 0#5 = r 0#5 ∧ r' 1#5 = r 1#5 ∧ r' 8#5 = r 8#5 ∧
      (∀ i : BitVec 5, (19 ≤ i.toNat ∧ i.toNat ≤ 30) → r' i = r i) ∧
      ps'.z = decide (Pp = r 0#5)) := by
  have vb' : s0.mem.read8 (r 5#5) = b := by rw [h5]; simpa using vb
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_ldrb_off 4#5 5#5 (by decide) (by decide) 0#64 (by simpa [h5] using rb)) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_and_imm 9#5 3#5 (by decide) (by decide) 0xf#64) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_mov 6#5 5#5 (by decide) (by decide)) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_extr 3#5 2#5 3#5 (by decide) (by decide) (by decide) 4) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_and_imm 7#5 4#5 (by decide) (by decide) 0xf0#64) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_sub_imm 5#5 5#5 (by decide) (by decide) 1#12) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_bitfield .UBFM 4#5 4#5 (by decide) (by decide) 60 3) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_add_shift0 10#5 1#5 7#5 (by decide) (by decide) (by decide)) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_add_shift0 11#5 1#5 4#5 (by decide) (by decide) (by decide)) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_ldr64_reg 9#5 8#5 9#5 (by decide) (by decide) (by decide) 3 (by simpa [upd, h8, h3] using rem_can tb l)) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_ldr64_gpr 12#5 11#5 (by decide) (by decide) 8#64 (by simpa [upd, h1, vb', ubfiz_eval] using tll_can tb b)) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_ldr64_reg 11#5 1#5 4#5 (by decide) (by decide) (by decide) 0 (by simpa [upd, h1, vb', ubfiz_eval] using tl_can tb b)) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_eor_shift 3#5 3#5 12#5 (by decide) (by decide) (by decide) .LSL 0) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_and_imm 4#5 3#5 (by decide) (by decide) 0xf#64) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_eor_shift 2#5 9#5 2#5 (by decide) (by decide) (by decide) .LSR 4) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_ldr64_reg 9#5 1#5 7#5 (by decide) (by decide) (by decide) 0 (by simpa [upd, h1, vb', ubfiz_eval] using th_can tb b)) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_eor_shift 2#5 2#5 11#5 (by decide) (by decide) (by decide) .LSL 0) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_ldr64_reg 7#5 8#5 4#5 (by decide) (by decide) (by decide) 3 (by simpa [upd, h8] using rem_can tb _)) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_extr 3#5 2#5 3#5 (by decide) (by decide) (by decide) 4) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_ldr64_gpr 4#5 10#5 (by decide) (by decide) 8#64 (by simpa [upd, h1, vb', ubfiz_eval] using thl_can tb b)) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_eor_shift 2#5 9#5 2#5 (by decide) (by decide) (by decide) .LSR 4) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_eor_shift 2#5 2#5 7#5 (by decide) (by decide) (by decide) .LSL 0) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_eor_shift 3#5 3#5 4#5 (by decide) (by decide) (by decide) .LSL 0) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_cmp_reg 6#5 0#5 (by decide) (by decide)) ?_
  refine Reach.done ⟨_, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have vb2 : s0.mem.read8 Pp = b := by simpa using vb
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h1, h2, h3, h5, h8, vb', vb2, ubfiz_eval,
      shift64, add_zero, BitVec.add_zero, BitVec.zero_eq, zero_add]
    have e1 := ss_codeA T (a, l) (b.toNat % 16) _ _ _ (tl_val tb b) (tll_val tb b)
      (rem_val tb l)
    have e2 := ss_code T (shoupStep T (a, l) (b.toNat % 16)) (b.toNat / 16) _ _ _ (th_val tb b)
      (thl_val tb b) (rem_val tb _)
    rw [e2, e1]
    simp only [Nat.reduceMod, BitVec.shiftLeft_zero, rem_val tb, tl_val tb b, tll_val tb b, th_val tb b,
      thl_val tb b]
  · simp [upd, h5]
  · simp [upd, h5]
  · simp [upd]
  · simp [upd]
  · simp [upd]
  · intro i hi
    have : ∀ k : BitVec 5, k.toNat < 13 → i ≠ k := by
      rintro k hk rfl; omega
    simp [upd, this 2#5 (by decide), this 3#5 (by decide), this 4#5 (by decide), this 5#5 (by decide),
      this 6#5 (by decide), this 7#5 (by decide), this 9#5 (by decide), this 10#5 (by decide),
      this 11#5 (by decide), this 12#5 (by decide)]
  · simp [upd, cmp64_z, h5]


/-- What is known of the registers on leaving the byte loop. -/
def Exit (pl : Placement) (s0 : State) (r : BitVec 5 → BitVec 64) (Z : BitVec 64 × BitVec 64) :
    State → Prop := fun s => ∃ r' ps', s = St pl s0 44 r' ps' ∧ r' 2#5 = Z.1 ∧ r' 3#5 = Z.2 ∧
      r' 0#5 = r 0#5 ∧ (∀ i : BitVec 5, (19 ≤ i.toNat ∧ i.toNat ≤ 30) → r' i = r i)

theorem add_ofNat_eq (X : BitVec 64) (k : Nat) (hk : k < 2 ^ 64) : (X + BitVec.ofNat 64 k = X) ↔ k = 0 := by
  constructor
  · intro h
    have h2 : BitVec.ofNat 64 k = 0#64 := by
      simpa using h
    have := congrArg BitVec.toNat h2
    simp at this
    omega
  · intro h; subst h; simp

theorem pred_ofNat (X : BitVec 64) (m : Nat) :
    X + BitVec.ofNat 64 (m + 1) - 1#64 = X + BitVec.ofNat 64 m := by
  bv_omega


theorem ZB_succ (T : Nat → BitVec 64 × BitVec 64) (xi : List (BitVec 8)) (j : Nat) :
    ZB T xi (j + 1) = shoupStep T (shoupStep T (ZB T xi j) ((xi.getD (14 - j) 0).toNat % 16))
      ((xi.getD (14 - j) 0).toNat / 16) := rfl

/-- The byte loop: from `j` bytes done, `n + 1` passes left (`j + n + 1 = 15`). -/
theorem loop (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (hC : (P pl ex).CodeLoaded s0.mem) (T : Nat → BitVec 64 × BitVec 64) (xi : List (BitVec 8))
    (X0 X1 RA : BitVec 64)
    (hx : ∀ i < 16, s0.mem.canRead (X0 + BitVec.ofNat 64 i) 1 = true ∧
      s0.mem.read8 (X0 + BitVec.ofNat 64 i) = xi.getD i 0)
    (tb : TblOk s0.mem X1 RA T) :
    ∀ (n j : Nat) (r : BitVec 5 → BitVec 64) (ps : PState), j + (n + 1) = 15 →
      r 0#5 = X0 → r 1#5 = X1 → r 8#5 = RA → r 2#5 = (ZB T xi j).1 → r 3#5 = (ZB T xi j).2 →
      r 5#5 = X0 + BitVec.ofNat 64 (14 - j) →
      Reach cpu (P pl ex) (St pl s0 19 r ps) (Exit pl s0 r (ZB T xi 15)) := by
  intro n
  induction n with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    intro j r ps hj h0 h1 h8 h2 h3 h5
    have hxb := hx (14 - j) (by omega)
    refine Reach.trans (body hE hrun hC r ps T _ _ (X0 + BitVec.ofNat 64 (14 - j)) X1 RA
      (xi.getD (14 - j) 0) h1 h2 h3 h5 h8 (by simpa using hxb.1) (by simpa using hxb.2) tb) ?_
    rintro _ ⟨r', ps', rfl, ep, e5, e6, e0, e1, e8, ek, ez⟩
    refine go hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
      (ex_bcond .NE 0xffffffffffffffa0#64) ?_
    have hcond : ConditionHolds .NE ps' ↔ ¬ (14 - j = 0) := by
      simp only [ConditionHolds, ez, h0, h5]
      simp [add_ofNat_eq X0 (14 - j) (by omega)]
  · -- last pass
    have hj0 : j = 14 := by omega
    subst hj0
    rw [if_neg (fun h => (hcond.1 h) rfl), A4]
    refine Reach.done ⟨r', ps', rfl, ?_, ?_, ?_, ?_⟩
    · rw [show (15 : Nat) = 14 + 1 from rfl, ZB_succ]
      exact congrArg Prod.fst ep
    · rw [show (15 : Nat) = 14 + 1 from rfl, ZB_succ]
      exact congrArg Prod.snd ep
    · exact e0
    · exact ek
  · have hne : ¬ (14 - j = 0) := by omega
    rw [if_pos (hcond.2 hne), br 43 19 _ (by decide)]
    have h5' : r' 5#5 = X0 + BitVec.ofNat 64 (14 - (j + 1)) := by
      rw [e5, show 14 - j = (14 - (j + 1)) + 1 by omega, pred_ofNat]
    refine Reach.mono (ih (j + 1) r' ps' (by omega) (e0.trans h0) (e1.trans h1) (e8.trans h8)
      ?_ ?_ h5') ?_
    · rw [ZB_succ]; exact congrArg Prod.fst ep
    · rw [ZB_succ]; exact congrArg Prod.snd ep
    · rintro _ ⟨r'', ps'', rfl, a2, a3, a0, ak⟩
      exact ⟨r'', ps'', rfl, a2, a3, a0.trans e0, fun i hi => (ak i hi).trans (ek i hi)⟩

end run

end AesGcmDebianAll.C4.Gm

end
end

section
section
/-! # The tables the 4-bit GHASH code reads, as `TblOk` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.C4.Gm

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian Sp80038D

abbrev remSym : String := "rem_4bit [libcrypto_lib_gcm128]"
abbrev data2 : List (BitVec 8) := opensslDebianAesGcmAllPlacedData2

theorem read64_eq_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) (w : BitVec 64)
    (e : ∀ j (hj : j < 8), bs[off + j]'(by omega) = w.extractLsb' (8 * j) 8) :
    m.read64 (a + BitVec.ofNat 64 off) = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hj : i / 8 < 8 := by omega
  have h1 := read64_of h off hn (i / 8) hj
  rw [e (i / 8) hj] at h1
  have h2 := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) h1
  simp only [BitVec.getLsbD_extractLsb'] at h2
  have h3 : i % 8 < 8 := by omega
  have h4 : 8 * (i / 8) + i % 8 = i := by omega
  simp only [h3, decide_true, Bool.true_and, h4] at h2
  exact h2

theorem rem_data2 : ∀ n < 16, ∀ j < 8, ∀ (hn : 8 * n + j < data2.length),
    data2[8 * n + j] = (rem4bit.getD n 0).extractLsb' (8 * j) 8 := by
  unfold data2 opensslDebianAesGcmAllPlacedData2 rem4bit
  decide +kernel

theorem data2_length : data2.length = 128 := by
  unfold data2 opensslDebianAesGcmAllPlacedData2; decide +kernel

theorem roData_rem (pl : Placement) : ∃ A B C : SepProp,
    roData pl = A ∗ B ∗ (pl.ρ remSym ↦ᵣ data2) ∗ C := ⟨_, _, _, rfl⟩


theorem shl4 (n : Nat) : BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (16 * n) := by bv_omega
theorem shl3 (n : Nat) : BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by bv_omega

theorem flat16_get {α : Type} (f : Nat → List α) (hf : ∀ i, (f i).length = 16) :
    ∀ (N n j : Nat), n < N → j < 16 → ((List.range N).flatMap f)[16 * n + j]? = (f n)[j]? := by
  intro N
  induction N with
  | zero => intro n j h; omega
  | succ N ih =>
    intro n j hn hj
    rw [List.range_succ, List.flatMap_append]
    have hl : ((List.range N).flatMap f).length = 16 * N := by
      rw [List.length_flatMap]
      simp [hf, List.map_const', List.sum_replicate_nat, mul_comm]
    by_cases h : n < N
    · rw [List.getElem?_append_left (by omega)]
      exact ih n j h hj
    · have hn' : n = N := by omega
      subst hn'
      rw [List.getElem?_append_right (by omega), hl, show 16 * n + j - 16 * n = j by omega]
      simp


/-- The block of `htable4` for entry `i`. -/
def blk (H : BitVec 128) (i : Nat) : List (BitVec 8) :=
  let v := mul (BitVec.ofNat 128 i <<< 124) H
  leBytes 8 (v.extractLsb' 64 64) ++ leBytes 8 (v.extractLsb' 0 64)

theorem htable4_eq (H : BitVec 128) : htable4 H = (List.range 16).flatMap (blk H) := rfl

theorem blk_length (H : BitVec 128) (i : Nat) : (blk H i).length = 16 := by
  simp [blk, leBytes_length]

theorem htable4_length (H : BitVec 128) : (htable4 H).length = 256 := by
  rw [htable4_eq, List.length_flatMap]
  simp [blk_length, List.map_const', List.sum_replicate_nat]

theorem htable_get (H : BitVec 128) (n j : Nat) (hn : n < 16) (hj : j < 16)
    (h : 16 * n + j < (htable4 H).length) :
    (htable4 H)[16 * n + j] = (blk H n)[j]'(by rw [blk_length]; exact hj) := by
  have := flat16_get (blk H) (blk_length H) 16 n j hn hj
  rw [← htable4_eq] at this
  rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem (by rw [blk_length]; exact hj)] at this
  exact Option.some.inj this

theorem blk_hi (H : BitVec 128) (n j : Nat) (hj : j < 8) (h : j < (blk H n).length) :
    (blk H n)[j] = ((table4 H n).1).extractLsb' (8 * j) 8 := by
  simp only [blk, table4]
  rw [List.getElem_append_left (by simp [leBytes_length]; omega), leBytes_getElem]

theorem blk_lo (H : BitVec 128) (n j : Nat) (hj : j < 8) (h : 8 + j < (blk H n).length) :
    (blk H n)[8 + j] = ((table4 H n).2).extractLsb' (8 * j) 8 := by
  simp only [blk, table4]
  rw [List.getElem_append_right (by simp [leBytes_length]), leBytes_getElem]
  simp [leBytes_length]

theorem tblOk_of {m : Memory} {X1 RA : BitVec 64} (H : BitVec 128)
    (hT : Readable m X1 (htable4 H)) (hR : Readable m RA data2) : TblOk m X1 RA (table4 H) := by
  have hl := htable4_length H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [shl4]; exact canRead_slice hT (16 * n) 8 (by omega)
  · intro n hn
    rw [shl4, BitVec.add_assoc]
    exact canRead_slice hT (16 * n + 8) 8 (by omega) |> fun x => by
      simpa [BitVec.ofNat_add] using x
  · intro n hn
    rw [shl4]
    refine read64_eq_of hT (16 * n) (by omega) _ (fun j hj => ?_)
    rw [htable_get H n j hn (by omega) (by omega)]
    exact blk_hi H n j hj _
  · intro n hn
    rw [shl4, BitVec.add_assoc, show BitVec.ofNat 64 (16 * n) + 8#64 = BitVec.ofNat 64 (16 * n + 8) by bv_omega]
    refine read64_eq_of hT (16 * n + 8) (by omega) _ (fun j hj => ?_)
    have e : (htable4 H)[16 * n + 8 + j]'(by omega) = (htable4 H)[16 * n + (8 + j)]'(by omega) := by
      congr 1; omega
    rw [e, htable_get H n (8 + j) hn (by omega) (by omega)]
    exact blk_lo H n j hj _
  · intro n hn
    rw [shl3]; exact canRead_slice hR (8 * n) 8 (by rw [data2_length]; omega)
  · intro n hn
    rw [shl3]
    refine read64_eq_of hR (8 * n) (by rw [data2_length]; omega) _ (fun j hj => ?_)
    exact rem_data2 n hn j hj _

end AesGcmDebianAll.C4.Gm

end
end

section
section
/-! # `gcm_gmult_4bit`: the words before the byte loop -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.C4.Gm

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian Sp80038D

theorem reloc2 : T.relocAt? (F + 4 * 2) =
    some { off := F + 4 * 2, kind := .adrpHi21, sym := remSym } := by
  unfold T opensslDebianAesGcmAllText CodeBlock.relocAt? F remSym; decide +kernel
theorem reloc3 : T.relocAt? (F + 4 * 2 + 4) =
    some { off := F + 4 * 2 + 4, kind := .addLo12, sym := remSym } := by
  unfold T opensslDebianAesGcmAllText CodeBlock.relocAt? F remSym; decide +kernel
theorem relax2 : T.relaxableAt (F + 4 * 2) = true := by
  unfold T opensslDebianAesGcmAllText CodeBlock.relaxableAt CodeBlock.relocAt? F; decide +kernel
theorem word2 : T.wordAt (F + 4 * 2) = 0x90000008#32 :=
  wordAt_of_slice sl 2 (by unfold words; decide)
theorem word3 : T.wordAt (F + 4 * 2 + 4) = 0x91000108#32 :=
  wordAt_of_slice sl 3 (by unfold words; decide)

theorem target2 (pl : Placement) :
    T.target pl { off := F + 4 * 2, kind := .adrpHi21, sym := remSym } = pl.ρ remSym := by
  have h : lookup remSym opensslDebianAesGcmAllText.symbols = none := by
    unfold opensslDebianAesGcmAllText remSym; decide +kernel
  unfold T
  simp [CodeBlock.target, CodeBlock.resolve, h, addSignedAddr]


section run
variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

set_option maxHeartbeats 4000000 in
/-- Words 0 to 18: load the last byte, the reduction table address, and `Z = T[lo] ⋅ T[hi]`. -/
theorem pre (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (hC : (P pl ex).CodeLoaded s0.mem) (r : BitVec 5 → BitVec 64) (ps : PState)
    (T : Nat → BitVec 64 × BitVec 64) (xi : List (BitVec 8)) (X0 X1 RA : BitVec 64)
    (h0 : r 0#5 = X0) (h1 : r 1#5 = X1) (hRA : RA = pl.ρ remSym)
    (hx : ∀ i < 16, s0.mem.canRead (X0 + BitVec.ofNat 64 i) 1 = true ∧
      s0.mem.read8 (X0 + BitVec.ofNat 64 i) = xi.getD i 0)
    (tb : TblOk s0.mem X1 RA T) :
    Reach cpu (P pl ex) (St pl s0 0 r ps) (fun s => ∃ r' ps', s = St pl s0 19 r' ps' ∧
      r' 2#5 = (ZB T xi 0).1 ∧ r' 3#5 = (ZB T xi 0).2 ∧ r' 5#5 = X0 + BitVec.ofNat 64 (14 - 0) ∧
      r' 0#5 = X0 ∧ r' 1#5 = X1 ∧ r' 8#5 = RA ∧
      (∀ i : BitVec 5, (19 ≤ i.toNat ∧ i.toNat ≤ 30) → r' i = r i)) := by
  subst hRA
  have hxb := hx 15 (by omega)
  have vb : s0.mem.read8 (X0 + 0xf#64) = xi.getD 15 0 := hxb.2
  have cb : s0.mem.canRead (X0 + 0xf#64) 1 = true := hxb.1
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_hint 0x22#7) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_ldrb_off 2#5 0#5 (by decide) (by decide) 0xf#64 (by simpa [h0] using cb)) ?_
  refine adrp_add (pl := pl) (ex := ex) (AesGcmAllFw.placeable hE) reloc2 reloc3 relax2 word2 word3
    (n := 8#5) (by decide) hrun hC ?_
  rw [target2]
  have eA : pl.base + BitVec.ofNat 64 (F + 4 * 2 + 8) = A pl 4 := by
    unfold A; congr 2
  rw [eA]
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_add_imm 5#5 0#5 (by decide) (by decide) 0xe#12) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_and_imm 3#5 2#5 (by decide) (by decide) 0xf0#64) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_bitfield .UBFM 2#5 2#5 (by decide) (by decide) 60 3) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_add_shift0 6#5 1#5 3#5 (by decide) (by decide) (by decide)) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_add_shift0 4#5 1#5 2#5 (by decide) (by decide) (by decide)) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_ldr64_reg 7#5 1#5 3#5 (by decide) (by decide) (by decide) 0 (by simpa [upd, h0, h1, vb, ubfiz_eval] using th_can tb (xi.getD 15 0))) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_ldr64_gpr 3#5 4#5 (by decide) (by decide) 8#64 (by simpa [upd, h0, h1, vb, ubfiz_eval] using tll_can tb (xi.getD 15 0))) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_ldr64_reg 2#5 1#5 2#5 (by decide) (by decide) (by decide) 0 (by simpa [upd, h0, h1, vb, ubfiz_eval] using tl_can tb (xi.getD 15 0))) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_and_imm 4#5 3#5 (by decide) (by decide) 0xf#64) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_ldr64_gpr 6#5 6#5 (by decide) (by decide) 8#64 (by simpa [upd, h0, h1, vb, ubfiz_eval] using thl_can tb (xi.getD 15 0))) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_ldr64_reg 4#5 8#5 4#5 (by decide) (by decide) (by decide) 3 (by simpa [upd] using rem_can tb _)) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_extr 3#5 2#5 3#5 (by decide) (by decide) (by decide) 4) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_eor_shift 2#5 7#5 2#5 (by decide) (by decide) (by decide) .LSR 4) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_eor_shift 3#5 3#5 6#5 (by decide) (by decide) (by decide) .LSL 0) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_eor_shift 2#5 2#5 4#5 (by decide) (by decide) (by decide) .LSL 0) ?_
  have hb : s0.mem.read8 (r 0#5 + 0xf#64) = xi.getD 15 0 := by rw [h0]; exact vb
  refine Reach.done ⟨_, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h0, h1, vb, ubfiz_eval, shift64,
      Nat.reduceMod, BitVec.shiftLeft_zero, BitVec.zero_eq, tl_val tb, tll_val tb, th_val tb, thl_val tb, rem_val tb]
    exact (congrArg Prod.fst (ss_code T (T ((xi.getD 15 0).toNat % 16)) ((xi.getD 15 0).toNat / 16)
      _ _ _ rfl rfl rfl)).symm
  · simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h0, h1, vb, ubfiz_eval, shift64,
      Nat.reduceMod, BitVec.shiftLeft_zero, BitVec.zero_eq, tl_val tb, tll_val tb, th_val tb, thl_val tb, rem_val tb]
    exact (congrArg Prod.snd (ss_code T (T ((xi.getD 15 0).toNat % 16)) ((xi.getD 15 0).toNat / 16)
      _ _ _ rfl rfl rfl)).symm
  · simp [upd, h0]
  · simp [upd, h0]
  · simp [upd, h1]
  · simp [upd]
  · intro i hi
    have : ∀ k : BitVec 5, k.toNat < 13 → i ≠ k := by
      rintro k hk rfl; omega
    simp [upd, this 2#5 (by decide), this 3#5 (by decide), this 4#5 (by decide), this 5#5 (by decide),
      this 6#5 (by decide), this 7#5 (by decide), this 8#5 (by decide)]

end run

end AesGcmDebianAll.C4.Gm

end
end

section
section
/-! # `gcm_gmult_4bit`: the store of the result and the return -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.C4.Gm

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian Sp80038D

section run
variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

set_option maxHeartbeats 4000000 in
/-- From word 46 on: the store, the zeroing and the return. -/
theorem tail46 (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (hC : (P pl ex).CodeLoaded s0.mem) (R : BitVec 5 → BitVec 64) (ps : PState)
    (X0 w2 w3 : BitVec 64) (h0 : R 0#5 = X0) (h2 : R 2#5 = w2) (h3 : R 3#5 = w3)
    (hk : ∀ i : BitVec 5, (19 ≤ i.toNat ∧ i.toNat ≤ 30) → R i = s0.regs.regs i)
    (cw1 : s0.mem.canWrite (X0 + 0#64) 8 = true) (cw2 : s0.mem.canWrite (X0 + 0#64 + 8#64) 8 = true) :
    Reach cpu (P pl ex) (St pl s0 46 R ps) (fun s => ∃ r' ps',
      s = mkS s0 (r' 30#5) r' s0.sp ps'
        ((s0.mem.write64 (X0 + 0#64) w2).write64 (X0 + 0#64 + 8#64) w3) s0.vregs.regs ∧
      (∀ i : BitVec 5, (19 ≤ i.toNat ∧ i.toNat ≤ 30) → r' i = s0.regs.regs i)) := by
  have hf := ft hE hC 46 (by omega) (by omega) (by omega)
    (.stp .W64 (.gpr 2#5) (.gpr 3#5) (.Offset (.gpr 0#5) 0#64)) (by decide)
  refine Reach.mkC hrun hC hf (fun hC' => ?_)
  have cw1' : s0.mem.canWrite (R 0#5 + 0#64) 8 = true := by rw [h0]; exact cw1
  have cw2' : s0.mem.canWrite (R 0#5 + 0#64 + 8#64) 8 = true := by rw [h0]; exact cw2
  have e := ex_stp64_gpr (svc := evalSvc (P pl ex).svc) (s0 := s0) (pc := A pl 46) (sp := s0.sp) (ps := ps) (m := s0.mem) (v := s0.vregs.regs) (r := R) 2#5 3#5 0#5 (by decide) (by decide) (by decide) 0#64 cw1' cw2'
  rw [e] at hC' ⊢
  rw [h0, h2, h3]
  have hC2 : (P pl ex).CodeLoaded ((s0.mem.write64 (X0 + 0#64) w2).write64 (X0 + 0#64 + 8#64) w3) := by
    rw [← h0, ← h2, ← h3]; exact hC'
  rw [A4 (pl := pl) 46]
  refine goM4 hE hrun hC2 (k := 47) (by omega) (by omega) (by omega) _ (by decide)
    (ex_movz64 0#5 (by decide) 0#16) ?_
  refine goM4 hE hrun hC2 (k := 48) (by omega) (by omega) (by omega) _ (by decide)
    (ex_movz64 1#5 (by decide) 0#16) ?_
  refine goM4 hE hrun hC2 (k := 49) (by omega) (by omega) (by omega) _ (by decide)
    (ex_movz64 2#5 (by decide) 0#16) ?_
  refine goM4 hE hrun hC2 (k := 50) (by omega) (by omega) (by omega) _ (by decide)
    (ex_movz64 3#5 (by decide) 0#16) ?_
  refine goM4 hE hrun hC2 (k := 51) (by omega) (by omega) (by omega) _ (by decide)
    (ex_movz64 4#5 (by decide) 0#16) ?_
  refine goM4 hE hrun hC2 (k := 52) (by omega) (by omega) (by omega) _ (by decide)
    (ex_movz64 5#5 (by decide) 0#16) ?_
  refine goM4 hE hrun hC2 (k := 53) (by omega) (by omega) (by omega) _ (by decide)
    (ex_movz64 6#5 (by decide) 0#16) ?_
  refine goM4 hE hrun hC2 (k := 54) (by omega) (by omega) (by omega) _ (by decide)
    (ex_movz64 7#5 (by decide) 0#16) ?_
  refine goM4 hE hrun hC2 (k := 55) (by omega) (by omega) (by omega) _ (by decide)
    (ex_movz64 8#5 (by decide) 0#16) ?_
  refine goM4 hE hrun hC2 (k := 56) (by omega) (by omega) (by omega) _ (by decide)
    (ex_movz64 9#5 (by decide) 0#16) ?_
  refine goM4 hE hrun hC2 (k := 57) (by omega) (by omega) (by omega) _ (by decide)
    (ex_movz64 10#5 (by decide) 0#16) ?_
  refine goM4 hE hrun hC2 (k := 58) (by omega) (by omega) (by omega) _ (by decide)
    (ex_movz64 11#5 (by decide) 0#16) ?_
  refine goM4 hE hrun hC2 (k := 59) (by omega) (by omega) (by omega) _ (by decide)
    (ex_movz64 12#5 (by decide) 0#16) ?_
  refine Reach.step hrun (ft hE hC2 60 (by omega) (by omega) (by omega) _ (by decide)) ex_ret
    (Reach.done ⟨_, ps, rfl, ?_⟩)
  · intro i hi
    have : ∀ k : BitVec 5, k.toNat < 13 → i ≠ k := by
      rintro k hk rfl; omega
    simp [upd, this 0#5 (by decide), this 1#5 (by decide), this 2#5 (by decide), this 3#5 (by decide),
      this 4#5 (by decide), this 5#5 (by decide), this 6#5 (by decide), this 7#5 (by decide),
      this 8#5 (by decide), this 9#5 (by decide), this 10#5 (by decide), this 11#5 (by decide),
      this 12#5 (by decide)]
    exact hk i hi

set_option maxHeartbeats 4000000 in
theorem tail (hE : EnvOk pl ex) {s0 : State} (hrun : s0.status = .Running)
    (hC : (P pl ex).CodeLoaded s0.mem) (r : BitVec 5 → BitVec 64) (ps : PState)
    (X0 z2 z3 : BitVec 64) (h0 : r 0#5 = X0) (h2 : r 2#5 = z2) (h3 : r 3#5 = z3)
    (hk : ∀ i : BitVec 5, (19 ≤ i.toNat ∧ i.toNat ≤ 30) → r i = s0.regs.regs i)
    (cw1 : s0.mem.canWrite (X0 + 0#64) 8 = true) (cw2 : s0.mem.canWrite (X0 + 0#64 + 8#64) 8 = true) :
    Reach cpu (P pl ex) (St pl s0 44 r ps) (fun s => ∃ r' ps',
      s = mkS s0 (r' 30#5) r' s0.sp ps'
        ((s0.mem.write64 (X0 + 0#64) (Arm64.rev64 z2)).write64 (X0 + 0#64 + 8#64) (Arm64.rev64 z3))
        s0.vregs.regs ∧
      (∀ i : BitVec 5, (19 ≤ i.toNat ∧ i.toNat ≤ 30) → r' i = s0.regs.regs i)) := by
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_rev64g 2#5 2#5 (by decide) (by decide)) ?_
  refine go4 hE hrun hC (by omega) (by omega) (by omega) _ (by decide)
    (ex_rev64g 3#5 3#5 (by decide) (by decide)) ?_
  refine tail46 hE hrun hC _ _ X0 _ _ (by simp [upd, h0]) (by simp [upd, h2]) (by simp [upd, h3]) ?_ cw1 cw2
  intro i hi
  have : ∀ k : BitVec 5, k.toNat < 4 → i ≠ k := by
    rintro k hk rfl; omega
  simp [upd, this 2#5 (by decide), this 3#5 (by decide)]
  exact hk i hi

end run

end AesGcmDebianAll.C4.Gm

end
end

section
section
/-! # The bytes `gcm_gmult_4bit` stores -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.C4.Gm

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian Sp80038D

theorem rev64_byte (z : BitVec 64) (j : Nat) (hj : j < 8) :
    (Arm64.rev64 z).extractLsb' (8 * j) 8 = z.extractLsb' (8 * (7 - j)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases j <;> interval_cases i <;>
    simp only [Arm64.rev64, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append] <;> simp

theorem final_bytes (xi : List (BitVec 8)) (hl : xi.length = 16) (z1 z2 : BitVec 64) :
    splice (splice xi 0 (unpack64 (Arm64.rev64 z1))) 8 (unpack64 (Arm64.rev64 z2)) =
      bytesOfBlock (z1 ++ z2) := by
  have u1 : (unpack64 (Arm64.rev64 z1)).length = 8 := by rw [unpack64_eq_leBytes]; exact leBytes_length _ _
  have u2 : (unpack64 (Arm64.rev64 z2)).length = 8 := by rw [unpack64_eq_leBytes]; exact leBytes_length _ _
  have e : splice (splice xi 0 (unpack64 (Arm64.rev64 z1))) 8 (unpack64 (Arm64.rev64 z2)) =
      unpack64 (Arm64.rev64 z1) ++ unpack64 (Arm64.rev64 z2) := by
    simp only [splice, u1, u2, List.take_zero, List.nil_append, List.length_append]
    have t1 : List.take 8 (unpack64 (Arm64.rev64 z1) ++ List.drop (0 + 8) xi) = unpack64 (Arm64.rev64 z1) := by
      rw [List.take_append_of_le_length (by omega)]; exact List.take_of_length_le (by omega)
    have t2 : List.drop (8 + 8) (unpack64 (Arm64.rev64 z1) ++ List.drop (0 + 8) xi) = [] := by
      apply List.drop_eq_nil_of_le; simp [u1, hl]
    rw [t1, t2, List.append_nil]
  rw [e]
  apply List.ext_getElem (by simp [u1, u2, bytesOfBlock])
  intro j h1 h2
  simp only [bytesOfBlock, List.getElem_map, List.getElem_range]
  have ub : ∀ (w : BitVec 64) (k : Nat) (hk : k < 8), (unpack64 w)[k]'(by rw [unpack64_eq_leBytes]; simp [leBytes_length]; omega)
      = w.extractLsb' (8 * k) 8 := by
    intro w k hk
    simp only [unpack64_eq_leBytes]
    exact leBytes_getElem 8 w k _
  have hj16 : j < 16 := by simpa [bytesOfBlock] using h2
  by_cases hj : j < 8
  · rw [List.getElem_append_left (by omega), ub _ j hj, rev64_byte _ j hj]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]
    rw [BitVec.getLsbD_append]
    simp only [show ¬ (8 * (15 - j) + i < 64) by omega, decide_false, cond_false]
    congr 1; omega
  · rw [List.getElem_append_right (by rw [u1]; omega)]
    simp only [u1]
    rw [ub _ _ (by omega), rev64_byte _ _ (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]
    rw [BitVec.getLsbD_append]
    simp only [show 8 * (15 - j) + i < 64 by omega, decide_true, cond_true]
    congr 1; omega

end AesGcmDebianAll.C4.Gm

end
end

section
section
/-! # `gcm_gmult_4bit` meets its contract -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.C4.Gm

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmDebian Sp80038D

theorem lookup_gmult : lookup "gcm_gmult_4bit [libcrypto_lib_gcm128]" opensslDebianAesGcmAllText.symbols =
    some F := by
  unfold opensslDebianAesGcmAllText F; decide +kernel

theorem gmult_ok : internalOk "gcm_gmult_4bit [libcrypto_lib_gcm128]" (fun _ _ => gmult4Spec) := by
  refine internalOk_of F lookup_gmult (by unfold opensslDebianAesGcmAllText; decide +kernel)
    fun cpu pl ex hE x R s0 hpc hrun hpre hal hCL => ?_
  obtain ⟨ro, H, xi⟩ := x
  simp only [gmult4Spec] at hpre
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨hxl, hpre⟩ := hpre
  set X0 := s0.readReg64 .x0 with hX0
  set X1 := s0.readReg64 .x1 with hX1
  rw [sepConj_assoc] at hpre
  have hxi : Readable s0.mem X0 xi := readable_of_rw hpre
  have hT : Readable s0.mem X1 (htable4 H) := readable_of_bytesIn (ro := ro)
    (F := (X0 ↦ₛ xi) ∗ roData pl ∗ R) (Satisfies.of_eq hpre (by ac_rfl))
  obtain ⟨SA, SB, SC, hrd⟩ := roData_rem pl
  have hR : Readable s0.mem (pl.ρ remSym) data2 := readable_of_ro
    (F := (X0 ↦ₛ xi) ∗ bytesIn ro X1 (htable4 H) ∗ SA ∗ SB ∗ SC ∗ R)
    (Satisfies.of_eq hpre (by rw [hrd]; ac_rfl))
  have tb := tblOk_of H hT hR
  have hx : ∀ i < 16, s0.mem.canRead (X0 + BitVec.ofNat 64 i) 1 = true ∧
      s0.mem.read8 (X0 + BitVec.ofNat 64 i) = xi.getD i 0 := by
    intro i hi
    refine ⟨canRead_slice hxi i 1 (by omega), ?_⟩
    have hi' : i < xi.length := by omega
    rw [read8_of hxi i hi']
    simp [List.getD_eq_getElem?_getD, hi']
  have cw1 : s0.mem.canWrite (X0 + 0#64) 8 = true := by
    have := (sat_write64' hpre 0 (by omega) 0#64).1
    simpa using this
  have cw2 : s0.mem.canWrite (X0 + 0#64 + 8#64) 8 = true := by
    have := (sat_write64' hpre 8 (by omega) 0#64).1
    simpa [BitVec.add_assoc] using this
  have e0 : s0 = St pl s0 0 s0.regs.regs s0.pstate := by
    unfold St
    have hpc' : s0.pc = A pl 0 := by rw [hpc]; simp [A]
    rw [← hpc']
    exact (mkS_self s0).symm
  have rd : ∀ i : BitVec 5, i ≠ 31#5 → s0.readReg64 (.gpr i) = s0.regs.regs i :=
    fun i hi => readGpr_eq s0 i hi
  have h0 : s0.regs.regs 0#5 = X0 := (rd 0#5 (by decide)).symm
  have h1 : s0.regs.regs 1#5 = X1 := (rd 1#5 (by decide)).symm
  have hreach : Reach cpu (P pl ex) (St pl s0 0 s0.regs.regs s0.pstate) (fun sf => ∃ r' ps',
      sf = mkS s0 (r' 30#5) r' s0.sp ps'
        ((s0.mem.write64 (X0 + 0#64) (Arm64.rev64 (ZB (table4 H) xi 15).1)).write64 (X0 + 0#64 + 8#64)
          (Arm64.rev64 (ZB (table4 H) xi 15).2)) s0.vregs.regs ∧
      (∀ i : BitVec 5, (19 ≤ i.toNat ∧ i.toNat ≤ 30) → r' i = s0.regs.regs i)) := by
    refine Reach.trans (pre hE hrun hCL s0.regs.regs s0.pstate (table4 H) xi X0 X1 (pl.ρ remSym) h0 h1 rfl hx tb) ?_
    rintro _ ⟨r1, ps1, rfl, e2, e3, e5, e0', e1', e8', ek⟩
    refine Reach.trans (loop hE hrun hCL (table4 H) xi X0 X1 (pl.ρ remSym) hx tb 14 0 r1 ps1 (by omega)
      e0' e1' e8' e2 e3 e5) ?_
    rintro _ ⟨r2, ps2, rfl, a2, a3, a0, ak⟩
    exact tail hE hrun hCL r2 ps2 X0 _ _ (a0.trans e0') a2 a3
      (fun i hi => (ak i hi).trans (ek i hi)) cw1 cw2
  suffices Reach cpu (P pl ex) (St pl s0 0 s0.regs.regs s0.pstate)
      (Done pl ((fun _ _ => gmult4Spec) cpu pl) (ro, H, xi) R s0) by
    rwa [← e0] at this
  refine Reach.mono hreach ?_
  rintro _ ⟨r', ps', rfl, hk⟩
  have hmul : (ZB (table4 H) xi 15).1 ++ (ZB (table4 H) xi 15).2 = mul (blockOfBytes xi) H := by
    have := ZB_15 (table4 H) xi hxl
    rw [← gmult4Ref_table4_eq_mul H xi hxl, ← this]
    rfl
  have l2 : (unpack64 (Arm64.rev64 (ZB (table4 H) xi 15).1)).length = 8 := by
    rw [unpack64_eq_leBytes]; exact leBytes_length _ _
  have l3 : (unpack64 (Arm64.rev64 (ZB (table4 H) xi 15).2)).length = 8 := by
    rw [unpack64_eq_leBytes]; exact leBytes_length _ _
  have hw1 := (sat_write64' hpre 0 (by omega) (Arm64.rev64 (ZB (table4 H) xi 15).1)).2
  have hlen : (splice xi 0 (unpack64 (Arm64.rev64 (ZB (table4 H) xi 15).1))).length = 16 := by
    rw [splice_length _ _ _ (by omega)]; exact hxl
  have hw2 := (sat_write64' hw1 8 (by omega) (Arm64.rev64 (ZB (table4 H) xi 15).2)).2
  have hfin := final_bytes xi hxl (ZB (table4 H) xi 15).1 (ZB (table4 H) xi 15).2
  rw [hmul] at hfin
  rw [hfin] at hw2
  refine done_of_mkS (s1 := s0) hrun (hk 30#5 (by decide)) rfl
    (fun k h1 h2 => hk k ⟨h1, by omega⟩) (fun _ _ _ => rfl) ?_
  simp only [gmult4Spec]
  rw [show X0 + 0#64 + 8#64 = X0 + BitVec.ofNat 64 8 by bv_omega]
  exact Satisfies.of_eq hw2 (by simp only [sepConj_assoc]; rfl)

end AesGcmDebianAll.C4.Gm

end
end

section
section
set_option autoImplicit false

namespace AesGcmDebianAll

theorem internalOk_gcm_gmult_4bit :
    internalOk "gcm_gmult_4bit [libcrypto_lib_gcm128]" (fun _ _ => gmult4Spec) :=
  C4.Gm.gmult_ok

end AesGcmDebianAll

end
end

section
open AesGcmDebianAll

theorem solution :
    internalOk "gcm_gmult_4bit [libcrypto_lib_gcm128]" (fun _ _ => gmult4Spec) := by
  apply AesGcmDebianAll.internalOk_gcm_gmult_4bit <;> assumption

end
