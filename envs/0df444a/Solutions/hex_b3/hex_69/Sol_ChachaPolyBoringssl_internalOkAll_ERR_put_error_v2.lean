-- Prove2me | solution 1 for ChachaPolyBoringssl.internalOkAll_ERR_put_error_v2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T16:25:30.987572+00:00
-- url     : https://prove2.me/submissions/94cc0cb8-647f-4879-b310-f825ff847a65

import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Mathlib.Data.List.Induction
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Theorems.hex_02.hex_22.Thm_UserSpace_range_of_owns
import Theorems.hex_5f.hex_eb.Thm_ChachaPolyBoringssl_internalOkAll_CRYPTO_get_set_thread_local_v2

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
theorem holds_sepExists_iff {α : Sort _} {P : α → SepProp} {h : Heap} :
    (sepExists P).holds h ↔ ∃ x, (P x).holds h := Iff.rfl
end SepProp

theorem holds_pointsTo8_iff {a : BitVec 64} {v : BitVec 8} {h : Heap} :
    (pointsTo8 a v).holds h ↔ h = Heap.singleton a v := Iff.rfl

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

theorem sepExists_sepConj {α : Sort _} (P : α → SepProp) (Q : SepProp) :
    ((∃∗ x, P x) ∗ Q) = ∃∗ x, (P x ∗ Q) := by
  ext h
  simp only [SepProp.holds_sepConj_iff, SepProp.holds_sepExists_iff]
  constructor
  · rintro ⟨h₁, h₂, hd, rfl, ⟨x, hp⟩, hq⟩; exact ⟨x, h₁, h₂, hd, rfl, hp, hq⟩
  · rintro ⟨x, h₁, h₂, hd, rfl, hp, hq⟩; exact ⟨h₁, h₂, hd, rfl, ⟨x, hp⟩, hq⟩

theorem sat_sepExists {m : Memory} {α : Sort _} {P : α → SepProp} :
    (m ⊨ ∃∗ x, P x) ↔ ∃ x, m ⊨ P x := by
  constructor
  · intro hs
    obtain ⟨h, ⟨x, hp⟩, hm⟩ := SepProp.satisfies_iff.mp hs
    exact ⟨x, SepProp.satisfies_iff.mpr ⟨h, hp, hm⟩⟩
  · rintro ⟨x, hs⟩
    obtain ⟨h, hp, hm⟩ := SepProp.satisfies_iff.mp hs
    exact SepProp.satisfies_iff.mpr ⟨h, ⟨x, hp⟩, hm⟩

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
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace ChachaPoly2Fw


open Arm64

def upd {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : BitVec 5 → α :=
  fun j => if j = i then v else r j

@[simp] theorem upd_same {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : upd r i v i = v := by
  simp [upd]

theorem upd_ne {α : Type} (r : BitVec 5 → α) {i j : BitVec 5} (v : α) (h : j ≠ i) :
    upd r i v j = r j := by
  simp [upd, h]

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

end ChachaPoly2Fw
end

section
/-! # Execution by backward chaining, and the loop rules

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` on `cpu`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace ChachaPoly2Fw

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

/-- Code loaded before stays loaded after any run. -/
theorem codeLoaded_steps {p : Program} {s s' : State} (h : Steps p s s') (hL : p.CodeLoaded s.mem) :
    p.CodeLoaded s'.mem := Arm64Facts.steps_codeLoaded_v2 h hL

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- `pc + 4` at an address `base + k`. -/
theorem pc4 (b : BitVec 64) (k : Nat) :
    b + BitVec.ofNat 64 k + 4#64 = b + BitVec.ofNat 64 (k + 4) :=
  pc_add b k 4

/-! ## Loops -/

end ChachaPoly2Fw
end

section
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

namespace ChachaPoly2Fw

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2

abbrev P (pl : Placement) (ex : String → Option (State → State)) : Program :=
  bsslAeadLib.program pl ex

abbrev T : CodeBlock := bsslAeadText

theorem lib_text : bsslAeadLib.text = bsslAeadText := by
  unfold bsslAeadLib; rfl

theorem text_code : bsslAeadText.code = bsslAeadPlacedCode := by
  unfold bsslAeadText; rfl

theorem code_length : bsslAeadPlacedCode.length = 28888 := by decide +kernel

theorem text_length : bsslAeadLib.text.code.length = 28888 := by
  rw [lib_text, text_code, code_length]

theorem text_externs : bsslAeadText.externs =
    ["OPENSSL_memory_alloc", "OPENSSL_memory_free", "__errno_location", "abort", "calloc", "free",
      "malloc", "memmove", "memset", "pthread_getspecific", "pthread_key_create", "pthread_mutex_lock",
      "pthread_mutex_unlock", "pthread_once", "pthread_setspecific"] := by unfold bsslAeadText; rfl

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

theorem placeable (h : EnvOk cpu env ex) : bsslAeadLib.Placeable env.pl := h.2.1
theorem linkOk (h : EnvOk cpu env ex) : Link.PlacedLib.LinkOk bsslAeadLib env.pl ex := h.2.2.1
theorem hooksOk (h : EnvOk cpu env ex) : HooksOk env ex := h.2.2.2.2.2.2.1
theorem reliableHooks (h : EnvOk cpu env ex) (hr : env.reliable = true) : ReliableHooks env ex :=
  h.2.2.2.2.2.2.2 hr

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

/-- The stub lookup returns the hook of `e` when hooks agree at equal addresses. -/
theorem findSome_stub {pl : Placement} {ex : String → Option (State → State)} {fns : List String}
    (hag : Link.HooksAgree fns pl.ρ ex) (e : String) (he : e ∈ fns) :
    ∀ L : List String, (∀ x ∈ L, x ∈ fns) →
      (L.map fun e' => (e', (pl.ρ e' - pl.base).toNat)).findSome?
        (fun (n, o) => if o == (pl.ρ e - pl.base).toNat then ex n else none) =
      if L.any (fun e' => (pl.ρ e' - pl.base).toNat == (pl.ρ e - pl.base).toNat) then ex e else none
  | [], _ => by simp
  | a :: L, hL => by
    have ih := findSome_stub hag e he L (fun x hx => hL x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.findSome?_cons, List.any_cons]
    by_cases hc : (pl.ρ a - pl.base).toNat = (pl.ρ e - pl.base).toNat
    · have hρ : pl.ρ a = pl.ρ e := by
        have := BitVec.eq_of_toNat_eq hc
        simpa using this
      have hx : ex a = ex e := hag a (hL a (by simp)) e he hρ
      simp only [hc, beq_self_eq_true, if_true, Bool.true_or, hx]
      cases h : ex e with
      | none => simp only [ih]; split <;> simp [h]
      | some f => rfl
    · have hc' : ((pl.ρ a - pl.base).toNat == (pl.ρ e - pl.base).toNat) = false := by
        simpa using hc
      simp only [hc', Bool.false_eq_true, if_false, Bool.false_or, ih]

theorem externFns_eq : Link.PlacedLib.externFns bsslAeadLib =
    bsslAeadText.externs := by
  unfold Link.PlacedLib.externFns
  rw [lib_text, text_externs]
  unfold bsslAeadLib bsslAeadData
  decide

/-- Under `LinkOk`, the hook found at an external function's address is its own. -/
theorem hook_extern {pl : Placement} {ex : String → Option (State → State)}
    (hL : Link.PlacedLib.LinkOk bsslAeadLib pl ex) (e : String)
    (he : e ∈ bsslAeadText.externs) :
    (P pl ex).externAt? (pl.ρ e) = ex e := by
  have h := findSome_stub hL.1 e (externFns_eq ▸ he) bsslAeadText.externs
    (fun x hx => externFns_eq ▸ hx)
  have hany : bsslAeadText.externs.any
      (fun e' => (pl.ρ e' - pl.base).toNat == (pl.ρ e - pl.base).toNat) = true := by
    rw [List.any_eq_true]; exact ⟨e, he, by simp⟩
  rw [hany, if_pos rfl] at h
  rw [prog_externAt, h]
  cases ex e with
  | some f => rfl
  | none =>
    rw [Option.none_or, findSome_none]; intro x _; exact ite_self _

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

/-- The bytes of the code at offset `F` are the little-endian words `W`. Prove it once per
function (or per segment) by `unfold Slice; decide +kernel`. -/
def Slice (F : Nat) (W : List (BitVec 32)) : Prop :=
  (bsslAeadPlacedCode.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE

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

end ChachaPoly2Fw
end

section
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Fw

open Arm64 Arm64.Obj

theorem awc_false_fst (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_setWidth]
  omega

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_stp64_pre_sp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hw1 : m.canWrite (sp + off) 8 = true)
    (hw2 : m.canWrite (sp + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 (.gpr a) (.gpr b) (.PreIndex .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r (sp + off) ps
        ((m.write64 (sp + off) (r a)).write64 (sp + off + 8#64) (r b)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw1, hw2, ha, hb,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_stp64_sp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hw1 : m.canWrite (sp + off) 8 = true)
    (hw2 : m.canWrite (sp + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 (.gpr a) (.gpr b) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps ((m.write64 (sp + off) (r a)).write64 (sp + off + 8#64) (r b)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw1, hw2, ha, hb,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_ldp64_sp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hr1 : m.canRead (sp + off) 8 = true)
    (hr2 : m.canRead (sp + off + 8#64) 8 = true) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a (m.read64 (sp + off))) b (m.read64 (sp + off + 8#64)))
        sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hr1, hr2, ha, hb,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldp64_post_sp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hr1 : m.canRead sp 8 = true)
    (hr2 : m.canRead (sp + 8#64) 8 = true) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.PostIndex .sp off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a (m.read64 sp)) b (m.read64 (sp + 8#64)))
        (sp + off) ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hr1, hr2, ha, hb,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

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

theorem ex_add_gpr_sp (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (sp + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd]

theorem ex_add_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd, hn]

theorem ex_movz32 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W32 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((imm.zeroExtend 64).truncate 32 |>.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, State.writeReg, hd]

theorem ex_cbz (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W64 false (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if r t = 0#64 then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : r t = 0#64 <;> simp [execInstWithSvc, State.readReg, ht, h]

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

theorem ex_nop :
    execInstWithSvc svc .nop (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_ret :
    execInstWithSvc svc (.ret (.gpr 30#5)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r 30#5) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_str64_gpr (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr a) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (r n + off) (r a)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ha, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_str64_sp (a : BitVec 5) (ha : a ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hw : m.canWrite (sp + off) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr a) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (sp + off) (r a)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw, ha,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_ldr64_sp (a : BitVec 5) (ha : a ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hr : m.canRead (sp + off) 8 = true) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr a) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r a (m.read64 (sp + off))) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hr, ha,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

end exec

/-! ## Flags of `cmp` -/

theorem al16_iff (x : BitVec 64) : (x &&& 0b1111#64 = 0#64) ↔ x.toNat % 16 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and]
  have : (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  simp

theorem sat_false {m : Memory} {F : SepProp} (h : m ⊨ ⌜False⌝ ∗ F) : False :=
  (sat_pure_sep.mp h).1

end ChachaPoly2Fw
end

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

namespace ChachaPoly2Fw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2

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

theorem decode_branch (w : BitVec 32) (hK : w &&& 0x7c000000#32 = 0x14000000#32) :
    decode w = some (if w.getLsbD 31 then .bl (((w.extractLsb' 0 26).signExtend 64) <<< 2)
      else .b (((w.extractLsb' 0 26).signExtend 64) <<< 2)) := by
  rw [decode]
  simp (config := {maxSteps := 4000000}) (disch := decide) only [beq_false_of_mask hK,
    beq_false_of_mask' hK, Bool.false_and, Bool.or_false, if_false, Bool.false_eq_true]
  rw [if_pos (by simpa using hK)]
  split <;> rfl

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

theorem hi_bits27 (D : BitVec 64) (h1 : -(2^27:Int) ≤ D.toInt) (h2 : D.toInt < 2^27) :
    ∀ i, 27 ≤ i → i < 64 → D.getLsbD i = D.getLsbD 27 := by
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

theorem decode_branchWord (W : BitVec 32) (hW : W &&& 0x7c000000#32 = 0x14000000#32)
    {Pl Tg : BitVec 64} (hr : BranchInRange Pl Tg) :
    decode (branchWord W Pl Tg) =
      some (if W.getLsbD 31 then .bl (Tg - Pl) else .b (Tg - Pl)) := by
  have hhi := hi_bits27 _ hr.2.1 hr.2.2
  have hal := hr.1
  unfold branchWord
  have hlo : ∀ i, i < 2 → (Tg - Pl).getLsbD i = false := by
    intro i hi
    simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    generalize (Tg - Pl).toNat = n at hal ⊢
    interval_cases i <;> simp <;> omega
  generalize Tg - Pl = D at hhi hlo
  have hb := fun i => (show (W.getLsbD i && (0x7c000000#32 : BitVec 32).getLsbD i) = _ by
    rw [← BitVec.getLsbD_and, hW])
  generalize hX : (W &&& 0xfc000000#32) ||| (((D >>> 2).setWidth 32) &&& 0x03ffffff#32) = X
  have hm : X &&& 0x7c000000#32 = 0x14000000#32 := by
    subst hX
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb i
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight]
    interval_cases i <;> simp_all
  have b31 : X.getLsbD 31 = W.getLsbD 31 := by subst hX; simp
  have off : ((X.extractLsb' 0 26).signExtend 64) <<< 2 = D := by
    subst hX
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.msb_eq_getLsbD_last]
    interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;>
      first | exact (hlo _ (by omega)).symm | exact hlo _ (by omega) | rfl |
        exact hhi _ (by omega) (by omega) | exact (hhi _ (by omega) (by omega)).symm
  rw [decode_branch _ hm, b31, off]

/-! ## Relocation entries of the block -/

theorem reloc_mem {off : Nat} {r : RelocEntry} (h : T.relocAt? off = some r) : r ∈ T.relocs :=
  List.mem_of_find?_eq_some h

theorem reloc_off {off : Nat} {r : RelocEntry} (h : T.relocAt? off = some r) : r.off = off := by
  have := List.find?_some h
  simpa using this

theorem reloc_range {pl : Placement} (hP : bsslAeadLib.Placeable pl) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) :
    off % 4 = 0 ∧ off + 4 ≤ 28888 ∧
      T.relocInRange pl r.kind off (pl.base + BitVec.ofNat 64 off) (T.relocTarget pl off r) := by
  have := (textPlaceable hP).relocs_ok r (reloc_mem h)
  rw [reloc_off h, show T.code = bsslAeadPlacedCode from text_code, code_length] at this
  exact this

theorem relocTarget_nonbranch (pl : Placement) (off : Nat) (r : RelocEntry)
    (h1 : r.kind ≠ .call26) (h2 : r.kind ≠ .jump26) : T.relocTarget pl off r = T.target pl r := by
  have : T.b2bNext? r = none := by
    unfold CodeBlock.b2bNext?
    rw [if_neg (by simp [h1, h2])]
  unfold CodeBlock.relocTarget
  rw [this]; split <;> simp_all

/-- A relocation other than a direct branch is never an undefined weak branch. -/
theorem undefWeakBranch_nonbranch (pl : Placement) (r : RelocEntry)
    (h : (r.kind == .call26 || r.kind == .jump26) = false) : T.undefWeakBranch pl r = false := by
  unfold CodeBlock.undefWeakBranch; rw [h]; simp

/-! ## Branches -/

theorem fetch_branch {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : bsslAeadLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) (hk : r.kind = .call26 ∨ r.kind = .jump26)
    (hb : T.b2bNext? r = none) (hnw : T.weakRefs.contains r.sym = false) {w : BitVec 32}
    (hw : T.wordAt off = w) (hW : w &&& 0x7c000000#32 = 0x14000000#32) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (if w.getLsbD 31 then .bl (T.target pl r - (pl.base + BitVec.ofNat 64 off))
        else .b (T.target pl r - (pl.base + BitVec.ofNat 64 off))) := by
  obtain ⟨hal, hlen, hr⟩ := reloc_range hP h
  have ht : T.relocTarget pl off r = T.target pl r := by
    unfold CodeBlock.relocTarget; rw [hb]; split <;> simp_all
  have hnu : T.undefWeakBranch pl r = false := by
    unfold CodeBlock.undefWeakBranch; rw [hnw]; rfl
  have hrel : ∀ o, T.relocAt? o = some r → T.relaxedAt pl o = false := by
    intro o ho
    unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
    rw [ho]
    split
    · rename_i r1 r2 e1 e2
      cases e1
      rcases hk with hk | hk <;> simp [hk]
    · rfl
  have hprev : (decide (4 ≤ off) && T.relaxedAt pl (off - 4)) = false := by
    by_cases h4 : 4 ≤ off
    · unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
      rw [show off - 4 + 4 = off by omega, h]
      split
      · rename_i r1 r2 e1 e2
        cases e2
        rcases hk with hk | hk <;> simp [hk]
      · simp
    · simp [h4]
  have hgot : r.kind.isGotOrTlsIe = false := by rcases hk with hk | hk <;> rw [hk] <;> rfl
  have hpw : T.patchedWord pl off =
      branchWord w (pl.base + BitVec.ofNat 64 off) (T.target pl r) := by
    unfold CodeBlock.patchedWord
    rw [h]
    simp only [hrel off h, hprev, hgot, hnu, ht, hw, Bool.false_and, Bool.false_eq_true, if_false]
    rcases hk with hk | hk <;> rw [hk] <;> rfl
  have hrg : BranchInRange (pl.base + BitVec.ofNat 64 off) (T.target pl r) := by
    rw [ht] at hr
    rcases hk with hk | hk <;> rw [hk] at hr <;> exact hr
  rw [fetch_word hP hCL hal hlen, hpw, decode_branchWord w hW hrg]

/-- `bl sym` (`call26`): `off` the relocated word, `r` its relocation. -/
theorem fetch_bl {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : bsslAeadLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) (hk : r.kind = .call26)
    (hb : T.b2bNext? r = none) (hnw : T.weakRefs.contains r.sym = false)
    (hw : T.wordAt off = 0x94000000#32) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (.bl (T.target pl r - (pl.base + BitVec.ofNat 64 off))) := by
  rw [fetch_branch hP hCL h (Or.inl hk) hb hnw hw (by decide)]; rfl

/-- The target of a relocation against an external symbol with addend `0`. -/
theorem target_extern {pl : Placement} {r : RelocEntry} {sym : String} (hs : r.sym = sym)
    (ha : r.addend = 0) (hx : lookup sym T.symbols = none) : T.target pl r = pl.ρ sym := by
  unfold CodeBlock.target addSignedAddr CodeBlock.resolve
  rw [hs, ha, hx]; rfl

/-- The target of a relocation against a function of the block with addend `0`. -/
theorem target_symbol {pl : Placement} {r : RelocEntry} {sym : String} {o : Nat} (hs : r.sym = sym)
    (ha : r.addend = 0) (hx : lookup sym T.symbols = some o) :
    T.target pl r = pl.base + BitVec.ofNat 64 o := by
  unfold CodeBlock.target addSignedAddr CodeBlock.resolve
  rw [hs, ha, hx]; rfl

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
    (hP : bsslAeadLib.Placeable pl) {off : Nat} {r1 r2 : RelocEntry}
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
  have hnu1 : T.undefWeakBranch pl r1 = false := undefWeakBranch_nonbranch pl r1 (by rw [k1]; decide)
  have hnu2 : T.undefWeakBranch pl r2 = false := undefWeakBranch_nonbranch pl r2 (by rw [k2]; decide)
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
    simp only [hrx, hprev, g1, hnu1, ht1, hw1, Bool.false_and, Bool.false_eq_true, if_false]
    rw [k1]; rfl
  have pw2 : T.patchedWord pl (off + 4) = if pl.relax off then
        adrWord (adrTemplate w2) (pl.base + BitVec.ofNat 64 (off + 4)) (T.target pl r1)
      else lo12Word 0 w2 (T.target pl r1) := by
    unfold CodeBlock.patchedWord
    rw [h2]
    have e4 : off + 4 - 4 = off := by omega
    have d4 : decide (4 ≤ off + 4) = true := by simp
    simp only [hnr2, e4, d4, hrx, g2, hnu2, ht2, tt, hw2, Bool.false_and, Bool.true_and,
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

end ChachaPoly2Fw
end

section
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Fw

open Arm64 Arm64.Obj

theorem memRegion_split (a : BitVec 64) (n k : Nat) (hnk : n + k < 2 ^ 64) :
    memRegion a (n + k) ⊢ memRegion a n ∗ memRegion (a + BitVec.ofNat 64 n) k := by
  intro h hh
  obtain ⟨bs, hb⟩ := memRegion_entails_bytes a (n + k) hnk h hh
  obtain ⟨hl, hb⟩ := pure_sepConj_holds.mp hb
  rw [pointsToBytes_split a bs n (by omega)] at hb
  have e1 : (bs.take n).length = n := by simp [hl]
  have e2 : (bs.drop n).length = k := by simp [hl]
  have m1 := bytes_entails_memRegion a (bs.take n)
  have m2 := bytes_entails_memRegion (a + BitVec.ofNat 64 n) (bs.drop n)
  rw [e1] at m1
  rw [e2] at m2
  exact sepConj_mono m1 m2 h hb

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

theorem add_add_ofNat (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-! ## Writing -/

/-- `bs` with `new` written over it at offset `off`. -/
def splice (bs : List (BitVec 8)) (off : Nat) (new : List (BitVec 8)) : List (BitVec 8) :=
  bs.take off ++ new ++ bs.drop (off + new.length)

theorem splice_length (bs new : List (BitVec 8)) (off : Nat) (h : off + new.length ≤ bs.length) :
    (splice bs off new).length = bs.length := by
  simp [splice]; omega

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

end ChachaPoly2Fw
end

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

namespace ChachaPoly2Fw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 VerifiedLibraries.Musl

/-! ## Judgments -/

/-- What the library lends every call beside the precondition: the read-only data objects and the
two weak GOT slots (`withData`). -/
def Lent (pl : Placement) : SepProp := roData pl ∗ weakGot pl

/-- The goal of a run: the final state of the subroutine entered at `s0` (a normal return). -/
def Done {α : Type} (pl : Placement) (spec : Spec α) (x : α) (R : SepProp) (s0 sf : State) : Prop :=
  Returned s0 sf ∧ CallingConventionPreserved s0 sf ∧
    (sf.mem ⊨ spec.post x s0 sf ∗ Lent pl ∗ R)

/-- The general goal of a run: any outcome the spec (with the lent data) allows. -/
def Outcome {α : Type} (pl : Placement) (spec : Spec α) (x : α) (R : SepProp) (s0 sf : State) : Prop :=
  SubroutineOutcome (withData pl spec) x R s0 sf

theorem outcome_of_done {α : Type} {pl : Placement} {spec : Spec α} {x : α} {R : SepProp}
    {s0 sf : State} (h : Done pl spec x R s0 sf) : Outcome pl spec x R s0 sf :=
  Or.inl ⟨h.1, h.2.1, Satisfies.of_eq h.2.2 (by simp only [withData, Lent, sepConj_assoc])⟩

/-- The hypotheses of a run from the entry of a judgment: `EnvOk` unpacked by the caller (see
`Program`), the entry state running at `entry`, the precondition with `Lent` and the frame, the stack
aligned, the code loaded. -/
def EntryOk {α : Type} (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State))
    (entry : BitVec 64) (spec : Spec α) (x : α) (R : SepProp) (s0 : State) : Prop :=
  EnvOk cpu env ex ∧ s0.pc = entry ∧ s0.status = .Running ∧
    (s0.mem ⊨ spec.pre x s0 ∗ Lent env.pl ∗ R) ∧ (s0.sp &&& 0b1111#64) = 0#64 ∧
    (P env.pl ex).CodeLoaded s0.mem

/-- `codeOkAll` from runs reaching any allowed outcome. -/
theorem codeOkAll_of' {α : Type} {entry : Placement → BitVec 64} {spec : V2.Cpu → LibEnv → Spec α}
    (h : ∀ (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State)) (x : α) (R : SepProp)
      (s0 : State), EntryOk cpu env ex (entry env.pl) (spec cpu env) x R s0 →
        Reach cpu (P env.pl ex) s0 (Outcome env.pl (spec cpu env) x R s0)) :
    codeOkAll entry spec := by
  intro cpu env ex hE x R s0 hpc hrun hpre hal hCL
  obtain ⟨sf, hst, ho⟩ := h cpu env ex x R s0 ⟨hE, hpc, hrun,
    Satisfies.of_eq hpre (by simp only [withData, Lent, sepConj_assoc]),
    by simpa [State.spAligned] using hal, hCL⟩
  exact ⟨sf, hst, ho⟩

/-- The entry address of a symbol of the block. -/
theorem fnAddr_entry {name : String} {off : Nat} (hsym : lookup name bsslAeadText.symbols = some off) :
    (fun pl => bsslAeadLib.fnAddr pl name) = fun pl => pl.base + BitVec.ofNat 64 off := by
  funext pl; exact fnAddr_of hsym

theorem internalOkAll_of {α : Type} {name : String} {spec : V2.Cpu → LibEnv → Spec α} (off : Nat)
    (hsym : lookup name bsslAeadText.symbols = some off)
    (hmem : name ∈ bsslAeadText.symbols.map Prod.fst)
    (h : codeOkAll (fun pl => pl.base + BitVec.ofNat 64 off) spec) :
    internalOkAll name spec :=
  ⟨hmem, by rw [show (fun pl => lib.fnAddr pl name) = _ from fnAddr_entry hsym]; exact h⟩

/-- A return from an abstract state: `pc` the entry `x30`, `sp` and the callee-saved registers
those of entry, and the postcondition in memory. -/
theorem done_of_mkS {α : Type} {pl : Placement} {spec : Spec α} {x : α} {R : SepProp}
    {s0 s1 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hrun : s1.status = .Running)
    (hpc : pc = s0.regs.regs 30#5) (hsp : sp = s0.sp)
    (hr : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hpost : m ⊨ spec.post x s0 (mkS s1 pc r sp ps m v) ∗ Lent pl ∗ R) :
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

/-- The callee-saved registers `x19`–`x29` of `sf` are those of `r`. -/
def KeptRegs (sf : State) (r : BitVec 5 → BitVec 64) : Prop :=
  ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → sf.regs.regs k = r k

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

/-- What a caller knows after a call from the registers `r`, `sp`, `v` with return address
`r 30`: the state `sf` is running at the return address with the callee-saved state restored,
the code still loaded. -/
structure Ret (p : Program) (r : BitVec 5 → BitVec 64) (sp : BitVec 64)
    (v : BitVec 5 → BitVec 128) (sf : State) : Prop where
  running : sf.status = .Running
  pc : sf.pc = r 30#5
  sp : sf.sp = sp
  kept : KeptRegs sf r
  vkept : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
    (sf.vregs.regs k).truncate 64 = (v k).truncate 64
  code : p.CodeLoaded sf.mem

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
    (hcont : ∀ sf : State, Ret p r sp v sf →
      (sf.mem ⊨ spec.post x (mkS sb tgt r sp ps m v) sf ∗ F) → Reach cpu p sf Q) :
    Reach cpu p (mkS sb tgt r sp ps m v) Q := by
  unfold V2.subroutine_ok at hOk
  have h := hOk x F (mkS sb tgt r sp ps m v) rfl hrun hpre
    (by simpa [State.spAligned] using hal)
  unfold V2.reaches_outcome at h
  obtain ⟨sf, hsteps, hout⟩ := h hCL
  refine Reach.steps hsteps ?_
  obtain ⟨h1, h2⟩ := ret_of_outcome hpan hexit hoom hout (hpres sf hsteps)
  exact hcont sf h1 h2

/-- The general call rule: as `call_entry`, for a callee whose contract allows outcomes other than
a normal return (`allowOomWhen`, panics, exits); `hother` says the caller's goal accepts each. -/
theorem call_entry_gen {α : Type} {cpu : V2.Cpu} {p : Program} (spec : Spec α) {tgt : BitVec 64} (x : α)
    (hOk : V2.subroutine_ok V2.isa cpu p tgt spec)
    {sb : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64) (hCL : p.CodeLoaded m)
    (hpres : ∀ sf, V2.Steps V2.isa cpu p (mkS sb tgt r sp ps m v) sf → p.CodeLoaded sf.mem)
    (hpre : m ⊨ spec.pre x (mkS sb tgt r sp ps m v) ∗ F)
    (hcont : ∀ sf : State, Ret p r sp v sf →
      (sf.mem ⊨ spec.post x (mkS sb tgt r sp ps m v) sf ∗ F) → Reach cpu p sf Q)
    (hother : ∀ sf : State, SubroutineOutcome spec x F (mkS sb tgt r sp ps m v) sf →
      sf.status ≠ .Running → Q sf) :
    Reach cpu p (mkS sb tgt r sp ps m v) Q := by
  have h := hOk x F (mkS sb tgt r sp ps m v) rfl hrun hpre (by simpa [State.spAligned] using hal)
  obtain ⟨sf, hsteps, hout⟩ := h hCL
  refine Reach.steps hsteps ?_
  rcases hout with ⟨⟨hpcf, hspf, hrunf⟩, ⟨_, hcs⟩, hpost⟩ | ⟨hs, ho⟩ | ⟨code, hs, ho⟩ | ⟨hs, ho⟩
  · have hn : SubroutineOutcome ({ pre := spec.pre, post := spec.post } : Spec α) x F
        (mkS sb tgt r sp ps m v) sf := Or.inl ⟨⟨hpcf, hspf, hrunf⟩, ⟨hspf, hcs⟩, hpost⟩
    obtain ⟨h1, h2⟩ := ret_of_outcome (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) hn
      (hpres sf hsteps)
    exact hcont sf h1 h2
  all_goals
    refine Reach.done (hother sf ?_ (by rw [hs]; simp))
  · exact Or.inr (Or.inl ⟨hs, ho⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨code, hs, ho⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hs, ho⟩))

/-- A call through a `codeOkAll` judgment (no bound on addresses). -/
theorem call_codeOkAll {α : Type} {cpu : V2.Cpu} {entry : Placement → BitVec 64}
    {spec : V2.Cpu → LibEnv → Spec α} (x : α)
    (hI : codeOkAll entry spec) {env : LibEnv} {ex : String → Option (State → State)}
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
    (hpre : m ⊨ ((spec cpu env).pre x (mkS sb tgt r sp ps m v) ∗ Lent env.pl) ∗ F)
    (hcont : ∀ sf : State, Ret (P env.pl ex) r sp v sf →
      (sf.mem ⊨ (spec cpu env).post x (mkS sb tgt r sp ps m v) sf ∗
        Lent env.pl ∗ F) → Reach cpu (P env.pl ex) sf Q) :
    Reach cpu (P env.pl ex) (mkS sb tgt r sp ps m v) Q := by
  have hOk := hI cpu env ex hE
  rw [← htgt] at hOk
  refine call_entry (withData env.pl (spec cpu env)) x hOk hpan hexit hoom F
    hrun hal hCL hpres (by simpa only [withData, Lent] using hpre)
    fun sf h1 h2 => ?_
  exact hcont sf h1 (Satisfies.of_eq h2 (by simp only [withData, Lent, sepConj_assoc]))

/-! ## Hooks -/

/-- At the address of the external function `e`, with the return address in `r 30`: the hook runs
and returns through its contract `spec`. -/
theorem hook_entry {α : Type} {pl : Placement} {ex : String → Option (State → State)}
    (hL : Link.PlacedLib.LinkOk bsslAeadLib pl ex) {e : String} (he : e ∈ bsslAeadText.externs)
    (spec : Spec α) (x : α) (hs : HookSat ex e spec)
    (hpan : ∀ x s s', spec.onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', spec.onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', spec.onOom x s s' = ⌜False⌝)
    {sb : State} {tgt : BitVec 64} (htgt : tgt = pl.ρ e)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hCL : (P pl ex).CodeLoaded m)
    (hpre : m ⊨ spec.pre x (mkS sb tgt r sp ps m v) ∗ F)
    (hcont : ∀ sf : State, Ret (P pl ex) r sp v sf →
      (sf.mem ⊨ spec.post x (mkS sb tgt r sp ps m v) sf ∗ F) → Reach cpu (P pl ex) sf Q) :
    Reach cpu (P pl ex) (mkS sb tgt r sp ps m v) Q := by
  obtain ⟨f, hf, hok⟩ := hs
  obtain ⟨hkf, hsym, hout⟩ := hok x F (mkS sb tgt r sp ps m v) hrun hpre
    (by simpa [State.spAligned] using hal)
  have hat : (P pl ex).externAt? (mkS sb tgt r sp ps m v).pc = some f := by
    rw [mkS_pc, htgt, hook_extern hL e he, hf]
  have hst1 : Steps (P pl ex) (mkS sb tgt r sp ps m v) (f (mkS sb tgt r sp ps m v)) :=
    Steps.step (Step.externHook (by simpa using hrun) hat hkf hsym) (Steps.refl _)
  have hst : V2.Steps V2.isa cpu (P pl ex) (mkS sb tgt r sp ps m v) (f (mkS sb tgt r sp ps m v)) :=
    V2.Steps.step (V2.Step.externHook (by simpa using hrun) hat hkf hsym) (V2.Steps.refl _)
  refine Reach.steps hst ?_
  obtain ⟨h1, h2⟩ := ret_of_outcome hpan hexit hoom hout (codeLoaded_steps hst1 hCL)
  exact hcont _ h1 h2

section
variable {env : LibEnv} {ex : String → Option (State → State)}

theorem calloc_hook (h : HooksOk env ex) : HookSat ex "calloc" (Libc.callocSpec env.A env.ea) := h.2.2.2.2.2.1
theorem free_hook (h : HooksOk env ex) : HookSat ex "free" (Libc.freeSpec env.A) := h.2.2.2.2.2.2.1
theorem callocNoFail_hook (h : ReliableHooks env ex) : HookSat ex "calloc" (Libc.callocNoFailSpec env.A env.ea) := h.2.1

end

theorem extern_calloc : "calloc" ∈ bsslAeadText.externs := by rw [text_externs]; decide
theorem extern_free : "free" ∈ bsslAeadText.externs := by rw [text_externs]; decide

end ChachaPoly2Fw
end

section
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Fw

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

/-! ## Loads and stores of vector registers

`LD1`/`ST1` of 1–4 `Q` registers, without and with post-increment by the transfer size
(`rm = 31`), and `LDR`/`STR`/`LDP`/`STP` of `Q` registers. -/

end exec

end ChachaPoly2Fw
end

section
/-! # Abstract states with `RegFile` / `VRegFile` (the pilot's style), over the framework

`mkS s0 pc m ps rf vf` is the entry state `s0` with `pc`, memory, flags, general and vector
registers replaced; `Reach cpu pl ex Q s`: from `s` the placed program reaches a state satisfying `Q`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPort

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj
open ChachaPoly2Fw (P)

/-! ## Abstract states -/

/-- The abstract state: `s0` with `pc`, memory, flags and both register files replaced. -/
def mkS (s0 : State) (pc : BitVec 64) (m : Memory) (ps : PState) (rf : RegFile) (vf : VRegFile) :
    State :=
  { s0 with pc := pc, mem := m, pstate := ps, regs := rf, vregs := vf }

section
variable (s0 : State) (pc : BitVec 64) (m : Memory) (ps : PState) (rf : RegFile) (vf : VRegFile)

@[simp] theorem mkS_mem : (mkS s0 pc m ps rf vf).mem = m := rfl
@[simp] theorem mkS_pc : (mkS s0 pc m ps rf vf).pc = pc := rfl
@[simp] theorem mkS_sp : (mkS s0 pc m ps rf vf).sp = s0.sp := rfl
@[simp] theorem mkS_status : (mkS s0 pc m ps rf vf).status = s0.status := rfl
@[simp] theorem mkS_pstate : (mkS s0 pc m ps rf vf).pstate = ps := rfl
@[simp] theorem mkS_vregs : (mkS s0 pc m ps rf vf).vregs = vf := rfl
@[simp] theorem mkS_regs : (mkS s0 pc m ps rf vf).regs = rf := rfl

end

end ChachaPolyPort
end

section
/-! # One `Reach` transformer per instruction shape

Each `r_*` lemma reduces `Reach` at an abstract state to `Reach` at its successor, with the new
register value in a clean form (vector results through `Ghash.lo`/`hi`/`pm`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPort

open Arm64 Arm64.Obj
open ChachaPoly2Fw (P lo hi pm revD trunc64_eq_lo ext8_eq)

variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)} {Q : State → Prop} {s0 : State} {pc : BitVec 64} {m : Memory}
  {ps : PState} {rf : RegFile} {vf : VRegFile}


/-! ## Vector moves -/


/-! ## General-register steps of `aes_v8_encrypt` -/

/-! ## Naming values and reading register files -/

@[simp] theorem vread_write_same (vf : VRegFile) (i : BitVec 5) (v : BitVec 128) :
    (vf.write i v).read i = v := by simp [VRegFile.read, VRegFile.write]

@[simp] theorem vread_write_ne (vf : VRegFile) {i j : BitVec 5} (v : BitVec 128) (h : j ≠ i) :
    (vf.write i v).read j = vf.read j := by simp [VRegFile.read, VRegFile.write, h]

@[simp] theorem gread_write_same (rf : RegFile) (i : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read i = v := by simp [RegFile.read, RegFile.write]

@[simp] theorem gread_write_ne (rf : RegFile) {i j : BitVec 5} (v : BitVec 64) (h : j ≠ i) :
    (rf.write i v).read j = rf.read j := by simp [RegFile.read, RegFile.write, h]

/-- Keeps the names that the `open … (…)` lines list reachable when a solution is pruned. -/
instance portKeep : Inhabited Unit :=
  have _ := (@ChachaPoly2Fw.lo, @ChachaPoly2Fw.hi, @ChachaPoly2Fw.pm, @ChachaPoly2Fw.revD)
  have _ := @ChachaPoly2Fw.trunc64_eq_lo
  have _ := @ChachaPoly2Fw.ext8_eq
  have _ := @ChachaPoly2Fw.lo_append
  have _ := @ChachaPoly2Fw.hi_append
  have _ := @ChachaPoly2Fw.hi_lo_self
  ⟨()⟩

end ChachaPolyPort
end

section
/-! # Bytes of 128-bit values: memory loads, byte reversal, SP 800-38D block conversion -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPort

open Arm64 Arm64.Obj
open ChachaPoly2Fw (lo hi revD lo_append hi_append)

end ChachaPolyPort
end

section
/-! # The shared stepping library for Debian's AArch64 AES-GCM (everything)

Import this module, or the parts: `MkS` (abstract states), `Exec` (`Reach`, loop rules),
`Program` (environment, hooks, fetch through code slices), `Int` / `Vec` (instruction lemmas),
`Reloc` (relocated instructions), `Mem` (loads and stores in owned bytes), `Call` (judgments,
calls, hooks). Namespace `ChachaPoly2Fw` (heap and separation-logic lemmas are in `Arm64`). -/
end

section
set_option autoImplicit false
namespace ChachaPoly2Err.Frozen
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


/-- Keeping the cells of every read-execute byte. -/
def KeepRx (m m' : Memory) : Prop := ∀ a, m.perm a = some Perm.rx → m'.cells a = m.cells a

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

abbrev Wr (m : Memory) (b : BitVec 64) : Prop :=
  ((fun p : Option Perm => p.w && !p.x) (m.perm b)) = true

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

end ChachaPoly2Err.Frozen
end

section
/-! # Rules shared by the error and allocation layer proofs: 32-bit memory, `ldst32` and
non-adjacent GOT relocations, a few instructions, and calls to functions that may end the process
for lack of memory. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Err

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Fw VerifiedLibraries.Musl

variable {cpu : V2.Cpu}

theorem steps_cl {p : Program} {s sf : State} (h : V2.Steps V2.isa cpu p s sf)
    (hL : p.CodeLoaded s.mem) : p.CodeLoaded sf.mem := Frozen.steps_cl h p hL

/-! ## 32-bit points-to -/

def unpack32 (v : BitVec 32) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]

@[simp] theorem unpack32_length (v : BitVec 32) : (unpack32 v).length = 4 := rfl

theorem pointsTo32_eq_bytes (a : BitVec 64) (v : BitVec 32) :
    (a ↦₃₂ v) = (a ↦ₛ unpack32 v) := by
  simp only [pointsTo32, unpack32, pointsToBytes_cons, pointsToBytes_nil, sepConj_emp,
    BitVec.add_zero]
  have h2 : a + 1#64 + 1#64 = a + 2#64 := by bv_omega
  have h3 : a + 2#64 + 1#64 = a + 3#64 := by bv_omega
  rw [h2, h3]

theorem concat4_extract (v : BitVec 32) :
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem word_of_list4 (l : List (BitVec 8)) (hl : l.length = 4) : ∃ v : BitVec 32, unpack32 v = l := by
  match l, hl with
  | [b0, b1, b2, b3], _ =>
    refine ⟨b3 ++ b2 ++ b1 ++ b0, ?_⟩
    simp only [unpack32, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
      interval_cases i <;> simp

theorem sat32_byte {m : Memory} {a : BitVec 64} {v : BitVec 32} {F : SepProp}
    (hs : m ⊨ (a ↦₃₂ v) ∗ F) (i : Nat) (hi : i < 4) :
    m.read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 ∧
      m.perm (a + BitVec.ofNat 64 i) = some Perm.rw ∧
      m.isLazyFree (a + BitVec.ofNat 64 i) = false := by
  rw [pointsTo32_eq_bytes] at hs
  have := sat_bytes_read hs i (by simp; omega)
  have e : (unpack32 v)[i]'(by simp; omega) = v.extractLsb' (8 * i) 8 := by
    interval_cases i <;> rfl
  rwa [e] at this

theorem sat32_read {m : Memory} {a : BitVec 64} {v : BitVec 32} {F : SepProp}
    (hs : m ⊨ (a ↦₃₂ v) ∗ F) : m.read32 a = v ∧ m.canRead a 4 = true ∧ m.canWrite a 4 = true := by
  refine ⟨?_, canRead_of (fun i hi => ?_), canWrite_of (fun i hi => (sat32_byte hs i hi).2.1)⟩
  · have h0 := (sat32_byte hs 0 (by omega)).1
    have h1 := (sat32_byte hs 1 (by omega)).1
    have h2 := (sat32_byte hs 2 (by omega)).1
    have h3 := (sat32_byte hs 3 (by omega)).1
    simp only [BitVec.ofNat_eq_ofNat, Nat.reduceMul, BitVec.add_zero] at h0 h1 h2 h3
    simp only [Memory.read32, BitVec.add_zero]
    rw [h0, h1, h2, h3]
    exact concat4_extract v
  · have := sat32_byte hs i hi
    rw [this.2.1]; exact ⟨rfl, this.2.2⟩

/-! ## Regions -/

theorem sat_region_bytes {m : Memory} {a : BitVec 64} {n : Nat} {F : SepProp} (hn : n < 2 ^ 64)
    (hs : m ⊨ memRegion a n ∗ F) : ∃ bs : List (BitVec 8), bs.length = n ∧ m ⊨ (a ↦ₛ bs) ∗ F := by
  have h := sat_sep_mono hs (memRegion_entails_bytes a n hn)
  rw [sepExists_sepConj, sat_sepExists] at h
  obtain ⟨bs, h⟩ := h
  rw [sepConj_assoc, sat_pure_sep] at h
  exact ⟨bs, h.1, h.2⟩

theorem sat_bytes_region {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} (n : Nat)
    (hn : bs.length = n) (hs : m ⊨ (a ↦ₛ bs) ∗ F) : m ⊨ memRegion a n ∗ F :=
  hn ▸ sat_sep_mono hs (bytes_entails_memRegion a bs)

/-- Split `n + k` bytes of a region. -/
theorem sat_split {m : Memory} {a : BitVec 64} (n k : Nat) (hnk : n + k < 2 ^ 64) {F : SepProp}
    (hs : m ⊨ memRegion a (n + k) ∗ F) :
    m ⊨ memRegion a n ∗ memRegion (a + BitVec.ofNat 64 n) k ∗ F :=
  Satisfies.of_eq (sat_sep_mono hs (memRegion_split a n k hnk)) (by rw [sepConj_assoc])

/-- Join two adjacent regions. -/
theorem sat_merge {m : Memory} {a b : BitVec 64} {n k : Nat} {F : SepProp}
    (hb : b = a + BitVec.ofNat 64 n) (hn : n < 2 ^ 64) (hk : k < 2 ^ 64)
    (hs : m ⊨ memRegion a n ∗ memRegion b k ∗ F) : m ⊨ memRegion a (n + k) ∗ F :=
  sat_sep_mono (Satisfies.of_eq hs (by rw [sepConj_assoc])) (memRegion_merge a b n k hb hn hk)

/-- The first 8 bytes of a region as a 64-bit cell. -/
theorem sat_cell {m : Memory} {a : BitVec 64} {F : SepProp} (hs : m ⊨ memRegion a 8 ∗ F) :
    ∃ v : BitVec 64, m ⊨ (a ↦₆₄ v) ∗ F := by
  obtain ⟨bs, hl, h⟩ := sat_region_bytes (by omega) hs
  have : ∃ v : BitVec 64, unpack64 v = bs := by
    match bs, hl with
    | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
      refine ⟨b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0, ?_⟩
      simp only [unpack64, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
        interval_cases i <;> simp
  obtain ⟨v, rfl⟩ := this
  exact ⟨v, by rw [pointsTo64_eq_bytes]; exact h⟩

theorem sat_cell_region {m : Memory} {a v : BitVec 64} {F : SepProp} (hs : m ⊨ (a ↦₆₄ v) ∗ F) :
    m ⊨ memRegion a 8 ∗ F := by
  rw [pointsTo64_eq_bytes] at hs
  exact sat_bytes_region 8 rfl hs

/-- Two 8-byte cells at `a` and `a + 8`. -/
theorem sat_cells2 {m : Memory} {a : BitVec 64} {F : SepProp} (hs : m ⊨ memRegion a 16 ∗ F) :
    ∃ v0 v1 : BitVec 64, m ⊨ (a ↦₆₄ v0) ∗ ((a + 8#64) ↦₆₄ v1) ∗ F := by
  have h := sat_split (n := 8) (k := 8) (by omega) hs
  obtain ⟨v0, h⟩ := sat_cell h
  have h' : m ⊨ memRegion (a + 8#64) 8 ∗ ((a ↦₆₄ v0) ∗ F) := Satisfies.of_eq h (by
    rw [show BitVec.ofNat 64 8 = 8#64 from rfl]; ac_rfl)
  obtain ⟨v1, h'⟩ := sat_cell h'
  exact ⟨v0, v1, Satisfies.of_eq h' (by ac_rfl)⟩

theorem sat_cells2_region {m : Memory} {a v0 v1 : BitVec 64} {F : SepProp}
    (hs : m ⊨ (a ↦₆₄ v0) ∗ ((a + 8#64) ↦₆₄ v1) ∗ F) : m ⊨ memRegion a 16 ∗ F := by
  have h1 := sat_cell_region hs
  have h2 : m ⊨ ((a + 8#64) ↦₆₄ v1) ∗ (memRegion a 8 ∗ F) := Satisfies.of_eq h1 (by ac_rfl)
  have h3 := sat_cell_region h2
  exact sat_merge (n := 8) (k := 8) rfl (by omega) (by omega) (Satisfies.of_eq h3 (by ac_rfl))

/-! ## `ldr w` / `str w` against `:lo12:` -/

section reloc
variable {pl : Placement} {ex : String → Option (State → State)} {m : Memory}

end reloc

/-! ## Instructions -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_ldr32_gpr (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 4 = true) :
    execInstWithSvc svc (.ldr .W32 .W32 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read32 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_str32_gpr (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 4 = true) :
    execInstWithSvc svc (.str .W32 (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write32 (r n + off) ((r t).truncate 32)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ht, hn,
    Memory.writeSized, AddrMode.baseReg]

end exec

/-! ## Calls to hooks that may end the process for lack of memory -/

/-- As `hook_entry`, for a hook whose contract allows ending the process (`hother` says the caller's
goal accepts that). -/
theorem hook_entry_gen {α : Type} {pl : Placement} {ex : String → Option (State → State)}
    (hL : Link.PlacedLib.LinkOk bsslAeadLib pl ex) {e : String} (he : e ∈ bsslAeadText.externs)
    (spec : Spec α) (x : α) (hs : HookSat ex e spec)
    {sb : State} {tgt : BitVec 64} (htgt : tgt = pl.ρ e)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hCL : (P pl ex).CodeLoaded m)
    (hpre : m ⊨ spec.pre x (mkS sb tgt r sp ps m v) ∗ F)
    (hcont : ∀ sf : State, Ret (P pl ex) r sp v sf →
      (sf.mem ⊨ spec.post x (mkS sb tgt r sp ps m v) sf ∗ F) → Reach cpu (P pl ex) sf Q)
    (hother : ∀ sf : State, SubroutineOutcome spec x F (mkS sb tgt r sp ps m v) sf →
      sf.status ≠ .Running → Q sf) :
    Reach cpu (P pl ex) (mkS sb tgt r sp ps m v) Q := by
  obtain ⟨f, hf, hok⟩ := hs
  obtain ⟨hkf, hsym, hout⟩ := hok x F (mkS sb tgt r sp ps m v) hrun hpre
    (by simpa [State.spAligned] using hal)
  have hat : (P pl ex).externAt? (mkS sb tgt r sp ps m v).pc = some f := by
    rw [mkS_pc, htgt, hook_extern hL e he, hf]
  have hst1 : Steps (P pl ex) (mkS sb tgt r sp ps m v) (f (mkS sb tgt r sp ps m v)) :=
    Steps.step (Step.externHook (by simpa using hrun) hat hkf hsym) (Steps.refl _)
  have hst : V2.Steps V2.isa cpu (P pl ex) (mkS sb tgt r sp ps m v) (f (mkS sb tgt r sp ps m v)) :=
    V2.Steps.step (V2.Step.externHook (by simpa using hrun) hat hkf hsym) (V2.Steps.refl _)
  refine Reach.steps hst ?_
  have hcl := codeLoaded_steps hst1 hCL
  rcases hout with ⟨⟨hpcf, hspf, hrunf⟩, ⟨_, hcs⟩, hpost⟩ | ⟨hs', ho⟩ | ⟨code, hs', ho⟩ | ⟨hs', ho⟩
  · have hn : SubroutineOutcome ({ pre := spec.pre, post := spec.post } : Spec α) x F
        (mkS sb tgt r sp ps m v) (f (mkS sb tgt r sp ps m v)) :=
      Or.inl ⟨⟨hpcf, hspf, hrunf⟩, ⟨hspf, hcs⟩, hpost⟩
    obtain ⟨h1, h2⟩ := ret_of_outcome (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) hn hcl
    exact hcont _ h1 h2
  all_goals
    refine Reach.done (hother _ ?_ (by rw [hs']; simp))
  · exact Or.inr (Or.inl ⟨hs', ho⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨code, hs', ho⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hs', ho⟩))

end ChachaPoly2Err
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Err

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem sl_err : Slice 4792 [0xa9bd7bfd#32, 0x2a1f03e0#32, 0xa90157f6#32, 0x910003fd#32, 0xa9024ff4#32, 0x94000000#32, 0xaa0003f3#32, 0xb4000200#32, 0xb9418668#32, 0xb9418269#32, 0x6b09011f#32, 0x540002e0#32, 0x11000508#32, 0x12000d15#32, 0x52800308#32, 0x9ba84eb6#32, 0xf94006c0#32, 0xb94012d4#32, 0x94000000#32, 0xa9007edf#32, 0xf9000adf#32, 0xb9018675#32, 0x1400000d#32, 0x52800020#32, 0x52803201#32, 0x94000000#32, 0xb4000100#32, 0xaa0003f3#32, 0x90000002#32, 0x91000042#32, 0x2a1f03e0#32, 0xaa1303e1#32, 0x94000000#32, 0x35fffce0#32, 0x2a1f03f4#32, 0x2a1403e0#32, 0xa9424ff4#32, 0xa94157f6#32, 0xa8c37bfd#32, 0xd65f03c0#32, 0xa9be7bfd#32, 0x2a1f03e0#32, 0xf9000bf3#32, 0x910003fd#32, 0x94000000#32, 0xaa0003f3#32, 0xb40008e0#32, 0xf9400660#32, 0x94000000#32, 0xf9401260#32, 0xa9007e7f#32, 0xf9000a7f#32, 0x94000000#32, 0xf9401e60#32, 0xa901fe7f#32, 0xf900167f#32, 0x94000000#32, 0xf9402a60#32, 0xa9037e7f#32, 0xf900227f#32, 0x94000000#32, 0xf9403660#32, 0xa904fe7f#32, 0xf9002e7f#32, 0x94000000#32, 0xf9404260#32, 0xa9067e7f#32, 0xf9003a7f#32, 0x94000000#32, 0xf9404e60#32, 0xa907fe7f#32, 0xf900467f#32, 0x94000000#32, 0xf9405a60#32, 0xa9097e7f#32, 0xf900527f#32, 0x94000000#32, 0xf9406660#32, 0xa90afe7f#32, 0xf9005e7f#32, 0x94000000#32, 0xf9407260#32, 0xa90c7e7f#32, 0xf9006a7f#32, 0x94000000#32, 0xf9407e60#32, 0xa90dfe7f#32, 0xf900767f#32, 0x94000000#32, 0xf9408a60#32, 0xa90f7e7f#32, 0xf900827f#32, 0x94000000#32, 0xf9409660#32, 0xa910fe7f#32, 0xf9008e7f#32, 0x94000000#32, 0xf940a260#32, 0xa9127e7f#32, 0xf9009a7f#32, 0x94000000#32, 0xf940ae60#32, 0xa913fe7f#32, 0xf900a67f#32, 0x94000000#32, 0xf940ba60#32, 0xa9157e7f#32, 0xf900b27f#32, 0x94000000#32, 0xf940c660#32, 0xa916fe7f#32, 0xf900be7f#32, 0x94000000#32, 0xa9187e7f#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0xd65f03c0#32, 0x52800020#32, 0x52803201#32, 0x94000000#32, 0xb4ffff40#32, 0xaa0003f3#32, 0x90000002#32, 0x91000042#32, 0x2a1f03e0#32, 0xaa1303e1#32, 0x94000000#32, 0x35fff600#32, 0x17fffff2#32, 0xa9bc7bfd#32, 0xa90257f6#32, 0x2a0003f5#32, 0x2a1f03e0#32, 0xf9000bf7#32, 0x910003fd#32, 0x2a0203f6#32, 0xa9034ff4#32, 0x2a0403f3#32, 0xaa0303f4#32, 0x94000000#32, 0xaa0003f7#32, 0xb40003e0#32, 0x71000abf#32, 0x54000081#32, 0x35000076#32, 0x94000000#32, 0xb9400016#32, 0xb94182e8#32, 0xb94186ea#32, 0x11000509#32, 0x12000d29#32, 0x6b0a013f#32, 0xb90182e9#32, 0x54000081#32, 0x11000908#32, 0x12000d08#32, 0xb90186e8#32, 0x52800308#32, 0x9ba85d37#32, 0xf94006e0#32, 0x94000000#32, 0x12002ec8#32, 0xa900feff#32, 0x2a156108#32, 0xf90002f4#32, 0x79002af3#32, 0xb90012e8#32, 0xa9434ff4#32, 0xf9400bf7#32, 0xa94257f6#32, 0xa8c47bfd#32, 0xd65f03c0#32, 0x52800020#32, 0x52803201#32, 0x94000000#32, 0xb4ffff00#32, 0xaa0003f7#32, 0x90000002#32, 0x91000042#32, 0x2a1f03e0#32, 0xaa1703e1#32, 0x94000000#32, 0x35fffb00#32, 0x17fffff0#32, 0xb4000980#32, 0xa9be7bfd#32, 0xf9400408#32, 0xf9000bf3#32, 0xaa0003f3#32, 0x910003fd#32, 0xaa0803e0#32, 0x94000000#32, 0xf9401260#32, 0xa9007e7f#32, 0xf9000a7f#32, 0x94000000#32, 0xf9401e60#32, 0xa901fe7f#32, 0xf900167f#32, 0x94000000#32, 0xf9402a60#32, 0xa9037e7f#32, 0xf900227f#32, 0x94000000#32, 0xf9403660#32, 0xa904fe7f#32, 0xf9002e7f#32, 0x94000000#32, 0xf9404260#32, 0xa9067e7f#32, 0xf9003a7f#32, 0x94000000#32, 0xf9404e60#32, 0xa907fe7f#32, 0xf900467f#32, 0x94000000#32, 0xf9405a60#32, 0xa9097e7f#32, 0xf900527f#32, 0x94000000#32, 0xf9406660#32, 0xa90afe7f#32, 0xf9005e7f#32, 0x94000000#32, 0xf9407260#32, 0xa90c7e7f#32, 0xf9006a7f#32, 0x94000000#32, 0xf9407e60#32, 0xa90dfe7f#32, 0xf900767f#32, 0x94000000#32, 0xf9408a60#32, 0xa90f7e7f#32, 0xf900827f#32, 0x94000000#32, 0xf9409660#32, 0xa910fe7f#32, 0xf9008e7f#32, 0x94000000#32, 0xf940a260#32, 0xa9127e7f#32, 0xf9009a7f#32, 0x94000000#32, 0xf940ae60#32, 0xa913fe7f#32, 0xf900a67f#32, 0x94000000#32, 0xf940ba60#32, 0xa9157e7f#32, 0xf900b27f#32, 0x94000000#32, 0xf940c660#32, 0xa916fe7f#32, 0xf900be7f#32, 0x94000000#32, 0xaa1303e0#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0x14000000#32, 0xd65f03c0#32] := by
  unfold Slice; decide +kernel

theorem word_of {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32}
    (hw : W[i]? = some w) (h : off = F + 4 * i) : T.wordAt off = w := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [h, wordAt_of_slice S i hi, hw']

theorem lk_0 : lookup "_ZN4bssl23CRYPTO_get_thread_localENS_19thread_local_data_tE" bsslAeadText.symbols = some 11336 := by
  decide +kernel

theorem lk_1 : lookup "free" bsslAeadText.symbols = none := by
  decide +kernel

theorem lk_2 : lookup "calloc" bsslAeadText.symbols = none := by
  decide +kernel

theorem lk_3 : lookup "_ZL14err_state_freePv [crypto_err_err_cc]" bsslAeadText.symbols = some 5528 := by
  decide +kernel

theorem lk_4 : lookup "_ZN4bssl23CRYPTO_set_thread_localENS_19thread_local_data_tEPvPFvS1_E" bsslAeadText.symbols = some 11484 := by
  decide +kernel

theorem bb_0 (off : Nat) : T.b2bNext? ⟨off, .call26, "_ZN4bssl23CRYPTO_get_thread_localENS_19thread_local_data_tE", 0, false⟩ = none :=
  (by decide +kernel : T.b2bNext? ⟨0, .call26, "_ZN4bssl23CRYPTO_get_thread_localENS_19thread_local_data_tE", 0, false⟩ = none)

theorem wk_0 : T.weakRefs.contains "_ZN4bssl23CRYPTO_get_thread_localENS_19thread_local_data_tE" = false := by decide +kernel

theorem bb_1 (off : Nat) : T.b2bNext? ⟨off, .call26, "free", 0, false⟩ = none :=
  (by decide +kernel : T.b2bNext? ⟨0, .call26, "free", 0, false⟩ = none)

theorem wk_1 : T.weakRefs.contains "free" = false := by decide +kernel

theorem bb_2 (off : Nat) : T.b2bNext? ⟨off, .call26, "calloc", 0, false⟩ = none :=
  (by decide +kernel : T.b2bNext? ⟨0, .call26, "calloc", 0, false⟩ = none)

theorem wk_2 : T.weakRefs.contains "calloc" = false := by decide +kernel

theorem bb_3 (off : Nat) : T.b2bNext? ⟨off, .call26, "_ZN4bssl23CRYPTO_set_thread_localENS_19thread_local_data_tEPvPFvS1_E", 0, false⟩ = none :=
  (by decide +kernel : T.b2bNext? ⟨0, .call26, "_ZN4bssl23CRYPTO_set_thread_localENS_19thread_local_data_tEPvPFvS1_E", 0, false⟩ = none)

theorem wk_3 : T.weakRefs.contains "_ZN4bssl23CRYPTO_set_thread_localENS_19thread_local_data_tEPvPFvS1_E" = false := by decide +kernel

theorem seg_5300 : (bsslAeadText.relocs.all fun r => decide (r.off < 5300 ∨ 5300 + 48 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5352 : (bsslAeadText.relocs.all fun r => decide (r.off < 5352 ∨ 5352 + 20 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5376 : (bsslAeadText.relocs.all fun r => decide (r.off < 5376 ∨ 5376 + 56 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5436 : (bsslAeadText.relocs.all fun r => decide (r.off < 5436 ∨ 5436 + 52 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5492 : (bsslAeadText.relocs.all fun r => decide (r.off < 5492 ∨ 5492 + 8 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5508 : (bsslAeadText.relocs.all fun r => decide (r.off < 5508 ∨ 5508 + 8 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5520 : (bsslAeadText.relocs.all fun r => decide (r.off < 5520 ∨ 5520 + 36 ≤ r.off)) = true := by
  decide +kernel

theorem c_5308 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5308) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xffffffffffffffc0#64)) := by
  exact fetch_slice hP hCL sl_err 129 5308 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5300 (by decide) (by decide)) (by rfl)

theorem c_5312 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5312) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x15#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64)) := by
  exact fetch_slice hP hCL sl_err 130 5312 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5300 (by decide) (by decide)) (by rfl)

theorem c_5316 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5316) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_err 131 5316 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5300 (by decide) (by decide)) (by rfl)

theorem c_5320 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5320) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_err 132 5320 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5300 (by decide) (by decide)) (by rfl)

theorem c_5324 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5324) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x17#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) := by
  exact fetch_slice hP hCL sl_err 133 5324 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5300 (by decide) (by decide)) (by rfl)

theorem c_5328 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5328) =
      some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.sp) 0x000#12 false) := by
  exact fetch_slice hP hCL sl_err 134 5328 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5300 (by decide) (by decide)) (by rfl)

theorem c_5332 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5332) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_err 135 5332 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5300 (by decide) (by decide)) (by rfl)

theorem c_5336 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5336) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000030#64)) := by
  exact fetch_slice hP hCL sl_err 136 5336 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5300 (by decide) (by decide)) (by rfl)

theorem c_5340 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5340) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_err 137 5340 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5300 (by decide) (by decide)) (by rfl)

theorem c_5344 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5344) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x03#5) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_err 138 5344 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5300 (by decide) (by decide)) (by rfl)

theorem c_5348 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5348) =
      some (.bl ((pl.base + BitVec.ofNat 64 11336) - (pl.base + BitVec.ofNat 64 5348))) := by
  have h : T.relocAt? 5348 = some ⟨5348, .call26, "_ZN4bssl23CRYPTO_get_thread_localENS_19thread_local_data_tE", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5348, .call26, "_ZN4bssl23CRYPTO_get_thread_localENS_19thread_local_data_tE", 0, false⟩ = (pl.base + BitVec.ofNat 64 11336) :=
    target_symbol (o := 11336) rfl rfl lk_0
  have hw : T.wordAt 5348 = 0x94000000#32 := word_of sl_err 139 5348 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_0 _) (wk_0) hw, ht]

theorem c_5352 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5352) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_err 140 5352 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5352 (by decide) (by decide)) (by rfl)

theorem c_5356 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5356) =
      some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x00#5) 0x000000000000007c#64) := by
  exact fetch_slice hP hCL sl_err 141 5356 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5352 (by decide) (by decide)) (by rfl)

theorem c_5360 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5360) =
      some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x15#5) 0x002#12 false) := by
  exact fetch_slice hP hCL sl_err 142 5360 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5352 (by decide) (by decide)) (by rfl)

theorem c_5364 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5364) =
      some (Arm64.Instr.bCond (Arm64.CondCode.NE) 0x0000000000000010#64) := by
  exact fetch_slice hP hCL sl_err 143 5364 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5352 (by decide) (by decide)) (by rfl)

theorem c_5368 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5368) =
      some (Arm64.Instr.cbz (Arm64.RegWidth.W32) true (Arm64.Reg.gpr 0x16#5) 0x000000000000000c#64) := by
  exact fetch_slice hP hCL sl_err 144 5368 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5352 (by decide) (by decide)) (by rfl)

theorem c_5380 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5380) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.W32) false (Arm64.Reg.gpr 0x08#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x17#5) 0x0000000000000180#64)) := by
  exact fetch_slice hP hCL sl_err 147 5380 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5376 (by decide) (by decide)) (by rfl)

theorem c_5384 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5384) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.W32) false (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x17#5) 0x0000000000000184#64)) := by
  exact fetch_slice hP hCL sl_err 148 5384 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5376 (by decide) (by decide)) (by rfl)

theorem c_5388 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5388) =
      some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) 0x001#12 false) := by
  exact fetch_slice hP hCL sl_err 149 5388 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5376 (by decide) (by decide)) (by rfl)

theorem c_5392 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5392) =
      some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 0x0000000f0000000f#64) := by
  exact fetch_slice hP hCL sl_err 150 5392 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5376 (by decide) (by decide)) (by rfl)

theorem c_5396 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5396) =
      some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_err 151 5396 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5376 (by decide) (by decide)) (by rfl)

theorem c_5400 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5400) =
      some (Arm64.Instr.str (Arm64.MemWidth.W32) (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x17#5) 0x0000000000000180#64)) := by
  exact fetch_slice hP hCL sl_err 152 5400 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5376 (by decide) (by decide)) (by rfl)

theorem c_5404 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5404) =
      some (Arm64.Instr.bCond (Arm64.CondCode.NE) 0x0000000000000010#64) := by
  exact fetch_slice hP hCL sl_err 153 5404 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5376 (by decide) (by decide)) (by rfl)

theorem c_5408 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5408) =
      some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) 0x002#12 false) := by
  exact fetch_slice hP hCL sl_err 154 5408 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5376 (by decide) (by decide)) (by rfl)

theorem c_5412 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5412) =
      some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) 0x0000000f0000000f#64) := by
  exact fetch_slice hP hCL sl_err 155 5412 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5376 (by decide) (by decide)) (by rfl)

theorem c_5416 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5416) =
      some (Arm64.Instr.str (Arm64.MemWidth.W32) (Arm64.Reg.gpr 0x08#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x17#5) 0x0000000000000184#64)) := by
  exact fetch_slice hP hCL sl_err 156 5416 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5376 (by decide) (by decide)) (by rfl)

theorem c_5420 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5420) =
      some (Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x08#5) 0x0018#16 0) := by
  exact fetch_slice hP hCL sl_err 157 5420 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5376 (by decide) (by decide)) (by rfl)

theorem c_5424 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5424) =
      some (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.UMADDL) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x17#5)) := by
  exact fetch_slice hP hCL sl_err 158 5424 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5376 (by decide) (by decide)) (by rfl)

theorem c_5428 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5428) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x17#5) 0x0000000000000008#64)) := by
  exact fetch_slice hP hCL sl_err 159 5428 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5376 (by decide) (by decide)) (by rfl)

theorem c_5432 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5432) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 5432))) := by
  have h : T.relocAt? 5432 = some ⟨5432, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5432, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 5432 = 0x94000000#32 := word_of sl_err 160 5432 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_5436 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5436) =
      some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x16#5) 0x00000fff00000fff#64) := by
  exact fetch_slice hP hCL sl_err 161 5436 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5436 (by decide) (by decide)) (by rfl)

theorem c_5440 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5440) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x17#5) 0x0000000000000008#64)) := by
  exact fetch_slice hP hCL sl_err 162 5440 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5436 (by decide) (by decide)) (by rfl)

theorem c_5444 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5444) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x15#5) (Arm64.ShiftType.LSL) 24) := by
  exact fetch_slice hP hCL sl_err 163 5444 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5436 (by decide) (by decide)) (by rfl)

theorem c_5448 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5448) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x14#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x17#5) 0x0000000000000000#64)) := by
  exact fetch_slice hP hCL sl_err 164 5448 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5436 (by decide) (by decide)) (by rfl)

theorem c_5452 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5452) =
      some (Arm64.Instr.str (Arm64.MemWidth.H16) (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x17#5) 0x0000000000000014#64)) := by
  exact fetch_slice hP hCL sl_err 165 5452 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5436 (by decide) (by decide)) (by rfl)

theorem c_5456 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5456) =
      some (Arm64.Instr.str (Arm64.MemWidth.W32) (Arm64.Reg.gpr 0x08#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x17#5) 0x0000000000000010#64)) := by
  exact fetch_slice hP hCL sl_err 166 5456 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5436 (by decide) (by decide)) (by rfl)

theorem c_5460 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5460) =
      some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000030#64)) := by
  exact fetch_slice hP hCL sl_err 167 5460 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5436 (by decide) (by decide)) (by rfl)

theorem c_5464 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5464) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x17#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) := by
  exact fetch_slice hP hCL sl_err 168 5464 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5436 (by decide) (by decide)) (by rfl)

theorem c_5468 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5468) =
      some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x15#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64)) := by
  exact fetch_slice hP hCL sl_err 169 5468 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5436 (by decide) (by decide)) (by rfl)

theorem c_5472 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5472) =
      some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000040#64)) := by
  exact fetch_slice hP hCL sl_err 170 5472 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5436 (by decide) (by decide)) (by rfl)

theorem c_5476 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5476) =
      some (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) := by
  exact fetch_slice hP hCL sl_err 171 5476 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5436 (by decide) (by decide)) (by rfl)

theorem c_5480 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5480) =
      some (Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0001#16 0) := by
  exact fetch_slice hP hCL sl_err 172 5480 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5436 (by decide) (by decide)) (by rfl)

theorem c_5484 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5484) =
      some (Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x01#5) 0x0190#16 0) := by
  exact fetch_slice hP hCL sl_err 173 5484 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5436 (by decide) (by decide)) (by rfl)

theorem c_5488 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5488) =
      some (.bl ((pl.ρ "calloc") - (pl.base + BitVec.ofNat 64 5488))) := by
  have h : T.relocAt? 5488 = some ⟨5488, .call26, "calloc", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5488, .call26, "calloc", 0, false⟩ = (pl.ρ "calloc") :=
    target_extern rfl rfl lk_2
  have hw : T.wordAt 5488 = 0x94000000#32 := word_of sl_err 174 5488 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_2 _) (wk_2) hw, ht]

theorem c_5492 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5492) =
      some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x00#5) 0xffffffffffffffe0#64) := by
  exact fetch_slice hP hCL sl_err 175 5492 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5492 (by decide) (by decide)) (by rfl)

theorem c_5496 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5496) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_err 176 5496 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5492 (by decide) (by decide)) (by rfl)

theorem a_5500 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 5508) (upd r 0x02#5 (pl.base + BitVec.ofNat 64 5528)) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 5500) r sp ps m v) Q := by
  have h1 : T.relocAt? 5500 = some ⟨5500, .adrpHi21, "_ZL14err_state_freePv [crypto_err_err_cc]", 0, false⟩ := by decide +kernel
  have h2 : T.relocAt? (5500 + 4) = some ⟨5504, .addLo12, "_ZL14err_state_freePv [crypto_err_err_cc]", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5500, .adrpHi21, "_ZL14err_state_freePv [crypto_err_err_cc]", 0, false⟩ = (pl.base + BitVec.ofNat 64 5528) :=
    target_symbol (o := 5528) rfl rfl lk_3
  refine adrp_add (n := 0x02#5) (w1 := 0x90000002#32) (w2 := 0x91000042#32) hP h1 h2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) hrun hCL ?_
  rw [ht]; exact h

theorem c_5508 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5508) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_err 179 5508 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5508 (by decide) (by decide)) (by rfl)

theorem c_5512 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5512) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x17#5) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_err 180 5512 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5508 (by decide) (by decide)) (by rfl)

theorem c_5516 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5516) =
      some (.bl ((pl.base + BitVec.ofNat 64 11484) - (pl.base + BitVec.ofNat 64 5516))) := by
  have h : T.relocAt? 5516 = some ⟨5516, .call26, "_ZN4bssl23CRYPTO_set_thread_localENS_19thread_local_data_tEPvPFvS1_E", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5516, .call26, "_ZN4bssl23CRYPTO_set_thread_localENS_19thread_local_data_tEPvPFvS1_E", 0, false⟩ = (pl.base + BitVec.ofNat 64 11484) :=
    target_symbol (o := 11484) rfl rfl lk_4
  have hw : T.wordAt 5516 = 0x94000000#32 := word_of sl_err 181 5516 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_3 _) (wk_3) hw, ht]

theorem c_5520 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5520) =
      some (Arm64.Instr.cbz (Arm64.RegWidth.W32) true (Arm64.Reg.gpr 0x00#5) 0xffffffffffffff60#64) := by
  exact fetch_slice hP hCL sl_err 182 5520 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5520 (by decide) (by decide)) (by rfl)

theorem c_5524 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5524) =
      some (Arm64.Instr.b 0xffffffffffffffc0#64) := by
  exact fetch_slice hP hCL sl_err 183 5524 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5520 (by decide) (by decide)) (by rfl)

end ChachaPoly2Err
end

section
/-! Instruction rules the shared library lacks, and calls with a maybe-reliable C library. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Err

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Fw VerifiedLibraries.Musl

theorem zext32_eq_zero (x : BitVec 32) : BitVec.setWidth 64 x = 0#64 ↔ x = 0#32 := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this ⊢
    have := x.isLt
    omega
  · intro h; rw [h]; rfl

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_cmp32_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W32 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp
        (AddWithCarry32 ((r n).truncate 32) (~~~((imm.zeroExtend 64).truncate 32)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, State.readReg32, hn]

theorem ex_cbnz32 (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W32 true (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if (r t).truncate 32 = 0#32 then pc + 4#64 else pc + off) r sp ps m v := by
  by_cases h : (r t).truncate 32 = 0#32 <;>
    simp [execInstWithSvc, State.readReg, State.readReg32, zext32_eq_zero, ht, h] <;>
    simp_all [zext32_eq_zero]

theorem ex_mov32 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) .xzr (.gpr n) .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift32, State.readReg32, hd, hn]

theorem ex_mov32_xzr (d : BitVec 5) (hd : d ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) .xzr .xzr .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d 0#64) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift32, State.readReg32, hd]

theorem ex_stp64_xzr (n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw1 : m.canWrite (r n + off) 8 = true) (hw2 : m.canWrite (r n + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 .xzr .xzr (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps ((m.write64 (r n + off) 0#64).write64 (r n + off + 8#64) 0#64) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw1, hw2, hn,
    Memory.writeSized, AddrMode.baseReg]

end exec

theorem cmp32_z (x y : BitVec 32) : (AddWithCarry32 x (~~~y) true).2.z = decide (x = y) := by
  have h : (AddWithCarry32 x (~~~y) true).1 = x - y := by
    simp only [AddWithCarry32, if_true]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
      BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := x.isLt; have := y.isLt
    omega
  show ((AddWithCarry32 x (~~~y) true).1 == 0#32) = decide (x = y)
  rw [h, Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro e
    have := BitVec.sub_add_cancel x y
    rw [e] at this
    simpa using this.symm
  · intro e; rw [e, BitVec.sub_self]

/-! ## A hook that is either the plain contract or the reliable one -/

/-- From `HooksOk` and (when reliable) `ReliableHooks`: a hook contract `spec` with the precondition
of `plain`, whose postcondition gives that of `plain` and, when the environment is reliable, `ok`. -/
theorem maybeReliable {α : Type} {env : LibEnv} {ex : String → Option (State → State)} {e : String}
    (plain strong : Spec α) (hp : HookSat ex e plain)
    (hs : env.reliable = true → HookSat ex e strong)
    (hpre : strong.pre = plain.pre)
    (hpan : strong.onPanic = plain.onPanic) (hexit : strong.onExit = plain.onExit)
    (hoom : strong.onOom = plain.onOom)
    (ok : α → State → State → Prop)
    (hpost : ∀ x s0 sf, strong.post x s0 sf = (⌜ok x s0 sf⌝ ∗ plain.post x s0 sf)) :
    ∃ spec : Spec α, HookSat ex e spec ∧ spec.pre = plain.pre ∧ spec.onPanic = plain.onPanic ∧
      spec.onExit = plain.onExit ∧ spec.onOom = plain.onOom ∧
      ∀ (x : α) (s0 sf : State) (m : Memory) (F : SepProp), (m ⊨ spec.post x s0 sf ∗ F) →
        (env.reliable = true → ok x s0 sf) ∧ (m ⊨ plain.post x s0 sf ∗ F) := by
  by_cases h : env.reliable = true
  · refine ⟨strong, hs h, hpre, hpan, hexit, hoom, fun x s0 sf m F hm => ?_⟩
    rw [hpost, sepConj_assoc, sat_pure_sep] at hm
    exact ⟨fun _ => hm.1, hm.2⟩
  · exact ⟨plain, hp, rfl, rfl, rfl, rfl, fun x s0 sf m F hm => ⟨fun h' => (h h').elim, hm⟩⟩

end ChachaPoly2Err
end

section
/-! `thread_local_init` (`crypto/thread_pthread.cc`), text offset 11432. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Err

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Fw VerifiedLibraries.Musl ProofLib

end ChachaPoly2Err
end

section
/-! The phases of the thread-local layer and the `pthread_once(…, thread_local_init)` call that
`CRYPTO_get_thread_local` and `CRYPTO_set_thread_local` make. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Err

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Fw VerifiedLibraries.Musl ProofLib

variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

end ChachaPoly2Err
end

section
/-! `CRYPTO_get_thread_local` (text offset 11336). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace ChachaPoly2Err

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Fw VerifiedLibraries.Musl ProofLib

theorem fr_get : fr "CRYPTO_get_thread_local" = 4128 := by decide

end ChachaPoly2Err
end

section
/-! A `bl` to a hooked external function. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Err

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Fw VerifiedLibraries.Musl ProofLib

variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

end ChachaPoly2Err
end

section
/-! Writing a doubleword inside a block held under `UserSpace.within`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Err.W

open Arm64 ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Fw ProofLib

theorem heapOk_empty : UserSpace.HeapOk Heap.empty := by
  intro a h
  rcases h with h | h <;> simp [Heap.empty] at h

theorem heapOk_union {h₁ h₂ : Heap} :
    UserSpace.HeapOk (h₁.union h₂) ↔ UserSpace.HeapOk h₁ ∧ UserSpace.HeapOk h₂ := by
  unfold UserSpace.HeapOk
  constructor
  · intro h
    refine ⟨fun a ha => h a ?_, fun a ha => h a ?_⟩
    · rcases ha with ha | ha
      · left; simp only [Heap.union]; rcases e : h₁.phys a with _ | b <;> simp_all
      · right; simp [Heap.union, ha]
    · rcases ha with ha | ha
      · left; simp only [Heap.union]; rcases e : h₁.phys a with _ | b <;> simp_all
      · right; simp [Heap.union, ha]
  · rintro ⟨h1, h2⟩ a ha
    rcases ha with ha | ha
    · simp only [Heap.union] at ha
      rcases e : h₁.phys a with _ | b
      · rw [e] at ha; exact h2 a (Or.inl ha)
      · exact h1 a (Or.inl (by simp [e]))
    · simp only [Heap.union, Bool.or_eq_true] at ha
      rcases ha with ha | ha
      · exact h1 a (Or.inr ha)
      · exact h2 a (Or.inr ha)

theorem within_split (P Q : SepProp) :
    UserSpace.within (P ∗ Q) ⊢ UserSpace.within P ∗ UserSpace.within Q := by
  intro h ⟨hh, hok⟩
  obtain ⟨h₁, h₂, hd, rfl, hp, hq⟩ := SepProp.holds_sepConj_iff.mp hh
  obtain ⟨o1, o2⟩ := heapOk_union.mp hok
  exact SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, ⟨hp, o1⟩, ⟨hq, o2⟩⟩

theorem within_merge (P Q : SepProp) :
    UserSpace.within P ∗ UserSpace.within Q ⊢ UserSpace.within (P ∗ Q) := by
  intro h hh
  obtain ⟨h₁, h₂, hd, rfl, ⟨hp, o1⟩, ⟨hq, o2⟩⟩ := SepProp.holds_sepConj_iff.mp hh
  exact ⟨SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, hp, hq⟩, heapOk_union.mpr ⟨o1, o2⟩⟩

theorem within_elim (P : SepProp) : UserSpace.within P ⊢ P := fun _ h => h.1

def Bnd (P : SepProp) : Prop := ∀ h : Heap, P.holds h → UserSpace.HeapOk h

theorem Bnd_sep {P Q : SepProp} (hp : Bnd P) (hq : Bnd Q) : Bnd (P ∗ Q) := by
  intro h hh
  obtain ⟨h₁, h₂, hd, rfl, hp', hq'⟩ := SepProp.holds_sepConj_iff.mp hh
  exact heapOk_union.mpr ⟨hp _ hp', hq _ hq'⟩

theorem Bnd_emp : Bnd emp := by
  intro h hh
  rw [hh]; exact heapOk_empty

theorem Range_add_ofNat {a : BitVec 64} {n o k : Nat} (h : UserSpace.Range a n) (hk : o + k ≤ n) :
    UserSpace.Range (a + BitVec.ofNat 64 o) k := by
  unfold UserSpace.Range at *
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 := a.isLt
  have : o % 2 ^ 64 = o := Nat.mod_eq_of_lt (by omega)
  rw [this, Nat.mod_eq_of_lt (by omega)]
  omega

theorem Addr_of_range {a : BitVec 64} {n : Nat} (h : UserSpace.Range a n) (hn : 0 < n) :
    UserSpace.Addr a := by
  unfold UserSpace.Range at h; unfold UserSpace.Addr; omega

theorem heapOk_singleton (a : BitVec 64) (b : BitVec 8) (h : UserSpace.Addr a) :
    UserSpace.HeapOk (Heap.singleton a b) := by
  intro x hx
  simp only [Heap.singleton] at hx
  by_cases e : x = a
  · rw [e]; exact h
  · simp [e] at hx

theorem Bnd_bytes : ∀ (bs : List (BitVec 8)) (a : BitVec 64), UserSpace.Range a bs.length →
    Bnd (a ↦ₛ bs)
  | [], a, _ => by
    unfold pointsToBytes; exact Bnd_emp
  | b :: bs, a, h => by
    unfold pointsToBytes
    refine Bnd_sep ?_ (Bnd_bytes bs (a + 1#64) ?_)
    · intro x hx
      have : x = Heap.singleton a b := hx
      rw [this]
      exact heapOk_singleton _ _ (Addr_of_range h (by simp))
    · have := Range_add_ofNat h (o := 1) (k := bs.length) (by simp only [List.length_cons]; omega)
      simpa using this

theorem within_pre {P F : SepProp} {m : Memory} (hb : Bnd P) (h : m ⊨ P ∗ F) :
    m ⊨ UserSpace.within P ∗ F := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, hp, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  exact ⟨_, SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, ⟨hp, hb _ hp⟩, hf⟩, hm⟩

theorem bytes_phys : ∀ (bs : List (BitVec 8)) (a : BitVec 64) (h : Heap), (a ↦ₛ bs).holds h →
    ∀ i < bs.length, (h.phys (a + BitVec.ofNat 64 i)).isSome = true
  | [], a, h, _, i, hi => by simp at hi
  | b :: bs, a, h, hh, i, hi => by
    unfold pointsToBytes at hh
    obtain ⟨h₁, h₂, hd, rfl, hp, hq⟩ := SepProp.holds_sepConj_iff.mp hh
    have e1 : h₁ = Heap.singleton a b := hp
    rcases i with _ | i
    · simp [Heap.union, e1, Heap.singleton]
    · have := bytes_phys bs (a + 1#64) h₂ hq i (by simp at hi; omega)
      have e : a + BitVec.ofNat 64 (i + 1) = a + 1#64 + BitVec.ofNat 64 i := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      rw [e]
      simp only [Heap.union]
      rcases hs : h₁.phys (a + 1#64 + BitVec.ofNat 64 i) with _ | c
      · simpa using this
      · simp

theorem rng_bytes {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (a ↦ₛ bs) ∗ F) (hn : 0 < bs.length) :
    UserSpace.Range a bs.length := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, ⟨hp, hok⟩, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  exact UserSpace.range_of_owns hok hn (bytes_phys bs a h₁ hp)

end ChachaPoly2Err.W
end

section
/-! `err_state_free` (`crypto/err/err.cc`, text offset 5528) on an error state whose entries hold no
data: seventeen `free(NULL)` and `free` of the state. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace ChachaPoly2Err

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Fw VerifiedLibraries.Musl ProofLib

variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

/-- Every data pointer of the 400 bytes (16 entries and `to_free`, at `24 i + 8`) is zero. -/
def DataNull (bs : List (BitVec 8)) : Prop :=
  bs.length = 400 ∧ ∀ i < 17, ∀ j < 8, bs[24 * i + 8 + j]? = some 0#8

theorem unpack64_zero : unpack64 0#64 = List.replicate 8 0#8 := by decide

theorem DataNull.read {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (h : DataNull bs) (hm : m ⊨ (a ↦ₛ bs) ∗ F) (i : Nat) (hi : i < 17) :
    m.read64 (a + BitVec.ofNat 64 (24 * i + 8)) = 0#64 ∧
      m.canRead (a + BitVec.ofNat 64 (24 * i + 8)) 8 = true := by
  have hl : 24 * i + 8 + 8 ≤ bs.length := by rw [h.1]; omega
  have e : bs = bs.take (24 * i + 8) ++ unpack64 0#64 ++ bs.drop (24 * i + 8 + 8) := by
    apply List.ext_getElem?
    intro k
    rw [unpack64_zero, List.append_assoc, List.getElem?_append]
    split
    · rename_i hk
      rw [List.getElem?_take_of_lt (by simp at hk; omega)]
    · rename_i hk
      simp only [List.length_take, not_lt] at hk
      rw [List.getElem?_append]
      split
      · rename_i hk2
        simp only [List.length_take, List.length_replicate] at hk2 ⊢
        rw [List.getElem?_replicate, if_pos (by omega)]
        have := h.2 i hi (k - (24 * i + 8)) (by omega)
        rwa [show 24 * i + 8 + (k - (24 * i + 8)) = k by omega] at this
      · rename_i hk2
        simp only [List.length_take, List.length_replicate, not_lt] at hk2 ⊢
        rw [List.getElem?_drop]
        congr 1; omega
  rw [e, pointsToBytes_append, pointsToBytes_append, ← pointsTo64_eq_bytes] at hm
  have elen : (bs.take (24 * i + 8)).length = 24 * i + 8 := by rw [List.length_take]; omega
  rw [elen] at hm
  have hm' : m ⊨ ((a + BitVec.ofNat 64 (24 * i + 8)) ↦₆₄ 0#64) ∗
      ((a ↦ₛ bs.take (24 * i + 8)) ∗
        ((a + BitVec.ofNat 64 (bs.take (24 * i + 8) ++ unpack64 0#64).length) ↦ₛ
          bs.drop (24 * i + 8 + 8)) ∗ F) := Satisfies.of_eq hm (by ac_rfl)
  exact ⟨(sat64_read hm').1, (sat64_read hm').2.1⟩

theorem leVal_zero : ∀ (l : List (BitVec 8)), leVal l = 0 → l = List.replicate l.length 0#8
  | [], _ => rfl
  | b :: l, h => by
    have h' : b.toNat + 256 * leVal l = 0 := h
    have e1 : b = 0#8 := BitVec.eq_of_toNat_eq (by simp; omega)
    have e2 := leVal_zero l (by omega)
    rw [List.length_cons, List.replicate_succ, e1, ← e2]

theorem DataNull.of_ok {bs : List (BitVec 8)} {q : List (BitVec 32)} (h : ErrBytesOk bs q) :
    DataNull bs := by
  obtain ⟨hl, _, _, htf, hd, _⟩ := h
  refine ⟨hl, fun i hi j hj => ?_⟩
  have h8 : u64At bs (24 * i + 8) = 0 := by
    by_cases h16 : i < 16
    · exact hd i h16
    · have : i = 16 := by omega
      subst this; exact htf
  have e := leVal_zero _ h8
  have hlen : ((bs.drop (24 * i + 8)).take 8).length = 8 := by
    rw [List.length_take, List.length_drop, hl]; omega
  rw [hlen] at e
  have := congrArg (fun l => l[j]?) e
  simp only [List.getElem?_take_of_lt hj, List.getElem?_drop, List.getElem?_replicate, if_pos hj]
    at this
  exact this

end ChachaPoly2Err
end

section
/-! 16 and 32-bit stores at an offset of owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Err

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Fw ProofLib

def unpack16 (v : BitVec 16) : List (BitVec 8) := [v.extractLsb' 0 8, v.extractLsb' 8 8]

theorem set_eq_splice (bs : List (BitVec 8)) (off : Nat) (x : BitVec 8) (h : off < bs.length) :
    bs.set off x = splice bs off [x] := by
  rw [List.set_eq_take_append_cons_drop, if_pos h]
  simp [splice]

theorem splice_splice (bs : List (BitVec 8)) (off : Nat) (xs ys : List (BitVec 8))
    (h : off + xs.length + ys.length ≤ bs.length) :
    splice (splice bs off xs) (off + xs.length) ys = splice bs off (xs ++ ys) := by
  unfold splice
  have l1 : (bs.take off ++ xs).length = off + xs.length := by simp; omega
  rw [List.take_left' l1, List.drop_append, List.drop_of_length_le (by omega), l1, List.nil_append,
    List.drop_drop, List.length_append,
    show off + xs.length + (off + xs.length + ys.length - (off + xs.length))
      = off + (xs.length + ys.length) by omega]
  simp only [List.append_assoc]

theorem sat_write8_at {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (off : Nat) (h : off < bs.length) (x : BitVec 8) :
    m.write8 (a + BitVec.ofNat 64 off) x ⊨ (a ↦ₛ splice bs off [x]) ∗ F := by
  rw [← set_eq_splice bs off x h]
  exact sat_bytes_write hs off h x

theorem sat_write16' {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (off : Nat) (h : off + 2 ≤ bs.length) (w : BitVec 16) :
    m.canWrite (a + BitVec.ofNat 64 off) 2 = true ∧
      m.write16 (a + BitVec.ofNat 64 off) w ⊨ (a ↦ₛ splice bs off (unpack16 w)) ∗ F := by
  refine ⟨?_, ?_⟩
  · refine canWrite_of fun i hi => ?_
    have := sat_bytes_read hs (off + i) (by omega)
    rw [add_add_ofNat]; exact this.2.1
  have s0 := sat_write8_at hs off (by omega) (w.extractLsb' 0 8)
  have s1 := sat_write8_at s0 (off + 1) (by rw [splice_length _ _ _ (by simp; omega)]; omega)
    (w.extractLsb' 8 8)
  have e := splice_splice bs off [w.extractLsb' 0 8] [w.extractLsb' 8 8] (by simp; omega)
  simp only [List.length_singleton] at e
  rw [e] at s1
  simp only [Memory.write16, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, add_add_ofNat,
    BitVec.add_zero]
  exact s1

theorem sat_write32' {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (off : Nat) (h : off + 4 ≤ bs.length) (w : BitVec 32) :
    m.canWrite (a + BitVec.ofNat 64 off) 4 = true ∧
      m.write32 (a + BitVec.ofNat 64 off) w ⊨ (a ↦ₛ splice bs off (unpack32 w)) ∗ F := by
  refine ⟨?_, ?_⟩
  · refine canWrite_of fun i hi => ?_
    have := sat_bytes_read hs (off + i) (by omega)
    rw [add_add_ofNat]; exact this.2.1
  have s0 := sat_write8_at hs off (by omega) (w.extractLsb' 0 8)
  have s1 := sat_write8_at s0 (off + 1) (by rw [splice_length _ _ _ (by simp; omega)]; omega)
    (w.extractLsb' 8 8)
  have e1 := splice_splice bs off [w.extractLsb' 0 8] [w.extractLsb' 8 8] (by simp; omega)
  simp only [List.length_singleton] at e1
  rw [e1] at s1
  have s2 := sat_write8_at s1 (off + 2)
    (by rw [splice_length _ _ _ (by simp; omega)]; omega) (w.extractLsb' 16 8)
  have e2 := splice_splice bs off ([w.extractLsb' 0 8] ++ [w.extractLsb' 8 8])
    [w.extractLsb' 16 8] (by simp; omega)
  simp only [List.length_append, List.length_singleton] at e2
  rw [e2] at s2
  have s3 := sat_write8_at s2 (off + 3)
    (by rw [splice_length _ _ _ (by simp; omega)]; omega) (w.extractLsb' 24 8)
  have e3 := splice_splice bs off
    ([w.extractLsb' 0 8] ++ [w.extractLsb' 8 8] ++ [w.extractLsb' 16 8]) [w.extractLsb' 24 8]
    (by simp; omega)
  simp only [List.length_append, List.length_singleton] at e3
  rw [e3] at s3
  simp only [Memory.write32, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
    show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
    show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, add_add_ofNat, BitVec.add_zero]
  exact s3

theorem leVal_cons (b : BitVec 8) (bs : List (BitVec 8)) :
    leVal (b :: bs) = b.toNat + 256 * leVal bs := rfl

theorem leVal_unpack32 (v : BitVec 32) : leVal (unpack32 v) = v.toNat := by
  have h := v.isLt
  simp only [unpack32, leVal_cons, show leVal [] = 0 from rfl, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]
  omega

/-- A 32-bit load at offset `off` of owned bytes. -/
theorem sat_read32' {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (off : Nat) (h : off + 4 ≤ bs.length) :
    m.canRead (a + BitVec.ofNat 64 off) 4 = true ∧
      m.read32 (a + BitVec.ofNat 64 off) = BitVec.ofNat 32 (u32At bs off) := by
  have lmid : ((bs.drop off).take 4).length = 4 := by simp; omega
  obtain ⟨v, hv⟩ := word_of_list4 _ lmid
  have e1 : (a ↦ₛ bs) = (a ↦ₛ bs.take off) ∗
      (((a + BitVec.ofNat 64 off) ↦ₛ (bs.drop off).take 4) ∗
        ((a + BitVec.ofNat 64 (off + 4)) ↦ₛ bs.drop (off + 4))) := by
    rw [pointsToBytes_split a bs off (by omega),
      pointsToBytes_split _ (bs.drop off) 4 (by simp; omega), List.drop_drop, add_add_ofNat]
  rw [e1, ← hv, ← pointsTo32_eq_bytes] at hs
  have hs' : m ⊨ ((a + BitVec.ofNat 64 off) ↦₃₂ v) ∗
      ((a ↦ₛ bs.take off) ∗ ((a + BitVec.ofNat 64 (off + 4)) ↦ₛ bs.drop (off + 4)) ∗ F) :=
    Satisfies.of_eq hs (by ac_rfl)
  have r := sat32_read hs'
  refine ⟨r.2.1, ?_⟩
  rw [r.1]
  unfold u32At
  rw [← hv, leVal_unpack32, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end ChachaPoly2Err
end

section
/-! The instructions `ERR_put_error` adds. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Err

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Fw ProofLib

variable (svc : State → State) (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64)
  (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128)

theorem ex_add32_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W32 .ADD (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (((r n).truncate 32 + (imm.zeroExtend 64).truncate 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, State.readReg32,
    AddWithCarry32, hd, hn]
  congr 2
  apply BitVec.eq_of_toNat_eq
  have h1 := (r n).isLt
  have h2 := imm.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
  omega

theorem ex_and32_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W32 .AND (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32 &&& mask.truncate 32).zeroExtend 64)) sp ps
        m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, State.readReg32, hd, hn]

theorem ex_cmp32_reg (n k : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W32 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp
        (AddWithCarry32 ((r n).truncate 32) (~~~((r k).truncate 32)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, State.readReg32, shiftVal,
    shift32, hn, hk]

theorem ex_umaddl (d n k a : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (ha : a ≠ 31#5) :
    execInstWithSvc svc (.dataProc3 .W64 .UMADDL (.gpr d) (.gpr n) (.gpr k) (.gpr a))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (r a + ((r n).truncate 32).zeroExtend 64 * ((r k).truncate 32).zeroExtend 64)) sp
        ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, State.readReg32, hd, hn, hk, ha]

theorem ex_orr32_lsl (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (sh : Nat) (hsh : sh < 32) :
    execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) (.gpr n) (.gpr k) .LSL sh)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (((r n).truncate 32).zeroExtend 64 |||
          (((r k).truncate 32 <<< sh)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift32, State.readReg32, hd, hn, hk, Nat.mod_eq_of_lt hsh]

theorem ex_strh_gpr (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 2 = true) :
    execInstWithSvc svc (.str .H16 (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write16 (r n + off) ((r t).truncate 16)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ht, hn,
    Memory.writeSized, AddrMode.baseReg, State.readReg]

end ChachaPoly2Err
end

section
/-! The error ring after one push, as bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Err

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Fw ProofLib

/-- `k` bytes at `o` of a splice that does not touch them. -/
theorem splice_slice_ne (bs xs : List (BitVec 8)) (o off k : Nat) (hx : off + xs.length ≤ bs.length)
    (hk : o + k ≤ bs.length) (h : o + k ≤ off ∨ off + xs.length ≤ o) :
    ((splice bs off xs).drop o).take k = (bs.drop o).take k := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, List.getElem?_take]
  split
  case isFalse => rfl
  rename_i hi
  rw [List.getElem?_drop, List.getElem?_drop]
  unfold splice
  rw [List.append_assoc, List.getElem?_append]
  have lt : (bs.take off).length = off := by simp; omega
  split
  · rename_i h1
    rw [lt] at h1
    rw [List.getElem?_take_of_lt h1]
  · rename_i h1
    rw [lt] at h1 ⊢
    rw [List.getElem?_append, if_neg (by omega), List.getElem?_drop]
    congr 1; omega

theorem splice_slice_eq (bs xs : List (BitVec 8)) (off : Nat) (hx : off + xs.length ≤ bs.length) :
    ((splice bs off xs).drop off).take xs.length = xs := by
  unfold splice
  have lt : (bs.take off).length = off := by simp; omega
  rw [List.append_assoc, List.drop_left' lt, List.take_left' rfl]

theorem u32At_ne (bs xs : List (BitVec 8)) (o off : Nat) (hx : off + xs.length ≤ bs.length)
    (hk : o + 4 ≤ bs.length) (h : o + 4 ≤ off ∨ off + xs.length ≤ o) :
    u32At (splice bs off xs) o = u32At bs o := by
  unfold u32At; rw [splice_slice_ne _ _ _ _ _ hx hk h]

theorem u64At_ne (bs xs : List (BitVec 8)) (o off : Nat) (hx : off + xs.length ≤ bs.length)
    (hk : o + 8 ≤ bs.length) (h : o + 8 ≤ off ∨ off + xs.length ≤ o) :
    u64At (splice bs off xs) o = u64At bs o := by
  unfold u64At; rw [splice_slice_ne _ _ _ _ _ hx hk h]

theorem u32At_eq (bs : List (BitVec 8)) (off : Nat) (w : BitVec 32) (h : off + 4 ≤ bs.length) :
    u32At (splice bs off (unpack32 w)) off = w.toNat := by
  unfold u32At
  rw [show 4 = (unpack32 w).length from rfl, splice_slice_eq _ _ _ (by simpa using h),
    leVal_unpack32]

theorem u64At_zero (bs : List (BitVec 8)) (off : Nat) (h : off + 8 ≤ bs.length) :
    u64At (splice bs off (unpack64 0#64)) off = 0 := by
  unfold u64At
  have e : (unpack64 0#64).length = 8 := by simp
  have := splice_slice_eq bs (unpack64 0#64) off (by rw [e]; omega)
  rw [e] at this
  rw [this]
  decide

/-- The entry at `i` after the six stores of `ERR_put_error`: data and the tail zeroed, then the
file, the line and the packed code. -/
def putEntry (bs : List (BitVec 8)) (i : Nat) (file : BitVec 64) (line : BitVec 16)
    (code : BitVec 32) : List (BitVec 8) :=
  splice (splice (splice (splice (splice bs (24 * i + 8) (unpack64 0#64))
    (24 * i + 16) (unpack64 0#64)) (24 * i) (unpack64 file))
    (24 * i + 20) (unpack16 line)) (24 * i + 16) (unpack32 code)

theorem len1 (bs : List (BitVec 8)) (off : Nat) (xs : List (BitVec 8)) (n : Nat) (hl : bs.length = n)
    (h : off + xs.length ≤ n) : (splice bs off xs).length = n := by
  rw [splice_length _ _ _ (by omega), hl]

theorem putEntry_length (bs : List (BitVec 8)) (i : Nat) (file : BitVec 64) (line : BitVec 16)
    (code : BitVec 32) (hl : bs.length = 400) (hi : i < 16) :
    (putEntry bs i file line code).length = 400 := by
  have e16 : (unpack16 line).length = 2 := rfl
  have e32 : (unpack32 code).length = 4 := rfl
  have e64 : ∀ w : BitVec 64, (unpack64 w).length = 8 := fun w => by simp
  have l1 := len1 bs (24 * i + 8) (unpack64 0#64) 400 hl (by rw [e64]; omega)
  have l2 := len1 _ (24 * i + 16) (unpack64 0#64) 400 l1 (by rw [e64]; omega)
  have l3 := len1 _ (24 * i) (unpack64 file) 400 l2 (by rw [e64]; omega)
  have l4 := len1 _ (24 * i + 20) (unpack16 line) 400 l3 (by rw [e16]; omega)
  exact len1 _ (24 * i + 16) (unpack32 code) 400 l4 (by rw [e32]; omega)

/-- Reading outside entry `i` is unchanged. -/
theorem putEntry_slice (bs : List (BitVec 8)) (i : Nat) (file : BitVec 64) (line : BitVec 16)
    (code : BitVec 32) (hl : bs.length = 400) (hi : i < 16) (o k : Nat) (hk : o + k ≤ 400)
    (h : o + k ≤ 24 * i ∨ 24 * i + 24 ≤ o) :
    ((putEntry bs i file line code).drop o).take k = (bs.drop o).take k := by
  have e16 : (unpack16 line).length = 2 := rfl
  have e32 : (unpack32 code).length = 4 := rfl
  have e64 : ∀ w : BitVec 64, (unpack64 w).length = 8 := fun w => by simp
  have l1 := len1 bs (24 * i + 8) (unpack64 0#64) 400 hl (by rw [e64]; omega)
  have l2 := len1 _ (24 * i + 16) (unpack64 0#64) 400 l1 (by rw [e64]; omega)
  have l3 := len1 _ (24 * i) (unpack64 file) 400 l2 (by rw [e64]; omega)
  have l4 := len1 _ (24 * i + 20) (unpack16 line) 400 l3 (by rw [e16]; omega)
  unfold putEntry
  rw [splice_slice_ne _ _ _ _ _ (by rw [l4, e32]; omega) (by rw [l4]; omega) (by rw [e32]; omega),
    splice_slice_ne _ _ _ _ _ (by rw [l3, e16]; omega) (by rw [l3]; omega) (by rw [e16]; omega),
    splice_slice_ne _ _ _ _ _ (by rw [l2, e64]; omega) (by rw [l2]; omega) (by rw [e64]; omega),
    splice_slice_ne _ _ _ _ _ (by rw [l1, e64]; omega) (by rw [l1]; omega) (by rw [e64]; omega),
    splice_slice_ne _ _ _ _ _ (by rw [hl, e64]; omega) (by rw [hl]; omega) (by rw [e64]; omega)]

/-- The new entry holds the code and no data. -/
theorem putEntry_code (bs : List (BitVec 8)) (i : Nat) (file : BitVec 64) (line : BitVec 16)
    (code : BitVec 32) (hl : bs.length = 400) (hi : i < 16) :
    u32At (putEntry bs i file line code) (24 * i + 16) = code.toNat ∧
      u64At (putEntry bs i file line code) (24 * i + 8) = 0 := by
  have e16 : (unpack16 line).length = 2 := rfl
  have e32 : (unpack32 code).length = 4 := rfl
  have e64 : ∀ w : BitVec 64, (unpack64 w).length = 8 := fun w => by simp
  have l1 := len1 bs (24 * i + 8) (unpack64 0#64) 400 hl (by rw [e64]; omega)
  have l2 := len1 _ (24 * i + 16) (unpack64 0#64) 400 l1 (by rw [e64]; omega)
  have l3 := len1 _ (24 * i) (unpack64 file) 400 l2 (by rw [e64]; omega)
  have l4 := len1 _ (24 * i + 20) (unpack16 line) 400 l3 (by rw [e16]; omega)
  unfold putEntry
  refine ⟨u32At_eq _ _ _ (by rw [l4]; omega), ?_⟩
  rw [u64At_ne _ _ _ _ (by rw [l4, e32]; omega) (by rw [l4]; omega) (by rw [e32]; omega),
    u64At_ne _ _ _ _ (by rw [l3, e16]; omega) (by rw [l3]; omega) (by rw [e16]; omega),
    u64At_ne _ _ _ _ (by rw [l2, e64]; omega) (by rw [l2]; omega) (by rw [e64]; omega),
    u64At_ne _ _ _ _ (by rw [l1, e64]; omega) (by rw [l1]; omega) (by rw [e64]; omega),
    u64At_zero _ _ (by rw [hl]; omega)]

/-- The ring after a push: `top` advanced, `bottom` advanced when `top` meets it, the entry at the
new `top` written. -/
theorem ring_push {bs bs2 : List (BitVec 8)} {q : List (BitVec 32)} (h : ErrBytesOk bs q)
    (file : BitVec 64) (line : BitVec 16) (code : BitVec 32) (t b : Nat)
    (ht : t = (u32At bs 384 + 1) % 16)
    (hb : b = if t = u32At bs 388 then (u32At bs 384 + 2) % 16 else u32At bs 388)
    (hl2 : bs2.length = 400) (h384 : u32At bs2 384 = t) (h388 : u32At bs2 388 = b)
    (hsame : ∀ o k, o + k ≤ 384 ∨ (392 ≤ o ∧ o + k ≤ 400) → (bs2.drop o).take k = (bs.drop o).take k) :
    ErrBytesOk (putEntry bs2 t file line code) (errPush q code) := by
  obtain ⟨hl, htop, hbot, hfree, hdata, hq⟩ := h
  have ht16 : t < 16 := by omega
  have hb16 : b < 16 := by rw [hb]; split <;> omega
  have out := fun o k hk h => putEntry_slice bs2 t file line code hl2 ht16 o k hk h
  have new := putEntry_code bs2 t file line code hl2 ht16
  have n384 : u32At (putEntry bs2 t file line code) 384 = t := by
    unfold u32At; rw [out 384 4 (by omega) (by omega)]; exact h384
  have n388 : u32At (putEntry bs2 t file line code) 388 = b := by
    unfold u32At; rw [out 388 4 (by omega) (by omega)]; exact h388
  refine ⟨putEntry_length _ _ _ _ _ hl2 ht16, by omega, by omega, ?_, ?_, ?_⟩
  · unfold u64At
    rw [out 392 8 (by omega) (by omega), hsame 392 8 (by omega)]
    exact hfree
  · intro i hi
    by_cases hit : i = t
    · rw [hit]; exact new.2
    · unfold u64At
      rw [out (24 * i + 8) 8 (by omega) (by omega), hsame (24 * i + 8) 8 (by omega)]
      exact hdata i hi
  · have old : ∀ i < 16, i ≠ t →
        u32At (putEntry bs2 t file line code) (24 * i + 16) = u32At bs (24 * i + 16) := by
      intro i hi hit
      unfold u32At
      rw [out (24 * i + 16) 4 (by omega) (by omega), hsame (24 * i + 16) 4 (by omega)]
    obtain ⟨T, eT⟩ : ∃ T, T = u32At bs 384 := ⟨_, rfl⟩
    obtain ⟨B, eB⟩ : ∃ B, B = u32At bs 388 := ⟨_, rfl⟩
    rw [← eT] at ht hb htop
    rw [← eB] at hb hbot
    have hqlen : q.length = (T + 16 - B) % 16 := by
      rw [← hq]; simp [ringQueue, ← eT, ← eB]
    have hqget : ∀ j (hj : j < q.length),
        q[j] = BitVec.ofNat 32 (u32At bs (24 * ((B + 1 + j) % 16) + 16)) := by
      intro j hj
      subst hq
      simp [ringQueue, ← eB]
    have hlen : (ringQueue (putEntry bs2 t file line code)).length = (t + 16 - b) % 16 := by
      simp [ringQueue, n384, n388]
    have hget : ∀ j (hj : j < (ringQueue (putEntry bs2 t file line code)).length),
        (ringQueue (putEntry bs2 t file line code))[j] = BitVec.ofNat 32
          (u32At (putEntry bs2 t file line code) (24 * ((b + 1 + j) % 16) + 16)) := by
      intro j hj
      simp [ringQueue, n388]
    have plen : (errPush q code).length = q.length + 1 - (q.length + 1 - 15) := by
      simp [errPush]
    have hq15 : q.length < 16 := by omega
    apply List.ext_getElem
    · rw [hlen, plen]
      by_cases hfull : t = B
      · rw [if_pos hfull] at hb; omega
      · rw [if_neg hfull] at hb; omega
    intro j h1 h2
    rw [hget j h1]
    rw [hlen] at h1
    rw [plen] at h2
    have key : (errPush q code)[j]'(by rw [plen]; exact h2) =
        (q ++ [code])[q.length + 1 - 15 + j]'(by simp; omega) := by
      simp [errPush]
    rw [key]
    have hidx : (b + 1 + j) % 16 = (B + 1 + (q.length + 1 - 15 + j)) % 16 := by
      by_cases hfull : t = B
      · rw [if_pos hfull] at hb; omega
      · rw [if_neg hfull] at hb
        have : q.length + 1 - 15 = 0 := by omega
        rw [this, hb]; simp
    by_cases hlast : q.length + 1 - 15 + j = q.length
    · have hpos : (b + 1 + j) % 16 = t := by rw [hidx, hlast]; omega
      rw [hpos, new.1, BitVec.ofNat_toNat, BitVec.setWidth_eq,
        List.getElem_append_right (by omega)]
      simp [hlast]
    · have hj' : q.length + 1 - 15 + j < q.length := by omega
      have hne : (b + 1 + j) % 16 ≠ t := by rw [hidx]; omega
      rw [old _ (Nat.mod_lt _ (by omega)) hne, List.getElem_append_left hj', hqget _ hj', hidx]

end ChachaPoly2Err
end

section
/-! `CRYPTO_set_thread_local` (text offset 11484). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace ChachaPoly2Err

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Fw VerifiedLibraries.Musl ProofLib

theorem addr_errFree (pl : Placement) : addr pl errFreeSym = pl.base + BitVec.ofNat 64 5528 :=
  fnAddr_of (by decide +kernel)

/-- The eight saved doublewords of the frame at `A`. -/
def Saved (A : BitVec 64) (r0 : BitVec 5 → BitVec 64) (c : BitVec 64) : SepProp :=
  (A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗ ((A + 16#64) ↦₆₄ r0 23#5) ∗ ((A + 24#64) ↦₆₄ c) ∗
    ((A + 32#64) ↦₆₄ r0 22#5) ∗ ((A + 40#64) ↦₆₄ r0 21#5) ∗ ((A + 48#64) ↦₆₄ r0 20#5) ∗
    ((A + 56#64) ↦₆₄ r0 19#5)

variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

end ChachaPoly2Err
end

section
/-! `ERR_put_error` after the thread's error state is known: the push (text offset 5360). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace ChachaPoly2Err

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Fw VerifiedLibraries.Musl ProofLib

variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

/-- What the call leaves besides the stack frame. -/
def PutPost (env : LibEnv) (s : ErrQ) (c : BitVec 32) : SepProp :=
  libStateAfter repC env (Pushed env.reliable s c)

theorem putPost_intro {m : Memory} {env : LibEnv} {s s' : ErrQ} {c : BitVec 32} {F : SepProp}
    (h : Pushed env.reliable s c s') (hm : m ⊨ libState repC env s' ∗ F) :
    m ⊨ PutPost env s c ∗ F := by
  unfold PutPost libStateAfter
  rw [sepExists_sepConj, sat_sepExists]
  refine ⟨s', ?_⟩
  rw [sepConj_assoc, sat_pure_sep]
  exact ⟨h, hm⟩

/-- The epilogue at 5460. -/
theorem put_epilogue (hE : EnvOk cpu env ex) (s0 : State) (R : SepProp) (s : ErrQ) (A c : BitVec 64)
    (hal : A &&& 0b1111#64 = 0#64) (esp : s0.sp = A + 64#64)
    (st : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (hrun : st.status = .Running) (hCL : (P env.pl ex).CodeLoaded m)
    (hk : ∀ k : BitVec 5, 24 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hm : m ⊨ PutPost env s (packOf s0) ∗ memRegion (A - 4192#64) 4192 ∗ Saved A s0.regs.regs c ∗
      Lent env.pl ∗ R) :
    Reach cpu (P env.pl ex) (mkS st (env.pl.base + BitVec.ofNat 64 5460) r A ps m v)
      (Outcome env.pl (putErrorSpec 4256 repC cpu env) s R s0) := by
  have hP := placeable hE
  obtain ⟨r0, er0⟩ : ∃ r0, r0 = s0.regs.regs := ⟨_, rfl⟩
  rw [← er0] at hk hm
  obtain ⟨M, eM⟩ : ∃ M : SepProp, M = (PutPost env s (packOf s0) ∗ memRegion (A - 4192#64) 4192 ∗
      Lent env.pl ∗ R) := ⟨_, rfl⟩
  have h0 : m ⊨ Saved A r0 c ∗ M := Satisfies.of_eq hm (by rw [eM]; ac_rfl)
  unfold Saved at h0
  have g20 : m ⊨ ((A + 48#64) ↦₆₄ r0 20#5) ∗ ((A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
      ((A + 16#64) ↦₆₄ r0 23#5) ∗ ((A + 24#64) ↦₆₄ c) ∗ ((A + 32#64) ↦₆₄ r0 22#5) ∗
      ((A + 40#64) ↦₆₄ r0 21#5) ∗ ((A + 56#64) ↦₆₄ r0 19#5) ∗ M) := Satisfies.of_eq h0 (by ac_rfl)
  have g19 : m ⊨ ((A + 56#64) ↦₆₄ r0 19#5) ∗ ((A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
      ((A + 16#64) ↦₆₄ r0 23#5) ∗ ((A + 24#64) ↦₆₄ c) ∗ ((A + 32#64) ↦₆₄ r0 22#5) ∗
      ((A + 40#64) ↦₆₄ r0 21#5) ∗ ((A + 48#64) ↦₆₄ r0 20#5) ∗ M) := Satisfies.of_eq h0 (by ac_rfl)
  have g23 : m ⊨ ((A + 16#64) ↦₆₄ r0 23#5) ∗ ((A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
      ((A + 56#64) ↦₆₄ r0 19#5) ∗ ((A + 24#64) ↦₆₄ c) ∗ ((A + 32#64) ↦₆₄ r0 22#5) ∗
      ((A + 40#64) ↦₆₄ r0 21#5) ∗ ((A + 48#64) ↦₆₄ r0 20#5) ∗ M) := Satisfies.of_eq h0 (by ac_rfl)
  have g22 : m ⊨ ((A + 32#64) ↦₆₄ r0 22#5) ∗ ((A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
      ((A + 56#64) ↦₆₄ r0 19#5) ∗ ((A + 24#64) ↦₆₄ c) ∗ ((A + 16#64) ↦₆₄ r0 23#5) ∗
      ((A + 40#64) ↦₆₄ r0 21#5) ∗ ((A + 48#64) ↦₆₄ r0 20#5) ∗ M) := Satisfies.of_eq h0 (by ac_rfl)
  have g21 : m ⊨ ((A + 40#64) ↦₆₄ r0 21#5) ∗ ((A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
      ((A + 56#64) ↦₆₄ r0 19#5) ∗ ((A + 24#64) ↦₆₄ c) ∗ ((A + 16#64) ↦₆₄ r0 23#5) ∗
      ((A + 32#64) ↦₆₄ r0 22#5) ∗ ((A + 48#64) ↦₆₄ r0 20#5) ∗ M) := Satisfies.of_eq h0 (by ac_rfl)
  have g29 : m ⊨ (A ↦₆₄ r0 29#5) ∗ (((A + 40#64) ↦₆₄ r0 21#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
      ((A + 56#64) ↦₆₄ r0 19#5) ∗ ((A + 24#64) ↦₆₄ c) ∗ ((A + 16#64) ↦₆₄ r0 23#5) ∗
      ((A + 32#64) ↦₆₄ r0 22#5) ∗ ((A + 48#64) ↦₆₄ r0 20#5) ∗ M) := Satisfies.of_eq h0 (by ac_rfl)
  have g30 : m ⊨ ((A + 8#64) ↦₆₄ r0 30#5) ∗ (((A + 40#64) ↦₆₄ r0 21#5) ∗ (A ↦₆₄ r0 29#5) ∗
      ((A + 56#64) ↦₆₄ r0 19#5) ∗ ((A + 24#64) ↦₆₄ c) ∗ ((A + 16#64) ↦₆₄ r0 23#5) ∗
      ((A + 32#64) ↦₆₄ r0 22#5) ∗ ((A + 48#64) ↦₆₄ r0 20#5) ∗ M) := Satisfies.of_eq h0 (by ac_rfl)
  have e56 : A + 48#64 + 8#64 = A + 56#64 := by bv_omega
  have e40 : A + 32#64 + 8#64 = A + 40#64 := by bv_omega
  refine Reach.mk hrun (c_5460 hP hCL) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hal (sat64_read g20).2.1
    (by rw [e56]; exact (sat64_read g19).2.1), e56, (sat64_read g20).1, (sat64_read g19).1, pc4]
  refine Reach.mk hrun (c_5464 hP hCL) ?_
  rw [ex_ldr64_sp _ (by decide) _ hal (sat64_read g23).2.1, (sat64_read g23).1, pc4]
  refine Reach.mk hrun (c_5468 hP hCL) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hal (sat64_read g22).2.1
    (by rw [e40]; exact (sat64_read g21).2.1), e40, (sat64_read g22).1, (sat64_read g21).1, pc4]
  refine Reach.mk hrun (c_5472 hP hCL) ?_
  rw [ex_ldp64_post_sp _ _ (by decide) (by decide) _ hal (sat64_read g29).2.1
    (sat64_read g30).2.1, (sat64_read g29).1, (sat64_read g30).1, pc4]
  rw [show A + 0x40#64 = s0.sp by rw [esp]]
  refine Reach.mk hrun (c_5476 hP hCL) ?_
  rw [ex_ret]
  refine Reach.done (outcome_of_done (done_of_mkS hrun ?_ rfl ?_ hv ?_))
  · rw [upd_same, er0]
  · intro k hk1 hk2
    rw [← er0]
    by_cases h19 : k = 19#5
    · subst h19; simp (disch := decide) only [upd_ne, upd_same]
    by_cases h20 : k = 20#5
    · subst h20; simp (disch := decide) only [upd_ne, upd_same]
    by_cases h21 : k = 21#5
    · subst h21; simp (disch := decide) only [upd_ne, upd_same]
    by_cases h22 : k = 22#5
    · subst h22; simp (disch := decide) only [upd_ne, upd_same]
    by_cases h23 : k = 23#5
    · subst h23; simp (disch := decide) only [upd_ne, upd_same]
    by_cases h29 : k = 29#5
    · subst h29; simp (disch := decide) only [upd_ne, upd_same]
    have n30 : k ≠ 30#5 := by intro h; subst h; simp at hk2
    simp (disch := assumption) only [upd_ne]
    have a : ∀ j : Nat, j < 32 → k ≠ BitVec.ofNat 5 j → k.toNat ≠ j := fun j hj h e =>
      h (BitVec.eq_of_toNat_eq (by simp [e, Nat.mod_eq_of_lt hj]))
    have a1 := a 19 (by omega) h19
    have a2 := a 20 (by omega) h20
    have a3 := a 21 (by omega) h21
    have a4 := a 22 (by omega) h22
    have a5 := a 23 (by omega) h23
    have a6 := a 29 (by omega) h29
    exact hk k (by omega) (by omega)
  · have eframe : stackFrame s0 4256 = memRegion (A - 4192#64) 4256 := by
      show memRegion (s0.sp - BitVec.ofNat 64 4256) 4256 = _
      rw [esp, show A + 64#64 - BitVec.ofNat 64 4256 = A - 4192#64 by bv_omega]
    show m ⊨ (PutPost env s (packOf s0) ∗ stackFrame s0 4256) ∗ Lent env.pl ∗ R
    rw [eframe]
    have a1 : m ⊨ ((A + 48#64) ↦₆₄ r0 20#5) ∗ ((A + 48#64 + 8#64) ↦₆₄ r0 19#5) ∗
        ((A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗ ((A + 16#64) ↦₆₄ r0 23#5) ∗
        ((A + 16#64 + 8#64) ↦₆₄ c) ∗ ((A + 32#64) ↦₆₄ r0 22#5) ∗
        ((A + 32#64 + 8#64) ↦₆₄ r0 21#5) ∗ M) :=
      Satisfies.of_eq h0 (by
        rw [e56, e40, show A + 16#64 + 8#64 = A + 24#64 by bv_omega]; ac_rfl)
    have a2 := sat_cells2_region a1
    have a3 : m ⊨ ((A + 32#64) ↦₆₄ r0 22#5) ∗ ((A + 32#64 + 8#64) ↦₆₄ r0 21#5) ∗
        ((A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗ ((A + 16#64) ↦₆₄ r0 23#5) ∗
        ((A + 16#64 + 8#64) ↦₆₄ c) ∗ memRegion (A + 48#64) 16 ∗ M) := Satisfies.of_eq a2 (by ac_rfl)
    have a4 := sat_cells2_region a3
    have a5 : m ⊨ ((A + 16#64) ↦₆₄ r0 23#5) ∗ ((A + 16#64 + 8#64) ↦₆₄ c) ∗
        ((A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗ memRegion (A + 32#64) 16 ∗
        memRegion (A + 48#64) 16 ∗ M) := Satisfies.of_eq a4 (by ac_rfl)
    have a6 := sat_cells2_region a5
    have a7 : m ⊨ (A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗ (memRegion (A + 16#64) 16 ∗
        memRegion (A + 32#64) 16 ∗ memRegion (A + 48#64) 16 ∗ M) := Satisfies.of_eq a6 (by ac_rfl)
    have a8 := sat_cells2_region a7
    have b1 : m ⊨ memRegion (A + 32#64) 16 ∗ memRegion (A + 48#64) 16 ∗ (memRegion A 16 ∗
        memRegion (A + 16#64) 16 ∗ M) := Satisfies.of_eq a8 (by ac_rfl)
    have b2 := sat_merge (n := 16) (k := 16) (by bv_omega) (by omega) (by omega) b1
    have b3 : m ⊨ memRegion A 16 ∗ memRegion (A + 16#64) 16 ∗ (memRegion (A + 32#64) (16 + 16) ∗
        M) := Satisfies.of_eq b2 (by ac_rfl)
    have b4 := sat_merge (n := 16) (k := 16) rfl (by omega) (by omega) b3
    have b5 : m ⊨ memRegion A (16 + 16) ∗ memRegion (A + 32#64) (16 + 16) ∗ M :=
      Satisfies.of_eq b4 (by ac_rfl)
    have b6 := sat_merge (n := 32) (k := 32) rfl (by omega) (by omega) b5
    rw [eM] at b6
    have b7 : m ⊨ memRegion (A - 4192#64) 4192 ∗ memRegion A (32 + 32) ∗ (PutPost env s (packOf s0) ∗
        Lent env.pl ∗ R) := Satisfies.of_eq b6 (by ac_rfl)
    have b8 := sat_merge (n := 4192) (k := 64) (by bv_omega) (by omega) (by omega) b7
    exact Satisfies.of_eq b8 (by ac_rfl)

/-! ## The push -/

theorem DataNull.splice_idx {bs : List (BitVec 8)} (h : DataNull bs) (off : Nat)
    (xs : List (BitVec 8)) (h1 : 384 ≤ off) (h2 : off + xs.length ≤ 392) :
    DataNull (splice bs off xs) := by
  have hl := h.1
  refine ⟨by rw [splice_length _ _ _ (by omega), hl], fun i hi j hj => ?_⟩
  have key : ((splice bs off xs).drop (24 * i + 8 + j)).take 1 =
      (bs.drop (24 * i + 8 + j)).take 1 :=
    splice_slice_ne _ _ _ _ _ (by omega) (by omega) (by omega)
  have := h.2 i hi j hj
  have g := congrArg (fun l => l[0]?) key
  simp only [List.getElem?_take, List.getElem?_drop, Nat.add_zero] at g
  simpa [this] using g

theorem and15 (n : Nat) (h : n < 16) :
    (BitVec.ofNat 32 n + 1#32) &&& 15#32 = BitVec.ofNat 32 ((n + 1) % 16) := by
  interval_cases n <;> decide

theorem and15_2 (n : Nat) (h : n < 16) :
    (BitVec.ofNat 32 n + 2#32) &&& 15#32 = BitVec.ofNat 32 ((n + 2) % 16) := by
  interval_cases n <;> decide

theorem tr32 (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  omega

theorem mul24 (e : BitVec 64) (t : Nat) (h : t < 16) :
    e + (BitVec.ofNat 32 t).zeroExtend 64 * (24#32).zeroExtend 64 = e + BitVec.ofNat 64 (24 * t) := by
  congr 1
  interval_cases t <;> decide

theorem code_eq (s0 : State) :
    (((s0.regs.regs 2#5).truncate 32 &&& 4095#32).zeroExtend 64
      ||| (((s0.regs.regs 0#5).truncate 32) <<< 24).zeroExtend 64).truncate 32 = packOf s0 := by
  have e : packOf s0 = ((s0.regs.regs 0#5).truncate 32) <<< 24 |||
      (((s0.regs.regs 2#5).truncate 32) &&& 4095#32) := rfl
  rw [e]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or]
  simp [hi, show i < 64 by omega, Bool.or_comm]

/-- The registers of the push path. -/
structure PRegs (s0 : State) (r : BitVec 5 → BitVec 64) : Prop where
  r19 : r 19#5 = ((s0.regs.regs 4#5).truncate 32).zeroExtend 64
  r20 : r 20#5 = s0.regs.regs 3#5
  r21 : r 21#5 = ((s0.regs.regs 0#5).truncate 32).zeroExtend 64
  r22 : r 22#5 = ((s0.regs.regs 2#5).truncate 32).zeroExtend 64

theorem put_push (hE : EnvOk cpu env ex) (s0 : State) (R : SepProp) (s : ErrQ) (A c e : BitVec 64)
    (q : List (BitVec 32)) (hal : A &&& 0b1111#64 = 0#64) (esp : s0.sp = A + 64#64)
    (hcomb : s0.readReg32 .x0 ≠ 2#32 ∨ s0.readReg32 .x2 ≠ 0#32)
    (hpush : Pushed env.reliable s (packOf s0) (some (errPush q (packOf s0))))
    (st : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (hrun : st.status = .Running) (hCL : (P env.pl ex).CodeLoaded m)
    (hreg : PRegs s0 r) (h23 : r 23#5 = e)
    (hk : ∀ k : BitVec 5, 24 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hm : m ⊨ errState env.A e q ∗ tlState env e ∗ env.A.pool ∗ Libc.errnoAny env.ea ∗
      memRegion (A - 4192#64) 4192 ∗ Saved A s0.regs.regs c ∗ Lent env.pl ∗ R) :
    Reach cpu (P env.pl ex) (mkS st (env.pl.base + BitVec.ofNat 64 5360) r A ps m v)
      (Outcome env.pl (putErrorSpec 4256 repC cpu env) s R s0) := by
  have hP := placeable hE
  -- the error state's bytes
  unfold errState at hm
  rw [sepExists_sepConj, sat_sepExists] at hm
  obtain ⟨bs, hm⟩ := hm
  unfold Libc.blockWith at hm
  simp only [sepConj_assoc] at hm
  rw [sat_pure_sep] at hm
  obtain ⟨hbs, hm⟩ := hm
  rw [sat_pure_sep] at hm
  obtain ⟨hea, hm⟩ := hm
  obtain ⟨G, eG⟩ : ∃ G : SepProp, G = (tlState env e ∗ env.A.pool ∗ Libc.errnoAny env.ea ∗
      memRegion (A - 4192#64) 4192 ∗ Saved A s0.regs.regs c ∗ Lent env.pl ∗ R) := ⟨_, rfl⟩
  rw [← eG] at hm
  have hm1 := sat_sep_mono hm (W.within_split _ _)
  have hm2 : m ⊨ UserSpace.within (e ↦ₛ bs) ∗ (UserSpace.within (env.A.live e bs.length) ∗ G) :=
    Satisfies.of_eq hm1 (by ac_rfl)
  have hlen : bs.length = 400 := hbs.1
  have hrng := W.rng_bytes hm2 (by omega)
  obtain ⟨G1, eG1⟩ : ∃ G1 : SepProp, G1 = (UserSpace.within (env.A.live e bs.length) ∗ G) :=
    ⟨_, rfl⟩
  rw [← eG1] at hm2
  have hb : m ⊨ (e ↦ₛ bs) ∗ G1 := sat_sep_mono hm2 (W.within_elim _)
  -- cmp w21, #2 and the errno test
  have go : ∀ (ps' : PState),
      Reach cpu (P env.pl ex) (mkS st (env.pl.base + BitVec.ofNat 64 5380) r A ps' m v)
        (Outcome env.pl (putErrorSpec 4256 repC cpu env) s R s0) := by
    intro ps'
    obtain ⟨T, eT⟩ : ∃ T, T = u32At bs 384 := ⟨_, rfl⟩
    obtain ⟨B, eB⟩ : ∃ B, B = u32At bs 388 := ⟨_, rfl⟩
    have hT : T < 16 := eT ▸ hbs.2.1
    have hB : B < 16 := eB ▸ hbs.2.2.1
    have rT := sat_read32' hb 384 (by omega)
    have rB := sat_read32' hb 388 (by omega)
    rw [← eT] at rT
    rw [← eB] at rB
    refine Reach.mk hrun (c_5380 hP hCL) ?_
    rw [ex_ldr32_gpr _ _ (by decide) (by decide) _
      (by rw [h23]; exact rT.1), h23,
      show m.read32 (e + 0x180#64) = BitVec.ofNat 32 T from rT.2, pc4]
    refine Reach.mk hrun (c_5384 hP hCL) ?_
    rw [ex_ldr32_gpr _ _ (by decide) (by decide) _
      (by rw [upd_ne _ _ (by decide), h23]; exact rB.1), upd_ne _ _ (by decide), h23,
      show m.read32 (e + 0x184#64) = BitVec.ofNat 32 B from rB.2, pc4]
    refine Reach.mk hrun (c_5388 hP hCL) ?_
    rw [ex_add32_imm _ _ _ _ _ _ _ _ _ _ (by decide) (by decide), pc4]
    simp (disch := decide) only [upd_ne, upd_same, tr32]
    refine Reach.mk hrun (c_5392 hP hCL) ?_
    rw [ex_and32_imm _ _ _ _ _ _ _ _ _ _ (by decide) (by decide), pc4]
    simp only [upd_same, upd_upd, tr32]
    rw [show (BitVec.ofNat 32 T + ((0x001#12 : BitVec 12).zeroExtend 64).truncate 32) &&&
      (0x0000000f0000000f#64 : BitVec 64).truncate 32 = BitVec.ofNat 32 ((T + 1) % 16) from
      and15 T hT]
    obtain ⟨t, et⟩ : ∃ t, t = (T + 1) % 16 := ⟨_, rfl⟩
    rw [← et]
    have ht : t < 16 := by omega
    refine Reach.mk hrun (c_5396 hP hCL) ?_
    rw [ex_cmp32_reg _ _ _ _ _ _ _ _ _ _ (by decide) (by decide), pc4]
    simp (disch := decide) only [upd_ne, upd_same, tr32]
    obtain ⟨ps2, eps2⟩ : ∃ ps2, ps2 =
        (AddWithCarry32 (BitVec.ofNat 32 t) (~~~(BitVec.ofNat 32 B)) true).2 := ⟨_, rfl⟩
    rw [← eps2]
    have hz : ps2.z = decide (t = B) := by
      rw [eps2, cmp32_z]
      have : (BitVec.ofNat 32 t = BitVec.ofNat 32 B) ↔ t = B := by
        constructor
        · intro h
          have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at this
          omega
        · intro h; rw [h]
      simp only [this]
    -- str w9, [x23, #0x180]
    have w1 := sat_write32' hb 384 (by omega) (BitVec.ofNat 32 t)
    refine Reach.mkC hrun hCL (c_5400 hP hCL) fun hCL1 => ?_
    rw [ex_str32_gpr _ _ (by decide) (by decide) _
      (by simp (disch := decide) only [upd_ne]; rw [h23]; exact w1.1)] at hCL1 ⊢
    rw [mkS_mem] at hCL1
    simp (disch := decide) only [upd_ne, upd_same, tr32, h23] at hCL1 ⊢
    obtain ⟨m1, em1⟩ : ∃ m1, m1 = m.write32 (e + 0x180#64) (BitVec.ofNat 32 t) := ⟨_, rfl⟩
    rw [← em1] at hCL1 ⊢
    have w1' : m1 ⊨ (e ↦ₛ splice bs 384 (unpack32 (BitVec.ofNat 32 t))) ∗ G1 := by
      rw [em1]; exact w1.2
    rw [pc4]
    obtain ⟨bs1, ebs1⟩ : ∃ l, l = splice bs 384 (unpack32 (BitVec.ofNat 32 t)) := ⟨_, rfl⟩
    rw [← ebs1] at w1'
    have l1 : bs1.length = 400 := by rw [ebs1]; exact len1 _ _ _ _ hlen (by simp)
    have n1_384 : u32At bs1 384 = t := by
      rw [ebs1, u32At_eq _ _ _ (by omega), BitVec.toNat_ofNat]; omega
    have n1_388 : u32At bs1 388 = B := by
      rw [ebs1, u32At_ne _ _ _ _ (by simp; omega) (by omega) (by simp), eB]
    have same1 : ∀ o k, o + k ≤ 384 ∨ (392 ≤ o ∧ o + k ≤ 400) →
        (bs1.drop o).take k = (bs.drop o).take k := by
      intro o k h
      rw [ebs1, splice_slice_ne _ _ _ _ _ (by simp; omega) (by omega) (by simp; omega)]
    have dn1 : DataNull bs1 := ebs1 ▸ (DataNull.of_ok hbs).splice_idx 384 _ (by omega) (by simp)
    -- the rest from 5420, whatever `bottom` became
    have rest : ∀ (m2 : Memory) (bs2 : List (BitVec 8)) (rr : BitVec 5 → BitVec 64) (ps3 : PState),
        rr 9#5 = (BitVec.ofNat 32 t).zeroExtend 64 →
        (∀ j : BitVec 5, j ≠ 8#5 → j ≠ 9#5 → j ≠ 10#5 → rr j = r j) →
        (P env.pl ex).CodeLoaded m2 → (m2 ⊨ (e ↦ₛ bs2) ∗ G1) → bs2.length = 400 → DataNull bs2 →
        u32At bs2 384 = t → u32At bs2 388 = (if t = B then (T + 2) % 16 else B) →
        (∀ o k, o + k ≤ 384 ∨ (392 ≤ o ∧ o + k ≤ 400) → (bs2.drop o).take k = (bs.drop o).take k) →
        Reach cpu (P env.pl ex) (mkS st (env.pl.base + BitVec.ofNat 64 5420) rr A ps3 m2 v)
          (Outcome env.pl (putErrorSpec 4256 repC cpu env) s R s0) := by
      intro m2 bs2 rr ps3 h9 hrr hCL2 hb2 l2 dn2 n384 n388 same2
      have rr23 : rr 23#5 = e := by rw [hrr _ (by decide) (by decide) (by decide)]; exact h23
      refine Reach.mk hrun (c_5420 hP hCL2) ?_
      rw [ex_movz32 _ (by decide), pc4]
      refine Reach.mk hrun (c_5424 hP hCL2) ?_
      rw [ex_umaddl _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide), pc4]
      simp (disch := decide) only [upd_ne, upd_same, rr23, h9]
      rw [show ((((0x0018#16 : BitVec 16).zeroExtend 64).truncate 32).zeroExtend 64) =
        (24#32 : BitVec 32).zeroExtend 64 from rfl]
      simp only [tr32]
      rw [mul24 e t ht]
      obtain ⟨p, ep⟩ : ∃ p, p = e + BitVec.ofNat 64 (24 * t) := ⟨_, rfl⟩
      rw [← ep]
      have a8 : p + 8#64 = e + BitVec.ofNat 64 (24 * t + 8) := by
        rw [ep, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
      have a16 : p + 8#64 + 8#64 = e + BitVec.ofNat 64 (24 * t + 16) := by
        rw [a8, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
      have a20 : p + 20#64 = e + BitVec.ofNat 64 (24 * t + 20) := by
        rw [ep, show (20#64 : BitVec 64) = BitVec.ofNat 64 20 from rfl, add_add_ofNat]
      have a16' : p + 16#64 = e + BitVec.ofNat 64 (24 * t + 16) := by
        rw [ep, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]
      have a0 : p + 0#64 = e + BitVec.ofNat 64 (24 * t) := by rw [BitVec.add_zero, ep]
      have rd := dn2.read hb2 t (by omega)
      -- ldr x0, [x23, #8]; bl free
      refine Reach.mk hrun (c_5428 hP hCL2) ?_
      rw [ex_ldr64_gpr _ _ (by decide) (by decide) _
        (by rw [upd_same, a8]; exact rd.2), upd_same, a8, rd.1, pc4]
      have hb3 : m2 ⊨ env.A.pool ∗ memRegion (A - 4096#64) 4096 ∗
          ((e ↦ₛ bs2) ∗ UserSpace.within (env.A.live e bs.length) ∗ memRegion (A - 4192#64) 96 ∗
            tlState env e ∗ Libc.errnoAny env.ea ∗ Saved A s0.regs.regs c ∗ Lent env.pl ∗ R) := by
        have h1 : m2 ⊨ memRegion (A - 4192#64) (96 + 4096) ∗ ((e ↦ₛ bs2) ∗
            UserSpace.within (env.A.live e bs.length) ∗ env.A.pool ∗ tlState env e ∗
            Libc.errnoAny env.ea ∗ Saved A s0.regs.regs c ∗ Lent env.pl ∗ R) :=
          Satisfies.of_eq hb2 (by rw [eG1, eG]; ac_rfl)
        have h2 := sat_split (n := 96) (k := 4096) (by omega) h1
        rw [show A - 4192#64 + BitVec.ofNat 64 96 = A - 4096#64 by bv_omega] at h2
        exact Satisfies.of_eq h2 (by ac_rfl)
      refine Reach.mk hrun (c_5432 hP hCL2) ?_
      rw [ex_bl, pc4, show ∀ a b : BitVec 64, a + (b - a) = b from fun a b => by bv_omega]
      refine hook_entry (linkOk hE) extern_free (Libc.freeSpec env.A) (0#64, 0)
        (free_hook (hooksOk hE)) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl
        ((e ↦ₛ bs2) ∗ UserSpace.within (env.A.live e bs.length) ∗ memRegion (A - 4192#64) 96 ∗
          tlState env e ∗ Libc.errnoAny env.ea ∗ Saved A s0.regs.regs c ∗ Lent env.pl ∗ R)
        hrun hal hCL2 ?_ fun sg hret hf => ?_
      · show m2 ⊨ (⌜_⌝ ∗ (env.A.pool ∗ (if (0#64 : BitVec 64) = 0#64 then emp
          else env.A.live 0#64 0 ∗ memRegion 0#64 0)) ∗ stackAt A externStack) ∗ _
        rw [show stackAt A externStack = memRegion (A - 4096#64) 4096 from rfl, sepConj_assoc,
          sat_pure_sep, if_pos rfl, sepConj_emp]
        exact ⟨by simp [Reg.x0, mkS_readGpr, upd_apply], Satisfies.of_eq hb3 (by ac_rfl)⟩
      have g1 := hret.running
      have g6 := hret.code
      have g2 : sg.pc = env.pl.base + BitVec.ofNat 64 5436 := by rw [hret.pc]; simp
      rw [← mkS_self sg, g2, hret.sp]
      obtain ⟨rg, erg⟩ : ∃ rg, rg = sg.regs.regs := ⟨_, rfl⟩
      rw [← erg]
      have gk : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 29 → j ≠ 23#5 → rg j = r j := by
        intro j j1 j2 j3
        have n30 : j ≠ 30#5 := by intro h; subst h; simp at j2
        have n0 : j ≠ 0#5 := by intro h; subst h; simp at j1
        have n8 : j ≠ 8#5 := by intro h; subst h; simp at j1
        have n9 : j ≠ 9#5 := by intro h; subst h; simp at j1
        have n10 : j ≠ 10#5 := by intro h; subst h; simp at j1
        rw [erg, hret.kept j (by omega) (by omega)]
        simp only [upd_ne _ _ n30, upd_ne _ _ n0, upd_ne _ _ n8, upd_ne _ _ j3]
        exact hrr j n8 n9 n10
      have g23 : rg 23#5 = p := by
        rw [erg, hret.kept _ (by decide) (by decide)]
        simp (disch := decide) only [upd_ne, upd_same]
      have g19 : rg 19#5 = ((s0.regs.regs 4#5).truncate 32).zeroExtend 64 := by
        rw [gk _ (by decide) (by decide) (by decide)]; exact hreg.r19
      have g20 : rg 20#5 = s0.regs.regs 3#5 := by
        rw [gk _ (by decide) (by decide) (by decide)]; exact hreg.r20
      have g21 : rg 21#5 = ((s0.regs.regs 0#5).truncate 32).zeroExtend 64 := by
        rw [gk _ (by decide) (by decide) (by decide)]; exact hreg.r21
      have g22 : rg 22#5 = ((s0.regs.regs 2#5).truncate 32).zeroExtend 64 := by
        rw [gk _ (by decide) (by decide) (by decide)]; exact hreg.r22
      have gv : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
          (sg.vregs.regs j).truncate 64 = (s0.vregs.regs j).truncate 64 := by
        intro j j1 j2; rw [hret.vkept j j1 j2]; exact hv j j1 j2
      have gkk : ∀ j : BitVec 5, 24 ≤ j.toNat → j.toNat < 29 → rg j = s0.regs.regs j := by
        intro j j1 j2
        have n23 : j ≠ 23#5 := by intro h; subst h; simp at j1
        rw [gk j (by omega) j2 n23]; exact hk j j1 j2
      have hf' : sg.mem ⊨ (e ↦ₛ bs2) ∗ (env.A.pool ∗ memRegion (A - 4096#64) 4096 ∗
          UserSpace.within (env.A.live e bs.length) ∗ memRegion (A - 4192#64) 96 ∗
          tlState env e ∗ Libc.errnoAny env.ea ∗ Saved A s0.regs.regs c ∗ Lent env.pl ∗ R) :=
        Satisfies.of_eq (show sg.mem ⊨ (env.A.pool ∗ memRegion (A - 4096#64) 4096) ∗ _ from hf)
          (by ac_rfl)
      obtain ⟨H, eH⟩ : ∃ H : SepProp, H = (env.A.pool ∗ memRegion (A - 4096#64) 4096 ∗
          UserSpace.within (env.A.live e bs.length) ∗ memRegion (A - 4192#64) 96 ∗
          tlState env e ∗ Libc.errnoAny env.ea ∗ Saved A s0.regs.regs c ∗ Lent env.pl ∗ R) :=
        ⟨_, rfl⟩
      rw [← eH] at hf'
      have e64 : ∀ w : BitVec 64, (unpack64 w).length = 8 := fun w => by simp
      have la := len1 bs2 (24 * t + 8) (unpack64 0#64) 400 l2 (by rw [e64]; omega)
      have lb := len1 _ (24 * t + 16) (unpack64 0#64) 400 la (by rw [e64]; omega)
      have lc := len1 _ (24 * t) (unpack64 (s0.regs.regs 3#5)) 400 lb (by rw [e64]; omega)
      obtain ⟨line, eline⟩ : ∃ line : BitVec 16, line =
          ((((s0.regs.regs 4#5).truncate 32).zeroExtend 64).truncate 16) := ⟨_, rfl⟩
      have ld := len1 _ (24 * t + 20) (unpack16 line) 400 lc (by simp [unpack16]; omega)
      have wa := sat_write64' hf' (24 * t + 8) (by omega) 0#64
      have wb := sat_write64' wa.2 (24 * t + 16) (by omega) 0#64
      have wb0 := sat_write64' hf' (24 * t + 16) (by omega) 0#64
      have wc := sat_write64' wb.2 (24 * t) (by omega) (s0.regs.regs 3#5)
      have wd := sat_write16' wc.2 (24 * t + 20) (by omega) line
      have we := sat_write32' wd.2 (24 * t + 16) (by omega) (packOf s0)
      -- and w8, w22, #0xfff
      refine Reach.mk g1 (c_5436 hP g6) ?_
      rw [ex_and32_imm _ _ _ _ _ _ _ _ _ _ (by decide) (by decide), pc4, g22]
      -- stp xzr, xzr, [x23, #8]
      refine Reach.mkC g1 g6 (c_5440 hP g6) fun hC1 => ?_
      rw [ex_stp64_xzr _ (by decide) _
        (by rw [upd_ne _ _ (by decide), g23, a8]; exact wa.1)
        (by rw [upd_ne _ _ (by decide), g23, a16]; exact wb0.1)] at hC1 ⊢
      rw [mkS_mem] at hC1
      rw [upd_ne _ _ (by decide), g23, a16, a8] at hC1 ⊢
      rw [pc4]
      refine Reach.mk g1 (c_5444 hP hC1) ?_
      rw [ex_orr32_lsl _ _ _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide) _ (by decide), pc4]
      simp (disch := decide) only [upd_ne, upd_same, upd_upd, g21]
      refine Reach.mkC g1 hC1 (c_5448 hP hC1) fun hC2 => ?_
      rw [ex_str64_gpr _ _ (by decide) (by decide) _
        (by rw [upd_ne _ _ (by decide), g23, a0]; exact wc.1)] at hC2 ⊢
      rw [mkS_mem] at hC2
      simp (disch := decide) only [upd_ne, upd_same] at hC2 ⊢
      rw [g23, g20, a0] at hC2 ⊢
      rw [pc4]
      refine Reach.mkC g1 hC2 (c_5452 hP hC2) fun hC3 => ?_
      rw [ex_strh_gpr _ _ _ _ _ _ _ _ _ _ (by decide) (by decide) _
        (by rw [upd_ne _ _ (by decide), g23, a20]; exact wd.1)] at hC3 ⊢
      rw [mkS_mem] at hC3
      simp (disch := decide) only [upd_ne, upd_same] at hC3 ⊢
      rw [g23, g19, a20, ← eline] at hC3 ⊢
      rw [pc4]
      refine Reach.mkC g1 hC3 (c_5456 hP hC3) fun hC4 => ?_
      rw [ex_str32_gpr _ _ (by decide) (by decide) _
        (by rw [upd_ne _ _ (by decide), g23, a16']; exact we.1)] at hC4 ⊢
      rw [mkS_mem] at hC4
      simp (disch := decide) only [upd_ne, upd_same] at hC4 ⊢
      rw [g23, a16'] at hC4 ⊢
      simp only [tr32] at hC4 ⊢
      rw [show (BitVec.truncate 32 (17587891081215#64)) = 4095#32 from rfl, code_eq] at hC4 ⊢
      rw [pc4]
      refine put_epilogue hE s0 R s A c hal esp sg _ _ _ _ g1 hC4 ?_ gv ?_
      · intro j j1 j2
        have n8 : j ≠ 8#5 := by intro h; subst h; simp at j1
        rw [upd_ne _ _ n8]; exact gkk j j1 j2
      have fin := we.2
      have efin : splice (splice (splice (splice (splice bs2 (24 * t + 8) (unpack64 0#64))
          (24 * t + 16) (unpack64 0#64)) (24 * t) (unpack64 (s0.regs.regs 3#5)))
          (24 * t + 20) (unpack16 line)) (24 * t + 16) (unpack32 (packOf s0))
          = putEntry bs2 t (s0.regs.regs 3#5) line (packOf s0) := rfl
      rw [efin] at fin
      have ok := ring_push hbs (s0.regs.regs 3#5) line (packOf s0) t
        (if t = B then (T + 2) % 16 else B) (by rw [← eT]; exact et) (by rw [← eT, ← eB]) l2 n384
        n388 same2
      have lfin : (putEntry bs2 t (s0.regs.regs 3#5) line (packOf s0)).length = bs.length := by
        rw [ok.1, hlen]
      obtain ⟨bs', ebs'⟩ : ∃ l, l = putEntry bs2 t (s0.regs.regs 3#5) line (packOf s0) := ⟨_, rfl⟩
      rw [← ebs'] at fin ok lfin
      have fin2 := W.within_pre (W.Bnd_bytes bs' e (by rw [lfin]; exact hrng)) fin
      rw [eH] at fin2
      have fin3 := Satisfies.of_eq
        (Q := (UserSpace.within (env.A.live e bs'.length) ∗ UserSpace.within (e ↦ₛ bs')) ∗
          (env.A.pool ∗ memRegion (A - 4096#64) 4096 ∗ memRegion (A - 4192#64) 96 ∗
          tlState env e ∗ Libc.errnoAny env.ea ∗ Saved A s0.regs.regs c ∗ Lent env.pl ∗ R))
        fin2 (by rw [lfin]; ac_rfl)
      have fin4 := sat_sep_mono fin3 (W.within_merge _ _)
      have fin5 : ∀ mm : Memory, (mm ⊨ UserSpace.within (env.A.live e bs'.length ∗ (e ↦ₛ bs')) ∗
          (env.A.pool ∗ memRegion (A - 4096#64) 4096 ∗ memRegion (A - 4192#64) 96 ∗
          tlState env e ∗ Libc.errnoAny env.ea ∗ Saved A s0.regs.regs c ∗ Lent env.pl ∗ R)) →
          mm ⊨ errState env.A e (errPush q (packOf s0)) ∗
          (env.A.pool ∗ memRegion (A - 4096#64) 4096 ∗ memRegion (A - 4192#64) 96 ∗
          tlState env e ∗ Libc.errnoAny env.ea ∗ Saved A s0.regs.regs c ∗ Lent env.pl ∗ R) := by
        intro mm h
        unfold errState
        rw [sepExists_sepConj, sat_sepExists]
        refine ⟨bs', ?_⟩
        unfold Libc.blockWith
        simp only [sepConj_assoc]
        rw [sat_pure_sep]
        refine ⟨ok, ?_⟩
        rw [sat_pure_sep]
        exact ⟨hea, h⟩
      have fin6 := Satisfies.of_eq (Q := memRegion (A - 4192#64) 96 ∗
          memRegion (A - 4096#64) 4096 ∗ (errState env.A e (errPush q (packOf s0)) ∗ env.A.pool ∗
          tlState env e ∗ Libc.errnoAny env.ea ∗ Saved A s0.regs.regs c ∗ Lent env.pl ∗ R))
        (fin5 _ fin4) (by ac_rfl)
      have fin7 := sat_merge (n := 96) (k := 4096) (by bv_omega) (by omega) (by omega) fin6
      refine putPost_intro (s' := some (errPush q (packOf s0))) hpush ?_
      have fin8 : ∀ mm : Memory, (mm ⊨ memRegion (A - 4192#64) (96 + 4096) ∗
          (errState env.A e (errPush q (packOf s0)) ∗ env.A.pool ∗ tlState env e ∗
          Libc.errnoAny env.ea ∗ Saved A s0.regs.regs c ∗ Lent env.pl ∗ R)) →
          mm ⊨ (∃∗ e' : BitVec 64, tlState env e' ∗ errState env.A e' (errPush q (packOf s0))) ∗
          (env.A.pool ∗ Libc.errnoAny env.ea ∗ memRegion (A - 4192#64) 4192 ∗
          Saved A s0.regs.regs c ∗ Lent env.pl ∗ R) := by
        intro mm h
        rw [sepExists_sepConj, sat_sepExists]
        exact ⟨e, Satisfies.of_eq h (by ac_rfl)⟩
      refine Satisfies.of_eq (fin8 _ fin7) ?_
      unfold libState repC
      simp only [sepConj_assoc]
    refine Reach.mk hrun (c_5404 hP hCL1) ?_
    rw [ex_bcond]
    by_cases hfull : t = B
    · have hc : ConditionHolds .NE ps2 = false := by
        simp [ConditionHolds, hz, hfull]
      rw [hc, if_neg (by simp), pc4]
      refine Reach.mk hrun (c_5408 hP hCL1) ?_
      rw [ex_add32_imm _ _ _ _ _ _ _ _ _ _ (by decide) (by decide), pc4]
      simp (disch := decide) only [upd_ne, upd_same, tr32]
      refine Reach.mk hrun (c_5412 hP hCL1) ?_
      rw [ex_and32_imm _ _ _ _ _ _ _ _ _ _ (by decide) (by decide), pc4]
      simp only [upd_same, tr32]
      rw [show (BitVec.ofNat 32 T + ((0x002#12 : BitVec 12).zeroExtend 64).truncate 32) &&&
        (0x0000000f0000000f#64 : BitVec 64).truncate 32 = BitVec.ofNat 32 ((T + 2) % 16) from
        and15_2 T hT]
      have w2 := sat_write32' w1' 388 (by omega) (BitVec.ofNat 32 ((T + 2) % 16))
      refine Reach.mkC hrun hCL1 (c_5416 hP hCL1) fun hCL2 => ?_
      rw [ex_str32_gpr _ _ (by decide) (by decide) _
        (by simp (disch := decide) only [upd_ne, h23]; exact w2.1)] at hCL2 ⊢
      rw [mkS_mem] at hCL2
      simp (disch := decide) only [upd_ne, upd_same, tr32, h23] at hCL2 ⊢
      obtain ⟨m2, em2⟩ : ∃ m2, m2 = m1.write32 (e + 0x184#64) (BitVec.ofNat 32 ((T + 2) % 16)) :=
        ⟨_, rfl⟩
      rw [← em2] at hCL2 ⊢
      rw [pc4]
      have l12 := len1 bs1 388 (unpack32 (BitVec.ofNat 32 ((T + 2) % 16))) 400 l1 (by simp)
      refine rest m2 (splice bs1 388 (unpack32 (BitVec.ofNat 32 ((T + 2) % 16)))) _ ps2 ?_ ?_ hCL2
        (by rw [em2]; exact w2.2) l12
        (dn1.splice_idx 388 _ (by omega) (by simp))
        (by rw [u32At_ne _ _ _ _ (by simp; omega) (by omega) (by simp)]; exact n1_384)
        (by rw [if_pos hfull, u32At_eq _ _ _ (by omega), BitVec.toNat_ofNat]; omega)
        (fun o k h => by
          rw [splice_slice_ne _ _ _ _ _ (by simp; omega) (by omega) (by simp; omega)]
          exact same1 o k h)
      · simp (disch := decide) only [upd_ne, upd_same]
      · intro j j8 j9 j10
        simp (disch := assumption) only [upd_ne]
    · have hc : ConditionHolds .NE ps2 = true := by
        simp [ConditionHolds, hz, hfull]
      rw [hc, if_pos rfl, show env.pl.base + BitVec.ofNat 64 5404 + 0x10#64 =
        env.pl.base + BitVec.ofNat 64 5420 from pc_add _ _ 16]
      refine rest m1 bs1 _ ps2 ?_ ?_ hCL1 w1' l1 dn1 n1_384 (by rw [if_neg hfull]; exact n1_388) same1
      · simp (disch := decide) only [upd_ne, upd_same]
      · intro j j8 j9 j10
        simp (disch := assumption) only [upd_ne]
  refine Reach.mk hrun (c_5360 hP hCL) ?_
  rw [ex_cmp32_imm _ (by decide), pc4, hreg.r21, tr32]
  obtain ⟨ps1, eps1⟩ : ∃ ps1, ps1 = (AddWithCarry32 ((s0.regs.regs 0#5).truncate 32)
      (~~~(((0x002#12 : BitVec 12).zeroExtend 64).truncate 32)) true).2 := ⟨_, rfl⟩
  rw [← eps1]
  have hz1 : ps1.z = decide ((s0.regs.regs 0#5).truncate 32 = 2#32) := by
    rw [eps1, cmp32_z]; rfl
  refine Reach.mk hrun (c_5364 hP hCL) ?_
  rw [ex_bcond]
  by_cases h2 : (s0.regs.regs 0#5).truncate 32 = 2#32
  · have hc : ConditionHolds .NE ps1 = false := by
      simp [ConditionHolds, hz1, h2]
    rw [hc, if_neg (by simp), pc4]
    have h22 : (r 22#5).truncate 32 ≠ 0#32 := by
      rw [hreg.r22, tr32]
      rcases hcomb with h | h
      · exact absurd (by simpa [State.readReg32, Reg.x0, readGpr_eq] using h2) h
      · intro e0
        exact h (by simpa [State.readReg32, Reg.x2, readGpr_eq] using e0)
    refine Reach.mk hrun (c_5368 hP hCL) ?_
    rw [ex_cbnz32 _ (by decide), if_neg h22, show env.pl.base + BitVec.ofNat 64 (5360 + 4 + 4) +
      0xc#64 = env.pl.base + BitVec.ofNat 64 5380 from pc_add _ _ 12]
    exact go ps1
  · have hc : ConditionHolds .NE ps1 = true := by
      simp [ConditionHolds, hz1, h2]
    rw [hc, if_pos rfl, show env.pl.base + BitVec.ofNat 64 (5360 + 4) + 0x10#64 =
      env.pl.base + BitVec.ofNat 64 5380 from pc_add _ _ 16]
    exact go ps1

end ChachaPoly2Err
end

section
/-! The paths of `CRYPTO_set_thread_local` after the key is known. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace ChachaPoly2Err

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Fw VerifiedLibraries.Musl ProofLib

variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

theorem sat_drop_right {m : Memory} {P Q : SepProp} (h : m ⊨ P ∗ Q) : m ⊨ P := by
  obtain ⟨hh, hp, hm⟩ := h
  obtain ⟨h1, h2, hd, rfl, a, _⟩ := SepProp.holds_sepConj_iff.mp hp
  exact ⟨h1, a, Heap.Matches.of_union_left hm⟩

/-- `upd` at a register below `x19` keeps `x19`–`x28`. -/
theorem upd_hi (r : BitVec 5 → BitVec 64) (j : BitVec 5) (x : BitVec 64)
    (hj : j.toNat < 19 ∨ j.toNat = 30) :
    ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 29 → upd r j x k = r k := by
  intro k k1 k2
  apply upd_ne
  intro e; subst e; omega

end ChachaPoly2Err
end

section
/-! The first call for a thread (`calloc`, `pthread_setspecific`) and the contract of
`CRYPTO_set_thread_local`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace ChachaPoly2Err

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Fw VerifiedLibraries.Musl ProofLib

variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

end ChachaPoly2Err
end

section
/-! `ERR_put_error`: the entry, and the first call for a thread (`calloc`, set). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace ChachaPoly2Err

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Fw VerifiedLibraries.Musl ProofLib

variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

theorem fr_put : fr "ERR_put_error" = 4256 := by decide

theorem addr_getTl (pl : Placement) : lib.fnAddr pl getTlSym = pl.base + BitVec.ofNat 64 11336 :=
  fnAddr_of (by decide +kernel)

theorem addr_setTl (pl : Placement) : lib.fnAddr pl setTlSym = pl.base + BitVec.ofNat 64 11484 :=
  fnAddr_of (by decide +kernel)

theorem errBytes_zero : ErrBytesOk (List.replicate (1 * 400) 0#8) [] := by
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The path at 5480: the thread has no error state yet. -/
theorem put_alloc (hE : EnvOk cpu env ex)
    (hSet : internalOkAll setTlSym (setTlSpec (fr "CRYPTO_set_thread_local")))
    (s0 : State) (R : SepProp) (A c : BitVec 64) (hal : A &&& 0b1111#64 = 0#64)
    (esp : s0.sp = A + 64#64)
    (hcomb : s0.readReg32 .x0 ≠ 2#32 ∨ s0.readReg32 .x2 ≠ 0#32)
    (st : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (hrun : st.status = .Running) (hCL : (P env.pl ex).CodeLoaded m)
    (hreg : PRegs s0 r)
    (hk : ∀ k : BitVec 5, 24 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hm : m ⊨ tlState env 0#64 ∗ env.A.pool ∗ Libc.errnoAny env.ea ∗
      memRegion (A - 4192#64) 4192 ∗ Saved A s0.regs.regs c ∗ Lent env.pl ∗ R) :
    Reach cpu (P env.pl ex) (mkS st (env.pl.base + BitVec.ofNat 64 5480) r A ps m v)
      (Outcome env.pl (putErrorSpec 4256 repC cpu env) none R s0) := by
  have hP := placeable hE
  -- the state without an error state
  have hlib : ∀ (mm : Memory) (F : SepProp), (mm ⊨ tlState env 0#64 ∗ env.A.pool ∗
      Libc.errnoAny env.ea ∗ F) → mm ⊨ libState repC env none ∗ F := by
    intro mm F h
    unfold libState repC
    simp only [sepExists_sepConj]
    rw [sat_sepExists]
    refine ⟨0#64, ?_⟩
    have h' : mm ⊨ ⌜(0#64 : BitVec 64) = 0#64⌝ ∗ (tlState env 0#64 ∗ env.A.pool ∗
        Libc.errnoAny env.ea ∗ F) := sat_pure_sep.mpr ⟨rfl, h⟩
    exact Satisfies.of_eq h' (by ac_rfl)
  unfold Libc.errnoAny at hm
  have hm0 : m ⊨ (∃∗ e : BitVec 32, Glibc.errnoAt env.ea e) ∗ (tlState env 0#64 ∗ env.A.pool ∗
      memRegion (A - 4192#64) 4192 ∗ Saved A s0.regs.regs c ∗ Lent env.pl ∗ R) :=
    Satisfies.of_eq hm (by ac_rfl)
  rw [sepExists_sepConj, sat_sepExists] at hm0
  obtain ⟨e0, hm1⟩ := hm0
  refine Reach.mk hrun (c_5480 hP hCL) ?_
  rw [ex_movz32 _ (by decide), pc4]
  refine Reach.mk hrun (c_5484 hP hCL) ?_
  rw [ex_movz32 _ (by decide), pc4]
  obtain ⟨spec, hs, hpre', hpan, hexit, hoom, hpost'⟩ :=
    maybeReliable (env := env) (Libc.callocSpec env.A env.ea) (Libc.callocNoFailSpec env.A env.ea)
      (calloc_hook (hooksOk hE)) (fun h => callocNoFail_hook (reliableHooks hE h)) rfl rfl rfl rfl
      (fun g _ sf => g.1 * g.2.1 ≠ 0 → g.1 * g.2.1 < 2 ^ 64 → sf.readReg64 .x0 ≠ 0#64)
      (fun _ _ _ => rfl)
  have hsplit : ∀ (mm : Memory) (F : SepProp), (mm ⊨ memRegion (A - 4192#64) 4192 ∗ F) →
      mm ⊨ memRegion (A - 4096#64) 4096 ∗ memRegion (A - 4192#64) 96 ∗ F := by
    intro mm F h
    have h' := sat_split (n := 96) (k := 4096) (by omega) h
    rw [show A - 4192#64 + BitVec.ofNat 64 96 = A - 4096#64 by bv_omega] at h'
    exact Satisfies.of_eq h' (by ac_rfl)
  have hmerge : ∀ (mm : Memory) (F : SepProp), (mm ⊨ memRegion (A - 4096#64) 4096 ∗
      memRegion (A - 4192#64) 96 ∗ F) → mm ⊨ memRegion (A - 4192#64) 4192 ∗ F := by
    intro mm F h
    have h' : mm ⊨ memRegion (A - 4192#64) 96 ∗ memRegion (A - 4096#64) 4096 ∗ F :=
      Satisfies.of_eq h (by ac_rfl)
    exact sat_merge (n := 96) (k := 4096) (by bv_omega) (by omega) (by omega) h'
  have hF1 : m ⊨ (env.A.pool ∗ Glibc.errnoAt env.ea e0) ∗ memRegion (A - 4096#64) 4096 ∗
      (R ∗ memRegion (A - 4192#64) 96 ∗ tlState env 0#64 ∗ Saved A s0.regs.regs c ∗
        Lent env.pl) := by
    have h1 : m ⊨ memRegion (A - 4192#64) 4192 ∗ (env.A.pool ∗ Glibc.errnoAt env.ea e0 ∗ R ∗
        tlState env 0#64 ∗ Saved A s0.regs.regs c ∗ Lent env.pl) :=
      Satisfies.of_eq hm1 (by ac_rfl)
    exact Satisfies.of_eq (hsplit _ _ h1) (by ac_rfl)
  refine Reach.mk hrun (c_5488 hP hCL) ?_
  rw [ex_bl, pc4, show ∀ a b : BitVec 64, a + (b - a) = b from fun a b => by bv_omega]
  refine hook_entry_gen (linkOk hE) extern_calloc spec (1, 400, e0) hs rfl
    (R ∗ memRegion (A - 4192#64) 96 ∗ tlState env 0#64 ∗ Saved A s0.regs.regs c ∗ Lent env.pl)
    hrun hal hCL ?_ (fun sg hret hq => ?_) (fun sf ho hn => ?_)
  · rw [hpre']
    show m ⊨ (⌜_⌝ ∗ (env.A.pool ∗ Glibc.errnoAt env.ea e0) ∗ stackAt A externStack) ∗ _
    rw [show stackAt A externStack = memRegion (A - 4096#64) 4096 from rfl, sepConj_assoc,
      sat_pure_sep]
    exact ⟨by constructor <;> simp [Reg.x0, Reg.x1, mkS_readGpr, upd_apply],
      Satisfies.of_eq hF1 (by ac_rfl)⟩
  case refine_3 =>
    rcases ho with ⟨hr, _⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨hs', h⟩
    · exact absurd hr.2.2 hn
    · rw [hpan] at h
      exact absurd (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ _ from h)).1 id
    · rw [hexit] at h
      exact absurd (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ _ from h)).1 id
    · rw [hoom] at h
      have h' := (sat_pure_sep.mp (show sf.mem ⊨ ⌜True⌝ ∗ _ from h)).2
      refine Or.inr (Or.inr (Or.inr ⟨hs', ?_⟩))
      show sf.mem ⊨ ⌜(none : ErrQ) = none⌝ ∗ R
      rw [sat_pure_sep]
      exact ⟨rfl, sat_drop_right h'⟩
  obtain ⟨hok, hq⟩ := hpost' _ _ _ _ _ hq
  have g1 := hret.running
  have g6 := hret.code
  have g2 : sg.pc = env.pl.base + BitVec.ofNat 64 5492 := by
    rw [hret.pc]; simp
  have g3 := hret.sp
  have g4 : KeptRegs sg (upd (upd r 0#5 ((((1#16 : BitVec 16).zeroExtend 64).truncate 32).zeroExtend 64))
      1#5 ((((0x190#16 : BitVec 16).zeroExtend 64).truncate 32).zeroExtend 64)) := by
    intro j j1 j2
    rw [hret.kept j j1 j2, upd_ne]
    intro h; subst h; simp at j2
  have g5 := hret.vkept
  rw [← mkS_self sg, g2, g3]
  have hkg : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 29 → sg.regs.regs j = r j := by
    intro j j1 j2
    rw [g4 j (by omega) (by omega), upd_hi _ _ _ (Or.inl (by decide)) j (by omega) j2,
      upd_hi _ _ _ (Or.inl (by decide)) j (by omega) j2]
  have hvg : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
      (sg.vregs.regs j).truncate 64 = (s0.vregs.regs j).truncate 64 := by
    intro j j1 j2; rw [g5 j j1 j2]; exact hv j j1 j2
  obtain ⟨p, ep⟩ : ∃ p, p = sg.readReg64 .x0 := ⟨_, rfl⟩
  have e0r : sg.regs.regs 0#5 = p := by rw [ep]; simp [Reg.x0, readGpr_eq]
  have hq' : sg.mem ⊨ ((env.A.pool ∗
      (if sg.readReg64 .x0 = 0#64 then
          ∃∗ e' : BitVec 32, ⌜(1 * 400 ≠ 0 → e' ≠ 0#32) ∧ (2 ^ 64 ≤ 1 * 400 → e' = Libc.ENOMEM)⌝ ∗
            Glibc.errnoAt env.ea e'
        else ⌜1 * 400 < 2 ^ 64⌝ ∗ Libc.blockWith env.A (sg.readReg64 .x0)
          (List.replicate (1 * 400) 0#8) ∗ Libc.errnoAny env.ea)) ∗
      memRegion (A - 4096#64) 4096) ∗ (R ∗ memRegion (A - 4192#64) 96 ∗ tlState env 0#64 ∗
      Saved A s0.regs.regs c ∗ Lent env.pl) := hq
  rw [← ep] at hq'
  have hpk : ∀ j : BitVec 5, 24 ≤ j.toNat → j.toNat < 29 → sg.regs.regs j = s0.regs.regs j := by
    intro j j1 j2; rw [hkg j (by omega) j2]; exact hk j j1 j2
  refine Reach.mk g1 (c_5492 hP g6) ?_
  rw [ex_cbz _ (by decide), e0r]
  by_cases hz : p = 0#64
  · rw [if_pos hz, show env.pl.base + BitVec.ofNat 64 5492 + 0xffffffffffffffe0#64 =
      env.pl.base + BitVec.ofNat 64 5460 by bv_omega]
    have hrel : env.reliable = false := by
      cases h : env.reliable with
      | false => rfl
      | true =>
        have hne := hok h (by show 1 * 400 ≠ 0; decide) (by show 1 * 400 < 2 ^ 64; decide)
        exact absurd (show p = 0#64 from hz) (ep ▸ hne)
    rw [if_pos hz] at hq'
    have h1 : sg.mem ⊨ (∃∗ e' : BitVec 32, ⌜(1 * 400 ≠ 0 → e' ≠ 0#32) ∧
        (2 ^ 64 ≤ 1 * 400 → e' = Libc.ENOMEM)⌝ ∗ Glibc.errnoAt env.ea e') ∗
        (env.A.pool ∗ memRegion (A - 4096#64) 4096 ∗ R ∗ memRegion (A - 4192#64) 96 ∗
        tlState env 0#64 ∗ Saved A s0.regs.regs c ∗ Lent env.pl) := Satisfies.of_eq hq' (by ac_rfl)
    rw [sepExists_sepConj, sat_sepExists] at h1
    obtain ⟨e', h1⟩ := h1
    rw [sepConj_assoc, sat_pure_sep] at h1
    obtain ⟨_, h1⟩ := h1
    have h2 : sg.mem ⊨ Libc.errnoAny env.ea ∗ (env.A.pool ∗ memRegion (A - 4096#64) 4096 ∗ R ∗
        memRegion (A - 4192#64) 96 ∗ tlState env 0#64 ∗ Saved A s0.regs.regs c ∗ Lent env.pl) := by
      unfold Libc.errnoAny
      rw [sepExists_sepConj, sat_sepExists]
      exact ⟨e', h1⟩
    have h3 := hmerge _ (env.A.pool ∗ Libc.errnoAny env.ea ∗ R ∗ tlState env 0#64 ∗
      Saved A s0.regs.regs c ∗ Lent env.pl) (Satisfies.of_eq h2 (by ac_rfl))
    refine put_epilogue hE s0 R none A c hal esp sg _ _ sg.mem _ g1 g6 hpk hvg ?_
    refine putPost_intro (s' := none) (Or.inr ⟨hrel, rfl⟩) (hlib _ _ ?_)
    exact Satisfies.of_eq h3 (by ac_rfl)
  rw [if_neg hz, pc4]
  rw [if_neg hz] at hq'
  have h1 : sg.mem ⊨ ⌜1 * 400 < 2 ^ 64⌝ ∗ (Libc.blockWith env.A p (List.replicate (1 * 400) 0#8) ∗
      Libc.errnoAny env.ea ∗ env.A.pool ∗ memRegion (A - 4096#64) 4096 ∗ R ∗
      memRegion (A - 4192#64) 96 ∗ tlState env 0#64 ∗ Saved A s0.regs.regs c ∗ Lent env.pl) :=
    Satisfies.of_eq hq' (by ac_rfl)
  rw [sat_pure_sep] at h1
  obtain ⟨_, h1⟩ := h1
  have h2 := hmerge _ (Libc.blockWith env.A p (List.replicate (1 * 400) 0#8) ∗
    Libc.errnoAny env.ea ∗ env.A.pool ∗ R ∗ tlState env 0#64 ∗ Saved A s0.regs.regs c ∗
    Lent env.pl) (Satisfies.of_eq h1 (by ac_rfl))
  have herr : sg.mem ⊨ errState env.A p [] ∗ (Libc.errnoAny env.ea ∗ env.A.pool ∗
      memRegion (A - 4192#64) 4192 ∗ R ∗ tlState env 0#64 ∗ Saved A s0.regs.regs c ∗
      Lent env.pl) := by
    unfold errState
    rw [sepExists_sepConj, sat_sepExists]
    refine ⟨List.replicate (1 * 400) 0#8, ?_⟩
    rw [sepConj_assoc, sat_pure_sep]
    exact ⟨errBytes_zero, Satisfies.of_eq h2 (by ac_rfl)⟩
  -- mov x23, x0 ; adrp+add x2 ; mov w0, wzr ; mov x1, x23 ; bl set
  refine Reach.mk g1 (c_5496 hP g6) ?_
  rw [ex_mov _ _ (by decide) (by decide), e0r, pc4]
  refine a_5500 hP g1 g6 ?_
  refine Reach.mk g1 (c_5508 hP g6) ?_
  rw [ex_mov32_xzr _ (by decide), pc4]
  refine Reach.mk g1 (c_5512 hP g6) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk g1 (c_5516 hP g6) ?_
  rw [ex_bl, pc4, show ∀ a b : BitVec 64, a + (b - a) = b from fun a b => by bv_omega]
  have hOk := hSet.2 cpu env ex hE
  simp only [addr_setTl] at hOk
  refine call_entry_gen (cpu := cpu) _ p hOk
    (R ∗ Saved A s0.regs.regs c) g1 hal g6
    (fun sf h => steps_cl h (by simpa only [mkS_mem] using g6)) ?_ (fun sh hret2 hu => ?_)
    (fun sf ho hn => ?_)
  case refine_3 =>
    rcases ho with ⟨hr, _⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨hs', h⟩
    · exact absurd hr.2.2 hn
    · exact absurd (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ _ from h)).1 id
    · exact absurd (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ _ from h)).1 id
    · have h' := (sat_pure_sep.mp (show sf.mem ⊨ ⌜True⌝ ∗ _ from h)).2
      refine Or.inr (Or.inr (Or.inr ⟨hs', ?_⟩))
      show sf.mem ⊨ ⌜(none : ErrQ) = none⌝ ∗ R
      rw [sat_pure_sep]
      exact ⟨rfl, sat_drop_right h'⟩
  · have hq2 : sg.mem ⊨ ((⌜True⌝ : SepProp) ∗ (tlState env 0#64 ∗ errState env.A p [] ∗ env.A.pool ∗
        Libc.errnoAny env.ea ∗ memRegion (A - 4192#64) 4192 ∗ Lent env.pl ∗ R ∗
        Saved A s0.regs.regs c)) := by
      rw [sat_pure_sep]
      exact ⟨trivial, Satisfies.of_eq herr (by ac_rfl)⟩
    simp only [withData]
    show sg.mem ⊨ (((⌜_⌝ ∗ tlState env 0#64 ∗ errState env.A p [] ∗ env.A.pool ∗
      Libc.errnoAny env.ea ∗ memRegion (A - 4192#64) 4192) ∗ Lent env.pl) ∗ _)
    rw [sepConj_assoc, sepConj_assoc, sat_pure_sep]
    refine ⟨⟨?_, ?_, ?_⟩, Satisfies.of_eq (sat_pure_sep.mp hq2).2 (by ac_rfl)⟩
    · simp [State.readReg32, Reg.x0, mkS_readGpr, upd_apply]
    · simp [Reg.x1, mkS_readGpr, upd_apply]
    · simp [Reg.x2, mkS_readGpr, upd_apply, addr_errFree]
  have q1 := hret2.running
  have q6 := hret2.code
  have q2 : sh.pc = env.pl.base + BitVec.ofNat 64 5520 := by
    rw [hret2.pc]; simp
  have q3 := hret2.sp
  rw [← mkS_self sh, q2, q3]
  have q4 : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 29 → j ≠ 23#5 →
      sh.regs.regs j = sg.regs.regs j := by
    intro j j1 j2 j3
    have n0 : j ≠ 0#5 := by intro h; subst h; simp at j1
    have n1 : j ≠ 1#5 := by intro h; subst h; simp at j1
    have n2 : j ≠ 2#5 := by intro h; subst h; simp at j1
    have n30 : j ≠ 30#5 := by intro h; subst h; simp at j2
    rw [hret2.kept j (by omega) (by omega)]
    simp only [upd_ne _ _ n30, upd_ne _ _ n1, upd_ne _ _ n0, upd_ne _ _ n2, upd_ne _ _ j3]
  have q23 : sh.regs.regs 23#5 = p := by
    rw [hret2.kept _ (by decide) (by decide)]
    simp (disch := decide) only [upd_ne, upd_same]
  have hkr : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 29 → j ≠ 23#5 → sh.regs.regs j = r j :=
    fun j j1 j2 j3 => (q4 j j1 j2 j3).trans (hkg j j1 j2)
  have hRh : PRegs s0 sh.regs.regs :=
    ⟨by rw [hkr _ (by decide) (by decide) (by decide)]; exact hreg.r19,
      by rw [hkr _ (by decide) (by decide) (by decide)]; exact hreg.r20,
      by rw [hkr _ (by decide) (by decide) (by decide)]; exact hreg.r21,
      by rw [hkr _ (by decide) (by decide) (by decide)]; exact hreg.r22⟩
  have hkh : ∀ j : BitVec 5, 24 ≤ j.toNat → j.toNat < 29 → sh.regs.regs j = s0.regs.regs j := by
    intro j j1 j2
    have n23 : j ≠ 23#5 := by intro h; subst h; simp at j1
    rw [hkr j (by omega) j2 n23]; exact hk j j1 j2
  have hvh : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
      (sh.vregs.regs j).truncate 64 = (s0.vregs.regs j).truncate 64 := by
    intro j j1 j2; rw [hret2.vkept j j1 j2]; exact hvg j j1 j2
  have hu' : sh.mem ⊨ ((((if sh.readReg32 .x0 = 1#32 then tlState env p ∗ errState env.A p []
      else ⌜sh.readReg32 .x0 = 0#32 ∧ env.reliable = false⌝ ∗ tlState env 0#64) ∗
      env.A.pool ∗ Libc.errnoAny env.ea ∗ memRegion (A - 4192#64) 4192) ∗ Lent env.pl) ∗
      (R ∗ Saved A s0.regs.regs c)) := hu
  have ew : (sh.regs.regs 0#5).truncate 32 = sh.readReg32 .x0 := rfl
  have hlent : sh.mem ⊨ (if sh.readReg32 .x0 = 1#32 then tlState env p ∗ errState env.A p []
      else ⌜sh.readReg32 .x0 = 0#32 ∧ env.reliable = false⌝ ∗ tlState env 0#64) ∗
      env.A.pool ∗ Libc.errnoAny env.ea ∗ memRegion (A - 4192#64) 4192 ∗ Lent env.pl ∗ R ∗
      Saved A s0.regs.regs c := Satisfies.of_eq hu' (by ac_rfl)
  refine Reach.mk q1 (c_5520 hP q6) ?_
  rw [ex_cbnz32 _ (by decide), ew]
  by_cases hw : sh.readReg32 .x0 = 1#32
  · rw [if_neg (by rw [hw]; decide), show env.pl.base + BitVec.ofNat 64 5520 +
      0xffffffffffffff60#64 = env.pl.base + BitVec.ofNat 64 5360 by bv_omega]
    rw [if_pos hw] at hlent
    have h23 : sh.regs.regs 23#5 = p := q23
    refine put_push hE s0 R none A c p [] hal esp hcomb (Or.inl (by simp [errPush]))
      sh _ _ sh.mem _ q1 q6 hRh h23 hkh hvh ?_
    exact Satisfies.of_eq hlent (by ac_rfl)
  · rw [if_neg hw] at hlent
    have h1 : sh.mem ⊨ ⌜sh.readReg32 .x0 = 0#32 ∧ env.reliable = false⌝ ∗ (tlState env 0#64 ∗
        env.A.pool ∗ Libc.errnoAny env.ea ∗ memRegion (A - 4192#64) 4192 ∗ Lent env.pl ∗ R ∗
        Saved A s0.regs.regs c) := Satisfies.of_eq hlent (by ac_rfl)
    rw [sat_pure_sep] at h1
    obtain ⟨⟨hw0, hrel⟩, h1⟩ := h1
    rw [if_pos hw0, pc4]
    refine Reach.mk q1 (c_5524 hP q6) ?_
    rw [ex_b, show env.pl.base + BitVec.ofNat 64 5524 + _ = env.pl.base + BitVec.ofNat 64 5460 by
      bv_omega]
    refine put_epilogue hE s0 R none A c hal esp sh _ _ sh.mem _ q1 q6 hkh hvh ?_
    have h2 := hlib sh.mem (memRegion (A - 4192#64) 4192 ∗ Saved A s0.regs.regs c ∗ Lent env.pl ∗ R)
      (Satisfies.of_eq h1 (by ac_rfl))
    exact putPost_intro (s' := none) (Or.inr ⟨hrel, rfl⟩) h2

end ChachaPoly2Err
end

section
/-! `ERR_put_error` (text offset 5308). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace ChachaPoly2Err

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Fw VerifiedLibraries.Musl ProofLib

/-- The part of `repC` that depends on whether the thread has an error state. -/
def qState (env : LibEnv) (e : BitVec 64) : ErrQ → SepProp
  | none => ⌜e = 0#64⌝
  | some q => errState env.A e q

theorem errPut_dev
    (hTl : internalOkAll getTlSym (getTlSpec (fr "CRYPTO_get_thread_local")) ∧
      internalOkAll setTlSym (setTlSpec (fr "CRYPTO_set_thread_local"))) :
    internalOkAll "ERR_put_error" (putErrorSpec (fr "ERR_put_error") repC) := by
  refine internalOkAll_of 5308 (by decide +kernel) (by decide +kernel) (codeOkAll_of' ?_)
  intro cpu env ex s R s0 ⟨hE, hpc, hrun, hpre, hal, hCL⟩
  have hP := placeable hE
  refine Reach.congr (mkS_self s0) ?_
  rw [hpc, fr_put] at *
  obtain ⟨sp, esp⟩ : ∃ sp, sp = s0.sp := ⟨_, rfl⟩
  rw [← esp] at hal ⊢
  obtain ⟨r0, er0⟩ : ∃ r0, r0 = s0.regs.regs := ⟨_, rfl⟩
  rw [← er0]
  replace hpre : s0.mem ⊨ (⌜s0.readReg32 .x0 ≠ 2#32 ∨ s0.readReg32 .x2 ≠ 0#32⌝ ∗
        libState repC env s ∗ memRegion (sp - 4256#64) 4256) ∗ Lent env.pl ∗ R := by
    rw [esp]; exact hpre
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨hcomb, hpre⟩ := hpre
  have hrep : repC env s = ∃∗ e : BitVec 64, tlState env e ∗ qState env e s := by
    unfold repC
    cases s <;> rfl
  unfold libState at hpre
  rw [hrep] at hpre
  simp only [sepExists_sepConj] at hpre
  rw [sat_sepExists] at hpre
  obtain ⟨e, hpre⟩ := hpre
  obtain ⟨M, eM⟩ : ∃ M : SepProp, M = qState env e s := ⟨_, rfl⟩
  have h1 : s0.mem ⊨ memRegion (sp - 4256#64) (4192 + 64) ∗
      (tlState env e ∗ M ∗ env.A.pool ∗ Libc.errnoAny env.ea ∗ Lent env.pl ∗ R) := by
    refine Satisfies.of_eq hpre ?_
    rw [eM]; ac_rfl
  have h2 := sat_split (n := 4192) (k := 64) (by omega) h1
  obtain ⟨A, eA⟩ : ∃ A, A = sp + 0xffffffffffffffc0#64 := ⟨_, rfl⟩
  have eA1 : sp - 4256#64 + BitVec.ofNat 64 4192 = A := by rw [eA]; bv_omega
  have eA2 : sp - 4256#64 = A - 4192#64 := by rw [eA]; bv_omega
  rw [eA1, eA2] at h2
  have hAal : A &&& 15#64 = 0#64 := by rw [al16_iff] at hal ⊢; bv_omega
  have esA : s0.sp = A + 64#64 := by rw [eA, ← esp]; bv_omega
  obtain ⟨G, eG⟩ : ∃ G : SepProp, G = (memRegion (A - 4192#64) 4192 ∗ tlState env e ∗ M ∗
      env.A.pool ∗ Libc.errnoAny env.ea ∗ Lent env.pl ∗ R) := ⟨_, rfl⟩
  have h3 : s0.mem ⊨ memRegion A (16 + 48) ∗ G := by
    rw [eG]; exact Satisfies.of_eq h2 (by ac_rfl)
  have h4 := sat_split (n := 16) (k := 48) (by omega) h3
  rw [show BitVec.ofNat 64 16 = 16#64 from rfl] at h4
  obtain ⟨c0, c1, h5⟩ := sat_cells2 h4
  have h6 : s0.mem ⊨ memRegion (A + 16#64) (16 + 32) ∗ ((A ↦₆₄ c0) ∗ ((A + 8#64) ↦₆₄ c1) ∗ G) :=
    Satisfies.of_eq h5 (by ac_rfl)
  have h7 := sat_split (n := 16) (k := 32) (by omega) h6
  rw [show A + 16#64 + BitVec.ofNat 64 16 = A + 32#64 by bv_omega] at h7
  obtain ⟨c2, c3, h8⟩ := sat_cells2 h7
  have h9 : s0.mem ⊨ memRegion (A + 32#64) (16 + 16) ∗ (((A + 16#64) ↦₆₄ c2) ∗
      ((A + 16#64 + 8#64) ↦₆₄ c3) ∗ (A ↦₆₄ c0) ∗ ((A + 8#64) ↦₆₄ c1) ∗ G) :=
    Satisfies.of_eq h8 (by ac_rfl)
  have h10 := sat_split (n := 16) (k := 16) (by omega) h9
  rw [show A + 32#64 + BitVec.ofNat 64 16 = A + 48#64 by bv_omega] at h10
  obtain ⟨c4, c5, h11⟩ := sat_cells2 h10
  have h12 : s0.mem ⊨ memRegion (A + 48#64) 16 ∗ (((A + 32#64) ↦₆₄ c4) ∗
      ((A + 32#64 + 8#64) ↦₆₄ c5) ∗ ((A + 16#64) ↦₆₄ c2) ∗ ((A + 16#64 + 8#64) ↦₆₄ c3) ∗
      (A ↦₆₄ c0) ∗ ((A + 8#64) ↦₆₄ c1) ∗ G) := Satisfies.of_eq h11 (by ac_rfl)
  obtain ⟨c6, c7, h13⟩ := sat_cells2 h12
  have e24 : A + 16#64 + 8#64 = A + 24#64 := by bv_omega
  have e40 : A + 32#64 + 8#64 = A + 40#64 := by bv_omega
  have e56 : A + 48#64 + 8#64 = A + 56#64 := by bv_omega
  rw [e24, e40, e56] at h13
  have s29 : s0.mem ⊨ (A ↦₆₄ c0) ∗ (((A + 8#64) ↦₆₄ c1) ∗ ((A + 16#64) ↦₆₄ c2) ∗
      ((A + 24#64) ↦₆₄ c3) ∗ ((A + 32#64) ↦₆₄ c4) ∗ ((A + 40#64) ↦₆₄ c5) ∗
      ((A + 48#64) ↦₆₄ c6) ∗ ((A + 56#64) ↦₆₄ c7) ∗ G) := Satisfies.of_eq h13 (by ac_rfl)
  have s30 : s0.mem ⊨ ((A + 8#64) ↦₆₄ c1) ∗ ((A ↦₆₄ c0) ∗ ((A + 16#64) ↦₆₄ c2) ∗
      ((A + 24#64) ↦₆₄ c3) ∗ ((A + 32#64) ↦₆₄ c4) ∗ ((A + 40#64) ↦₆₄ c5) ∗
      ((A + 48#64) ↦₆₄ c6) ∗ ((A + 56#64) ↦₆₄ c7) ∗ G) := Satisfies.of_eq h13 (by ac_rfl)
  have w29 := sat64_write s29 (r0 29#5)
  have w30a : s0.mem.write64 A (r0 29#5) ⊨ ((A + 8#64) ↦₆₄ c1) ∗ ((A ↦₆₄ r0 29#5) ∗
      ((A + 16#64) ↦₆₄ c2) ∗ ((A + 24#64) ↦₆₄ c3) ∗ ((A + 32#64) ↦₆₄ c4) ∗
      ((A + 40#64) ↦₆₄ c5) ∗ ((A + 48#64) ↦₆₄ c6) ∗ ((A + 56#64) ↦₆₄ c7) ∗ G) :=
    Satisfies.of_eq w29 (by ac_rfl)
  have w30 := sat64_write w30a (r0 30#5)
  obtain ⟨m1, em1⟩ : ∃ m1, m1 = (s0.mem.write64 A (r0 29#5)).write64 (A + 8#64) (r0 30#5) :=
    ⟨_, rfl⟩
  rw [← em1] at w30
  have s22 : m1 ⊨ ((A + 32#64) ↦₆₄ c4) ∗ (((A + 8#64) ↦₆₄ r0 30#5) ∗ (A ↦₆₄ r0 29#5) ∗
      ((A + 16#64) ↦₆₄ c2) ∗ ((A + 24#64) ↦₆₄ c3) ∗ ((A + 40#64) ↦₆₄ c5) ∗
      ((A + 48#64) ↦₆₄ c6) ∗ ((A + 56#64) ↦₆₄ c7) ∗ G) := Satisfies.of_eq w30 (by ac_rfl)
  have s21 : m1 ⊨ ((A + 40#64) ↦₆₄ c5) ∗ (((A + 8#64) ↦₆₄ r0 30#5) ∗ (A ↦₆₄ r0 29#5) ∗
      ((A + 16#64) ↦₆₄ c2) ∗ ((A + 24#64) ↦₆₄ c3) ∗ ((A + 32#64) ↦₆₄ c4) ∗
      ((A + 48#64) ↦₆₄ c6) ∗ ((A + 56#64) ↦₆₄ c7) ∗ G) := Satisfies.of_eq w30 (by ac_rfl)
  have w22 := sat64_write s22 (r0 22#5)
  have w21a : m1.write64 (A + 32#64) (r0 22#5) ⊨ ((A + 40#64) ↦₆₄ c5) ∗
      (((A + 32#64) ↦₆₄ r0 22#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗ (A ↦₆₄ r0 29#5) ∗
      ((A + 16#64) ↦₆₄ c2) ∗ ((A + 24#64) ↦₆₄ c3) ∗ ((A + 48#64) ↦₆₄ c6) ∗
      ((A + 56#64) ↦₆₄ c7) ∗ G) := Satisfies.of_eq w22 (by ac_rfl)
  have w21 := sat64_write w21a (r0 21#5)
  obtain ⟨m2, em2⟩ : ∃ m2, m2 = (m1.write64 (A + 32#64) (r0 22#5)).write64 (A + 40#64) (r0 21#5) :=
    ⟨_, rfl⟩
  rw [← em2] at w21
  have s23 : m2 ⊨ ((A + 16#64) ↦₆₄ c2) ∗ (((A + 40#64) ↦₆₄ r0 21#5) ∗ ((A + 32#64) ↦₆₄ r0 22#5) ∗
      ((A + 8#64) ↦₆₄ r0 30#5) ∗ (A ↦₆₄ r0 29#5) ∗ ((A + 24#64) ↦₆₄ c3) ∗
      ((A + 48#64) ↦₆₄ c6) ∗ ((A + 56#64) ↦₆₄ c7) ∗ G) := Satisfies.of_eq w21 (by ac_rfl)
  have w23 := sat64_write s23 (r0 23#5)
  obtain ⟨m3, em3⟩ : ∃ m3, m3 = m2.write64 (A + 16#64) (r0 23#5) := ⟨_, rfl⟩
  rw [← em3] at w23
  have s20 : m3 ⊨ ((A + 48#64) ↦₆₄ c6) ∗ (((A + 16#64) ↦₆₄ r0 23#5) ∗ ((A + 40#64) ↦₆₄ r0 21#5) ∗
      ((A + 32#64) ↦₆₄ r0 22#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗ (A ↦₆₄ r0 29#5) ∗
      ((A + 24#64) ↦₆₄ c3) ∗ ((A + 56#64) ↦₆₄ c7) ∗ G) := Satisfies.of_eq w23 (by ac_rfl)
  have s19 : m3 ⊨ ((A + 56#64) ↦₆₄ c7) ∗ (((A + 16#64) ↦₆₄ r0 23#5) ∗ ((A + 40#64) ↦₆₄ r0 21#5) ∗
      ((A + 32#64) ↦₆₄ r0 22#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗ (A ↦₆₄ r0 29#5) ∗
      ((A + 24#64) ↦₆₄ c3) ∗ ((A + 48#64) ↦₆₄ c6) ∗ G) := Satisfies.of_eq w23 (by ac_rfl)
  have w20 := sat64_write s20 (r0 20#5)
  have w19a : m3.write64 (A + 48#64) (r0 20#5) ⊨ ((A + 56#64) ↦₆₄ c7) ∗
      (((A + 48#64) ↦₆₄ r0 20#5) ∗ ((A + 16#64) ↦₆₄ r0 23#5) ∗ ((A + 40#64) ↦₆₄ r0 21#5) ∗
      ((A + 32#64) ↦₆₄ r0 22#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗ (A ↦₆₄ r0 29#5) ∗
      ((A + 24#64) ↦₆₄ c3) ∗ G) := Satisfies.of_eq w20 (by ac_rfl)
  have w19 := sat64_write w19a (r0 19#5)
  obtain ⟨m4, em4⟩ : ∃ m4, m4 = (m3.write64 (A + 48#64) (r0 20#5)).write64 (A + 56#64) (r0 19#5) :=
    ⟨_, rfl⟩
  rw [← em4] at w19
  -- stp x29, x30, [sp, #-64]!
  refine Reach.mkC hrun hCL (c_5308 hP hCL) fun hCL1 => ?_
  rw [ex_stp64_pre_sp _ _ (by decide) (by decide) _ hal
    (by rw [← eA]; exact (sat64_read s29).2.2) (by rw [← eA]; exact (sat64_read s30).2.2)] at hCL1 ⊢
  rw [mkS_mem] at hCL1
  rw [← eA] at hCL1
  rw [← em1] at hCL1
  rw [← eA, ← em1, pc4]
  -- stp x22, x21, [sp, #32]
  refine Reach.mkC hrun hCL1 (c_5312 hP hCL1) fun hCL2 => ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hAal (sat64_read s22).2.2
    (by rw [show A + 32#64 + 8#64 = A + 40#64 by bv_omega]; exact (sat64_read s21).2.2),
    show A + 32#64 + 8#64 = A + 40#64 by bv_omega] at hCL2 ⊢
  rw [mkS_mem, ← em2] at hCL2
  rw [← em2, pc4]
  refine Reach.mk hrun (c_5316 hP hCL2) ?_
  rw [ex_mov32 _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (c_5320 hP hCL2) ?_
  rw [ex_mov32_xzr _ (by decide), pc4]
  refine Reach.mkC hrun hCL2 (c_5324 hP hCL2) fun hCL3 => ?_
  rw [ex_str64_sp _ (by decide) _ hAal (sat64_read s23).2.2] at hCL3 ⊢
  rw [mkS_mem] at hCL3
  simp (disch := decide) only [upd_ne] at hCL3 ⊢
  rw [← em3] at hCL3 ⊢
  rw [pc4]
  refine Reach.mk hrun (c_5328 hP hCL3) ?_
  rw [ex_add_gpr_sp _ (by decide), pc4]
  refine Reach.mk hrun (c_5332 hP hCL3) ?_
  rw [ex_mov32 _ _ (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne]
  refine Reach.mkC hrun hCL3 (c_5336 hP hCL3) fun hCL4 => ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hAal (sat64_read s20).2.2
    (by rw [show A + 48#64 + 8#64 = A + 56#64 by bv_omega]; exact (sat64_read s19).2.2),
    show A + 48#64 + 8#64 = A + 56#64 by bv_omega] at hCL4 ⊢
  rw [mkS_mem] at hCL4
  simp (disch := decide) only [upd_ne] at hCL4 ⊢
  rw [← em4] at hCL4 ⊢
  rw [pc4]
  refine Reach.mk hrun (c_5340 hP hCL4) ?_
  rw [ex_mov32 _ _ (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (c_5344 hP hCL4) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne]
  -- bl CRYPTO_get_thread_local
  refine Reach.mk hrun (c_5348 hP hCL4) ?_
  rw [ex_bl, pc4, show ∀ a b : BitVec 64, a + (b - a) = b from fun a b => by bv_omega]
  have hsp : ∀ (mm : Memory) (F : SepProp), (mm ⊨ memRegion (A - 4192#64) 4192 ∗ F) →
      mm ⊨ memRegion (A - 4128#64) 4128 ∗ memRegion (A - 4192#64) 64 ∗ F := by
    intro mm F h
    have h' := sat_split (n := 64) (k := 4128) (by omega) h
    rw [show A - 4192#64 + BitVec.ofNat 64 64 = A - 4128#64 by bv_omega] at h'
    exact Satisfies.of_eq h' (by ac_rfl)
  have hF : m4 ⊨ memRegion (A - 4192#64) 4192 ∗ (tlState env e ∗ M ∗ env.A.pool ∗
      Libc.errnoAny env.ea ∗ Saved A r0 c3 ∗ Lent env.pl ∗ R) := by
    refine Satisfies.of_eq w19 ?_
    rw [eG]; unfold Saved; ac_rfl
  have hF' := hsp _ _ hF
  have hgi := hTl.1.2
  refine call_codeOkAll e hgi hE (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)
    (addr_getTl env.pl).symm (M ∗ env.A.pool ∗ Libc.errnoAny env.ea ∗ Saved A r0 c3 ∗
      memRegion (A - 4192#64) 64 ∗ R) hrun hAal hCL4
    (fun sf h => steps_cl h (by simpa only [mkS_mem] using hCL4)) ?_ (fun sg hret hq => ?_)
  · rw [fr_get]
    show m4 ⊨ (((⌜_⌝ ∗ tlState env e ∗ memRegion (A - 4128#64) 4128) ∗ Lent env.pl) ∗ _)
    rw [sepConj_assoc, sepConj_assoc, sat_pure_sep]
    exact ⟨by simp [State.readReg32, Reg.x0, mkS_readGpr, upd_apply],
      Satisfies.of_eq hF' (by ac_rfl)⟩
  rw [fr_get] at hq
  have g1 := hret.running
  have g6 := hret.code
  have g2 : sg.pc = env.pl.base + BitVec.ofNat 64 5352 := by
    rw [hret.pc]; simp
  have g3 := hret.sp
  rw [← mkS_self sg, g2, g3]
  have hq' : sg.mem ⊨ (⌜sg.readReg64 .x0 = e⌝ ∗ tlState env e ∗ memRegion (A - 4128#64) 4128) ∗
      (Lent env.pl ∗ (M ∗ env.A.pool ∗ Libc.errnoAny env.ea ∗ Saved A r0 c3 ∗
      memRegion (A - 4192#64) 64 ∗ R)) := hq
  rw [sepConj_assoc, sat_pure_sep] at hq'
  obtain ⟨hx0, hq'⟩ := hq'
  have e0r : sg.regs.regs 0#5 = e := by rw [← hx0]; simp [Reg.x0, readGpr_eq]
  have hmerged : sg.mem ⊨ memRegion (A - 4192#64) 4192 ∗ (tlState env e ∗ M ∗ env.A.pool ∗
      Libc.errnoAny env.ea ∗ Saved A r0 c3 ∗ Lent env.pl ∗ R) := by
    have a : sg.mem ⊨ memRegion (A - 4192#64) 64 ∗ memRegion (A - 4128#64) 4128 ∗
        (tlState env e ∗ M ∗ env.A.pool ∗ Libc.errnoAny env.ea ∗ Saved A r0 c3 ∗ Lent env.pl ∗ R) :=
      Satisfies.of_eq hq' (by ac_rfl)
    exact sat_merge (n := 64) (k := 4128) (by bv_omega) (by omega) (by omega) a
  have hkeep : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 29 → j ≠ 23#5 →
      sg.regs.regs j = (upd (upd (upd (upd (upd (upd r0 21#5 ((r0 0#5).truncate 32 |>.zeroExtend 64))
        0#5 0#64) 29#5 (A + BitVec.zeroExtend 64 0#12)) 22#5 ((r0 2#5).truncate 32 |>.zeroExtend 64))
        19#5 ((r0 4#5).truncate 32 |>.zeroExtend 64)) 20#5 (r0 3#5)) j := by
    intro j j1 j2 j3
    have n30 : j ≠ 30#5 := by intro h; subst h; simp at j2
    rw [hret.kept j (by omega) (by omega)]
    simp only [upd_ne _ _ n30]
  refine Reach.mk g1 (c_5352 hP g6) ?_
  rw [ex_mov _ _ (by decide) (by decide), e0r, pc4]
  have hPR : PRegs s0 (upd sg.regs.regs 23#5 e) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      rw [upd_ne _ _ (by decide), hkeep _ (by decide) (by decide) (by decide), ← er0] <;>
      simp (disch := decide) only [upd_ne, upd_same]
  have hK : ∀ j : BitVec 5, 24 ≤ j.toNat → j.toNat < 29 → upd sg.regs.regs 23#5 e j = s0.regs.regs j := by
    intro j j1 j2
    have n23 : j ≠ 23#5 := by intro h; subst h; simp at j1
    have n0 : j ≠ 0#5 := by intro h; subst h; simp at j1
    have n19 : j ≠ 19#5 := by intro h; subst h; simp at j1
    have n20 : j ≠ 20#5 := by intro h; subst h; simp at j1
    have n21 : j ≠ 21#5 := by intro h; subst h; simp at j1
    have n22 : j ≠ 22#5 := by intro h; subst h; simp at j1
    have n29 : j ≠ 29#5 := by intro h; subst h; simp at j2
    rw [upd_ne _ _ n23, hkeep j (by omega) j2 n23, ← er0]
    simp only [upd_ne _ _ n0, upd_ne _ _ n19, upd_ne _ _ n20, upd_ne _ _ n21, upd_ne _ _ n22,
      upd_ne _ _ n29]
  have hV : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
      (sg.vregs.regs j).truncate 64 = (s0.vregs.regs j).truncate 64 := by
    intro j j1 j2; rw [hret.vkept j j1 j2]
  refine Reach.mk g1 (c_5356 hP g6) ?_
  rw [ex_cbz _ (by decide), upd_ne _ _ (by decide), e0r]
  by_cases he : e = 0#64
  · rw [if_pos he, show env.pl.base + BitVec.ofNat 64 (5352 + 4) + 0x7c#64 =
      env.pl.base + BitVec.ofNat 64 5480 from pc_add _ _ 124]
    subst he
    have hs : s = none := by
      cases s with
      | none => rfl
      | some q =>
        exfalso
        have a : sg.mem ⊨ errState env.A 0#64 q ∗ (memRegion (A - 4192#64) 4192 ∗ tlState env 0#64 ∗
            env.A.pool ∗ Libc.errnoAny env.ea ∗ Saved A r0 c3 ∗ Lent env.pl ∗ R) :=
          Satisfies.of_eq hmerged (by simp only [eM, qState]; ac_rfl)
        unfold errState at a
        rw [sepExists_sepConj, sat_sepExists] at a
        obtain ⟨bs, a⟩ := a
        rw [sepConj_assoc, sat_pure_sep] at a
        obtain ⟨_, a⟩ := a
        unfold Libc.blockWith at a
        rw [sepConj_assoc, sat_pure_sep] at a
        exact a.1.1 rfl
    subst hs
    have hM : M = (⌜(0#64 : BitVec 64) = 0#64⌝ : SepProp) := eM
    have a : sg.mem ⊨ ⌜(0#64 : BitVec 64) = 0#64⌝ ∗ (tlState env 0#64 ∗ env.A.pool ∗
        Libc.errnoAny env.ea ∗ memRegion (A - 4192#64) 4192 ∗ Saved A s0.regs.regs c3 ∗
        Lent env.pl ∗ R) := Satisfies.of_eq hmerged (by rw [hM, ← er0]; ac_rfl)
    rw [sat_pure_sep] at a
    exact put_alloc hE hTl.2 s0 R A c3 hAal esA hcomb sg _ _ sg.mem _ g1 g6 hPR hK hV a.2
  · rw [if_neg he, pc4]
    cases s with
    | none =>
      exfalso
      have hM : M = (⌜e = 0#64⌝ : SepProp) := eM
      have a : sg.mem ⊨ ⌜e = 0#64⌝ ∗ (memRegion (A - 4192#64) 4192 ∗ tlState env e ∗
          env.A.pool ∗ Libc.errnoAny env.ea ∗ Saved A r0 c3 ∗ Lent env.pl ∗ R) :=
        Satisfies.of_eq hmerged (by rw [hM]; ac_rfl)
      exact he (sat_pure_sep.mp a).1
    | some q =>
      have hM : M = errState env.A e q := eM
      refine put_push hE s0 R (some q) A c3 e q hAal esA hcomb rfl sg _ _ sg.mem _ g1 g6 hPR
        (upd_same _ _ _) hK hV ?_
      refine Satisfies.of_eq hmerged ?_
      rw [hM, ← er0]; ac_rfl

end ChachaPoly2Err
end

section
theorem ChachaPolyBoringssl.internalOkAll_ERR_put_error_v2_dev :
    ChachaPolyBoringsslV2.internalOkAll "ERR_put_error"
      (ChachaPolyBoringsslV2.putErrorSpec (ChachaPolyBoringsslV2.fr "ERR_put_error")
        ChachaPolyBoringsslV2.repC) :=
  ChachaPoly2Err.errPut_dev ChachaPolyBoringssl.internalOkAll_CRYPTO_get_set_thread_local_v2
end

section
open ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem solution :
    internalOkAll "ERR_put_error" (putErrorSpec (fr "ERR_put_error") repC) := @ChachaPolyBoringssl.internalOkAll_ERR_put_error_v2_dev

end
