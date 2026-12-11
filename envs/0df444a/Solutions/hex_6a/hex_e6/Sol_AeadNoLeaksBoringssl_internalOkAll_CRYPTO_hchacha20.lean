-- Prove2me | solution 1 for AeadNoLeaksBoringssl.internalOkAll_CRYPTO_hchacha20
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-11T00:28:50.046767+00:00
-- url     : https://prove2.me/submissions/2b1aea9b-e45d-4097-b668-63d848336f34

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Mathlib.Data.List.Induction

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

namespace AeadNoLeaksFw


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

end AeadNoLeaksFw

end
end

section
section
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksFw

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

theorem ex_movz32 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W32 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((imm.zeroExtend 64).truncate 32 |>.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, State.writeReg, hd]

theorem ex_bcond (c : CondCode) (off : BitVec 64) :
    execInstWithSvc svc (.bCond c off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if ConditionHolds c ps then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : ConditionHolds c ps <;> simp [execInstWithSvc, h]

theorem ex_ret :
    execInstWithSvc svc (.ret (.gpr 30#5)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r 30#5) r sp ps m v := by
  simp [execInstWithSvc]

end exec

/-! ## Flags of `cmp` -/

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

end AeadNoLeaksFw

end
end

section
section
/-! # 32-bit integer instruction lemmas on abstract states (the ChaCha rounds) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK0.Hc

open Arm64 Arm64.Obj AeadNoLeaksFw

/-- A `W` register value: the 32-bit word zero-extended. -/
abbrev w32 (a : BitVec 32) : BitVec 64 := a.zeroExtend 64

/-- The low word of a register. -/
abbrev lo32 (a : BitVec 64) : BitVec 32 := a.truncate 32

theorem lo32_w32 (a : BitVec 32) : lo32 (w32 a) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate_eq_setWidth, hi, show i < 64 by omega]

theorem awc32_add (x y : BitVec 32) : (AddWithCarry32 x y false).1 = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry32, BitVec.toNat_add, Nat.add_comm]

/-- `ror` as `extr` of a register with itself. -/
theorem extr32_self (x : BitVec 32) (k : Nat) (hk : k < 32) :
    (((x ++ x : BitVec 64) >>> k).truncate 32) = x.rotateRight k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and]
  rw [Nat.mod_eq_of_lt hk]
  by_cases h : k + i < 32
  · simp [h, show i < 32 - k by omega, BitVec.getLsbD_eq_getElem]
  · simp [h, show ¬ i < 32 - k by omega, show k + i < 64 by omega]
    congr 1; omega

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_addw_reg (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (w32 (lo32 (r n) + lo32 (r k)))) sp ps m v := by
  rw [← awc32_add]
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, State.readReg32, shiftVal,
    shift32, hd, hn, hk]

theorem ex_eorw_reg (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .EOR (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (w32 (lo32 (r n) ^^^ lo32 (r k)))) sp ps m v := by
  have e : ∀ a b : BitVec 64, (((a.truncate 32).zeroExtend 64 ^^^ (b.truncate 32).zeroExtend 64 :
      BitVec 64).truncate 32).zeroExtend 64 = w32 (lo32 a ^^^ lo32 b) := by
    intro a b
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h : i < 32 <;> simp [BitVec.truncate_eq_setWidth, h]
  rw [← e]
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, State.readReg32, shiftVal,
    shift32, hd, hn, hk]

theorem ex_rorw (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (k : Nat) (hk : k < 32) :
    execInstWithSvc svc (.extr .W32 (.gpr d) (.gpr n) (.gpr n) k) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (w32 ((lo32 (r n)).rotateRight k))) sp ps m v := by
  rw [← extr32_self _ k hk]
  simp [execInstWithSvc, State.writeReg, State.readReg32, hd, hn, Nat.mod_eq_of_lt hk]

theorem ex_addx_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + BitVec.ofNat 64 imm.toNat)) sp ps m v := by
  have : imm.zeroExtend 64 = BitVec.ofNat 64 imm.toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [← this]; exact ex_add_imm d n hd hn imm

theorem ex_subx_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - BitVec.ofNat 64 imm.toNat)) sp ps m v := by
  have : imm.zeroExtend 64 = BitVec.ofNat 64 imm.toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [← this]; exact ex_sub_imm d n hd hn imm

/-- The flags of `cmp x, #imm`. -/
def cmpFlags (x : BitVec 64) (imm : Nat) : PState :=
  (AddWithCarry64 x (~~~(BitVec.ofNat 64 imm)) true).2

theorem ex_cmpx_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (cmpFlags (r n) imm.toNat) m v := by
  have : imm.zeroExtend 64 = BitVec.ofNat 64 imm.toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [cmpFlags, ← this]; exact ex_cmp_imm n hn imm

theorem ex_subsx_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - BitVec.ofNat 64 imm.toNat)) sp (cmpFlags (r n) imm.toNat)
        m v := by
  have : imm.zeroExtend 64 = BitVec.ofNat 64 imm.toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [cmpFlags, ← this, ← awc_sub]
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, hd, hn]

end exec

end AeadNoLeaksK0.Hc

end
end

section
section
/-! # A symbolic executor for the ChaCha round code

A straight-line run of 32-bit additions, XORs and rotations (and a few 64-bit counter updates and
compares) is executed on symbolic words `W` by kernel evaluation (`run`), and `run_sound` turns the
result into facts about the concrete state. Additions and XORs are built by `mkAdd`/`mkXor`, which
order their operands by a cached hash, so that two computations differing only in operand order
give the same term; this is what lets a check compare the code's result with the RFC's quarter
round term for term. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK0.Hc

open Arm64 Arm64.Obj AeadNoLeaksFw

def mix (k a b : Nat) : Nat := (k * 1000003 + a * 7919 + b * 104729 + 17) % 1000000007

/-- Symbolic 32-bit words. The first argument of each compound constructor is a cached hash. -/
inductive W where
  | var (i : Nat)
  | vl (i j : Nat)
  | add (h : Nat) (a b : W)
  | xor (h : Nat) (a b : W)
  | rotr (h : Nat) (k : Nat) (a : W)
  | shr (h : Nat) (k : Nat) (a : W)
  deriving DecidableEq, Inhabited

def W.h : W → Nat
  | .var i => mix 1 i 0
  | .vl i j => mix 2 i j
  | .add h _ _ => h
  | .xor h _ _ => h
  | .rotr h _ _ => h
  | .shr h _ _ => h

def mkAdd (a b : W) : W :=
  if a.h ≤ b.h then .add (mix 3 a.h b.h) a b else .add (mix 3 b.h a.h) b a
def mkXor (a b : W) : W :=
  if a.h ≤ b.h then .xor (mix 4 a.h b.h) a b else .xor (mix 4 b.h a.h) b a
def mkRotr (k : Nat) (a : W) : W := .rotr (mix 5 k a.h) k a
def mkShr (k : Nat) (a : W) : W := .shr (mix 6 k a.h) k a

/-- The value of a symbolic word, `g` giving the initial words of the general registers and `gv`
the lanes of the initial vector registers. -/
def W.den (g : Nat → BitVec 32) (gv : Nat → Nat → BitVec 32) : W → BitVec 32
  | .var i => g i
  | .vl i j => gv i j
  | .add _ a b => a.den g gv + b.den g gv
  | .xor _ a b => a.den g gv ^^^ b.den g gv
  | .rotr _ k a => (a.den g gv).rotateRight k
  | .shr _ k a => a.den g gv >>> k

section
variable (g : Nat → BitVec 32) (gv : Nat → Nat → BitVec 32)

@[simp] theorem den_mkAdd (a b : W) : (mkAdd a b).den g gv = a.den g gv + b.den g gv := by
  unfold mkAdd; split <;> simp [W.den, BitVec.add_comm]
@[simp] theorem den_mkXor (a b : W) : (mkXor a b).den g gv = a.den g gv ^^^ b.den g gv := by
  unfold mkXor; split <;> simp [W.den, BitVec.xor_comm]
@[simp] theorem den_mkRotr (k : Nat) (a : W) : (mkRotr k a).den g gv = (a.den g gv).rotateRight k := rfl
@[simp] theorem den_mkShr (k : Nat) (a : W) : (mkShr k a).den g gv = a.den g gv >>> k := rfl
end

/-- Symbolic 64-bit counters. -/
inductive X where
  | init (i : Nat)
  | addI (a : X) (n : Nat)
  | subI (a : X) (n : Nat)
  deriving DecidableEq, Inhabited

def X.den (g64 : Nat → BitVec 64) : X → BitVec 64
  | .init i => g64 i
  | .addI a n => a.den g64 + BitVec.ofNat 64 n
  | .subI a n => a.den g64 - BitVec.ofNat 64 n

/-- A symbolic general register: a word (zero-extended) or a 64-bit counter. -/
inductive RV where
  | w (e : W)
  | x (e : X)
  deriving DecidableEq, Inhabited

/-- A symbolic vector register: four 32-bit lanes, lane 0 least significant. -/
structure V4 where
  l0 : W
  l1 : W
  l2 : W
  l3 : W
  deriving DecidableEq, Inhabited

/-- The symbolic machine: registers, vector registers, the flags of the last compare. -/
structure SSt where
  x : Nat → RV
  v : Nat → V4
  f : Option (X × Nat)

def SSt.setX (σ : SSt) (d : Nat) (e : RV) : SSt :=
  { σ with x := fun j => if j = d then e else σ.x j }

def SSt.init : SSt := ⟨fun i => .x (.init i), fun i => ⟨.vl i 0, .vl i 1, .vl i 2, .vl i 3⟩, none⟩

def rdW (σ : SSt) (n : Nat) : Option W :=
  match σ.x n with
  | .w e => some e
  | .x (.init i) => some (.var i)
  | .x _ => none

def rdX (σ : SSt) (n : Nat) : Option X :=
  match σ.x n with
  | .x e => some e
  | .w _ => none

/-- One symbolic step; `none` for an instruction the executor does not model. -/
def sstep (i : Instr) (σ : SSt) : Option SSt :=
  match i with
  | .addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0 =>
    if d = 31#5 ∨ n = 31#5 ∨ k = 31#5 then none else
    match rdW σ n.toNat, rdW σ k.toNat with
    | some a, some b => some (σ.setX d.toNat (.w (mkAdd a b)))
    | _, _ => none
  | .logicalShift .W32 .EOR (.gpr d) (.gpr n) (.gpr k) .LSL 0 =>
    if d = 31#5 ∨ n = 31#5 ∨ k = 31#5 then none else
    match rdW σ n.toNat, rdW σ k.toNat with
    | some a, some b => some (σ.setX d.toNat (.w (mkXor a b)))
    | _, _ => none
  | .extr .W32 (.gpr d) (.gpr n) (.gpr k) lsb =>
    if d = 31#5 ∨ n = 31#5 ∨ k ≠ n ∨ 32 ≤ lsb then none else
    match rdW σ n.toNat with
    | some a => some (σ.setX d.toNat (.w (mkRotr lsb a)))
    | none => none
  | .addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false =>
    if d = 31#5 ∨ n = 31#5 then none else
    match rdX σ n.toNat with
    | some a => some (σ.setX d.toNat (.x (.addI a imm.toNat)))
    | none => none
  | .addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false =>
    if d = 31#5 ∨ n = 31#5 then none else
    match rdX σ n.toNat with
    | some a => some (σ.setX d.toNat (.x (.subI a imm.toNat)))
    | none => none
  | .addSubImm .W64 .SUBS .xzr (.gpr n) imm false =>
    if n = 31#5 then none else
    match rdX σ n.toNat with
    | some a => some { σ with f := some (a, imm.toNat) }
    | none => none
  | .addSubImm .W64 .SUBS (.gpr d) (.gpr n) imm false =>
    if d = 31#5 ∨ n = 31#5 then none else
    match rdX σ n.toNat with
    | some a => some { σ.setX d.toNat (.x (.subI a imm.toNat)) with f := some (a, imm.toNat) }
    | none => none
  | _ => none

def run : List Instr → SSt → Option SSt
  | [], σ => some σ
  | i :: is, σ => match sstep i σ with
    | some σ' => run is σ'
    | none => none

/-! ## Agreement with a concrete state -/

/-- The lanes of a vector register. -/
def lane (x : BitVec 128) (j : Nat) : BitVec 32 := x.extractLsb' (32 * j) 32

def ofLanes (a b c d : BitVec 32) : BitVec 128 := d ++ c ++ b ++ a

section den
variable (g : Nat → BitVec 32) (gv : Nat → Nat → BitVec 32) (g64 : Nat → BitVec 64)

def RV.den : RV → BitVec 64
  | .w e => w32 (e.den g gv)
  | .x e => e.den g64

def V4.den (e : V4) : BitVec 128 := ofLanes (e.l0.den g gv) (e.l1.den g gv) (e.l2.den g gv) (e.l3.den g gv)

/-- The concrete registers `r`, vectors `v` and flags `ps` agree with `σ`. -/
structure Agree (ps0 : PState) (r : BitVec 5 → BitVec 64) (v : BitVec 5 → BitVec 128) (ps : PState)
    (σ : SSt) : Prop where
  x : ∀ i : BitVec 5, i ≠ 31#5 → r i = (σ.x i.toNat).den g gv g64
  v : ∀ i : BitVec 5, v i = (σ.v i.toNat).den g gv
  f : ∀ a n, σ.f = some (a, n) → ps = cmpFlags (a.den g64) n
  f0 : σ.f = none → ps = ps0
end den

/-- The environment of the initial registers. -/
def gOf (r : BitVec 5 → BitVec 64) : Nat → BitVec 32 := fun i => lo32 (r (BitVec.ofNat 5 i))
def gvOf (v : BitVec 5 → BitVec 128) : Nat → Nat → BitVec 32 := fun i j => lane (v (BitVec.ofNat 5 i)) j
def g64Of (r : BitVec 5 → BitVec 64) : Nat → BitVec 64 := fun i => r (BitVec.ofNat 5 i)

theorem ofLanes_lane (x : BitVec 128) : ofLanes (lane x 0) (lane x 1) (lane x 2) (lane x 3) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ofLanes, lane, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  have h4 : i - 32 - 32 - 32 < 32 := by omega
  split_ifs <;> rename_i h <;> (try simp only [h, h4, decide_true, Bool.true_and]) <;>
    (try simp only [Nat.zero_add, Nat.mul_zero]) <;> congr 1 <;> omega

theorem agree_init (r : BitVec 5 → BitVec 64) (v : BitVec 5 → BitVec 128) (ps : PState) :
    Agree (gOf r) (gvOf v) (g64Of r) ps r v ps SSt.init where
  x i _ := by simp [SSt.init, RV.den, X.den, g64Of]
  v i := by simp [SSt.init, V4.den, W.den, gvOf, ofLanes_lane]
  f a n h := by simp [SSt.init] at h
  f0 _ := rfl

section sound
variable {g : Nat → BitVec 32} {gv : Nat → Nat → BitVec 32} {g64 : Nat → BitVec 64} {ps0 : PState}

theorem rdW_den {r : BitVec 5 → BitVec 64} {v : BitVec 5 → BitVec 128} {ps : PState} {σ : SSt}
    (h : Agree g gv g64 ps0 r v ps σ) (hg : ∀ i, g i = lo32 (g64 i)) {n : BitVec 5} (hn : n ≠ 31#5) {a : W}
    (ha : rdW σ n.toNat = some a) : lo32 (r n) = a.den g gv := by
  rw [h.x n hn]
  unfold rdW at ha
  split at ha
  · rename_i e he; rw [he]; simp at ha; subst ha; simp [RV.den, lo32_w32]
  · rename_i i he; rw [he]; simp at ha; subst ha; simp [RV.den, X.den, W.den, hg]
  · simp at ha

theorem rdX_den {r : BitVec 5 → BitVec 64} {v : BitVec 5 → BitVec 128} {ps : PState} {σ : SSt}
    (h : Agree g gv g64 ps0 r v ps σ) {n : BitVec 5} (hn : n ≠ 31#5) {a : X}
    (ha : rdX σ n.toNat = some a) : r n = a.den g64 := by
  rw [h.x n hn]
  unfold rdX at ha
  split at ha
  · rename_i e he; rw [he]; simp at ha; subst ha; simp [RV.den]
  · simp at ha

theorem agree_setX {r : BitVec 5 → BitVec 64} {v : BitVec 5 → BitVec 128} {ps : PState} {σ : SSt}
    (h : Agree g gv g64 ps0 r v ps σ) {d : BitVec 5} (e : RV) :
    Agree g gv g64 ps0 (upd r d (e.den g gv g64)) v ps (σ.setX d.toNat e) where
  x i hi := by
    by_cases hid : i = d
    · subst hid; simp [SSt.setX]
    · have : i.toNat ≠ d.toNat := fun e => hid (BitVec.eq_of_toNat_eq e)
      simp [SSt.setX, hid, this, h.x i hi]
  v i := h.v i
  f a n hf := h.f a n hf
  f0 hf := h.f0 hf

theorem agree_setF {r : BitVec 5 → BitVec 64} {v : BitVec 5 → BitVec 128} {ps : PState} {σ : SSt}
    (h : Agree g gv g64 ps0 r v ps σ) (a : X) (n : Nat) :
    Agree g gv g64 ps0 r v (cmpFlags (a.den g64) n) { σ with f := some (a, n) } where
  x i hi := h.x i hi
  v i := h.v i
  f a' n' hf := by simp at hf; obtain ⟨rfl, rfl⟩ := hf; rfl
  f0 hf := by simp at hf

/-- One step is sound: the concrete instruction gives an abstract state agreeing with the
symbolic step's result. -/
theorem sstep_sound {svc : State → State} {s0 : State} {pc : BitVec 64}
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {σ σ' : SSt} (hg : ∀ i, g i = lo32 (g64 i))
    (h : Agree g gv g64 ps0 r v ps σ) (i : Instr) (hs : sstep i σ = some σ') :
    ∃ r' v' ps', execInstWithSvc svc i (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r' sp ps' m v' ∧
      Agree g gv g64 ps0 r' v' ps' σ' := by
  unfold sstep at hs
  split at hs
  all_goals first | (simp at hs; done) | skip
  · -- add w
    rename_i d n k
    split at hs; · simp at hs
    rename_i hc; simp only [not_or] at hc; obtain ⟨hd, hn, hk⟩ := hc
    split at hs
    · rename_i a b ha hb; simp at hs; subst hs
      refine ⟨_, _, _, ex_addw_reg d n k hd hn hk, ?_⟩
      have := agree_setX h (d := d) (.w (mkAdd a b))
      rwa [RV.den, den_mkAdd, ← rdW_den h hg hn ha, ← rdW_den h hg hk hb] at this
    · simp at hs
  · -- eor w
    rename_i d n k
    split at hs; · simp at hs
    rename_i hc; simp only [not_or] at hc; obtain ⟨hd, hn, hk⟩ := hc
    split at hs
    · rename_i a b ha hb; simp at hs; subst hs
      refine ⟨_, _, _, ex_eorw_reg d n k hd hn hk, ?_⟩
      have := agree_setX h (d := d) (.w (mkXor a b))
      rwa [RV.den, den_mkXor, ← rdW_den h hg hn ha, ← rdW_den h hg hk hb] at this
    · simp at hs
  · -- ror w
    rename_i d n k lsb
    split at hs; · simp at hs
    rename_i hc; simp only [not_or, not_not, not_le] at hc; obtain ⟨hd, hn, hk, hl⟩ := hc
    subst hk
    split at hs
    · rename_i a ha; simp at hs; subst hs
      refine ⟨_, _, _, ex_rorw d k hd hn lsb hl, ?_⟩
      have := agree_setX h (d := d) (.w (mkRotr lsb a))
      rwa [RV.den, den_mkRotr, ← rdW_den h hg hn ha] at this
    · simp at hs
  · -- add x imm
    rename_i d n imm
    split at hs; · simp at hs
    rename_i hc; simp only [not_or] at hc; obtain ⟨hd, hn⟩ := hc
    split at hs
    · rename_i a ha; simp at hs; subst hs
      refine ⟨_, _, _, ex_addx_imm d n hd hn imm, ?_⟩
      have := agree_setX h (d := d) (.x (.addI a imm.toNat))
      rwa [RV.den, X.den, ← rdX_den h hn ha] at this
    · simp at hs
  · -- sub x imm
    rename_i d n imm
    split at hs; · simp at hs
    rename_i hc; simp only [not_or] at hc; obtain ⟨hd, hn⟩ := hc
    split at hs
    · rename_i a ha; simp at hs; subst hs
      refine ⟨_, _, _, ex_subx_imm d n hd hn imm, ?_⟩
      have := agree_setX h (d := d) (.x (.subI a imm.toNat))
      rwa [RV.den, X.den, ← rdX_den h hn ha] at this
    · simp at hs
  · -- cmp x imm
    rename_i n imm
    split at hs; · simp at hs
    rename_i hn
    split at hs
    · rename_i a ha; simp at hs; subst hs
      refine ⟨_, _, _, ex_cmpx_imm n hn imm, ?_⟩
      have := agree_setF h a imm.toNat
      rwa [← rdX_den h hn ha] at this
    · simp at hs
  · -- subs x imm
    rename_i d n imm
    split at hs; · simp at hs
    rename_i hc; simp only [not_or] at hc; obtain ⟨hd, hn⟩ := hc
    split at hs
    · rename_i a ha; simp at hs; subst hs
      refine ⟨_, _, _, ex_subsx_imm d n hd hn imm, ?_⟩
      have := agree_setF (agree_setX h (d := d) (.x (.subI a imm.toNat))) a imm.toNat
      rwa [RV.den, X.den, ← rdX_den h hn ha] at this
    · simp at hs

end sound

end AeadNoLeaksK0.Hc

end
end

section
section
/-! # Execution by backward chaining, and the loop rules

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` on `cpu`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AeadNoLeaksFw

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

theorem Reach.mono {cpu : V2.Cpu} {p : Program} {s : State} {Q Q' : State → Prop}
    (h : Reach cpu p s Q) (hq : ∀ s, Q s → Q' s) : Reach cpu p s Q' := by
  obtain ⟨sf, hst2, h⟩ := h; exact ⟨sf, hst2, hq _ h⟩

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

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- `pc + 4` at an address `base + k`. -/
theorem pc4 (b : BitVec 64) (k : Nat) :
    b + BitVec.ofNat 64 k + 4#64 = b + BitVec.ofNat 64 (k + 4) :=
  pc_add b k 4

/-! ## Loops -/

end AeadNoLeaksFw

end
end

section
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

namespace AeadNoLeaksFw

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl

abbrev P (pl : Placement) (ex : String → Option (State → State)) : Program :=
  bsslAeadLib.program pl ex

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

end AeadNoLeaksFw

end
end

section
section
/-! # Running a straight-line block symbolically

`reach_run`: a block of instructions fetched from a code slice, all modelled by `sstep`, run from an
abstract state whose registers agree with the symbolic initial state; the continuation gets the
registers agreeing with the symbolic result. Memory and the stack pointer are unchanged. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK0.Hc

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl

section
variable {g : Nat → BitVec 32} {gv : Nat → Nat → BitVec 32} {g64 : Nat → BitVec 64} {ps0 : PState}

theorem run_cons {i : Instr} {is : List Instr} {σ σ' : SSt} (h : run (i :: is) σ = some σ') :
    ∃ σ1, sstep i σ = some σ1 ∧ run is σ1 = some σ' := by
  unfold run at h
  split at h
  · rename_i σ1 h1; exact ⟨σ1, h1, h⟩
  · simp at h

/-- The capability bits of ChaCha's code: FP and Advanced SIMD. -/
abbrev cbits : List V2.HwcapBit := [V2.Hwcap.FP, V2.Hwcap.ASIMD]

def noMidr : Instr → Bool
  | .sysReg true r _ => r != V2.midrSysReg
  | _ => true

def gateOk (is : List Instr) : Bool :=
  is.all fun i => (V2.baseReqs i).all (fun b => decide (b ∈ cbits)) && noMidr i

theorem gate_of_ok {cpu : V2.Cpu} (hcpu : CpuHas cbits cpu) {is : List Instr}
    (h : gateOk is = true) : ∀ i ∈ is, Gate cpu i := by
  intro i hi
  simp only [gateOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h i hi
  refine Gate.of_has hcpu (fun b hb => ?_) (fun rt hrt => ?_)
  · simpa using h1 b hb
  · subst hrt; simp [noMidr] at h2

theorem cpuHas_of {cpu : V2.Cpu} (h : CpuOk cpu) : CpuHas cbits cpu := by
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact h.1
  · exact h.2

theorem reach_run {cpu : V2.Cpu} {p : Program} {Q : State → Prop} (hg : ∀ i, g i = lo32 (g64 i)) :
    ∀ (is : List Instr) (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64)
      (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (σ σ' : SSt),
      run is σ = some σ' → Agree g gv g64 ps0 r v ps σ →
      (∀ i ∈ is, Gate cpu i) → s0.status = .Running →
      (∀ k (h : k < is.length), p.fetchMem m (pc + BitVec.ofNat 64 (4 * k)) = some is[k]) →
      (∀ r' v' ps', Agree g gv g64 ps0 r' v' ps' σ' →
        Reach cpu p (mkS s0 (pc + BitVec.ofNat 64 (4 * is.length)) r' sp ps' m v') Q) →
      Reach cpu p (mkS s0 pc r sp ps m v) Q
  | [], s0, pc, r, sp, ps, m, v, σ, σ', hr, ha, _, _, _, hc => by
    simp [run] at hr; subst hr
    have := hc r v ps ha
    simpa using this
  | i :: is, s0, pc, r, sp, ps, m, v, σ, σ', hr, ha, hgt, hrun, hf, hc => by
    obtain ⟨σ1, h1, h2⟩ := run_cons hr
    obtain ⟨r1, v1, ps1, he, ha1⟩ := sstep_sound (svc := evalSvc p.svc) (s0 := s0) (pc := pc)
      (sp := sp) (m := m) hg ha i h1
    have h0 : p.fetchMem m pc = some i := by
      have := hf 0 (by simp); simpa using this
    refine Reach.exec (by simpa using hrun) (by simpa using h0) (hgt i (List.mem_cons_self ..)) ?_
    rw [he]
    refine reach_run hg is s0 (pc + 4#64) r1 sp ps1 m v1 σ1 σ' h2 ha1
      (fun j hj => hgt j (List.mem_cons_of_mem _ hj)) hrun (fun k hk => ?_) (fun r' v' ps' ha' => ?_)
    · have := hf (k + 1) (by simpa using hk)
      rw [show pc + 4#64 + BitVec.ofNat 64 (4 * k) = pc + BitVec.ofNat 64 (4 * (k + 1)) by
        rw [BitVec.add_assoc, show 4 * (k + 1) = 4 + 4 * k by omega, BitVec.ofNat_add]]
      simpa using this
    · have := hc r' v' ps' ha'
      rwa [show pc + BitVec.ofNat 64 (4 * (i :: is).length) =
        pc + 4#64 + BitVec.ofNat 64 (4 * is.length) by
        rw [BitVec.add_assoc, List.length_cons, show 4 * (is.length + 1) = 4 + 4 * is.length by omega,
          BitVec.ofNat_add]] at this
end

/-- A block at offset `F` of the text: its words decode to `is`, none is relocated. -/
theorem fetch_block {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    {is : List Instr} (hd : W.map decode = is.map some)
    (hlen : F + 4 * W.length ≤ 28888) (hF : F % 4 = 0)
    (hrel : (bsslAeadText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true)
    {m : Memory} (hCL : (P pl ex).CodeLoaded m) :
    ∀ (k : Nat) (h : k < is.length),
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 F + BitVec.ofNat 64 (4 * k)) = some is[k] := by
  intro k hk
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

end AeadNoLeaksK0.Hc

end
end

section
section
/-! # The RFC 8439 round on symbolic words

`symQR` is the quarter round built from `mkAdd`/`mkXor`/`mkRotr` (rotations written as the code
writes them, `ror` by 16, 20, 24, 25); `symInner` is `inner_block` on a list of 16 symbolic words.
`den_symInner`: its value is `innerBlock` of the values. Proved once, used by every kernel. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK0.Hc

open ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl

def symQR (a b c d : W) : W × W × W × W :=
  let a := mkAdd a b; let d := mkRotr 16 (mkXor d a)
  let c := mkAdd c d; let b := mkRotr 20 (mkXor b c)
  let a := mkAdd a b; let d := mkRotr 24 (mkXor d a)
  let c := mkAdd c d; let b := mkRotr 25 (mkXor b c)
  (a, b, c, d)

def symQround (st : List W) (x y z w : Nat) : List W :=
  let (a, b, c, d) := symQR st[x]! st[y]! st[z]! st[w]!
  ((st.set x a).set y b |>.set z c).set w d

def symInner (st : List W) : List W :=
  let st := symQround st 0 4 8 12
  let st := symQround st 1 5 9 13
  let st := symQround st 2 6 10 14
  let st := symQround st 3 7 11 15
  let st := symQround st 0 5 10 15
  let st := symQround st 1 6 11 12
  let st := symQround st 2 7 8 13
  symQround st 3 4 9 14

theorem rotl_eq_rotr (x : BitVec 32) (k : Nat) (hk : 0 < k) (hk' : k < 32) :
    x.rotateLeft k = x.rotateRight (32 - k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt hk',
    Nat.mod_eq_of_lt (show 32 - k < 32 by omega)]
  have e : 32 - (32 - k) = k := by omega
  rw [e]

section
variable (g : Nat → BitVec 32) (gv : Nat → Nat → BitVec 32)

theorem den_symQR (a b c d : W) :
    (let r := symQR a b c d; (r.1.den g gv, r.2.1.den g gv, r.2.2.1.den g gv, r.2.2.2.den g gv)) =
      quarterRound (a.den g gv) (b.den g gv) (c.den g gv) (d.den g gv) := by
  simp only [symQR, quarterRound, den_mkAdd, den_mkXor, den_mkRotr,
    rotl_eq_rotr _ 16 (by decide) (by decide), rotl_eq_rotr _ 12 (by decide) (by decide),
    rotl_eq_rotr _ 8 (by decide) (by decide), rotl_eq_rotr _ 7 (by decide) (by decide)]

theorem den_symQround (st : List W) (x y z w : Nat) (hx : x < st.length) (hy : y < st.length)
    (hz : z < st.length) (hw : w < st.length) :
    (symQround st x y z w).map (W.den g gv) = qround (st.map (W.den g gv)) x y z w := by
  have e := den_symQR g gv st[x]! st[y]! st[z]! st[w]!
  simp only [symQround, qround, List.map_set]
  have gx : (st.map (W.den g gv))[x]! = st[x]!.den g gv := by simp [hx]
  have gy : (st.map (W.den g gv))[y]! = st[y]!.den g gv := by simp [hy]
  have gz : (st.map (W.den g gv))[z]! = st[z]!.den g gv := by simp [hz]
  have gw : (st.map (W.den g gv))[w]! = st[w]!.den g gv := by simp [hw]
  rw [gx, gy, gz, gw, ← e]

theorem length_symQround (st : List W) (x y z w : Nat) :
    (symQround st x y z w).length = st.length := by
  simp [symQround]

theorem den_symInner (st : List W) (h : st.length = 16) :
    (symInner st).map (W.den g gv) = innerBlock (st.map (W.den g gv)) := by
  simp only [symInner, innerBlock]
  repeat rw [den_symQround _ _ _ _ _ _ _ (by simp [length_symQround, h])
    (by simp [length_symQround, h]) (by simp [length_symQround, h])
    (by simp [length_symQround, h])]

end

end AeadNoLeaksK0.Hc

end
end

section
section
set_option maxRecDepth 100000
namespace AeadNoLeaksK0.Hc
open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl

def w_hcBody : List (BitVec 32) := [
  0x0b0d00c6#32,
  0x0b090042#32,
  0x0b0a0021#32,
  0x4a0300c3#32,
  0x4a040044#32,
  0x0b0f0231#32,
  0x4a050025#32,
  0x13834063#32,
  0x13844084#32,
  0x4a120232#32,
  0x138540a5#32,
  0x91000908#32,
  0x13924252#32,
  0x0b0b0067#32,
  0x0b100090#32,
  0x0b0c00ac#32,
  0x4a0d00eb#32,
  0x4a090209#32,
  0x0b0e0253#32,
  0x4a0a018a#32,
  0x138b5174#32,
  0x4a0f026b#32,
  0x13895135#32,
  0x138a5156#32,
  0x138b5177#32,
  0x0b060286#32,
  0xf100491f#32,
  0x0b0202a2#32,
  0x0b0102d8#32,
  0x4a0300c9#32,
  0x4a04004a#32,
  0x0b1102eb#32,
  0x4a05030d#32,
  0x13896123#32,
  0x138a6144#32,
  0x4a120169#32,
  0x138d61ad#32,
  0x13896125#32,
  0x0b10008a#32,
  0x0b070069#32,
  0x0b0c01ae#32,
  0x0b1300af#32,
  0x4a15014c#32,
  0x4a1601d0#32,
  0x4a1701e1#32,
  0x138c6591#32,
  0x4a14012c#32,
  0x13906612#32,
  0x13816421#32,
  0x138c6590#32,
  0x0b06022c#32,
  0x0b020242#32,
  0x0b180027#32,
  0x4a050185#32,
  0x0b0b020b#32,
  0x4a030043#32,
  0x4a0400e4#32,
  0x4a0d016d#32,
  0x138540a5#32,
  0x13834063#32,
  0x13844084#32,
  0x138d41ad#32,
  0x0b0e00ae#32,
  0x0b0f006f#32,
  0x0b090089#32,
  0x0b0a01aa#32,
  0x4a1101d1#32,
  0x4a1201f2#32,
  0x4a010121#32,
  0x4a100150#32,
  0x13915233#32,
  0x13925254#32,
  0x13815035#32,
  0x13905216#32,
  0x0b0c0266#32,
  0x0b020282#32,
  0x0b0702a1#32,
  0x0b0b02d1#32,
  0x4a0500cc#32,
  0x4a030050#32,
  0x4a040024#32,
  0x4a0d022b#32,
  0x138c6192#32,
  0x13906203#32,
  0x13846084#32,
  0x138b6165#32,
  0x0b0e024c#32,
  0x0b0f006e#32,
  0x0b09008b#32,
  0x0b0a00b0#32,
  0x4a130189#32,
  0x4a1401ca#32,
  0x4a15016d#32,
  0x4a160207#32,
  0x13896529#32,
  0x138a654a#32,
  0x138d65af#32,
  0x138764ed#32]

theorem sl_hcBody : Slice 4068 w_hcBody := by unfold Slice w_hcBody; decide +kernel

def i_hcBody : List Instr := [
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x03#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x03#5) 16,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x04#5) 16,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x12#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) 16,
  Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) 0x002#12 false,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x12#5) 16,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) 20,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 20,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) 20,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) 20,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x06#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x08#5) 0x012#12 false,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x02#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x03#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x11#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 24,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) 24,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x12#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) 24,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 24,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x07#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x15#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x16#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x17#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 25,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x14#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x10#5) 25,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 25,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 25,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x06#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x02#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x18#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x03#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) 16,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x03#5) 16,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x04#5) 16,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) 16,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x11#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x12#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) 20,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x12#5) 20,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 20,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x10#5) 20,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x02#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x07#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x03#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 24,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x10#5) 24,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x04#5) 24,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) 24,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x14#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x15#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x16#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 25,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) 25,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) 25,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) 25]

theorem d_hcBody : w_hcBody.map decode = i_hcBody.map some := by decide +kernel

theorem r_hcBody : (bsslAeadText.relocs.all fun r => decide (r.off < 4068 ∨ 4068 + 4 * w_hcBody.length ≤ r.off)) = true := by decide +kernel

theorem g_hcBody : gateOk i_hcBody = true := by decide +kernel

def hcRegs : List Nat := [6, 2, 1, 17, 13, 9, 10, 15, 11, 16, 12, 14, 3, 4, 5, 18]

/-- Registers the loop body leaves alone. -/
def hcKeep : List Nat := [0, 25, 26, 27, 28, 29, 30]

def hcCheck : Bool :=
  match run i_hcBody SSt.init with
  | some σ => (hcRegs.map σ.x) == (symInner (hcRegs.map W.var)).map RV.w &&
      σ.x 8 == RV.x (.addI (.init 8) 2) && σ.f == some (.addI (.init 8) 2, 18) &&
      hcKeep.all (fun i => σ.x i == RV.x (.init i)) &&
      (List.range 32).all (fun i => σ.v i == SSt.init.v i)
  | none => false

set_option maxHeartbeats 0 in
theorem hcCheck_ok : hcCheck = true := by decide +kernel

end AeadNoLeaksK0.Hc

end
end

section
section
set_option maxRecDepth 100000
namespace AeadNoLeaksK0.Hc
open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl

def w_hcPro : List (BitVec 32) := [
  0xa9bd5ff8#32,
  0x2940242d#32,
  0x29413c2a#32,
  0x2942402b#32,
  0x2943382c#32,
  0x29401043#32,
  0x29414845#32,
  0x528cae91#32,
  0x5285a641#32,
  0x528c8dc2#32,
  0x528f0ca6#32,
  0x72ad6411#32,
  0x72af2c41#32,
  0x72a66402#32,
  0x72ac2e06#32,
  0x92800028#32,
  0xa90157f6#32,
  0xa9024ff4#32]

theorem sl_hcPro : Slice 3996 w_hcPro := by unfold Slice w_hcPro; decide +kernel

def i_hcPro : List Instr := [
  Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x17#5) (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xffffffffffffffd0#64),
  Arm64.Instr.ldp (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x01#5) 0x0000000000000000#64),
  Arm64.Instr.ldp (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x01#5) 0x0000000000000008#64),
  Arm64.Instr.ldp (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x10#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x01#5) 0x0000000000000010#64),
  Arm64.Instr.ldp (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x01#5) 0x0000000000000018#64),
  Arm64.Instr.ldp (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x04#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x02#5) 0x0000000000000000#64),
  Arm64.Instr.ldp (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x12#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x02#5) 0x0000000000000008#64),
  Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x11#5) 0x6574#16 0,
  Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x01#5) 0x2d32#16 0,
  Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x02#5) 0x646e#16 0,
  Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x06#5) 0x7865#16 0,
  Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVK) (Arm64.Reg.gpr 0x11#5) 0x6b20#16 16,
  Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVK) (Arm64.Reg.gpr 0x01#5) 0x7962#16 16,
  Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVK) (Arm64.Reg.gpr 0x02#5) 0x3320#16 16,
  Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVK) (Arm64.Reg.gpr 0x06#5) 0x6170#16 16,
  Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVN) (Arm64.Reg.gpr 0x08#5) 0x0001#16 0,
  Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x15#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64),
  Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64)]

theorem d_hcPro : w_hcPro.map decode = i_hcPro.map some := by decide +kernel

theorem r_hcPro : (bsslAeadText.relocs.all fun r => decide (r.off < 3996 ∨ 3996 + 4 * w_hcPro.length ≤ r.off)) = true := by decide +kernel

def w_hcEpi : List (BitVec 32) := [
  0x54fff3c3#32,
  0xa9424ff4#32,
  0x29000806#32,
  0xa94157f6#32,
  0x29014401#32,
  0x29021003#32,
  0x29034805#32,
  0xa8c35ff8#32,
  0xd65f03c0#32]

theorem sl_hcEpi : Slice 4460 w_hcEpi := by unfold Slice w_hcEpi; decide +kernel

def i_hcEpi : List Instr := [
  Arm64.Instr.bCond (Arm64.CondCode.CC) 0xfffffffffffffe78#64,
  Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64),
  Arm64.Instr.stp (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x02#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x00#5) 0x0000000000000000#64),
  Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x15#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64),
  Arm64.Instr.stp (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x11#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x00#5) 0x0000000000000008#64),
  Arm64.Instr.stp (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x04#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64),
  Arm64.Instr.stp (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x12#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x00#5) 0x0000000000000018#64),
  Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x17#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000030#64),
  Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)]

theorem d_hcEpi : w_hcEpi.map decode = i_hcEpi.map some := by decide +kernel

theorem r_hcEpi : (bsslAeadText.relocs.all fun r => decide (r.off < 4460 ∨ 4460 + 4 * w_hcEpi.length ≤ r.off)) = true := by decide +kernel

end AeadNoLeaksK0.Hc

end
end

section
section
/-! # Word loads and stores, `movk`, `movn` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK0.Hc

open Arm64 Arm64.Obj AeadNoLeaksFw

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_ldpw_gpr (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5)
    (off : BitVec 64) (hr1 : m.canRead (r n + off) 4 = true)
    (hr2 : m.canRead (r n + off + 4#64) 4 = true) :
    execInstWithSvc svc (.ldp .W32 false (.gpr a) (.gpr b) (.Offset (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a (w32 (m.read32 (r n + off)))) b (w32 (m.read32 (r n + off + 4#64))))
        sp ps m v := by
  have e : ∀ x : BitVec 32, ((x.zeroExtend 64 : BitVec 64).truncate 32).zeroExtend 64 = w32 x := by
    intro x; rw [show (x.zeroExtend 64 : BitVec 64).truncate 32 = lo32 (w32 x) from rfl, lo32_w32]
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr1, hr2, ha, hb, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg, MemWidth.bytes, e]

theorem ex_stpw_gpr (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5)
    (off : BitVec 64) (hw1 : m.canWrite (r n + off) 4 = true)
    (hw2 : m.canWrite (r n + off + 4#64) 4 = true) :
    execInstWithSvc svc (.stp .W32 (.gpr a) (.gpr b) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps
        ((m.write32 (r n + off) (lo32 (r a))).write32 (r n + off + 4#64) (lo32 (r b))) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw1, hw2, ha, hb, hn,
    Memory.writeSized, AddrMode.baseReg, MemWidth.bytes]

theorem ex_movk32_16 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W32 .MOVK (.gpr d) imm 16) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (w32 (((((r d).truncate 32).zeroExtend 64 &&& ~~~(0xffff#64 <<< 16)) |||
          (imm.zeroExtend 64 <<< 16)).truncate 32))) sp ps m v := by
  simp [execInstWithSvc, State.writeReg, State.readReg, State.readReg32, hd]

theorem ex_movn64 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W64 .MOVN (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (~~~(imm.zeroExtend 64))) sp ps m v := by
  simp [execInstWithSvc, State.writeReg, hd]

end exec

theorem write32_pair (m : Memory) (a : BitVec 64) (x y : BitVec 32) :
    (m.write32 a x).write32 (a + 4#64) y = m.write64 a (y ++ x) := by
  simp only [Memory.write32, Memory.write64, BitVec.add_assoc]
  have h : ∀ k : Nat, k < 4 → (y ++ x).extractLsb' (32 + 8 * k) 8 = y.extractLsb' (8 * k) 8 := by
    intro k hk
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [show ¬ 32 + 8 * k + i < 32 by omega, hi]; congr 1; omega
  have h' : ∀ k : Nat, k < 4 → (y ++ x).extractLsb' (8 * k) 8 = x.extractLsb' (8 * k) 8 := by
    intro k hk
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [show 8 * k + i < 32 by omega, hi]
  have e0 := h' 0 (by decide); have e1 := h' 1 (by decide); have e2 := h' 2 (by decide)
  have e3 := h' 3 (by decide)
  have f0 := h 0 (by decide); have f1 := h 1 (by decide); have f2 := h 2 (by decide)
  have f3 := h 3 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at e0 e1 e2 e3 f0 f1 f2 f3
  norm_num at e0 e1 e2 e3 f0 f1 f2 f3
  rw [e0, e1, e2, e3, f0, f1, f2, f3]
  rfl

end AeadNoLeaksK0.Hc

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

namespace AeadNoLeaksFw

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
    {F : SepProp} (hs : m ⊨ ChachaPolyBoringsslV2.bytesIn ro a bs ∗ F) : Readable m a bs := by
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

theorem read32_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 4 ≤ bs.length) (j : Nat) (hj : j < 4) :
    (m.read32 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 = bs[off + j]'(by omega) := by
  have e : (m.read32 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 =
      m.read8 (a + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    simp only [Memory.read32]
    rw [show ∀ b : BitVec 64, b + 0#64 = b + BitVec.ofNat 64 0 by intro b; rfl]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb']
    interval_cases j <;> interval_cases i <;> simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append] <;> simp
  rw [e, add_add_ofNat]
  exact (h (off + j) (by omega)).1

/-! ## Writing -/

/-- `bs` with `new` written over it at offset `off`. -/
def splice (bs : List (BitVec 8)) (off : Nat) (new : List (BitVec 8)) : List (BitVec 8) :=
  bs.take off ++ new ++ bs.drop (off + new.length)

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

end AeadNoLeaksFw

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

namespace AeadNoLeaksFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl

/-! ## Decoding by masks -/

/-! ## Page arithmetic -/

/-! ## The patched words decode -/

/-! ## Relocation entries of the block -/

/-! ## Branches -/

/-! ## `ADRP` and `ADD :lo12:`, not adjacent -/

/-! ## The adjacent `ADRP`+`ADD` pair -/

/-! ## GOT accesses -/

end AeadNoLeaksFw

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

namespace AeadNoLeaksFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl
open VerifiedLibraries.Musl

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

/-- `codeOkAll` from runs reaching a normal return. -/
theorem codeOkAll_of {α : Type} {entry : Placement → BitVec 64} {spec : V2.Cpu → LibEnv → Spec α}
    (h : ∀ (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State)) (x : α) (R : SepProp)
      (s0 : State), EntryOk cpu env ex (entry env.pl) (spec cpu env) x R s0 →
        Reach cpu (P env.pl ex) s0 (Done env.pl (spec cpu env) x R s0)) :
    codeOkAll entry spec :=
  codeOkAll_of' fun cpu env ex x R s0 he =>
    Reach.mono (h cpu env ex x R s0 he) fun _ hd => outcome_of_done hd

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

/-! ## Hooks -/

section
variable {env : LibEnv} {ex : String → Option (State → State)}

end

end AeadNoLeaksFw

end
end

section
section
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksFw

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

end AeadNoLeaksFw

end
end

section
section
/-! # Abstract states with `RegFile` / `VRegFile` (the pilot's style), over the framework

`mkS s0 pc m ps rf vf` is the entry state `s0` with `pc`, memory, flags, general and vector
registers replaced; `Reach cpu pl ex Q s`: from `s` the placed program reaches a state satisfying `Q`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPort

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj
open AeadNoLeaksFw (P)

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
end

section
section
/-! # One `Reach` transformer per instruction shape

Each `r_*` lemma reduces `Reach` at an abstract state to `Reach` at its successor, with the new
register value in a clean form (vector results through `Ghash.lo`/`hi`/`pm`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPort

open Arm64 Arm64.Obj
open AeadNoLeaksFw (P lo hi pm revD trunc64_eq_lo ext8_eq)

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
  have _ := (@AeadNoLeaksFw.lo, @AeadNoLeaksFw.hi, @AeadNoLeaksFw.pm, @AeadNoLeaksFw.revD)
  have _ := @AeadNoLeaksFw.trunc64_eq_lo
  have _ := @AeadNoLeaksFw.ext8_eq
  have _ := @AeadNoLeaksFw.lo_append
  have _ := @AeadNoLeaksFw.hi_append
  have _ := @AeadNoLeaksFw.hi_lo_self
  ⟨()⟩

end ChachaPolyPort

end
end

section
section
/-! # Bytes of 128-bit values: memory loads, byte reversal, SP 800-38D block conversion -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPort

open Arm64 Arm64.Obj
open AeadNoLeaksFw (lo hi revD lo_append hi_append)

/-- Byte `j` (little-endian) of `v`. -/
abbrev byte {w : Nat} (v : BitVec w) (j : Nat) : BitVec 8 := v.extractLsb' (8 * j) 8

theorem eq_of_bytes {w : Nat} {v u : BitVec w} (h : ∀ j, 8 * j < w → byte v j = byte u j) : v = u := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) (h (i / 8) (by omega))
  simp only [byte, BitVec.getLsbD_extractLsb'] at this
  have e : 8 * (i / 8) + i % 8 = i := by omega
  simpa [show i % 8 < 8 by omega, e] using this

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

theorem extract_self8 (b : BitVec 8) : b.extractLsb' 0 8 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

end ChachaPolyPort

end
end

section
section
/-! # Memory facts for the HChaCha20 proof: 8-byte cells, word reads, the output bytes -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK0.Hc

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl

theorem cell_write {m : Memory} {a : BitVec 64} {F : SepProp} (h : m ⊨ memRegion a 8 ∗ F)
    (w : BitVec 64) : m.canWrite a 8 = true ∧ m.write64 a w ⊨ (a ↦₆₄ w) ∗ F := by
  have h' := sat_sep_mono h (memRegion_entails_bytes a 8 (by decide))
  rw [sepExists_sepConj] at h'
  obtain ⟨bs, hb⟩ := sat_sepExists.mp h'
  rw [sepConj_assoc] at hb
  obtain ⟨hl, hb⟩ := sat_pure_sep.mp hb
  have w1 := sat_write64' hb 0 (by omega) w
  have z0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero _
  rw [z0] at w1
  have e : splice bs 0 (unpack64 w) = unpack64 w := by
    simp [splice, List.drop_of_length_le (show bs.length ≤ 8 by omega)]
  rw [e, ← pointsTo64_eq_bytes] at w1
  exact w1

theorem pair_write {m : Memory} {a b : BitVec 64} {F : SepProp}
    (h : m ⊨ memRegion a 8 ∗ memRegion b 8 ∗ F) (x y : BitVec 64) :
    m.canWrite a 8 = true ∧ m.canWrite b 8 = true ∧
      (m.write64 a x).write64 b y ⊨ (a ↦₆₄ x) ∗ (b ↦₆₄ y) ∗ F := by
  have c1 := cell_write h x
  have h' : m ⊨ memRegion b 8 ∗ memRegion a 8 ∗ F := Satisfies.of_eq h (by ac_rfl)
  have c2 := (cell_write h' y).1
  have c3 := cell_write (Satisfies.of_eq c1.2 (Q := memRegion b 8 ∗ (a ↦₆₄ x) ∗ F) (by ac_rfl)) y
  refine ⟨c1.1, ?_, Satisfies.of_eq c3.2 (by ac_rfl)⟩
  exact c2

theorem cell_canWrite4 {m : Memory} {a : BitVec 64} {F : SepProp} (h : m ⊨ memRegion a 8 ∗ F) :
    m.canWrite a 4 = true ∧ m.canWrite (a + 4#64) 4 = true := by
  have h' := sat_sep_mono h (memRegion_entails_bytes a 8 (by decide))
  rw [sepExists_sepConj] at h'
  obtain ⟨bs, hb⟩ := sat_sepExists.mp h'
  rw [sepConj_assoc] at hb
  obtain ⟨hl, hb⟩ := sat_pure_sep.mp hb
  refine ⟨canWrite_of fun i hi => (sat_bytes_read hb i (by omega)).2.1,
    canWrite_of fun i hi => ?_⟩
  have := (sat_bytes_read hb (4 + i) (by omega)).2.1
  rwa [← add_add_ofNat] at this

theorem out_write {m : Memory} {a : BitVec 64} {F : SepProp} (h : m ⊨ memRegion a 8 ∗ F)
    (x y : BitVec 32) :
    m.canWrite a 4 = true ∧ m.canWrite (a + 4#64) 4 = true ∧
      (m.write32 a x).write32 (a + 4#64) y ⊨ (a ↦₆₄ (y ++ x)) ∗ F := by
  obtain ⟨c1, c2⟩ := cell_canWrite4 h
  refine ⟨c1, c2, ?_⟩
  rw [write32_pair]
  exact (cell_write h _).2

theorem pair_read {m : Memory} {a b x y : BitVec 64} {F : SepProp}
    (h : m ⊨ (a ↦₆₄ x) ∗ (b ↦₆₄ y) ∗ F) :
    m.read64 a = x ∧ m.canRead a 8 = true ∧ m.read64 b = y ∧ m.canRead b 8 = true := by
  have h1 := sat64_read h
  have h2 := sat64_read (Satisfies.of_eq h (Q := (b ↦₆₄ y) ∗ (a ↦₆₄ x) ∗ F) (by ac_rfl))
  exact ⟨h1.1, h1.2.1, h2.1, h2.2.1⟩

theorem open32 (a : BitVec 64) : memRegion a 32 ⊢
    memRegion a 8 ∗ memRegion (a + 8#64) 8 ∗ memRegion (a + 16#64) 8 ∗ memRegion (a + 24#64) 8 := by
  intro h hh
  have h1 := memRegion_split a 8 24 (by norm_num) h hh
  have h2 := sepConj_mono (Entails.refl _) (memRegion_split _ 8 16 (by norm_num)) h h1
  have h3 := sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (memRegion_split _ 8 8 (by norm_num))) h h2
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h3
  exact h3

theorem open48 (a : BitVec 64) : memRegion a 48 ⊢
    memRegion a 8 ∗ memRegion (a + 8#64) 8 ∗ memRegion (a + 16#64) 8 ∗ memRegion (a + 24#64) 8 ∗
      memRegion (a + 32#64) 8 ∗ memRegion (a + 40#64) 8 := by
  intro h hh
  have h1 := memRegion_split a 8 40 (by norm_num) h hh
  have h2 := sepConj_mono (Entails.refl _) (memRegion_split _ 8 32 (by norm_num)) h h1
  have h3 := sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (memRegion_split _ 8 24 (by norm_num))) h h2
  have h4 := sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono
    (Entails.refl _) (memRegion_split _ 8 16 (by norm_num)))) h h3
  have h5 := sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono
    (Entails.refl _) (sepConj_mono (Entails.refl _) (memRegion_split _ 8 8 (by norm_num))))) h h4
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h5
  exact h5

theorem cells4_bytes (a v0 v1 v2 v3 : BitVec 64) :
    ((a ↦₆₄ v0) ∗ ((a + 8#64) ↦₆₄ v1) ∗ ((a + 16#64) ↦₆₄ v2) ∗ ((a + 24#64) ↦₆₄ v3)) =
      (a ↦ₛ (unpack64 v0 ++ unpack64 v1 ++ unpack64 v2 ++ unpack64 v3)) := by
  simp only [List.append_assoc, pointsToBytes_append, unpack64_length,
    pointsTo64_eq_bytes, BitVec.add_assoc, BitVec.reduceAdd]

theorem cells6_close (a v0 v1 v2 v3 v4 v5 : BitVec 64) :
    ((a ↦₆₄ v0) ∗ ((a + 8#64) ↦₆₄ v1) ∗ ((a + 16#64) ↦₆₄ v2) ∗ ((a + 24#64) ↦₆₄ v3) ∗
      ((a + 32#64) ↦₆₄ v4) ∗ ((a + 40#64) ↦₆₄ v5)) ⊢ memRegion a 48 := by
  have e : ((a ↦₆₄ v0) ∗ ((a + 8#64) ↦₆₄ v1) ∗ ((a + 16#64) ↦₆₄ v2) ∗ ((a + 24#64) ↦₆₄ v3) ∗
      ((a + 32#64) ↦₆₄ v4) ∗ ((a + 40#64) ↦₆₄ v5)) =
      (a ↦ₛ (unpack64 v0 ++ unpack64 v1 ++ unpack64 v2 ++ unpack64 v3 ++ unpack64 v4 ++
        unpack64 v5)) := by
    simp only [List.append_assoc, pointsToBytes_append, unpack64_length,
      pointsTo64_eq_bytes, BitVec.add_assoc, BitVec.reduceAdd]
  rw [e]
  have h := bytes_entails_memRegion a (unpack64 v0 ++ unpack64 v1 ++ unpack64 v2 ++ unpack64 v3 ++
    unpack64 v4 ++ unpack64 v5)
  simpa using h

theorem read32_leWord {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (i : Nat) (hi : 4 * i + 4 ≤ bs.length) :
    m.read32 (a + BitVec.ofNat 64 (4 * i)) = leWord bs i := by
  apply ChachaPolyPort.eq_of_bytes
  intro j hj
  simp only [ChachaPolyPort.byte]
  rw [read32_of h (4 * i) hi j (by omega)]
  have g0 : bs[4 * i]! = bs[4 * i] := by simp [show 4 * i < bs.length by omega]
  have g1 : bs[4 * i + 1]! = bs[4 * i + 1] := by simp [show 4 * i + 1 < bs.length by omega]
  have g2 : bs[4 * i + 2]! = bs[4 * i + 2] := by simp [show 4 * i + 2 < bs.length by omega]
  have g3 : bs[4 * i + 3]! = bs[4 * i + 3] := by simp [show 4 * i + 3 < bs.length by omega]
  simp only [leWord, g0, g1, g2, g3, BitVec.append_eq]
  have hj4 : j < 4 := by omega
  open ChachaPolyPort in
  interval_cases j
  · rw [byte_append_lo _ _ _ (by decide), byte_append_lo _ _ _ (by decide),
      byte_append_lo _ _ _ (by decide)]; exact (extract_self8 _).symm
  · rw [byte_append_lo _ _ _ (by decide), byte_append_lo _ _ _ (by decide),
      byte_append_hi _ _ _ (by decide)]; exact (extract_self8 _).symm
  · rw [byte_append_lo _ _ _ (by decide), byte_append_hi _ _ _ (by decide)]
    exact (extract_self8 _).symm
  · rw [byte_append_hi _ _ _ (by decide)]; exact (extract_self8 _).symm

theorem unpack64_pair (x y : BitVec 32) : unpack64 (y ++ x) = serialize [x, y] := by
  simp only [unpack64, serialize, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, List.singleton_append]
  have h : ∀ k : Nat, k < 4 → (y ++ x).extractLsb' (32 + 8 * k) 8 = y.extractLsb' (8 * k) 8 := by
    intro k hk
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [show ¬ 32 + 8 * k + i < 32 by omega, hi]; congr 1; omega
  have h' : ∀ k : Nat, k < 4 → (y ++ x).extractLsb' (8 * k) 8 = x.extractLsb' (8 * k) 8 := by
    intro k hk
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [show 8 * k + i < 32 by omega, hi]
  have e0 := h' 0 (by decide); have e1 := h' 1 (by decide); have e2 := h' 2 (by decide)
  have e3 := h' 3 (by decide)
  have f0 := h 0 (by decide); have f1 := h 1 (by decide); have f2 := h 2 (by decide)
  have f3 := h 3 (by decide)
  norm_num at e0 e1 e2 e3 f0 f1 f2 f3
  simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul]
  rw [e0, e1, e2, e3, f0, f1, f2, f3]

theorem serialize_append (a b : List (BitVec 32)) : serialize (a ++ b) = serialize a ++ serialize b := by
  simp [serialize, List.flatMap_append]

theorem foldl_range_iterate {α : Type} (f : α → α) : ∀ (n : Nat) (x : α),
    (List.range n).foldl (fun st _ => f st) x = f^[n] x
  | 0, x => rfl
  | n + 1, x => by
    rw [List.range_succ, List.foldl_append, foldl_range_iterate f n x, Function.iterate_succ_apply']
    rfl

theorem cc_loop : ∀ j < 10, ConditionHolds .CC
    (cmpFlags (BitVec.ofNat 64 (2 * j) - 2#64 + BitVec.ofNat 64 2) 18) = decide (j + 1 < 10) := by
  decide +kernel

end AeadNoLeaksK0.Hc

end
end

section
section
/-! # The HChaCha20 round loop (offsets 4068–4460): ten double rounds -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK0.Hc

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl

/-- The sixteen state words held in the registers `hcRegs`. -/
def hcSt (r : BitVec 5 → BitVec 64) : List (BitVec 32) :=
  hcRegs.map fun i => lo32 (r (BitVec.ofNat 5 i))

theorem hc_facts : ∃ σ, run i_hcBody SSt.init = some σ ∧
    hcRegs.map σ.x = (symInner (hcRegs.map W.var)).map RV.w ∧
    σ.x 8 = RV.x (.addI (.init 8) 2) ∧ σ.f = some (.addI (.init 8) 2, 18) ∧
    (∀ i ∈ hcKeep, σ.x i = RV.x (.init i)) ∧ (∀ i < 32, σ.v i = SSt.init.v i) := by
  have h := hcCheck_ok
  unfold hcCheck at h
  split at h
  · rename_i σ hσ
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    exact ⟨σ, hσ, h1, h2, h3, h4, fun i hi => h5 i hi⟩
  · simp at h

theorem toNat_ofNat5' (i : Nat) (h : i < 32) : (BitVec.ofNat 5 i).toNat = i := by
  simp [Nat.mod_eq_of_lt h]

theorem ofNat5_ne31 (i : Nat) (h : i < 31) : BitVec.ofNat 5 i ≠ 31#5 := by
  intro e
  have := congrArg BitVec.toNat e
  simp [Nat.mod_eq_of_lt (show i < 32 by omega)] at this; omega

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
  {s0 : State} {Q : State → Prop}

/-- One pass of the loop body (98 instructions): a double round on the state registers, `x8 += 2`,
the flags of `cmp x8, #18`, the registers `hcKeep` and the vectors unchanged. -/
theorem hc_body (hP : bsslAeadLib.Placeable pl) (hcpu : CpuHas cbits cpu) (hrun : s0.status = .Running)
    (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128)
    (hCL : (P pl ex).CodeLoaded m)
    (K : ∀ (r' : BitVec 5 → BitVec 64) (ps' : PState), hcSt r' = innerBlock (hcSt r) →
      r' 8#5 = r 8#5 + BitVec.ofNat 64 2 → ps' = cmpFlags (r 8#5 + BitVec.ofNat 64 2) 18 →
      (∀ i ∈ hcKeep, r' (BitVec.ofNat 5 i) = r (BitVec.ofNat 5 i)) →
      Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 4460) r' sp ps' m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 4068) r sp ps m v) Q := by
  obtain ⟨σ, hσ, h1, h2, h3, h4, h5⟩ := hc_facts
  refine reach_run (g := gOf r) (gv := gvOf v) (g64 := g64Of r) (fun i => rfl) i_hcBody s0 _ r sp ps
    m v SSt.init σ hσ (agree_init r v ps) (gate_of_ok hcpu g_hcBody) hrun
    (fetch_block hP sl_hcBody d_hcBody (by decide) (by decide) r_hcBody hCL) ?_
  intro r' v' ps' ha
  have ev : v' = v := by
    funext i
    rw [ha.v i, h5 _ i.isLt]
    simp [SSt.init, V4.den, W.den, gvOf, ofLanes_lane]
  rw [ev]
  rw [show i_hcBody.length = 98 from rfl, pc_add]
  have hx : ∀ i, i < 31 → r' (BitVec.ofNat 5 i) = (σ.x i).den (gOf r) (gvOf v) (g64Of r) := by
    intro i hi
    rw [ha.x _ (ofNat5_ne31 i hi), toNat_ofNat5' i (by omega)]
  refine K r' ps' ?_ ?_ ?_ ?_
  · have e1 : hcSt r' = (hcRegs.map σ.x).map fun e => lo32 (e.den (gOf r) (gvOf v) (g64Of r)) := by
      unfold hcSt
      rw [List.map_map]
      apply List.map_congr_left
      intro i hi
      simp only [hcRegs, List.mem_cons, List.not_mem_nil, or_false] at hi
      have hi31 : i < 31 := by omega
      simp only [Function.comp]
      rw [hx i hi31]
    rw [e1, h1, List.map_map]
    have e2 : ((fun e : RV => lo32 (e.den (gOf r) (gvOf v) (g64Of r))) ∘ RV.w) = W.den (gOf r) (gvOf v) := by
      funext e; simp [RV.den, lo32_w32]
    rw [e2, den_symInner _ _ _ (by rfl), List.map_map]
    rfl
  · have e := hx 8 (by decide)
    rw [h2] at e
    simpa [RV.den, X.den, g64Of] using e
  · have e := ha.f _ _ h3
    simp only [X.den, g64Of] at e
    exact e
  · intro i hi
    have hi' : i < 31 := by
      simp only [hcKeep, List.mem_cons, List.not_mem_nil, or_false] at hi; omega
    rw [hx i hi', h4 i hi]; rfl

theorem two_step (j : Nat) :
    BitVec.ofNat 64 (2 * j) - 2#64 + BitVec.ofNat 64 2 = BitVec.ofNat 64 (2 * (j + 1)) - 2#64 := by
  rw [show 2 * (j + 1) = 2 * j + 2 by omega, BitVec.ofNat_add]
  rw [BitVec.sub_add_comm]

theorem hc_loop (hP : bsslAeadLib.Placeable pl) (hcpu : CpuHas cbits cpu) (hrun : s0.status = .Running)
    (sp : BitVec 64) (m : Memory) (v : BitVec 5 → BitVec 128) (hCL : (P pl ex).CodeLoaded m)
    (st0 : List (BitVec 32)) (r0 : BitVec 5 → BitVec 64)
    (K : ∀ (r' : BitVec 5 → BitVec 64) (ps' : PState), hcSt r' = innerBlock^[10] st0 →
      (∀ i ∈ hcKeep, r' (BitVec.ofNat 5 i) = r0 (BitVec.ofNat 5 i)) →
      Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 4464) r' sp ps' m v) Q) :
    ∀ (n j : Nat) (r : BitVec 5 → BitVec 64) (ps : PState), n + j = 10 → 0 < n →
      hcSt r = innerBlock^[j] st0 → r 8#5 = BitVec.ofNat 64 (2 * j) - 2#64 →
      (∀ i ∈ hcKeep, r (BitVec.ofNat 5 i) = r0 (BitVec.ofNat 5 i)) →
      Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 4068) r sp ps m v) Q := by
  have hfE := fetch_block hP sl_hcEpi d_hcEpi (by decide) (by decide) r_hcEpi hCL
  intro n
  induction n with
  | zero => intro j r ps _ h; omega
  | succ n ih =>
    intro j r ps hnj _ hst h8 hk
    refine hc_body hP hcpu hrun r sp ps m v hCL fun r' ps' e1 e2 e3 e4 => ?_
    have f0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4460) =
        some (.bCond .CC 0xfffffffffffffe78#64) := by
      have := hfE 0 (by decide)
      simpa [i_hcEpi] using this
    refine Reach.mk hrun f0 ?_
    rw [ex_bcond, e3, h8, cc_loop j (by omega)]
    have hst' : hcSt r' = innerBlock^[j + 1] st0 := by
      rw [e1, hst, Function.iterate_succ_apply']
    have h8' : r' 8#5 = BitVec.ofNat 64 (2 * (j + 1)) - 2#64 := by rw [e2, h8, two_step]
    have hk' : ∀ i ∈ hcKeep, r' (BitVec.ofNat 5 i) = r0 (BitVec.ofNat 5 i) :=
      fun i hi => (e4 i hi).trans (hk i hi)
    by_cases hj : j + 1 < 10
    · simp only [hj, decide_true, if_true]
      rw [show pl.base + BitVec.ofNat 64 4460 + 0xfffffffffffffe78#64 = pl.base + BitVec.ofNat 64 4068 by
        rw [BitVec.add_assoc]; rfl]
      exact ih (j + 1) r' _ (by omega) (by omega) hst' h8' hk'
    · simp only [hj, decide_false]
      rw [pc4]
      have : j + 1 = 10 := by omega
      rw [this] at hst'
      exact K r' _ hst' hk'
end

end AeadNoLeaksK0.Hc

end
end

section
section
/-! # `CRYPTO_hchacha20` (text offset 3996) meets `hchachaSpec 48` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK0.Hc

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl

theorem fr_hc : fr "CRYPTO_hchacha20" = 48 := by decide +kernel

theorem negF : -(48#64 : BitVec 64) = 0xffffffffffffffd0#64 := by decide

theorem fF (s : BitVec 64) : s + 0xffffffffffffffd0#64 = s - 48#64 := by
  rw [BitVec.sub_eq_add_neg, negF]

theorem fetch_at {pl : Placement} {ex : String → Option (State → State)} {m : Memory} {F : Nat}
    {is : List Instr}
    (hf : ∀ (k : Nat) (h : k < is.length),
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 F + BitVec.ofNat 64 (4 * k)) = some is[k])
    (k N : Nat) {i : Instr} (hk : is[k]? = some i) (hN : F + 4 * k = N) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 N) = some i := by
  obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.mp hk
  rw [← hN, ← pc_add, ← e]
  exact hf k h

set_option maxHeartbeats 4000000 in
theorem hchacha_ok : internalOkAll hchachaSym (fun _ _ => (hchachaSpec (fr "CRYPTO_hchacha20")).keepsTrace) := by
  refine internalOkAll_of 3996 (by decide +kernel) (by decide +kernel)
    (codeOkAll_of fun cpu env ex g R s0 he => ?_)
  obtain ⟨hE, hpc, hrun, hpre, hal, hCL⟩ := he
  have hP : bsslAeadLib.Placeable env.pl := hE.2.1
  have hcpu : CpuHas cbits cpu := cpuHas_of hE.1
  obtain ⟨ro1, ro2, key, nonce⟩ := g
  simp only [hchachaSpec, Spec.keepsTrace, fr_hc] at hpre ⊢
  generalize hX0 : s0.readReg64 .x0 = X0 at hpre ⊢
  generalize hX1 : s0.readReg64 .x1 = X1 at hpre ⊢
  generalize hX2 : s0.readReg64 .x2 = X2 at hpre ⊢
  generalize hL : Lent env.pl ∗ R = L at hpre ⊢
  have e0 : s0.regs.regs 0#5 = X0 := by rw [← hX0]; exact (readGpr_eq s0 0#5 (by decide)).symm
  have e1 : s0.regs.regs 1#5 = X1 := by rw [← hX1]; exact (readGpr_eq s0 1#5 (by decide)).symm
  have e2 : s0.regs.regs 2#5 = X2 := by rw [← hX2]; exact (readGpr_eq s0 2#5 (by decide)).symm
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨⟨hkl, hnl⟩, hpre⟩ := hpre
  rw [show frame s0 48 = memRegion (s0.sp - 48#64) 48 from rfl] at hpre
  have halF := al16_sub s0.sp 48 (by decide) (by decide) hal
  generalize hF : s0.sp - 48#64 = F at hpre halF
  have hm0 : s0.mem ⊨ (memRegion F 8 ∗ memRegion (F + 8#64) 8 ∗ memRegion (F + 16#64) 8 ∗
      memRegion (F + 24#64) 8 ∗ memRegion (F + 32#64) 8 ∗ memRegion (F + 40#64) 8) ∗
      (memRegion X0 8 ∗ memRegion (X0 + 8#64) 8 ∗ memRegion (X0 + 16#64) 8 ∗
        memRegion (X0 + 24#64) 8) ∗ bytesIn ro1 X1 key ∗ bytesIn ro2 X2 nonce ∗ L := by
    have h1 := Satisfies.of_eq hpre (Q := memRegion F 48 ∗ memRegion X0 32 ∗ bytesIn ro1 X1 key ∗
      bytesIn ro2 X2 nonce ∗ L) (by ac_rfl)
    have h2 := sat_sep_mono h1 (open48 F)
    have h3 := sat_sep_mono (Satisfies.of_eq h2 (Q := memRegion X0 32 ∗
      (memRegion F 8 ∗ memRegion (F + 8#64) 8 ∗ memRegion (F + 16#64) 8 ∗
      memRegion (F + 24#64) 8 ∗ memRegion (F + 32#64) 8 ∗ memRegion (F + 40#64) 8) ∗
      bytesIn ro1 X1 key ∗ bytesIn ro2 X2 nonce ∗ L) (by ac_rfl)) (open32 X0)
    exact Satisfies.of_eq h3 (by ac_rfl)
  have hs : s0 = mkS s0 (env.pl.base + BitVec.ofNat 64 3996) s0.regs.regs s0.sp s0.pstate s0.mem
      s0.vregs.regs := by rw [← hpc]; exact (mkS_self s0).symm
  refine Reach.congr hs.symm ?_
  -- 3996: stp x24, x23, [sp, #-48]!
  obtain ⟨w1, w2, hm1⟩ := pair_write (Satisfies.of_eq hm0 (Q := memRegion F 8 ∗ memRegion (F + 8#64) 8 ∗
      (memRegion (F + 16#64) 8 ∗ memRegion (F + 24#64) 8 ∗ memRegion (F + 32#64) 8 ∗
        memRegion (F + 40#64) 8) ∗ (memRegion X0 8 ∗ memRegion (X0 + 8#64) 8 ∗ memRegion (X0 + 16#64) 8 ∗
        memRegion (X0 + 24#64) 8) ∗ bytesIn ro1 X1 key ∗ bytesIn ro2 X2 nonce ∗ L) (by ac_rfl))
    (s0.regs.regs 24#5) (s0.regs.regs 23#5)
  refine Reach.mkC hrun hCL (fetch_at (fetch_block hP sl_hcPro d_hcPro (by decide) (by decide) r_hcPro hCL)
    0 3996 rfl rfl) fun hCL1 => ?_
  have ex1 := ex_stp64_pre_sp (svc := evalSvc (P env.pl ex).svc) (s0 := s0)
    (pc := env.pl.base + BitVec.ofNat 64 3996) (r := s0.regs.regs) (ps := s0.pstate)
    (v := s0.vregs.regs) 24#5 23#5 (by decide) (by decide) _ hal (by rw [fF, hF]; exact w1)
    (by rw [fF, hF]; exact w2)
  rw [fF, hF] at ex1
  rw [ex1, pc4]
  rw [ex1] at hCL1
  simp only [mkS_mem] at hCL1
  generalize hm1e : (s0.mem.write64 F (s0.regs.regs 24#5)).write64 (F + 8#64) (s0.regs.regs 23#5) = m1
    at hm1 hCL1 ⊢
  have rk : Readable m1 X1 key := readable_of_bytesIn (ro := ro1)
    (Satisfies.of_eq hm1 (Q := bytesIn ro1 X1 key ∗ ((F ↦₆₄ s0.regs.regs 24#5) ∗
      ((F + 8#64) ↦₆₄ s0.regs.regs 23#5) ∗ (memRegion (F + 16#64) 8 ∗ memRegion (F + 24#64) 8 ∗
        memRegion (F + 32#64) 8 ∗ memRegion (F + 40#64) 8) ∗ (memRegion X0 8 ∗ memRegion (X0 + 8#64) 8 ∗
        memRegion (X0 + 16#64) 8 ∗ memRegion (X0 + 24#64) 8) ∗ bytesIn ro2 X2 nonce ∗ L)) (by ac_rfl))
  have rn : Readable m1 X2 nonce := readable_of_bytesIn (ro := ro2)
    (Satisfies.of_eq hm1 (Q := bytesIn ro2 X2 nonce ∗ ((F ↦₆₄ s0.regs.regs 24#5) ∗
      ((F + 8#64) ↦₆₄ s0.regs.regs 23#5) ∗ (memRegion (F + 16#64) 8 ∗ memRegion (F + 24#64) 8 ∗
        memRegion (F + 32#64) 8 ∗ memRegion (F + 40#64) 8) ∗ (memRegion X0 8 ∗ memRegion (X0 + 8#64) 8 ∗
        memRegion (X0 + 16#64) 8 ∗ memRegion (X0 + 24#64) 8) ∗ bytesIn ro1 X1 key ∗ L)) (by ac_rfl))
  have fP := fetch_block hP sl_hcPro d_hcPro (by decide) (by decide) r_hcPro hCL1
  have ck : ∀ o : Nat, o + 4 ≤ 32 → m1.canRead (X1 + BitVec.ofNat 64 o) 4 = true :=
    fun o h => canRead_slice rk o 4 (by omega)
  have cn : ∀ o : Nat, o + 4 ≤ 16 → m1.canRead (X2 + BitVec.ofNat 64 o) 4 = true :=
    fun o h => canRead_slice rn o 4 (by omega)
  -- 4000..4020: the key and nonce words
  refine Reach.mk hrun (fetch_at fP 1 4000 rfl rfl) ?_
  rw [ex_ldpw_gpr 13#5 9#5 1#5 (by decide) (by decide) (by decide) _ (by rw [e1]; exact ck 0 (by omega))
    (by rw [e1]; rw [BitVec.add_assoc]; exact ck 4 (by omega)), pc4]
  refine Reach.mk hrun (fetch_at fP 2 4004 rfl rfl) ?_
  rw [ex_ldpw_gpr 10#5 15#5 1#5 (by decide) (by decide) (by decide) _
    (by simp (disch := decide) only [upd_ne]; rw [e1]; exact ck 8 (by omega))
    (by simp (disch := decide) only [upd_ne]; rw [e1]; rw [BitVec.add_assoc]; exact ck 12 (by omega)), pc4]
  refine Reach.mk hrun (fetch_at fP 3 4008 rfl rfl) ?_
  rw [ex_ldpw_gpr 11#5 16#5 1#5 (by decide) (by decide) (by decide) _
    (by simp (disch := decide) only [upd_ne]; rw [e1]; exact ck 16 (by omega))
    (by simp (disch := decide) only [upd_ne]; rw [e1]; rw [BitVec.add_assoc]; exact ck 20 (by omega)), pc4]
  refine Reach.mk hrun (fetch_at fP 4 4012 rfl rfl) ?_
  rw [ex_ldpw_gpr 12#5 14#5 1#5 (by decide) (by decide) (by decide) _
    (by simp (disch := decide) only [upd_ne]; rw [e1]; exact ck 24 (by omega))
    (by simp (disch := decide) only [upd_ne]; rw [e1]; rw [BitVec.add_assoc]; exact ck 28 (by omega)), pc4]
  refine Reach.mk hrun (fetch_at fP 5 4016 rfl rfl) ?_
  rw [ex_ldpw_gpr 3#5 4#5 2#5 (by decide) (by decide) (by decide) _
    (by simp (disch := decide) only [upd_ne]; rw [e2]; exact cn 0 (by omega))
    (by simp (disch := decide) only [upd_ne]; rw [e2]; rw [BitVec.add_assoc]; exact cn 4 (by omega)), pc4]
  refine Reach.mk hrun (fetch_at fP 6 4020 rfl rfl) ?_
  rw [ex_ldpw_gpr 5#5 18#5 2#5 (by decide) (by decide) (by decide) _
    (by simp (disch := decide) only [upd_ne]; rw [e2]; exact cn 8 (by omega))
    (by simp (disch := decide) only [upd_ne]; rw [e2]; rw [BitVec.add_assoc]; exact cn 12 (by omega)), pc4]
  -- 4024..4056: the constants, x8 = -2
  refine Reach.mk hrun (fetch_at fP 7 4024 rfl rfl) ?_
  rw [ex_movz32 17#5 (by decide), pc4]
  refine Reach.mk hrun (fetch_at fP 8 4028 rfl rfl) ?_
  rw [ex_movz32 1#5 (by decide), pc4]
  refine Reach.mk hrun (fetch_at fP 9 4032 rfl rfl) ?_
  rw [ex_movz32 2#5 (by decide), pc4]
  refine Reach.mk hrun (fetch_at fP 10 4036 rfl rfl) ?_
  rw [ex_movz32 6#5 (by decide), pc4]
  refine Reach.mk hrun (fetch_at fP 11 4040 rfl rfl) ?_
  rw [ex_movk32_16 17#5 (by decide), pc4]
  refine Reach.mk hrun (fetch_at fP 12 4044 rfl rfl) ?_
  rw [ex_movk32_16 1#5 (by decide), pc4]
  refine Reach.mk hrun (fetch_at fP 13 4048 rfl rfl) ?_
  rw [ex_movk32_16 2#5 (by decide), pc4]
  refine Reach.mk hrun (fetch_at fP 14 4052 rfl rfl) ?_
  rw [ex_movk32_16 6#5 (by decide), pc4]
  refine Reach.mk hrun (fetch_at fP 15 4056 rfl rfl) ?_
  rw [ex_movn64 8#5 (by decide), pc4]
  -- 4060, 4064: save x22, x21, x20, x19
  obtain ⟨w3, w4, hm2⟩ := pair_write (Satisfies.of_eq hm1 (Q := memRegion (F + 16#64) 8 ∗
      memRegion (F + 24#64) 8 ∗ ((F ↦₆₄ s0.regs.regs 24#5) ∗ ((F + 8#64) ↦₆₄ s0.regs.regs 23#5) ∗
        memRegion (F + 32#64) 8 ∗ memRegion (F + 40#64) 8 ∗ (memRegion X0 8 ∗ memRegion (X0 + 8#64) 8 ∗
        memRegion (X0 + 16#64) 8 ∗ memRegion (X0 + 24#64) 8) ∗ bytesIn ro1 X1 key ∗
        bytesIn ro2 X2 nonce ∗ L)) (by ac_rfl)) (s0.regs.regs 22#5) (s0.regs.regs 21#5)
  have a24 : F + 16#64 + 8#64 = F + 24#64 := by rw [BitVec.add_assoc]; rfl
  have a40 : F + 32#64 + 8#64 = F + 40#64 := by rw [BitVec.add_assoc]; rfl
  refine Reach.mkC hrun hCL1 (fetch_at fP 16 4060 rfl rfl) fun hCL2 => ?_
  rw [ex_stp64_sp 22#5 21#5 (by decide) (by decide) _ halF w3 (by rw [a24]; exact w4)] at hCL2 ⊢
  rw [pc4]
  simp (disch := decide) only [upd_ne, mkS_mem] at hCL2 ⊢
  rw [a24] at hCL2 ⊢
  generalize hm2e : (m1.write64 (F + 16#64) (s0.regs.regs 22#5)).write64 (F + 24#64)
    (s0.regs.regs 21#5) = m2 at hm2 hCL2 ⊢
  obtain ⟨w5, w6, hm3⟩ := pair_write (Satisfies.of_eq hm2 (Q := memRegion (F + 32#64) 8 ∗
      memRegion (F + 40#64) 8 ∗ ((F ↦₆₄ s0.regs.regs 24#5) ∗ ((F + 8#64) ↦₆₄ s0.regs.regs 23#5) ∗
        ((F + 16#64) ↦₆₄ s0.regs.regs 22#5) ∗ ((F + 24#64) ↦₆₄ s0.regs.regs 21#5) ∗
        (memRegion X0 8 ∗ memRegion (X0 + 8#64) 8 ∗
        memRegion (X0 + 16#64) 8 ∗ memRegion (X0 + 24#64) 8) ∗ bytesIn ro1 X1 key ∗
        bytesIn ro2 X2 nonce ∗ L)) (by ac_rfl)) (s0.regs.regs 20#5) (s0.regs.regs 19#5)
  have fP2 := fetch_block hP sl_hcPro d_hcPro (by decide) (by decide) r_hcPro hCL2
  refine Reach.mkC hrun hCL2 (fetch_at fP2 17 4064 rfl rfl) fun hCL3 => ?_
  rw [ex_stp64_sp 20#5 19#5 (by decide) (by decide) _ halF w5 (by rw [a40]; exact w6)] at hCL3 ⊢
  rw [pc4]
  simp (disch := decide) only [upd_ne, mkS_mem] at hCL3 ⊢
  rw [a40] at hCL3 ⊢
  generalize hm3e : (m2.write64 (F + 32#64) (s0.regs.regs 20#5)).write64 (F + 40#64)
    (s0.regs.regs 19#5) = m3 at hm3 hCL3 ⊢
  have rdk : ∀ i, i < 8 → m1.read32 (X1 + BitVec.ofNat 64 (4 * i)) = leWord key i :=
    fun i h => read32_leWord rk i (by omega)
  have rdn : ∀ i, i < 4 → m1.read32 (X2 + BitVec.ofNat 64 (4 * i)) = leWord nonce i :=
    fun i h => read32_leWord rn i (by omega)
  have k0 : m1.read32 X1 = leWord key 0 := by simpa using rdk 0 (by omega)
  have n0 : m1.read32 X2 = leWord nonce 0 := by simpa using rdn 0 (by omega)
  have k1 : m1.read32 (X1 + 4#64) = leWord key 1 := rdk 1 (by omega)
  have k2 : m1.read32 (X1 + 8#64) = leWord key 2 := rdk 2 (by omega)
  have k3 : m1.read32 (X1 + 12#64) = leWord key 3 := rdk 3 (by omega)
  have k4 : m1.read32 (X1 + 16#64) = leWord key 4 := rdk 4 (by omega)
  have k5 : m1.read32 (X1 + 20#64) = leWord key 5 := rdk 5 (by omega)
  have k6 : m1.read32 (X1 + 24#64) = leWord key 6 := rdk 6 (by omega)
  have k7 : m1.read32 (X1 + 28#64) = leWord key 7 := rdk 7 (by omega)
  have n1 : m1.read32 (X2 + 4#64) = leWord nonce 1 := rdn 1 (by omega)
  have n2 : m1.read32 (X2 + 8#64) = leWord nonce 2 := rdn 2 (by omega)
  have n3 : m1.read32 (X2 + 12#64) = leWord nonce 3 := rdn 3 (by omega)
  refine hc_loop hP hcpu hrun F m3 s0.vregs.regs hCL3 (constants ++ leWords key 8 ++ leWords nonce 4)
    _ ?K 10 0 _ _ rfl (by decide) ?st ?r8 (fun _ _ => rfl)
  case st =>
    simp only [hcSt, hcRegs, List.map_cons, List.map_nil, Function.iterate_zero_apply]
    simp (disch := decide) only [upd_ne, upd_same]
    rw [e1, e2]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, lo32_w32]
    rw [k0, n0, k1, k2, k3, k4, k5, k6, k7, n1, n2, n3]
    simp only [constants, leWords, List.range_succ, List.range_zero, List.map_append, List.map_cons,
      List.map_nil, List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq, and_true]
    decide
  case r8 =>
    simp (disch := decide) only [upd_ne, upd_same]
    decide
  case K =>
    intro r' ps' hst hk
    have hk' : ∀ i ∈ hcKeep, r' (BitVec.ofNat 5 i) = s0.regs.regs (BitVec.ofNat 5 i) := by
      intro i hi
      rw [hk i hi]
      simp only [hcKeep, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [upd_ne]
    have q0 : r' 0#5 = X0 := by rw [hk' 0 (by decide)]; exact e0
    have q30 : r' 30#5 = s0.regs.regs 30#5 := hk' 30 (by decide)
    have fE := fetch_block hP sl_hcEpi d_hcEpi (by decide) (by decide) r_hcEpi hCL3
    -- 4464: ldp x20, x19, [sp, #0x20]
    have pr1 := pair_read hm3
    refine Reach.mk hrun (fetch_at fE 1 4464 rfl rfl) ?_
    rw [ex_ldp64_sp 20#5 19#5 (by decide) (by decide) _ halF pr1.2.1 (by rw [a40]; exact pr1.2.2.2),
      a40, pr1.1, pr1.2.2.1, pc4]
    -- 4468: stp w6, w2, [x0]
    have o1 := out_write (Satisfies.of_eq hm3 (Q := memRegion X0 8 ∗ ((F + 32#64) ↦₆₄ s0.regs.regs 20#5) ∗
      ((F + 40#64) ↦₆₄ s0.regs.regs 19#5) ∗ (F ↦₆₄ s0.regs.regs 24#5) ∗ ((F + 8#64) ↦₆₄ s0.regs.regs 23#5) ∗
      ((F + 16#64) ↦₆₄ s0.regs.regs 22#5) ∗ ((F + 24#64) ↦₆₄ s0.regs.regs 21#5) ∗
      memRegion (X0 + 8#64) 8 ∗ memRegion (X0 + 16#64) 8 ∗ memRegion (X0 + 24#64) 8 ∗
      bytesIn ro1 X1 key ∗ bytesIn ro2 X2 nonce ∗ L) (by ac_rfl)) (lo32 (r' 6#5)) (lo32 (r' 2#5))
    refine Reach.mkC hrun hCL3 (fetch_at fE 2 4468 rfl rfl) fun hCL4 => ?_
    rw [ex_stpw_gpr 6#5 2#5 0#5 (by decide) (by decide) (by decide) _
      (by simp (disch := decide) only [upd_ne]; rw [q0, BitVec.add_zero]; exact o1.1)
      (by simp (disch := decide) only [upd_ne]; rw [q0, BitVec.add_zero]; exact o1.2.1)] at hCL4 ⊢
    rw [pc4]
    simp (disch := decide) only [upd_ne, mkS_mem] at hCL4 ⊢
    rw [q0, BitVec.add_zero] at hCL4 ⊢
    generalize hm4e : (m3.write32 X0 (lo32 (r' 6#5))).write32 (X0 + 4#64) (lo32 (r' 2#5)) = m4
      at o1 hCL4 ⊢
    have hm4 := o1.2.2
    -- 4472: ldp x22, x21, [sp, #0x10]
    have pr2 := pair_read (Satisfies.of_eq hm4 (Q := ((F + 16#64) ↦₆₄ s0.regs.regs 22#5) ∗
      ((F + 24#64) ↦₆₄ s0.regs.regs 21#5) ∗ (X0 ↦₆₄ (lo32 (r' 2#5) ++ lo32 (r' 6#5))) ∗ (F ↦₆₄ s0.regs.regs 24#5) ∗ ((F + 8#64) ↦₆₄ s0.regs.regs 23#5) ∗
      ((F + 32#64) ↦₆₄ s0.regs.regs 20#5) ∗ ((F + 40#64) ↦₆₄ s0.regs.regs 19#5) ∗
      memRegion (X0 + 8#64) 8 ∗ memRegion (X0 + 16#64) 8 ∗ memRegion (X0 + 24#64) 8 ∗ bytesIn ro1 X1 key ∗ bytesIn ro2 X2 nonce ∗ L) (by ac_rfl))
    have fE4 := fetch_block hP sl_hcEpi d_hcEpi (by decide) (by decide) r_hcEpi hCL4
    refine Reach.mk hrun (fetch_at fE4 3 4472 rfl rfl) ?_
    rw [ex_ldp64_sp 22#5 21#5 (by decide) (by decide) _ halF pr2.2.1 (by rw [a24]; exact pr2.2.2.2),
      a24, pr2.1, pr2.2.2.1, pc4]
    -- 4476: stp w1, w17, [x0, #8]
    have o2 := out_write (Satisfies.of_eq hm4 (Q := memRegion (X0 + 8#64) 8 ∗ ((X0 ↦₆₄ (lo32 (r' 2#5) ++ lo32 (r' 6#5))) ∗ (F ↦₆₄ s0.regs.regs 24#5) ∗ ((F + 8#64) ↦₆₄ s0.regs.regs 23#5) ∗ ((F + 16#64) ↦₆₄ s0.regs.regs 22#5) ∗ ((F + 24#64) ↦₆₄ s0.regs.regs 21#5) ∗ ((F + 32#64) ↦₆₄ s0.regs.regs 20#5) ∗ ((F + 40#64) ↦₆₄ s0.regs.regs 19#5) ∗
      memRegion (X0 + 16#64) 8 ∗ memRegion (X0 + 24#64) 8 ∗ bytesIn ro1 X1 key ∗ bytesIn ro2 X2 nonce ∗ L)) (by ac_rfl))
      (lo32 (r' 1#5)) (lo32 (r' 17#5))
    refine Reach.mkC hrun hCL4 (fetch_at fE4 4 4476 rfl rfl) fun hCL5 => ?_
    rw [ex_stpw_gpr 1#5 17#5 0#5 (by decide) (by decide) (by decide) _
      (by simp (disch := decide) only [upd_ne]; rw [q0]; exact o2.1)
      (by simp (disch := decide) only [upd_ne]; rw [q0]; exact o2.2.1)] at hCL5 ⊢
    rw [pc4]
    simp (disch := decide) only [upd_ne, mkS_mem] at hCL5 ⊢
    rw [q0] at hCL5 ⊢
    generalize hm5e : (m4.write32 (X0 + 8#64) (lo32 (r' 1#5))).write32 (X0 + 8#64 + 4#64)
      (lo32 (r' 17#5)) = m5 at o2 hCL5 ⊢
    have hm5 := o2.2.2
    -- 4480: stp w3, w4, [x0, #0x10]
    have o3 := out_write (Satisfies.of_eq hm5 (Q := memRegion (X0 + 16#64) 8 ∗ (((X0 + 8#64) ↦₆₄ (lo32 (r' 17#5) ++ lo32 (r' 1#5))) ∗ (X0 ↦₆₄ (lo32 (r' 2#5) ++ lo32 (r' 6#5))) ∗ (F ↦₆₄ s0.regs.regs 24#5) ∗ ((F + 8#64) ↦₆₄ s0.regs.regs 23#5) ∗ ((F + 16#64) ↦₆₄ s0.regs.regs 22#5) ∗ ((F + 24#64) ↦₆₄ s0.regs.regs 21#5) ∗ ((F + 32#64) ↦₆₄ s0.regs.regs 20#5) ∗ ((F + 40#64) ↦₆₄ s0.regs.regs 19#5) ∗
      memRegion (X0 + 24#64) 8 ∗ bytesIn ro1 X1 key ∗ bytesIn ro2 X2 nonce ∗ L)) (by ac_rfl)) (lo32 (r' 3#5)) (lo32 (r' 4#5))
    have fE5 := fetch_block hP sl_hcEpi d_hcEpi (by decide) (by decide) r_hcEpi hCL5
    refine Reach.mkC hrun hCL5 (fetch_at fE5 5 4480 rfl rfl) fun hCL6 => ?_
    rw [ex_stpw_gpr 3#5 4#5 0#5 (by decide) (by decide) (by decide) _
      (by simp (disch := decide) only [upd_ne]; rw [q0]; exact o3.1)
      (by simp (disch := decide) only [upd_ne]; rw [q0]; exact o3.2.1)] at hCL6 ⊢
    rw [pc4]
    simp (disch := decide) only [upd_ne, mkS_mem] at hCL6 ⊢
    rw [q0] at hCL6 ⊢
    generalize hm6e : (m5.write32 (X0 + 16#64) (lo32 (r' 3#5))).write32 (X0 + 16#64 + 4#64)
      (lo32 (r' 4#5)) = m6 at o3 hCL6 ⊢
    have hm6 := o3.2.2
    -- 4484: stp w5, w18, [x0, #0x18]
    have o4 := out_write (Satisfies.of_eq hm6 (Q := memRegion (X0 + 24#64) 8 ∗ (((X0 + 16#64) ↦₆₄ (lo32 (r' 4#5) ++ lo32 (r' 3#5))) ∗ ((X0 + 8#64) ↦₆₄ (lo32 (r' 17#5) ++ lo32 (r' 1#5))) ∗ (X0 ↦₆₄ (lo32 (r' 2#5) ++ lo32 (r' 6#5))) ∗ (F ↦₆₄ s0.regs.regs 24#5) ∗ ((F + 8#64) ↦₆₄ s0.regs.regs 23#5) ∗ ((F + 16#64) ↦₆₄ s0.regs.regs 22#5) ∗ ((F + 24#64) ↦₆₄ s0.regs.regs 21#5) ∗ ((F + 32#64) ↦₆₄ s0.regs.regs 20#5) ∗ ((F + 40#64) ↦₆₄ s0.regs.regs 19#5) ∗
      bytesIn ro1 X1 key ∗ bytesIn ro2 X2 nonce ∗ L)) (by ac_rfl)) (lo32 (r' 5#5)) (lo32 (r' 18#5))
    have fE6 := fetch_block hP sl_hcEpi d_hcEpi (by decide) (by decide) r_hcEpi hCL6
    refine Reach.mkC hrun hCL6 (fetch_at fE6 6 4484 rfl rfl) fun hCL7 => ?_
    rw [ex_stpw_gpr 5#5 18#5 0#5 (by decide) (by decide) (by decide) _
      (by simp (disch := decide) only [upd_ne]; rw [q0]; exact o4.1)
      (by simp (disch := decide) only [upd_ne]; rw [q0]; exact o4.2.1)] at hCL7 ⊢
    rw [pc4]
    simp (disch := decide) only [upd_ne, mkS_mem] at hCL7 ⊢
    rw [q0] at hCL7 ⊢
    generalize hm7e : (m6.write32 (X0 + 24#64) (lo32 (r' 5#5))).write32 (X0 + 24#64 + 4#64)
      (lo32 (r' 18#5)) = m7 at o4 hCL7 ⊢
    have hm7 := o4.2.2
    -- 4488: ldp x24, x23, [sp], #0x30
    have pr3 := pair_read (Satisfies.of_eq hm7 (Q := (F ↦₆₄ s0.regs.regs 24#5) ∗
      ((F + 8#64) ↦₆₄ s0.regs.regs 23#5) ∗ (((X0 + 24#64) ↦₆₄ (lo32 (r' 18#5) ++ lo32 (r' 5#5))) ∗ ((X0 + 16#64) ↦₆₄ (lo32 (r' 4#5) ++ lo32 (r' 3#5))) ∗ ((X0 + 8#64) ↦₆₄ (lo32 (r' 17#5) ++ lo32 (r' 1#5))) ∗ (X0 ↦₆₄ (lo32 (r' 2#5) ++ lo32 (r' 6#5))) ∗ ((F + 16#64) ↦₆₄ s0.regs.regs 22#5) ∗
      ((F + 24#64) ↦₆₄ s0.regs.regs 21#5) ∗ ((F + 32#64) ↦₆₄ s0.regs.regs 20#5) ∗
      ((F + 40#64) ↦₆₄ s0.regs.regs 19#5) ∗ bytesIn ro1 X1 key ∗ bytesIn ro2 X2 nonce ∗ L)) (by ac_rfl))
    have fE7 := fetch_block hP sl_hcEpi d_hcEpi (by decide) (by decide) r_hcEpi hCL7
    refine Reach.mk hrun (fetch_at fE7 7 4488 rfl rfl) ?_
    rw [ex_ldp64_post_sp 24#5 23#5 (by decide) (by decide) _ halF pr3.2.1 pr3.2.2.2, pr3.1, pr3.2.2.1, pc4]
    -- 4492: ret
    refine Reach.mk hrun (fetch_at fE7 8 4492 rfl rfl) ?_
    rw [ex_ret]
    have hsp : F + 48#64 = s0.sp := by rw [← hF]; exact BitVec.sub_add_cancel _ _
    rw [hsp]
    refine Reach.done (done_of_mkS (s1 := s0) hrun ?_ rfl ?_ (fun _ _ _ => rfl) ?_)
    · simp (disch := decide) only [upd_ne]; exact q30
    · intro k h1 h2
      obtain ⟨n, hn, rfl⟩ : ∃ n, n < 32 ∧ k = BitVec.ofNat 5 n := ⟨k.toNat, k.isLt, by simp⟩
      rw [toNat_ofNat5' n hn] at h1 h2
      interval_cases n <;>
        first
        | (simp (disch := decide) only [upd_ne, upd_same]; done)
        | (simp (disch := decide) only [upd_ne]; exact hk' _ (by decide))
    · have hout : hchacha20 key nonce = (unpack64 (lo32 (r' 2#5) ++ lo32 (r' 6#5)) ++ unpack64 (lo32 (r' 17#5) ++ lo32 (r' 1#5)) ++ unpack64 (lo32 (r' 4#5) ++ lo32 (r' 3#5)) ++ unpack64 (lo32 (r' 18#5) ++ lo32 (r' 5#5))) := by
        simp only [hchacha20, foldl_range_iterate]
        rw [← hst, unpack64_pair, unpack64_pair, unpack64_pair, unpack64_pair,
          ← serialize_append, ← serialize_append, ← serialize_append]
        simp [hcSt, hcRegs]
      dsimp only
      rw [sepConj_assoc, sat_pure_sep]
      refine ⟨rfl, ?_⟩
      rw [hX0, hX1, hX2, hL, show frame s0 48 = memRegion F 48 by rw [← hF], hout]
      have h1 := Satisfies.of_eq hm7 (Q := ((X0 ↦₆₄ (lo32 (r' 2#5) ++ lo32 (r' 6#5))) ∗ ((X0 + 8#64) ↦₆₄ (lo32 (r' 17#5) ++ lo32 (r' 1#5))) ∗ ((X0 + 16#64) ↦₆₄ (lo32 (r' 4#5) ++ lo32 (r' 3#5))) ∗ ((X0 + 24#64) ↦₆₄ (lo32 (r' 18#5) ++ lo32 (r' 5#5)))) ∗ ((F ↦₆₄ s0.regs.regs 24#5) ∗ ((F + 8#64) ↦₆₄ s0.regs.regs 23#5) ∗ ((F + 16#64) ↦₆₄ s0.regs.regs 22#5) ∗ ((F + 24#64) ↦₆₄ s0.regs.regs 21#5) ∗ ((F + 32#64) ↦₆₄ s0.regs.regs 20#5) ∗ ((F + 40#64) ↦₆₄ s0.regs.regs 19#5)) ∗ bytesIn ro1 X1 key ∗ bytesIn ro2 X2 nonce ∗ L) (by ac_rfl)
      rw [cells4_bytes] at h1
      have h2 := sat_sep_mono (Satisfies.of_eq h1 (Q := ((F ↦₆₄ s0.regs.regs 24#5) ∗ ((F + 8#64) ↦₆₄ s0.regs.regs 23#5) ∗ ((F + 16#64) ↦₆₄ s0.regs.regs 22#5) ∗ ((F + 24#64) ↦₆₄ s0.regs.regs 21#5) ∗ ((F + 32#64) ↦₆₄ s0.regs.regs 20#5) ∗ ((F + 40#64) ↦₆₄ s0.regs.regs 19#5)) ∗ (X0 ↦ₛ (unpack64 (lo32 (r' 2#5) ++ lo32 (r' 6#5)) ++ unpack64 (lo32 (r' 17#5) ++ lo32 (r' 1#5)) ++ unpack64 (lo32 (r' 4#5) ++ lo32 (r' 3#5)) ++ unpack64 (lo32 (r' 18#5) ++ lo32 (r' 5#5)))) ∗ bytesIn ro1 X1 key ∗ bytesIn ro2 X2 nonce ∗ L) (by ac_rfl))
        (cells6_close F _ _ _ _ _ _)
      exact Satisfies.of_eq h2 (by ac_rfl)

end AeadNoLeaksK0.Hc

theorem AeadNoLeaksBoringssl.internalOkAll_CRYPTO_hchacha20_dev :
    AeadNoLeaksBoringssl.internalOkAll ChachaPolyBoringsslV2.hchachaSym
      (fun _ _ => (ChachaPolyBoringsslV2.hchachaSpec (AeadNoLeaksBoringssl.fr "CRYPTO_hchacha20")).keepsTrace) :=
  AeadNoLeaksK0.Hc.hchacha_ok

end
end

section
open AeadNoLeaksBoringssl
open ChachaPolyBoringsslV2 (hchachaSym hchachaSpec)
open AeadNoLeaksBoringssl

theorem solution :
    internalOkAll hchachaSym (fun _ _ => (hchachaSpec (fr "CRYPTO_hchacha20")).keepsTrace) := by
  apply AeadNoLeaksBoringssl.internalOkAll_CRYPTO_hchacha20_dev <;> assumption

end
