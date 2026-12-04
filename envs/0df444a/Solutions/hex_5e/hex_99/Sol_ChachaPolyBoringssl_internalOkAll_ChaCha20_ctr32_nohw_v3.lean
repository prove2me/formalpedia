-- Prove2me | solution 1 for ChachaPolyBoringssl.internalOkAll_ChaCha20_ctr32_nohw_v3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T18:52:50.58105+00:00
-- url     : https://prove2.me/submissions/282814d8-8fa4-430d-a905-0766b65c9810

import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Mathlib.Data.List.Induction
import Definitions.hex_05.hex_06.Def_ChachaPolyBoringssl_Ctr32Lent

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
end

section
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

theorem ex_stp64_gpr (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5)
    (off : BitVec 64) (hw1 : m.canWrite (r n + off) 8 = true)
    (hw2 : m.canWrite (r n + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 (.gpr a) (.gpr b) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps
        ((m.write64 (r n + off) (r a)).write64 (r n + off + 8#64) (r b)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw1, hw2, ha, hb, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_ldp64_post_sp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hr1 : m.canRead sp 8 = true)
    (hr2 : m.canRead (sp + 8#64) 8 = true) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.PostIndex .sp off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a (m.read64 sp)) b (m.read64 (sp + 8#64)))
        (sp + off) ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hr1, hr2, ha, hb,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldp64_gpr (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5)
    (off : BitVec 64) (hr1 : m.canRead (r n + off) 8 = true)
    (hr2 : m.canRead (r n + off + 8#64) 8 = true) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.Offset (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a (m.read64 (r n + off))) b (m.read64 (r n + off + 8#64)))
        sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr1, hr2, ha, hb, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_strb_reg (t n k : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (hw : m.canWrite (r n + r k) 1 = true) :
    execInstWithSvc svc (.str .B8 (.gpr t) (.RegOffset (.gpr n) (.gpr k) .UXTX 0))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write8 (r n + r k) ((r t).truncate 8)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, extendVal, hw, ht, hn,
    hk, Memory.writeSized, AddrMode.baseReg]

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

theorem ex_add_shift (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (sh : ShiftType) (amt : Nat) :
    execInstWithSvc svc (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) sh amt)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + shift64 (r k) sh amt)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, awc_false_fst, hd, hn,
    hk]

theorem ex_bitfield (op : BitfieldOp) (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (immr imms : Nat) :
    execInstWithSvc svc (.bitfield .W64 op (.gpr d) (.gpr n) immr imms) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (evalBitfield .W64 op (r d) (r n) immr imms)) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn]

theorem ex_bcond (c : CondCode) (off : BitVec 64) :
    execInstWithSvc svc (.bCond c off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if ConditionHolds c ps then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : ConditionHolds c ps <;> simp [execInstWithSvc, h]

theorem ex_nop :
    execInstWithSvc svc .nop (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_ret :
    execInstWithSvc svc (.ret (.gpr 30#5)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r 30#5) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_ldrb_reg (t n k : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (hr : m.canRead (r n + r k) 1 = true) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.RegOffset (.gpr n) (.gpr k) .UXTX 0))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read8 (r n + r k)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, extendVal, hr, ht,
    hn, hk, Memory.readSized, AddrMode.baseReg, State.writeReg]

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

end ChachaPoly2Fw

end
end

section
section
/-! # 32-bit integer instruction lemmas on abstract states (the ChaCha rounds) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw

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

end ChachaPoly2Chacha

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

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw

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

end ChachaPoly2Chacha

end
end

section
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

end ChachaPoly2Fw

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

end ChachaPoly2Fw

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

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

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

end ChachaPoly2Chacha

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

namespace ChachaPoly2Chacha

open ChachaPolyBoringssl ChachaPolyBoringsslV2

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

end ChachaPoly2Chacha

end
end

section
section
set_option maxRecDepth 100000
namespace ChachaPoly2Chacha
open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

def w_nhBody : List (BitVec 32) := [
  0xd1000484#32,
  0x0b0900a5#32,
  0x0b0a00c6#32,
  0x0b0b00e7#32,
  0x0b0c0108#32,
  0x4a050231#32,
  0x4a060273#32,
  0x4a070294#32,
  0x4a0802b5#32,
  0x13914231#32,
  0x13934273#32,
  0x13944294#32,
  0x139542b5#32,
  0x0b1101ad#32,
  0x0b1301ce#32,
  0x0b1401ef#32,
  0x0b150210#32,
  0x4a0d0129#32,
  0x4a0e014a#32,
  0x4a0f016b#32,
  0x4a10018c#32,
  0x13895129#32,
  0x138a514a#32,
  0x138b516b#32,
  0x138c518c#32,
  0x0b0900a5#32,
  0x0b0a00c6#32,
  0x0b0b00e7#32,
  0x0b0c0108#32,
  0x4a050231#32,
  0x4a060273#32,
  0x4a070294#32,
  0x4a0802b5#32,
  0x13916231#32,
  0x13936273#32,
  0x13946294#32,
  0x139562b5#32,
  0x0b1101ad#32,
  0x0b1301ce#32,
  0x0b1401ef#32,
  0x0b150210#32,
  0x4a0d0129#32,
  0x4a0e014a#32,
  0x4a0f016b#32,
  0x4a10018c#32,
  0x13896529#32,
  0x138a654a#32,
  0x138b656b#32,
  0x138c658c#32,
  0x0b0a00a5#32,
  0x0b0b00c6#32,
  0x0b0c00e7#32,
  0x0b090108#32,
  0x4a0502b5#32,
  0x4a060231#32,
  0x4a070273#32,
  0x4a080294#32,
  0x139542b5#32,
  0x13914231#32,
  0x13934273#32,
  0x13944294#32,
  0x0b1501ef#32,
  0x0b110210#32,
  0x0b1301ad#32,
  0x0b1401ce#32,
  0x4a0f014a#32,
  0x4a10016b#32,
  0x4a0d018c#32,
  0x4a0e0129#32,
  0x138a514a#32,
  0x138b516b#32,
  0x138c518c#32,
  0x13895129#32,
  0x0b0a00a5#32,
  0x0b0b00c6#32,
  0x0b0c00e7#32,
  0x0b090108#32,
  0x4a0502b5#32,
  0x4a060231#32,
  0x4a070273#32,
  0x4a080294#32,
  0x139562b5#32,
  0x13916231#32,
  0x13936273#32,
  0x13946294#32,
  0x0b1501ef#32,
  0x0b110210#32,
  0x0b1301ad#32,
  0x0b1401ce#32,
  0x4a0f014a#32,
  0x4a10016b#32,
  0x4a0d018c#32,
  0x4a0e0129#32,
  0x138a654a#32,
  0x138b656b#32,
  0x138c658c#32,
  0x13896529#32]

theorem sl_nhBody : Slice 21984 w_nhBody := by unfold Slice w_nhBody; decide +kernel

def i_nhBody : List Instr := [
  Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x04#5) 0x001#12 false,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x06#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x07#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) 16,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) 16,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) 16,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) 16,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x11#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x14#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x15#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 20,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) 20,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) 20,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 20,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x06#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x07#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) 24,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) 24,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) 24,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) 24,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x11#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x14#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x15#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 25,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) 25,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) 25,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 25,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x06#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x07#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) 16,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) 16,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) 16,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) 16,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x15#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x11#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x14#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) 20,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) 20,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 20,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 20,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x06#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x07#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) 24,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) 24,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) 24,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) 24,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x15#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x11#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x14#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) 25,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) 25,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 25,
  Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 25]

theorem d_nhBody : w_nhBody.map decode = i_nhBody.map some := by decide +kernel

theorem r_nhBody : (bsslAeadText.relocs.all fun r => decide (r.off < 21984 ∨ 21984 + 4 * w_nhBody.length ≤ r.off)) = true := by decide +kernel

theorem g_nhBody : gateOk i_nhBody = true := by decide +kernel

/-- The state words of `ChaCha20_ctr32_nohw`'s rounds, in state order. -/
def nhRegs : List Nat := [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21]

/-- Registers the round body leaves alone. -/
def nhKeep : List Nat := [0, 1, 2, 3, 18, 22, 23, 24, 25, 26, 27, 28, 29, 30]

def nhCheck : Bool :=
  match run i_nhBody SSt.init with
  | some σ => (nhRegs.map σ.x) == (symInner (nhRegs.map W.var)).map RV.w &&
      σ.x 4 == RV.x (.subI (.init 4) 1) && σ.f == none &&
      nhKeep.all (fun i => σ.x i == RV.x (.init i)) &&
      (List.range 32).all (fun i => σ.v i == SSt.init.v i)
  | none => false

set_option maxHeartbeats 0 in
theorem nhCheck_ok : nhCheck = true := by decide +kernel

end ChachaPoly2Chacha

end
end

section
section
set_option maxRecDepth 100000
namespace ChachaPoly2Chacha
open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

def w_nhA0 : List (BitVec 32) := [
  0xa9ba7bfd#32,
  0x910003fd#32]

theorem sl_nhA0 : Slice 21856 w_nhA0 := by unfold Slice w_nhA0; decide +kernel

def i_nhA0 : List Instr := [
  Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xffffffffffffffa0#64),
  Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.sp) 0x000#12 false]

theorem d_nhA0 : w_nhA0.map decode = i_nhA0.map some := by decide +kernel

theorem r_nhA0 : (bsslAeadText.relocs.all fun r => decide (r.off < 21856 ∨ 21856 + 4 * w_nhA0.length ≤ r.off)) = true := by decide +kernel

def w_nhA : List (BitVec 32) := [
  0xa90153f3#32,
  0xa9025bf5#32,
  0xa90363f7#32,
  0xa9046bf9#32,
  0xa90573fb#32,
  0xd10103ff#32,
  0xa9405cb6#32,
  0xa9406478#32,
  0xa9416c7a#32,
  0xa940789c#32,
  0x2a1603e5#32,
  0xd360fec6#32,
  0x2a1703e7#32,
  0xd360fee8#32,
  0x2a1803e9#32,
  0xd360ff0a#32,
  0x2a1903eb#32,
  0xd360ff2c#32,
  0x2a1a03ed#32,
  0xd360ff4e#32,
  0x2a1b03ef#32,
  0xd360ff70#32,
  0x2a1c03f1#32,
  0xd360ff93#32,
  0x2a1e03f4#32,
  0xd360ffd5#32,
  0xd2800144#32,
  0xf1010042#32]

theorem sl_nhA : Slice 21872 w_nhA := by unfold Slice w_nhA; decide +kernel

def i_nhA : List Instr := [
  Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x14#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64),
  Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x16#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64),
  Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x18#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000030#64),
  Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x19#5) (Arm64.Reg.gpr 0x1a#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000040#64),
  Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x1b#5) (Arm64.Reg.gpr 0x1c#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000050#64),
  Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.sp) (Arm64.Reg.sp) 0x040#12 false,
  Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x17#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x05#5) 0x0000000000000000#64),
  Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x19#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000000#64),
  Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x1a#5) (Arm64.Reg.gpr 0x1b#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000010#64),
  Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x1c#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x04#5) 0x0000000000000000#64),
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x16#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x16#5) 32 63,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x17#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x17#5) 32 63,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x18#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x18#5) 32 63,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x19#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x19#5) 32 63,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x1a#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x1a#5) 32 63,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x1b#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x1b#5) 32 63,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x1c#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x1c#5) 32 63,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x1e#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x1e#5) 32 63,
  Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x04#5) 0x000a#16 0,
  Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x02#5) 0x040#12 false]

theorem d_nhA : w_nhA.map decode = i_nhA.map some := by decide +kernel

theorem r_nhA : (bsslAeadText.relocs.all fun r => decide (r.off < 21872 ∨ 21872 + 4 * w_nhA.length ≤ r.off)) = true := by decide +kernel

def w_nhB : List (BitVec 32) := [
  0xb5fff3e4#32,
  0x0b1600a5#32,
  0x8b5680c6#32,
  0x0b1700e7#32,
  0x8b578108#32,
  0x0b180129#32,
  0x8b58814a#32,
  0x0b19016b#32,
  0x8b59818c#32,
  0x0b1a01ad#32,
  0x8b5a81ce#32,
  0x0b1b01ef#32,
  0x8b5b8210#32,
  0x0b1c0231#32,
  0x8b5c8273#32,
  0x0b1e0294#32,
  0x8b5e82b5#32,
  0x540004c3#32,
  0x8b0680a5#32,
  0x8b0880e7#32,
  0xa9402026#32,
  0x8b0a8129#32,
  0x8b0c816b#32,
  0xa941302a#32,
  0x8b0e81ad#32,
  0x8b1081ef#32,
  0xa942402e#32,
  0x8b138231#32,
  0x8b158294#32,
  0xa9435433#32,
  0x91010021#32,
  0xca0600a5#32,
  0xca0800e7#32,
  0xca0a0129#32,
  0xca0c016b#32,
  0xca0e01ad#32,
  0xca1001ef#32,
  0xca130231#32,
  0xca150294#32,
  0xa9001c05#32,
  0x9100079c#32,
  0xa9012c09#32,
  0xa9023c0d#32,
  0xa9035011#32,
  0x91010000#32,
  0x54ffec08#32,
  0xa94153b3#32,
  0x910103ff#32,
  0xa9425bb5#32,
  0xa94363b7#32,
  0xa9446bb9#32,
  0xa94573bb#32,
  0xa8c67bfd#32,
  0xd65f03c0#32,
  0xd503201f#32,
  0x91010042#32,
  0xd1000400#32,
  0x8b020021#32,
  0x8b020000#32,
  0x8b2263e4#32,
  0xcb0203e2#32,
  0x8b0680a5#32,
  0x8b0880e7#32,
  0x8b0a8129#32,
  0x8b0c816b#32,
  0x8b0e81ad#32,
  0x8b1081ef#32,
  0x8b138231#32,
  0x8b158294#32,
  0xa9001fe5#32,
  0xa9012fe9#32,
  0xa9023fed#32,
  0xa90353f1#32,
  0x3862682a#32,
  0x3862688b#32,
  0x91000442#32,
  0x4a0b014a#32,
  0x3822680a#32,
  0xb5ffff62#32,
  0xa9007fff#32,
  0xa9017fff#32,
  0xa9027fff#32,
  0xa9037fff#32,
  0xa94153b3#32,
  0x910103ff#32,
  0xa9425bb5#32,
  0xa94363b7#32,
  0xa9446bb9#32,
  0xa94573bb#32,
  0xa8c67bfd#32,
  0xd65f03c0#32,
  0xd503201f#32,
  0xd503201f#32,
  0xd503201f#32,
  0xd503201f#32]

theorem sl_nhB : Slice 22372 w_nhB := by unfold Slice w_nhB; decide +kernel

def i_nhB : List Instr := [
  Arm64.Instr.cbz (Arm64.RegWidth.W64) true (Arm64.Reg.gpr 0x04#5) 0xfffffffffffffe7c#64,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x16#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x16#5) (Arm64.ShiftType.LSR) 32,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x17#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x17#5) (Arm64.ShiftType.LSR) 32,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x18#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x18#5) (Arm64.ShiftType.LSR) 32,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x19#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x19#5) (Arm64.ShiftType.LSR) 32,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x1a#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x1a#5) (Arm64.ShiftType.LSR) 32,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x1b#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x1b#5) (Arm64.ShiftType.LSR) 32,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x1c#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x1c#5) (Arm64.ShiftType.LSR) 32,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.ShiftType.LSR) 32,
  Arm64.Instr.bCond (Arm64.CondCode.CC) 0x0000000000000098#64,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x06#5) (Arm64.ShiftType.LSL) 32,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 32,
  Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x08#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x01#5) 0x0000000000000000#64),
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 32,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.ShiftType.LSL) 32,
  Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x01#5) 0x0000000000000010#64),
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 32,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSL) 32,
  Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x10#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x01#5) 0x0000000000000020#64),
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 32,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x15#5) (Arm64.ShiftType.LSL) 32,
  Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x15#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x01#5) 0x0000000000000030#64),
  Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x040#12 false,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x06#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x15#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x07#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x00#5) 0x0000000000000000#64),
  Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1c#5) (Arm64.Reg.gpr 0x1c#5) 0x001#12 false,
  Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64),
  Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64),
  Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x14#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x00#5) 0x0000000000000030#64),
  Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x00#5) 0x040#12 false,
  Arm64.Instr.bCond (Arm64.CondCode.HI) 0xfffffffffffffd80#64,
  Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x14#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x1d#5) 0x0000000000000010#64),
  Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.sp) (Arm64.Reg.sp) 0x040#12 false,
  Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x16#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x1d#5) 0x0000000000000020#64),
  Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x18#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x1d#5) 0x0000000000000030#64),
  Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x19#5) (Arm64.Reg.gpr 0x1a#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x1d#5) 0x0000000000000040#64),
  Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x1b#5) (Arm64.Reg.gpr 0x1c#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x1d#5) 0x0000000000000050#64),
  Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000060#64),
  Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5),
  Arm64.Instr.nop,
  Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x02#5) 0x040#12 false,
  Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x00#5) 0x001#12 false,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x02#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x02#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubExt (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.sp) (Arm64.Reg.gpr 0x02#5) (Arm64.ExtendType.UXTX) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x06#5) (Arm64.ShiftType.LSL) 32,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 32,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 32,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.ShiftType.LSL) 32,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 32,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSL) 32,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 32,
  Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x15#5) (Arm64.ShiftType.LSL) 32,
  Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x07#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000000#64),
  Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64),
  Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64),
  Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x14#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000030#64),
  Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.B8) false (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.RegOffset (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x02#5) (Arm64.ExtendType.UXTX) 0),
  Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.B8) false (Arm64.Reg.gpr 0x0b#5) (Arm64.AddrMode.RegOffset (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x02#5) (Arm64.ExtendType.UXTX) 0),
  Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x02#5) 0x001#12 false,
  Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0,
  Arm64.Instr.str (Arm64.MemWidth.B8) (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.RegOffset (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x02#5) (Arm64.ExtendType.UXTX) 0),
  Arm64.Instr.cbz (Arm64.RegWidth.W64) true (Arm64.Reg.gpr 0x02#5) 0xffffffffffffffec#64,
  Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000000#64),
  Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64),
  Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64),
  Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000030#64),
  Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x14#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x1d#5) 0x0000000000000010#64),
  Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.sp) (Arm64.Reg.sp) 0x040#12 false,
  Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x16#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x1d#5) 0x0000000000000020#64),
  Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x18#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x1d#5) 0x0000000000000030#64),
  Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x19#5) (Arm64.Reg.gpr 0x1a#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x1d#5) 0x0000000000000040#64),
  Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x1b#5) (Arm64.Reg.gpr 0x1c#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x1d#5) 0x0000000000000050#64),
  Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000060#64),
  Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5),
  Arm64.Instr.nop,
  Arm64.Instr.nop,
  Arm64.Instr.nop,
  Arm64.Instr.nop]

theorem d_nhB : w_nhB.map decode = i_nhB.map some := by decide +kernel

theorem r_nhB : (bsslAeadText.relocs.all fun r => decide (r.off < 22372 ∨ 22372 + 4 * w_nhB.length ≤ r.off)) = true := by decide +kernel

end ChachaPoly2Chacha

end
end

section
section
set_option maxRecDepth 100000
namespace ChachaPoly2Chacha
open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

end ChachaPoly2Chacha

end
end

section
section
set_option maxRecDepth 100000
namespace ChachaPoly2Chacha
open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

end ChachaPoly2Chacha

end
end

section
section
/-! # Word loads and stores, `movk`, `movn` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

end exec

end ChachaPoly2Chacha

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

end ChachaPoly2Fw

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

/-- The target of a relocation against an external symbol with addend `0`. -/
theorem target_extern {pl : Placement} {r : RelocEntry} {sym : String} (hs : r.sym = sym)
    (ha : r.addend = 0) (hx : lookup sym T.symbols = none) : T.target pl r = pl.ρ sym := by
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

end ChachaPoly2Fw

end
end

section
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
end

section
section
/-! # Bytes of 128-bit values: memory loads, byte reversal, SP 800-38D block conversion -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPort

open Arm64 Arm64.Obj
open ChachaPoly2Fw (lo hi revD lo_append hi_append)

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

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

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

end ChachaPoly2Chacha

end
end

section
section
/-! # The HChaCha20 round loop (offsets 4068–4460): ten double rounds -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem toNat_ofNat5' (i : Nat) (h : i < 32) : (BitVec.ofNat 5 i).toNat = i := by
  simp [Nat.mod_eq_of_lt h]

theorem ofNat5_ne31 (i : Nat) (h : i < 31) : BitVec.ofNat 5 i ≠ 31#5 := by
  intro e
  have := congrArg BitVec.toNat e
  simp [Nat.mod_eq_of_lt (show i < 32 by omega)] at this; omega

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
  {s0 : State} {Q : State → Prop}

end

end ChachaPoly2Chacha

end
end

section
section
/-! # More integer instruction lemmas (`ChaCha20_ctr32_nohw`): `mov w`, `lsr #32`, 64-bit `eor`,
`add` with a shifted register, `cbnz`, `ldrb`/`strb` with a register offset -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_movw (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) .xzr (.gpr n) .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (w32 (lo32 (r n)))) sp ps m v := by
  have e : ∀ a : BitVec 64, ((0#64 ||| (a.truncate 32).zeroExtend 64 : BitVec 64).truncate 32).zeroExtend 64 =
      w32 (lo32 a) := by
    intro a; apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h : i < 32 <;> simp [BitVec.truncate_eq_setWidth, h]
  rw [← e]
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, State.readReg32, shiftVal,
    shift32, hd, hn]

theorem ex_lsr32 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 32 63) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n >>> 32)) sp ps m v := by
  rw [ex_bitfield .UBFM d n hd hn 32 63]
  congr 2

theorem ex_eorx (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W64 .EOR (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n ^^^ r k)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, shiftVal, shift64, hd, hn, hk]

theorem ex_cbnz (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W64 true (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if r t = 0#64 then pc + 4#64 else pc + off) r sp ps m v := by
  by_cases h : r t = 0#64 <;> simp [execInstWithSvc, State.readReg, ht, h]

end exec

end ChachaPoly2Chacha

end
end

section
section
/-! # Stack-pointer arithmetic, `add xd, sp, xk`, `neg`, `stp xzr, xzr` (`ChaCha20_ctr32_nohw`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_addsp (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD .sp .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r (sp + imm.zeroExtend 64) ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst]

theorem ex_subsp (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUB .sp .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r (sp - imm.zeroExtend 64) ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub]

theorem ex_add_ext_sp (d k : BitVec 5) (hd : d ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubExt .W64 .ADD (.gpr d) .sp (.gpr k) .UXTX 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (sp + r k)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd, hk, extendVal]

theorem ex_neg (d k : BitVec 5) (hd : d ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUB (.gpr d) .xzr (.gpr k) .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (-r k)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub, shiftVal, shift64, hd, hk]

theorem ex_stp_zero_sp (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hw1 : m.canWrite (sp + off) 8 = true)
    (hw2 : m.canWrite (sp + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 .xzr .xzr (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps ((m.write64 (sp + off) 0#64).write64 (sp + off + 8#64) 0#64) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw1, hw2,
    Memory.writeSized, AddrMode.baseReg]

end exec

end ChachaPoly2Chacha

end
end

section
section
/-! # The round loop of `ChaCha20_ctr32_nohw` (offsets 21984–22372): ten double rounds -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

/-- The sixteen state words held in the registers `nhRegs`. -/
def nhSt (r : BitVec 5 → BitVec 64) : List (BitVec 32) :=
  nhRegs.map fun i => lo32 (r (BitVec.ofNat 5 i))

theorem nh_facts : ∃ σ, run i_nhBody SSt.init = some σ ∧
    nhRegs.map σ.x = (symInner (nhRegs.map W.var)).map RV.w ∧
    σ.x 4 = RV.x (.subI (.init 4) 1) ∧ σ.f = none ∧
    (∀ i ∈ nhKeep, σ.x i = RV.x (.init i)) ∧ (∀ i < 32, σ.v i = SSt.init.v i) := by
  have h := nhCheck_ok
  unfold nhCheck at h
  split at h
  · rename_i σ hσ
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    refine ⟨σ, hσ, h1, h2, ?_, h4, fun i hi => h5 i hi⟩
    cases e : σ.f with
    | none => rfl
    | some _ => rw [e] at h3; simp at h3
  · simp at h

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
  {s0 : State} {Q : State → Prop}

/-- One pass of the loop body (97 instructions): `x4 -= 1`, a double round on the state registers,
the flags, the registers `nhKeep` and the vectors unchanged. -/
theorem nh_body (hP : bsslAeadLib.Placeable pl) (hcpu : CpuHas cbits cpu) (hrun : s0.status = .Running)
    (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128)
    (hCL : (P pl ex).CodeLoaded m)
    (K : ∀ (r' : BitVec 5 → BitVec 64), nhSt r' = innerBlock (nhSt r) →
      r' 4#5 = r 4#5 - 1#64 →
      (∀ i ∈ nhKeep, r' (BitVec.ofNat 5 i) = r (BitVec.ofNat 5 i)) →
      Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 22372) r' sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 21984) r sp ps m v) Q := by
  obtain ⟨σ, hσ, h1, h2, h3, h4, h5⟩ := nh_facts
  refine reach_run (g := gOf r) (gv := gvOf v) (g64 := g64Of r) (fun i => rfl) i_nhBody s0 _ r sp ps
    m v SSt.init σ hσ (agree_init r v ps) (gate_of_ok hcpu g_nhBody) hrun
    (fetch_block hP sl_nhBody d_nhBody (by decide) (by decide) r_nhBody hCL) ?_
  intro r' v' ps' ha
  have ev : v' = v := by
    funext i
    rw [ha.v i, h5 _ i.isLt]
    simp [SSt.init, V4.den, W.den, gvOf, ofLanes_lane]
  have ep : ps' = ps := ha.f0 h3
  rw [ev, ep]
  rw [show i_nhBody.length = 97 from rfl, pc_add]
  have hx : ∀ i, i < 31 → r' (BitVec.ofNat 5 i) = (σ.x i).den (gOf r) (gvOf v) (g64Of r) := by
    intro i hi
    rw [ha.x _ (ofNat5_ne31 i hi), toNat_ofNat5' i (by omega)]
  refine K r' ?_ ?_ ?_
  · have e1 : nhSt r' = (nhRegs.map σ.x).map fun e => lo32 (e.den (gOf r) (gvOf v) (g64Of r)) := by
      unfold nhSt
      rw [List.map_map]
      apply List.map_congr_left
      intro i hi
      simp only [nhRegs, List.mem_cons, List.not_mem_nil, or_false] at hi
      have hi31 : i < 31 := by omega
      simp only [Function.comp]
      rw [hx i hi31]
    rw [e1, h1, List.map_map]
    have e2 : ((fun e : RV => lo32 (e.den (gOf r) (gvOf v) (g64Of r))) ∘ RV.w) = W.den (gOf r) (gvOf v) := by
      funext e; simp [RV.den, lo32_w32]
    rw [e2, den_symInner _ _ _ (by rfl), List.map_map]
    rfl
  · have e := hx 4 (by decide)
    rw [h2] at e
    simpa [RV.den, X.den, g64Of] using e
  · intro i hi
    have hi' : i < 31 := by
      simp only [nhKeep, List.mem_cons, List.not_mem_nil, or_false] at hi; omega
    rw [hx i hi', h4 i hi]; rfl

theorem nh_loop (hP : bsslAeadLib.Placeable pl) (hcpu : CpuHas cbits cpu) (hrun : s0.status = .Running)
    (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (hCL : (P pl ex).CodeLoaded m)
    (st0 : List (BitVec 32)) (r0 : BitVec 5 → BitVec 64)
    (K : ∀ (r' : BitVec 5 → BitVec 64), nhSt r' = innerBlock^[10] st0 → r' 4#5 = 0#64 →
      (∀ i ∈ nhKeep, r' (BitVec.ofNat 5 i) = r0 (BitVec.ofNat 5 i)) →
      Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 22376) r' sp ps m v) Q) :
    ∀ (n j : Nat) (r : BitVec 5 → BitVec 64), n + j = 10 → 0 < n →
      nhSt r = innerBlock^[j] st0 → r 4#5 = BitVec.ofNat 64 n →
      (∀ i ∈ nhKeep, r (BitVec.ofNat 5 i) = r0 (BitVec.ofNat 5 i)) →
      Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 21984) r sp ps m v) Q := by
  have hfB := fetch_block hP sl_nhB d_nhB (by decide) (by decide) r_nhB hCL
  intro n
  induction n with
  | zero => intro j r _ h; omega
  | succ n ih =>
    intro j r hnj _ hst h4 hk
    refine nh_body hP hcpu hrun r sp ps m v hCL fun r' e1 e2 e4 => ?_
    have f0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 22372) =
        some (.cbz .W64 true (.gpr 4#5) 0xfffffffffffffe7c#64) := by
      have := hfB 0 (by decide)
      simpa [i_nhB] using this
    refine Reach.mk hrun f0 ?_
    rw [ex_cbnz _ (by decide)]
    have hst' : nhSt r' = innerBlock^[j + 1] st0 := by
      rw [e1, hst, Function.iterate_succ_apply']
    have h4' : r' 4#5 = BitVec.ofNat 64 n := by
      rw [e2, h4]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
    have hk' : ∀ i ∈ nhKeep, r' (BitVec.ofNat 5 i) = r0 (BitVec.ofNat 5 i) :=
      fun i hi => (e4 i hi).trans (hk i hi)
    by_cases hn : n = 0
    · subst hn
      simp only [h4', if_true]
      rw [pc4]
      have : j + 1 = 10 := by omega
      rw [this] at hst'
      exact K r' hst' (h4'.trans rfl) hk'
    · have hne : r' 4#5 ≠ 0#64 := by
        rw [h4']; intro e
        have := congrArg BitVec.toNat e
        simp at this
        omega
      simp only [hne, if_false]
      rw [show pl.base + BitVec.ofNat 64 22372 + 0xfffffffffffffe7c#64 = pl.base + BitVec.ofNat 64 21984 by
        rw [BitVec.add_assoc]; rfl]
      exact ih (j + 1) r' (by omega) (by omega) hst' h4' hk'
end

end ChachaPoly2Chacha

end
end

section
section
/-! # The ChaCha `.rodata` object (`sigma`) among the lent read-only data -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem sepAll_cons' (p : SepProp) (ps : List SepProp) : sepAll (p :: ps) = p ∗ sepAll ps := by
  cases ps with
  | nil => simp only [sepAll]; rw [sepConj_emp]
  | cons q qs => rfl

theorem sepAll_mid (x : SepProp) :
    ∀ (l1 l2 : List SepProp), sepAll (l1 ++ x :: l2) = x ∗ sepAll (l1 ++ l2)
  | [], l2 => by simp only [List.nil_append]; rw [sepAll_cons']
  | a :: l1, l2 => by
    rw [List.cons_append, sepAll_cons', sepAll_mid x l1 l2, List.cons_append, sepAll_cons']; ac_rfl

def rodataSym : String := "gen_crypto_chacha_armv8_linux_S:.rodata"

def dChacha : SymDataInfo :=
  { sym := rodataSym, align := 32, readOnly := true, bytes := bsslAeadPlacedData14, zeroTail := 0,
    relocs := [] }

theorem roData_chacha (pl : Placement) :
    ∃ R : SepProp, roData pl = (pl.ρ rodataSym ↦ᵣ bsslAeadPlacedData14) ∗ R := by
  have h : lib.data = bsslAeadData := by unfold lib bsslAeadLib; rfl
  have hd : bsslAeadData = bsslAeadData.take 14 ++ dChacha :: bsslAeadData.drop 15 := by
    unfold dChacha rodataSym; decide +kernel
  have hpd : lib.patchedData pl dChacha = bsslAeadPlacedData14 := by
    unfold PlacedLib.patchedData dChacha; simp
  refine ⟨sepAll (((bsslAeadData.take 14).filter (·.readOnly) ++
    (bsslAeadData.drop 15).filter (·.readOnly)).map fun d =>
      pl.ρ d.sym ↦ᵣ lib.patchedData pl d), ?_⟩
  unfold roData
  rw [h]
  conv_lhs => rw [hd]
  rw [List.filter_append, List.filter_cons_of_pos (show dChacha.readOnly = true from rfl), List.map_append,
    List.map_cons, sepAll_mid, hpd, ← List.map_append]
  rfl

end ChachaPoly2Chacha

end
end

section
section
/-! # One ChaCha20 block of `ChaCha20_ctr32_nohw` in registers (offsets 21912–22440)

The loop head unpacks the packed state `x22`–`x28`, `x30` (two words each) into sixteen W registers,
sets `x4 = 10`, `subs x2, x2, #64`, runs ten double rounds and adds the packed state back. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem fetchAt {pl : Placement} {ex : String → Option (State → State)} {m : Memory} {F : Nat}
    {is : List Instr}
    (hf : ∀ (k : Nat) (h : k < is.length),
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 F + BitVec.ofNat 64 (4 * k)) = some is[k])
    (k N : Nat) {i : Instr} (hk : is[k]? = some i) (hN : F + 4 * k = N) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 N) = some i := by
  obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.mp hk
  rw [← hN, ← pc_add, ← e]
  exact hf k h

/-- The registers holding the packed input state, two words each (low half first). -/
def nhPk : List Nat := [22, 23, 24, 25, 26, 27, 28, 30]

/-- The input state: the halves of `x22`–`x28`, `x30`. -/
def nhInit (r : BitVec 5 → BitVec 64) : List (BitVec 32) :=
  nhPk.flatMap fun i => [lo32 (r (BitVec.ofNat 5 i)), lo32 (r (BitVec.ofNat 5 i) >>> 32)]

/-- The block function's words before serialization: ten double rounds, plus the input. -/
def nhOut (st0 : List (BitVec 32)) : List (BitVec 32) :=
  List.zipWith (· + ·) (innerBlock^[10] st0) st0

/-- The registers holding even state words (zero-extended after the feed-forward). -/
def nhEven : List Nat := [5, 7, 9, 11, 13, 15, 17, 20]

/-- Registers the block leaves alone. -/
def nhBlkKeep : List Nat := [0, 1, 3, 18, 22, 23, 24, 25, 26, 27, 28, 29, 30]

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
  {s0 : State} {Q : State → Prop}

theorem lo32_add (a b : BitVec 64) : lo32 (a + b) = lo32 a + lo32 b := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

set_option maxHeartbeats 4000000 in
theorem nh_block (hP : bsslAeadLib.Placeable pl) (hcpu : CpuHas cbits cpu) (hrun : s0.status = .Running)
    (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128)
    (hCL : (P pl ex).CodeLoaded m)
    (K : ∀ (r' : BitVec 5 → BitVec 64), nhSt r' = nhOut (nhInit r) →
      (∀ i ∈ nhEven, r' (BitVec.ofNat 5 i) = w32 (lo32 (r' (BitVec.ofNat 5 i)))) →
      r' 4#5 = 0#64 → r' 2#5 = r 2#5 - BitVec.ofNat 64 64 →
      (∀ i ∈ nhBlkKeep, r' (BitVec.ofNat 5 i) = r (BitVec.ofNat 5 i)) →
      Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 22440) r' sp (cmpFlags (r 2#5) 64) m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 21912) r sp ps m v) Q := by
  have fA := fetch_block hP sl_nhA d_nhA (by decide) (by decide) r_nhA hCL
  have fB := fetch_block hP sl_nhB d_nhB (by decide) (by decide) r_nhB hCL
  refine Reach.mk hrun (fetchAt fA 10 21912 rfl rfl) ?_
  rw [ex_movw 5#5 22#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fA 11 21916 rfl rfl) ?_
  rw [ex_lsr32 6#5 22#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fA 12 21920 rfl rfl) ?_
  rw [ex_movw 7#5 23#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fA 13 21924 rfl rfl) ?_
  rw [ex_lsr32 8#5 23#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fA 14 21928 rfl rfl) ?_
  rw [ex_movw 9#5 24#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fA 15 21932 rfl rfl) ?_
  rw [ex_lsr32 10#5 24#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fA 16 21936 rfl rfl) ?_
  rw [ex_movw 11#5 25#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fA 17 21940 rfl rfl) ?_
  rw [ex_lsr32 12#5 25#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fA 18 21944 rfl rfl) ?_
  rw [ex_movw 13#5 26#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fA 19 21948 rfl rfl) ?_
  rw [ex_lsr32 14#5 26#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fA 20 21952 rfl rfl) ?_
  rw [ex_movw 15#5 27#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fA 21 21956 rfl rfl) ?_
  rw [ex_lsr32 16#5 27#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fA 22 21960 rfl rfl) ?_
  rw [ex_movw 17#5 28#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fA 23 21964 rfl rfl) ?_
  rw [ex_lsr32 19#5 28#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fA 24 21968 rfl rfl) ?_
  rw [ex_movw 20#5 30#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fA 25 21972 rfl rfl) ?_
  rw [ex_lsr32 21#5 30#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fA 26 21976 rfl rfl) ?_
  rw [ex_movz64 4#5 (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fA 27 21980 rfl rfl) ?_
  rw [ex_subsx_imm 2#5 2#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  generalize hr1 : upd _ 2#5 _ = r1
  refine nh_loop hP hcpu hrun sp _ m v hCL (nhInit r) r1 ?_ 10 0 r1 rfl (by decide) ?_ ?_ (fun _ _ => rfl)
  rotate_left
  · rw [← hr1]; unfold nhSt nhInit nhRegs nhPk
    simp
  · rw [← hr1]; simp
  intro r' hst h4 hk
  have hr1k : ∀ i ∈ nhBlkKeep, r1 (BitVec.ofNat 5 i) = r (BitVec.ofNat 5 i) := by
    intro i hi
    simp only [nhBlkKeep, List.mem_cons, List.not_mem_nil, or_false] at hi
    rw [← hr1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hkk : ∀ i ∈ nhBlkKeep, r' (BitVec.ofNat 5 i) = r (BitVec.ofNat 5 i) := by
    intro i hi
    refine (hk i ?_).trans (hr1k i hi)
    simp only [nhBlkKeep, nhKeep, List.mem_cons, List.not_mem_nil, or_false] at hi ⊢
    omega
  have h2 : r' 2#5 = r 2#5 - BitVec.ofNat 64 64 := by
    rw [hk 2 (by decide), ← hr1]; simp
  refine Reach.mk hrun (fetchAt fB 1 22376 rfl rfl) ?_
  rw [ex_addw_reg 5#5 5#5 22#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB 2 22380 rfl rfl) ?_
  rw [ex_add_shift 6#5 6#5 22#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB 3 22384 rfl rfl) ?_
  rw [ex_addw_reg 7#5 7#5 23#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB 4 22388 rfl rfl) ?_
  rw [ex_add_shift 8#5 8#5 23#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB 5 22392 rfl rfl) ?_
  rw [ex_addw_reg 9#5 9#5 24#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB 6 22396 rfl rfl) ?_
  rw [ex_add_shift 10#5 10#5 24#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB 7 22400 rfl rfl) ?_
  rw [ex_addw_reg 11#5 11#5 25#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB 8 22404 rfl rfl) ?_
  rw [ex_add_shift 12#5 12#5 25#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB 9 22408 rfl rfl) ?_
  rw [ex_addw_reg 13#5 13#5 26#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB 10 22412 rfl rfl) ?_
  rw [ex_add_shift 14#5 14#5 26#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB 11 22416 rfl rfl) ?_
  rw [ex_addw_reg 15#5 15#5 27#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB 12 22420 rfl rfl) ?_
  rw [ex_add_shift 16#5 16#5 27#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB 13 22424 rfl rfl) ?_
  rw [ex_addw_reg 17#5 17#5 28#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB 14 22428 rfl rfl) ?_
  rw [ex_add_shift 19#5 19#5 28#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB 15 22432 rfl rfl) ?_
  rw [ex_addw_reg 20#5 20#5 30#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB 16 22436 rfl rfl) ?_
  rw [ex_add_shift 21#5 21#5 30#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  have e22 := hkk 22 (by decide)
  have e23 := hkk 23 (by decide)
  have e24 := hkk 24 (by decide)
  have e25 := hkk 25 (by decide)
  have e26 := hkk 26 (by decide)
  have e27 := hkk 27 (by decide)
  have e28 := hkk 28 (by decide)
  have e30 := hkk 30 (by decide)
  refine K _ ?_ ?_ ?_ ?_ ?_
  · unfold nhOut; rw [← hst]
    unfold nhSt nhInit nhRegs nhPk
    simp [e22, e23, e24, e25, e26, e27, e28, e30, lo32_add, shift64]
  · intro i hi
    simp only [nhEven, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · simpa using h4
  · simpa using h2
  · intro i hi
    have := hkk i hi
    simp only [nhBlkKeep, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simpa using this
end

end ChachaPoly2Chacha

end
end

section
section
/-! # `chacha20Encrypt` block by block -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem xorBytes_length (xs ks : List (BitVec 8)) : (xorBytes xs ks).length = min xs.length ks.length := by
  simp [xorBytes]

theorem serialize_length (st : List (BitVec 32)) : (serialize st).length = 4 * st.length := by
  induction st with
  | nil => simp [serialize]
  | cons a l ih => simp [serialize, List.flatMap_cons] at ih ⊢; omega

theorem innerBlock_length (st : List (BitVec 32)) : (innerBlock st).length = st.length := by
  simp [innerBlock, qround]

theorem iterate_innerBlock_length (n : Nat) (st : List (BitVec 32)) :
    (innerBlock^[n] st).length = st.length := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih, innerBlock_length]

theorem block_length (key nonce : List (BitVec 8)) (c : BitVec 32) :
    (chacha20Block key c nonce).length = 64 := by
  unfold chacha20Block
  rw [serialize_length, List.length_zipWith, foldl_range_iterate, iterate_innerBlock_length]
  simp [initState, constants, leWords]

theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β} (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- The blocks of an input prefix. -/
theorem enc_take_succ (key nonce : List (BitVec 8)) (ctr : BitVec 32) (x : List (BitVec 8)) (j : Nat)
    (hj : 64 * j < x.length) :
    chacha20Encrypt key ctr nonce (x.take (64 * (j + 1))) =
      chacha20Encrypt key ctr nonce (x.take (64 * j)) ++
        xorBytes ((x.drop (64 * j)).take 64) (chacha20Block key (ctr + BitVec.ofNat 32 j) nonce) := by
  unfold chacha20Encrypt
  have l1 : ((x.take (64 * (j + 1))).length + 63) / 64 = j + 1 := by
    simp only [List.length_take]; omega
  have l0 : ((x.take (64 * j)).length + 63) / 64 = j := by
    simp only [List.length_take]; omega
  rw [l1, l0, List.range_succ, List.flatMap_append]
  congr 1
  · apply flatMap_congr'
    intro k hk
    rw [List.mem_range] at hk
    congr 1
    rw [List.drop_take, List.drop_take, List.take_take, List.take_take]
    congr 1; omega
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    congr 1
    rw [List.drop_take, List.take_take]
    congr 1; omega

end ChachaPoly2Chacha

end
end

section
section
/-! # Bytes of the packed output words and of the input reads (`ChaCha20_ctr32_nohw`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

/-- `x_even + (x_odd << 32)` with `x_even` zero-extended packs the two words. -/
theorem pack_eq (a b : BitVec 64) (ha : a = w32 (lo32 a)) :
    a + b <<< 32 = lo32 b ++ lo32 a := by
  apply BitVec.eq_of_toNat_eq
  have h1 : a.toNat < 2 ^ 32 := by
    rw [ha]; simp [w32, lo32]; omega
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_append]
  simp [lo32]
  have h2 : a.toNat % 4294967296 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  rw [← Nat.shiftLeft_add_eq_or_of_lt h2]
  simp only [Nat.shiftLeft_eq]
  have : a.toNat % 4294967296 = a.toNat := Nat.mod_eq_of_lt h1
  rw [this]
  omega

theorem unpack64_xor (X R : BitVec 64) :
    unpack64 (X ^^^ R) = xorBytes (unpack64 R) (unpack64 X) := by
  simp only [unpack64, xorBytes, List.zipWith_cons_cons, List.zipWith_nil_left]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, Bool.xor_comm]

/-- The bytes of a `read64` from readable memory. -/
theorem unpack64_read {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) :
    unpack64 (m.read64 (a + BitVec.ofNat 64 off)) = (bs.drop off).take 8 := by
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    simp only [unpack64_length] at h1
    rw [List.getElem_take, List.getElem_drop]
    rw [← read64_of h off hn j h1]
    interval_cases j <;> rfl

/-- One 8-byte chunk of a full block: the packed pair XORed with the input word. -/
theorem chunk (a b R : BitVec 64) (ha : a = w32 (lo32 a)) :
    unpack64 ((a + b <<< 32) ^^^ R) = xorBytes (unpack64 R) (serialize [lo32 a, lo32 b]) := by
  rw [unpack64_xor, pack_eq a b ha, unpack64_pair]

theorem xorBytes_append (a b c d : List (BitVec 8)) (h : a.length = c.length) :
    xorBytes (a ++ b) (c ++ d) = xorBytes a c ++ xorBytes b d := by
  simp [xorBytes, List.zipWith_append, h]

end ChachaPoly2Chacha

namespace ChachaPoly2Chacha
open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem open64 (a : BitVec 64) : memRegion a 64 ⊢
    (memRegion a 8 ∗ memRegion (a + 8#64) 8) ∗ (memRegion (a + 16#64) 8 ∗ memRegion (a + 24#64) 8) ∗
      (memRegion (a + 32#64) 8 ∗ memRegion (a + 40#64) 8) ∗
        (memRegion (a + 48#64) 8 ∗ memRegion (a + 56#64) 8) := by
  intro h hh
  have h1 := memRegion_split a 32 32 (by norm_num) h hh
  have h2 := sepConj_mono (open32 a) (open32 _) h h1
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h2
  simpa only [sepConj_assoc] using h2

theorem cells8_bytes (a v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 64) :
    ((a ↦₆₄ v0) ∗ ((a + 8#64) ↦₆₄ v1)) ∗ (((a + 16#64) ↦₆₄ v2) ∗ ((a + 24#64) ↦₆₄ v3)) ∗
      (((a + 32#64) ↦₆₄ v4) ∗ ((a + 40#64) ↦₆₄ v5)) ∗ (((a + 48#64) ↦₆₄ v6) ∗ ((a + 56#64) ↦₆₄ v7)) =
      (a ↦ₛ (unpack64 v0 ++ unpack64 v1 ++ unpack64 v2 ++ unpack64 v3 ++ unpack64 v4 ++ unpack64 v5 ++
        unpack64 v6 ++ unpack64 v7)) := by
  simp only [List.append_assoc, pointsToBytes_append, unpack64_length,
    pointsTo64_eq_bytes, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

end ChachaPoly2Chacha

namespace ChachaPoly2Chacha
open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem xor_step (xs : List (BitVec 8)) (h : 8 ≤ xs.length) (a b : BitVec 32) (rest : List (BitVec 32)) :
    xorBytes xs (serialize (a :: b :: rest)) =
      xorBytes (xs.take 8) (serialize [a, b]) ++ xorBytes (xs.drop 8) (serialize rest) := by
  conv_lhs => rw [← List.take_append_drop 8 xs]
  rw [show a :: b :: rest = [a, b] ++ rest from rfl, serialize_append, xorBytes_append]
  rw [List.length_take, serialize_length]; simp; omega

theorem xor_split (xs : List (BitVec 8)) (hxs : xs.length = 64)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : BitVec 32) :
    xorBytes xs (serialize [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15]) =
      xorBytes (xs.take 8) (serialize [w0, w1]) ++ xorBytes ((xs.drop 8).take 8) (serialize [w2, w3]) ++
      xorBytes ((xs.drop 16).take 8) (serialize [w4, w5]) ++
      xorBytes ((xs.drop 24).take 8) (serialize [w6, w7]) ++
      xorBytes ((xs.drop 32).take 8) (serialize [w8, w9]) ++
      xorBytes ((xs.drop 40).take 8) (serialize [w10, w11]) ++
      xorBytes ((xs.drop 48).take 8) (serialize [w12, w13]) ++
      xorBytes ((xs.drop 56).take 8) (serialize [w14, w15]) := by
  rw [xor_step xs (by omega)]
  rw [xor_step (xs.drop 8) (by simp; omega)]
  rw [List.drop_drop, xor_step (xs.drop 16) (by simp; omega)]
  rw [List.drop_drop, xor_step (xs.drop 24) (by simp; omega)]
  rw [List.drop_drop, xor_step (xs.drop 32) (by simp; omega)]
  rw [List.drop_drop, xor_step (xs.drop 40) (by simp; omega)]
  rw [List.drop_drop, xor_step (xs.drop 48) (by simp; omega)]
  rw [List.drop_drop, xor_step (xs.drop 56) (by simp; omega)]
  have : serialize [] = [] := rfl
  rw [this]
  simp only [List.append_assoc]
  simp [xorBytes]

end ChachaPoly2Chacha

end
end

section
section
/-! # A full 64-byte block of `ChaCha20_ctr32_nohw` (offsets 22440–22552)

`b.cc` not taken: the packed keystream words are XORed with eight input words and stored at `x0`;
`x0`, `x1` advance by 64, the counter in `x28` by one, and `b.hi` decides between the loop head and
the epilogue. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
  {s0 : State} {Q : State → Prop}

theorem stp_pair (hrun : s0.status = .Running) {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (hCL : (P pl ex).CodeLoaded m) (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5)
    (off A B : BitVec 64) (hA : r n + off = A) (hB : r n + off + 8#64 = B) (F : SepProp)
    (hm : m ⊨ memRegion A 8 ∗ memRegion B 8 ∗ F)
    (hf : (P pl ex).fetchMem m pc = some (.stp .W64 (.gpr a) (.gpr b) (.Offset (.gpr n) off)))
    (K : ∀ m' : Memory, (m' ⊨ (A ↦₆₄ r a) ∗ (B ↦₆₄ r b) ∗ F) → (P pl ex).CodeLoaded m' →
      Reach cpu (P pl ex) (mkS s0 (pc + 4#64) r sp ps m' v) Q) :
    Reach cpu (P pl ex) (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨c1, c2, hw⟩ := pair_write hm (r a) (r b)
  refine Reach.mkC hrun hCL hf fun hCL' => ?_
  rw [ex_stp64_gpr a b n ha hb hn off (by rw [hA]; exact c1) (by rw [hB]; exact c2)] at hCL' ⊢
  simp only [mkS_mem] at hCL'
  have hB' : A + 8#64 = B := by rw [← hA]; exact hB
  rw [hA, hB'] at hCL' ⊢
  exact K _ hw hCL'

theorem stp_pre (hrun : s0.status = .Running) {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (hCL : (P pl ex).CodeLoaded m) (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5)
    (off A B : BitVec 64) (hA : r n + off = A) (hB : r n + off + 8#64 = B) (Pre F : SepProp)
    (hm : m ⊨ Pre ∗ memRegion A 8 ∗ memRegion B 8 ∗ F)
    (hf : (P pl ex).fetchMem m pc = some (.stp .W64 (.gpr a) (.gpr b) (.Offset (.gpr n) off)))
    (K : ∀ m' : Memory, (m' ⊨ (Pre ∗ (A ↦₆₄ r a) ∗ (B ↦₆₄ r b)) ∗ F) → (P pl ex).CodeLoaded m' →
      Reach cpu (P pl ex) (mkS s0 (pc + 4#64) r sp ps m' v) Q) :
    Reach cpu (P pl ex) (mkS s0 pc r sp ps m v) Q := by
  have hm' : m ⊨ memRegion A 8 ∗ memRegion B 8 ∗ (Pre ∗ F) := Satisfies.of_eq hm (by ac_rfl)
  exact stp_pair hrun hCL a b n ha hb hn off A B hA hB _ hm' hf fun m' h hc =>
    K m' (Satisfies.of_eq h (by ac_rfl)) hc

theorem cells8_close {m : Memory} {a v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 64} {F : SepProp}
    (h : m ⊨ ((((emp ∗ (a ↦₆₄ v0) ∗ ((a + 8#64) ↦₆₄ v1)) ∗ ((a + 16#64) ↦₆₄ v2) ∗
      ((a + 24#64) ↦₆₄ v3)) ∗ ((a + 32#64) ↦₆₄ v4) ∗ ((a + 40#64) ↦₆₄ v5)) ∗
      ((a + 48#64) ↦₆₄ v6) ∗ ((a + 56#64) ↦₆₄ v7)) ∗ F) :
    m ⊨ (a ↦ₛ (unpack64 v0 ++ unpack64 v1 ++ unpack64 v2 ++ unpack64 v3 ++ unpack64 v4 ++
      unpack64 v5 ++ unpack64 v6 ++ unpack64 v7)) ∗ F := by
  rw [← cells8_bytes]
  exact Satisfies.of_eq h (by rw [emp_sepConj]; ac_rfl)

theorem open64F {m : Memory} {a : BitVec 64} {F : SepProp} (h : m ⊨ memRegion a 64 ∗ F) :
    m ⊨ emp ∗ memRegion a 8 ∗ memRegion (a + 8#64) 8 ∗ memRegion (a + 16#64) 8 ∗
      memRegion (a + 24#64) 8 ∗ memRegion (a + 32#64) 8 ∗ memRegion (a + 40#64) 8 ∗
      memRegion (a + 48#64) 8 ∗ memRegion (a + 56#64) 8 ∗ F := by
  have h1 := sat_sep_mono h (open64 a)
  exact Satisfies.of_eq h1 (by rw [emp_sepConj]; ac_rfl)

/-- Registers a full block leaves alone. -/
def nhFullKeep : List Nat := [2, 3, 4, 18, 22, 23, 24, 25, 26, 27, 29, 30]

set_option maxHeartbeats 4000000 in
theorem nh_full (hP : bsslAeadLib.Placeable pl) (hrun : s0.status = .Running)
    (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128)
    (hCL : (P pl ex).CodeLoaded m) (hcc : ConditionHolds .CC ps = false)
    (xs : List (BitVec 8)) (hxs : xs.length = 64)
    (hin : ∀ k, k < 8 → m.canRead (r 1#5 + BitVec.ofNat 64 (8 * k)) 8 = true ∧
      unpack64 (m.read64 (r 1#5 + BitVec.ofNat 64 (8 * k))) = (xs.drop (8 * k)).take 8)
    (F : SepProp) (hm : m ⊨ memRegion (r 0#5) 64 ∗ F)
    (ks : List (BitVec 32)) (hst : nhSt r = ks)
    (hev : ∀ i ∈ nhEven, r (BitVec.ofNat 5 i) = w32 (lo32 (r (BitVec.ofNat 5 i))))
    (K : ∀ (r' : BitVec 5 → BitVec 64) (m' : Memory),
      (m' ⊨ (r 0#5 ↦ₛ xorBytes xs (serialize ks)) ∗ F) → (P pl ex).CodeLoaded m' →
      r' 0#5 = r 0#5 + 64#64 → r' 1#5 = r 1#5 + 64#64 → r' 28#5 = r 28#5 + 1#64 →
      (∀ i ∈ nhFullKeep, r' (BitVec.ofNat 5 i) = r (BitVec.ofNat 5 i)) →
      Reach cpu (P pl ex) (mkS s0 (if ConditionHolds .HI ps then pl.base + BitVec.ofNat 64 21912
        else pl.base + BitVec.ofNat 64 22556) r' sp ps m' v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 22440) r sp ps m v) Q := by
  have fB := fetch_block hP sl_nhB d_nhB (by decide) (by decide) r_nhB hCL
  refine Reach.mk hrun (fetchAt fB 17 22440 rfl rfl) ?_
  rw [ex_bcond, hcc]
  simp only [Bool.false_eq_true, if_false]
  rw [pc4]
  refine Reach.mk hrun (fetchAt fB 18 22444 rfl rfl) ?_
  rw [ex_add_shift 5#5 5#5 6#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB 19 22448 rfl rfl) ?_
  rw [ex_add_shift 7#5 7#5 8#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB 20 22452 rfl rfl) ?_
  rw [ex_ldp64_gpr 6#5 8#5 1#5 (by decide) (by decide) (by decide) _ (by simpa [BitVec.add_assoc] using (hin 0 (by decide)).1) (by simpa [BitVec.add_assoc] using (hin 1 (by decide)).1), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB 21 22456 rfl rfl) ?_
  rw [ex_add_shift 9#5 9#5 10#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB 22 22460 rfl rfl) ?_
  rw [ex_add_shift 11#5 11#5 12#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB 23 22464 rfl rfl) ?_
  rw [ex_ldp64_gpr 10#5 12#5 1#5 (by decide) (by decide) (by decide) _ (by simpa [BitVec.add_assoc] using (hin 2 (by decide)).1) (by simpa [BitVec.add_assoc] using (hin 3 (by decide)).1), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB 24 22468 rfl rfl) ?_
  rw [ex_add_shift 13#5 13#5 14#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB 25 22472 rfl rfl) ?_
  rw [ex_add_shift 15#5 15#5 16#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB 26 22476 rfl rfl) ?_
  rw [ex_ldp64_gpr 14#5 16#5 1#5 (by decide) (by decide) (by decide) _ (by simpa [BitVec.add_assoc] using (hin 4 (by decide)).1) (by simpa [BitVec.add_assoc] using (hin 5 (by decide)).1), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB 27 22480 rfl rfl) ?_
  rw [ex_add_shift 17#5 17#5 19#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB 28 22484 rfl rfl) ?_
  rw [ex_add_shift 20#5 20#5 21#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB 29 22488 rfl rfl) ?_
  rw [ex_ldp64_gpr 19#5 21#5 1#5 (by decide) (by decide) (by decide) _ (by simpa [BitVec.add_assoc] using (hin 6 (by decide)).1) (by simpa [BitVec.add_assoc] using (hin 7 (by decide)).1), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB 30 22492 rfl rfl) ?_
  rw [ex_add_imm 1#5 1#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB 31 22496 rfl rfl) ?_
  rw [ex_eorx 5#5 5#5 6#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB 32 22500 rfl rfl) ?_
  rw [ex_eorx 7#5 7#5 8#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB 33 22504 rfl rfl) ?_
  rw [ex_eorx 9#5 9#5 10#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB 34 22508 rfl rfl) ?_
  rw [ex_eorx 11#5 11#5 12#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB 35 22512 rfl rfl) ?_
  rw [ex_eorx 13#5 13#5 14#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB 36 22516 rfl rfl) ?_
  rw [ex_eorx 15#5 15#5 16#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB 37 22520 rfl rfl) ?_
  rw [ex_eorx 17#5 17#5 19#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB 38 22524 rfl rfl) ?_
  rw [ex_eorx 20#5 20#5 21#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  have hm0 := open64F hm
  refine stp_pre hrun hCL 5#5 7#5 0#5 (by decide) (by decide) (by decide) _ (r 0#5) (r 0#5 + 8#64)
    (by simp) (by simp) _ _ hm0 (fetchAt fB 39 22528 rfl rfl) fun m1 hm1 hCL1 => ?_
  rw [pc4]
  have fB1 := fetch_block hP sl_nhB d_nhB (by decide) (by decide) r_nhB hCL1
  refine Reach.mk hrun (fetchAt fB1 40 22532 rfl rfl) ?_
  rw [ex_add_imm 28#5 28#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine stp_pre hrun hCL1 9#5 11#5 0#5 (by decide) (by decide) (by decide) _ (r 0#5 + 16#64)
    (r 0#5 + 24#64) (by simp) (by simp [BitVec.add_assoc]) _ _ hm1
    (fetchAt fB1 41 22536 rfl rfl) fun m2 hm2 hCL2 => ?_
  rw [pc4]
  have fB2 := fetch_block hP sl_nhB d_nhB (by decide) (by decide) r_nhB hCL2
  refine stp_pre hrun hCL2 13#5 15#5 0#5 (by decide) (by decide) (by decide) _ (r 0#5 + 32#64)
    (r 0#5 + 40#64) (by simp) (by simp [BitVec.add_assoc]) _ _ hm2
    (fetchAt fB2 42 22540 rfl rfl) fun m3 hm3 hCL3 => ?_
  rw [pc4]
  have fB3 := fetch_block hP sl_nhB d_nhB (by decide) (by decide) r_nhB hCL3
  refine stp_pre hrun hCL3 17#5 20#5 0#5 (by decide) (by decide) (by decide) _ (r 0#5 + 48#64)
    (r 0#5 + 56#64) (by simp) (by simp [BitVec.add_assoc]) _ _ hm3
    (fetchAt fB3 43 22544 rfl rfl) fun m4 hm4 hCL4 => ?_
  rw [pc4]
  have fB4 := fetch_block hP sl_nhB d_nhB (by decide) (by decide) r_nhB hCL4
  refine Reach.mk hrun (fetchAt fB4 44 22548 rfl rfl) ?_
  rw [ex_add_imm 0#5 0#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne]
  refine Reach.mk hrun (fetchAt fB4 45 22552 rfl rfl) ?_
  rw [ex_bcond]
  have hm5 := cells8_close hm4
  rw [pc4, show pl.base + BitVec.ofNat 64 22552 + 0xfffffffffffffd80#64 = pl.base + BitVec.ofNat 64 21912 by
    rw [BitVec.add_assoc]; rfl]
  refine K _ m4 ?_ hCL4 ?_ ?_ ?_ ?_
  · convert hm5 using 3
    rw [← hst]; unfold nhSt nhRegs
    simp (disch := decide) only [upd_ne, upd_same, shift64]
    simp only [List.map_cons, List.map_nil, Nat.reduceMod, BitVec.add_zero, BitVec.add_assoc,
      BitVec.reduceAdd]
    have R : ∀ k, k < 8 → ∀ c : BitVec 64, c = BitVec.ofNat 64 (8 * k) →
        unpack64 (m.read64 (r 1#5 + c)) = (xs.drop (8 * k)).take 8 := by
      intro k hk c hc; rw [hc]; exact (hin k hk).2
    have R0 : unpack64 (m.read64 (r 1#5)) = xs.take 8 := by
      simpa using (hin 0 (by decide)).2
    rw [chunk _ _ _ (hev 5 (by decide)), chunk _ _ _ (hev 7 (by decide)), chunk _ _ _ (hev 9 (by decide)),
      chunk _ _ _ (hev 11 (by decide)), chunk _ _ _ (hev 13 (by decide)), chunk _ _ _ (hev 15 (by decide)),
      chunk _ _ _ (hev 17 (by decide)), chunk _ _ _ (hev 20 (by decide)), R0, R 1 (by decide) _ rfl,
      R 2 (by decide) _ rfl, R 3 (by decide) _ rfl, R 4 (by decide) _ rfl, R 5 (by decide) _ rfl,
      R 6 (by decide) _ rfl, R 7 (by decide) _ rfl, xor_split xs hxs]
  · simp
  · simp
  · simp
  · intro i hi
    simp only [nhFullKeep, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end

end ChachaPoly2Chacha

end
end

section
section
/-! # The last partial block of `ChaCha20_ctr32_nohw` (offsets 22592–22700)

The keystream block goes to the 64-byte stack buffer, a byte loop XORs the `rem < 64` remaining
input bytes with it, and the buffer is zeroed. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem byte_write {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (j : Nat) (hj : j < bs.length) (v : BitVec 8) :
    m.canWrite (a + BitVec.ofNat 64 j) 1 = true ∧
      m.write8 (a + BitVec.ofNat 64 j) v ⊨ (a ↦ₛ bs.set j v) ∗ F := by
  refine ⟨canWrite_of fun i hi => ?_, sat_bytes_write hs j hj v⟩
  have hi0 : i = 0 := by omega
  subst hi0
  simpa using (sat_bytes_read hs j hj).2.1

theorem ys_step (xs kb y : List (BitVec 8)) (t : Nat) (ht : t < xs.length) (hk : xs.length ≤ kb.length)
    (hy : y.length = xs.length) :
    (xorBytes (xs.take t) kb ++ y.drop t).set t (xs[t] ^^^ kb[t]'(by omega)) =
      xorBytes (xs.take (t + 1)) kb ++ y.drop (t + 1) := by
  apply List.ext_getElem
  · simp [xorBytes]; omega
  · intro i h1 h2
    simp only [List.length_set, List.length_append, xorBytes, List.length_zipWith, List.length_take,
      List.length_drop] at h1 h2
    rw [List.getElem_set]
    by_cases hit : i = t
    · subst hit
      simp only [if_true]
      rw [List.getElem_append_left (by simp [xorBytes]; omega)]
      simp [xorBytes]
    · rw [if_neg (Ne.symm hit)]
      by_cases hlt : i < t
      · rw [List.getElem_append_left (by simp [xorBytes]; omega),
          List.getElem_append_left (by simp [xorBytes]; omega)]
        simp [xorBytes]
      · rw [List.getElem_append_right (by simp [xorBytes]; omega),
          List.getElem_append_right (by simp [xorBytes]; omega)]
        simp [xorBytes]
        congr 1; omega

theorem trunc_xor (a b : BitVec 8) :
    (w32 (lo32 (a.zeroExtend 64) ^^^ lo32 (b.zeroExtend 64))).truncate 8 = a ^^^ b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [w32, lo32, hi]

theorem addr_rr (I : BitVec 64) (t rem : Nat) :
    I + BitVec.ofNat 64 rem + (BitVec.ofNat 64 t - BitVec.ofNat 64 rem) = I + BitVec.ofNat 64 t := by
  bv_omega

theorem addr_strb (O : BitVec 64) (t rem : Nat) :
    O - 1#64 + BitVec.ofNat 64 rem + (BitVec.ofNat 64 t - BitVec.ofNat 64 rem + (0x001#12).zeroExtend 64) =
      O + BitVec.ofNat 64 t := by
  rw [show (0x001#12).zeroExtend 64 = 1#64 from rfl]; bv_omega

theorem cnt_step (t rem : Nat) :
    BitVec.ofNat 64 t - BitVec.ofNat 64 rem + (0x001#12).zeroExtend 64 =
      BitVec.ofNat 64 (t + 1) - BitVec.ofNat 64 rem := by
  rw [show (0x001#12).zeroExtend 64 = 1#64 from rfl]; bv_omega

theorem cnt_ne (t rem : Nat) (h : t < rem) (hr : rem < 64) :
    BitVec.ofNat 64 t - BitVec.ofNat 64 rem ≠ 0#64 := by
  intro e; bv_omega

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
  {s0 : State} {Q : State → Prop}

set_option maxHeartbeats 4000000 in
theorem nh_bytes (hP : bsslAeadLib.Placeable pl) (hrun : s0.status = .Running)
    (sp : BitVec 64) (ps : PState) (v : BitVec 5 → BitVec 128)
    (O I SP : BitVec 64) (rem : Nat) (hrem : rem < 64) (xs kb y : List (BitVec 8))
    (hxl : xs.length = rem) (hkl : kb.length = 64) (hyl : y.length = rem) (Rest : SepProp)
    (hin : ∀ (m : Memory) (t : Nat) (ht : t < rem),
      (m ⊨ (O ↦ₛ (xorBytes (xs.take t) kb ++ y.drop t)) ∗ (SP ↦ₛ kb) ∗ Rest) →
      m.canRead (I + BitVec.ofNat 64 t) 1 = true ∧ m.read8 (I + BitVec.ofNat 64 t) = xs[t]'(by omega))
    (X29 : BitVec 64)
    (K : ∀ (r' : BitVec 5 → BitVec 64) (m' : Memory),
      (m' ⊨ (O ↦ₛ xorBytes xs kb) ∗ (SP ↦ₛ kb) ∗ Rest) → (P pl ex).CodeLoaded m' → r' 29#5 = X29 →
      Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 22688) r' sp ps m' v) Q) :
    ∀ (n t : Nat) (r : BitVec 5 → BitVec 64) (m : Memory), n + t = rem → 0 < n →
      r 1#5 = I + BitVec.ofNat 64 rem → r 4#5 = SP + BitVec.ofNat 64 rem →
      r 0#5 = O - 1#64 + BitVec.ofNat 64 rem → r 2#5 = BitVec.ofNat 64 t - BitVec.ofNat 64 rem →
      r 29#5 = X29 → (m ⊨ (O ↦ₛ (xorBytes (xs.take t) kb ++ y.drop t)) ∗ (SP ↦ₛ kb) ∗ Rest) →
      (P pl ex).CodeLoaded m →
      Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 22664) r sp ps m v) Q := by
  intro n
  induction n with
  | zero => intro t r m h0 h; omega
  | succ n ih =>
    intro t r m hnt _ h1 h4 h0 h2 h29 hm hCL
    have ht : t < rem := by omega
    have fB := fetch_block hP sl_nhB d_nhB (by decide) (by decide) r_nhB hCL
    obtain ⟨ci, ri⟩ := hin m t ht hm
    have rk : Readable m SP kb := readable_of_rw (Satisfies.of_eq hm
      (Q := (SP ↦ₛ kb) ∗ (O ↦ₛ (xorBytes (xs.take t) kb ++ y.drop t)) ∗ Rest) (by ac_rfl))
    have a1 : r 1#5 + r 2#5 = I + BitVec.ofNat 64 t := by rw [h1, h2]; exact addr_rr I t rem
    have a4 : r 4#5 + r 2#5 = SP + BitVec.ofNat 64 t := by rw [h4, h2]; exact addr_rr SP t rem
    refine Reach.mk hrun (fetchAt fB 73 22664 rfl rfl) ?_
    rw [ex_ldrb_reg 10#5 1#5 2#5 (by decide) (by decide) (by decide) (by rw [a1]; exact ci), pc4]
    try simp (disch := decide) only [upd_ne]
    refine Reach.mk hrun (fetchAt fB 74 22668 rfl rfl) ?_
    rw [ex_ldrb_reg 11#5 4#5 2#5 (by decide) (by decide) (by decide)
      (by (try simp (disch := decide) only [upd_ne]); rw [a4]; exact canRead_slice rk t 1 (by omega)), pc4]
    try simp (disch := decide) only [upd_ne]
    refine Reach.mk hrun (fetchAt fB 75 22672 rfl rfl) ?_
    rw [ex_add_imm 2#5 2#5 (by decide) (by decide), pc4]
    try simp (disch := decide) only [upd_ne, upd_same]
    refine Reach.mk hrun (fetchAt fB 76 22676 rfl rfl) ?_
    rw [ex_eorw_reg 10#5 10#5 11#5 (by decide) (by decide) (by decide), pc4]
    try simp (disch := decide) only [upd_ne, upd_same]
    have a0 : r 0#5 + (r 2#5 + (0x001#12).zeroExtend 64) = O + BitVec.ofNat 64 t := by
      rw [h0, h2]; exact addr_strb O t rem
    have hyl' : t < (xorBytes (xs.take t) kb ++ y.drop t).length := by simp [xorBytes]; omega
    obtain ⟨cw, hw⟩ := byte_write hm t hyl' (xs[t]'(by omega) ^^^ kb[t]'(by omega))
    refine Reach.mkC hrun hCL (fetchAt fB 77 22680 rfl rfl) fun hCL' => ?_
    rw [ex_strb_reg 10#5 0#5 2#5 (by decide) (by decide) (by decide) (by
      simp (disch := decide) only [upd_ne, upd_same]; rw [a0]; exact cw)] at hCL' ⊢
    simp (disch := decide) only [upd_ne, upd_same, mkS_mem] at hCL' ⊢
    rw [a0, a1, a4, ri, read8_of rk t (by omega), trunc_xor] at hCL' ⊢
    rw [ys_step xs kb y t (by omega) (by omega) (by omega)] at hw
    rw [pc4]
    have fB' := fetch_block hP sl_nhB d_nhB (by decide) (by decide) r_nhB hCL'
    refine Reach.mk hrun (fetchAt fB' 78 22684 rfl rfl) ?_
    rw [ex_cbnz _ (by decide)]
    simp (disch := decide) only [upd_ne, upd_same]
    rw [h2, cnt_step]
    have hw' := hw
    by_cases hn : n = 0
    · subst hn
      have ht1 : t + 1 = rem := by omega
      rw [ht1, BitVec.sub_self]
      simp only [if_true]
      rw [pc4]
      rw [ht1, List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.append_nil] at hw'
      exact K _ _ hw' hCL' (by simp (disch := decide) only [upd_ne]; exact h29)
    · rw [if_neg (cnt_ne (t + 1) rem (by omega) hrem)]
      rw [show pl.base + BitVec.ofNat 64 22684 + 0xffffffffffffffec#64 = pl.base + BitVec.ofNat 64 22664 by
        rw [BitVec.add_assoc]; rfl]
      exact ih (t + 1) _ _ (by omega) (by omega) (by simp (disch := decide) only [upd_ne]; exact h1)
        (by simp (disch := decide) only [upd_ne]; exact h4)
        (by simp (disch := decide) only [upd_ne]; exact h0)
        (by simp (disch := decide) only [upd_ne, upd_same])
        (by simp (disch := decide) only [upd_ne]; exact h29) hw' hCL'

theorem stp_pre_sp (hrun : s0.status = .Running) {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (hCL : (P pl ex).CodeLoaded m) (hal : (sp &&& 0b1111#64) = 0#64) (a b : BitVec 5) (ha : a ≠ 31#5)
    (hb : b ≠ 31#5) (off A B : BitVec 64) (hA : sp + off = A) (hB : sp + off + 8#64 = B) (Pre F : SepProp)
    (hm : m ⊨ Pre ∗ memRegion A 8 ∗ memRegion B 8 ∗ F)
    (hf : (P pl ex).fetchMem m pc = some (.stp .W64 (.gpr a) (.gpr b) (.Offset .sp off)))
    (K : ∀ m' : Memory, (m' ⊨ (Pre ∗ (A ↦₆₄ r a) ∗ (B ↦₆₄ r b)) ∗ F) → (P pl ex).CodeLoaded m' →
      Reach cpu (P pl ex) (mkS s0 (pc + 4#64) r sp ps m' v) Q) :
    Reach cpu (P pl ex) (mkS s0 pc r sp ps m v) Q := by
  have hm' : m ⊨ memRegion A 8 ∗ memRegion B 8 ∗ (Pre ∗ F) := Satisfies.of_eq hm (by ac_rfl)
  obtain ⟨c1, c2, hw⟩ := pair_write hm' (r a) (r b)
  refine Reach.mkC hrun hCL hf fun hCL' => ?_
  rw [ex_stp64_sp a b ha hb off hal (by rw [hA]; exact c1) (by rw [hB]; exact c2)] at hCL' ⊢
  simp only [mkS_mem] at hCL'
  have hB' : A + 8#64 = B := by rw [← hA]; exact hB
  rw [hA, hB'] at hCL' ⊢
  exact K _ (Satisfies.of_eq hw (by ac_rfl)) hCL'

theorem stpz_pre_sp (hrun : s0.status = .Running) {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (hCL : (P pl ex).CodeLoaded m) (hal : (sp &&& 0b1111#64) = 0#64)
    (off A B : BitVec 64) (hA : sp + off = A) (hB : sp + off + 8#64 = B) (Pre F : SepProp)
    (hm : m ⊨ Pre ∗ memRegion A 8 ∗ memRegion B 8 ∗ F)
    (hf : (P pl ex).fetchMem m pc = some (.stp .W64 .xzr .xzr (.Offset .sp off)))
    (K : ∀ m' : Memory, (m' ⊨ (Pre ∗ (A ↦₆₄ 0#64) ∗ (B ↦₆₄ 0#64)) ∗ F) → (P pl ex).CodeLoaded m' →
      Reach cpu (P pl ex) (mkS s0 (pc + 4#64) r sp ps m' v) Q) :
    Reach cpu (P pl ex) (mkS s0 pc r sp ps m v) Q := by
  have hm' : m ⊨ memRegion A 8 ∗ memRegion B 8 ∗ (Pre ∗ F) := Satisfies.of_eq hm (by ac_rfl)
  obtain ⟨c1, c2, hw⟩ := pair_write hm' 0#64 0#64
  refine Reach.mkC hrun hCL hf fun hCL' => ?_
  rw [ex_stp_zero_sp off hal (by rw [hA]; exact c1) (by rw [hB]; exact c2)] at hCL' ⊢
  simp only [mkS_mem] at hCL'
  have hB' : A + 8#64 = B := by rw [← hA]; exact hB
  rw [hA, hB'] at hCL' ⊢
  exact K _ (Satisfies.of_eq hw (by ac_rfl)) hCL'

theorem pack_bytes (a b : BitVec 64) (ha : a = w32 (lo32 a)) :
    unpack64 (a + b <<< 32) = serialize [lo32 a, lo32 b] := by
  rw [pack_eq a b ha, unpack64_pair]

theorem rem_add (rem : Nat) (h : rem < 64) :
    BitVec.ofNat 64 rem - BitVec.ofNat 64 64 + (0x040#12).zeroExtend 64 = BitVec.ofNat 64 rem := by
  rw [show (0x040#12).zeroExtend 64 = 64#64 from rfl]; bv_omega

theorem neg_rem (rem : Nat) : -BitVec.ofNat 64 rem = BitVec.ofNat 64 0 - BitVec.ofNat 64 rem := by
  bv_omega

theorem sub1 (O : BitVec 64) : O - (0x001#12).zeroExtend 64 = O - 1#64 := rfl

set_option maxHeartbeats 4000000 in
theorem nh_tail (hP : bsslAeadLib.Placeable pl) (hrun : s0.status = .Running)
    (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128)
    (hCL : (P pl ex).CodeLoaded m) (hcc : ConditionHolds .CC ps = true) (hal : (sp &&& 0b1111#64) = 0#64)
    (rem : Nat) (hrem0 : 0 < rem) (hrem : rem < 64) (h2 : r 2#5 = BitVec.ofNat 64 rem - BitVec.ofNat 64 64)
    (xs y : List (BitVec 8)) (hxl : xs.length = rem) (hyl : y.length = rem) (Rest : SepProp)
    (hm : m ⊨ (r 0#5 ↦ₛ y) ∗ memRegion sp 64 ∗ Rest)
    (hin : ∀ (kb : List (BitVec 8)), kb.length = 64 → ∀ (m : Memory) (t : Nat) (ht : t < rem),
      (m ⊨ (r 0#5 ↦ₛ (xorBytes (xs.take t) kb ++ y.drop t)) ∗ (sp ↦ₛ kb) ∗ Rest) →
      m.canRead (r 1#5 + BitVec.ofNat 64 t) 1 = true ∧ m.read8 (r 1#5 + BitVec.ofNat 64 t) = xs[t]'(by omega))
    (ks : List (BitVec 32)) (hst : nhSt r = ks)
    (hev : ∀ i ∈ nhEven, r (BitVec.ofNat 5 i) = w32 (lo32 (r (BitVec.ofNat 5 i))))
    (K : ∀ (r' : BitVec 5 → BitVec 64) (m' : Memory),
      (m' ⊨ (r 0#5 ↦ₛ xorBytes xs (serialize ks)) ∗ memRegion sp 64 ∗ Rest) → (P pl ex).CodeLoaded m' →
      r' 29#5 = r 29#5 →
      Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 22704) r' sp ps m' v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 22440) r sp ps m v) Q := by
  have fB := fetch_block hP sl_nhB d_nhB (by decide) (by decide) r_nhB hCL
  refine Reach.mk hrun (fetchAt fB 17 22440 rfl rfl) ?_
  rw [ex_bcond, hcc]
  simp only [if_true]
  rw [show pl.base + BitVec.ofNat 64 22440 + 0x0000000000000098#64 = pl.base + BitVec.ofNat 64 22592 by
    rw [BitVec.add_assoc]; rfl]
  refine Reach.mk hrun (fetchAt fB 55 22592 rfl rfl) ?_
  rw [ex_add_imm 2#5 2#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (fetchAt fB 56 22596 rfl rfl) ?_
  rw [ex_sub_imm 0#5 0#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (fetchAt fB 57 22600 rfl rfl) ?_
  rw [ex_add_shift0 1#5 1#5 2#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (fetchAt fB 58 22604 rfl rfl) ?_
  rw [ex_add_shift0 0#5 0#5 2#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (fetchAt fB 59 22608 rfl rfl) ?_
  rw [ex_add_ext_sp 4#5 2#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (fetchAt fB 60 22612 rfl rfl) ?_
  rw [ex_neg 2#5 2#5 (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (fetchAt fB 61 22616 rfl rfl) ?_
  rw [ex_add_shift 5#5 5#5 6#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (fetchAt fB 62 22620 rfl rfl) ?_
  rw [ex_add_shift 7#5 7#5 8#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (fetchAt fB 63 22624 rfl rfl) ?_
  rw [ex_add_shift 9#5 9#5 10#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (fetchAt fB 64 22628 rfl rfl) ?_
  rw [ex_add_shift 11#5 11#5 12#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (fetchAt fB 65 22632 rfl rfl) ?_
  rw [ex_add_shift 13#5 13#5 14#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (fetchAt fB 66 22636 rfl rfl) ?_
  rw [ex_add_shift 15#5 15#5 16#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (fetchAt fB 67 22640 rfl rfl) ?_
  rw [ex_add_shift 17#5 17#5 19#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun (fetchAt fB 68 22644 rfl rfl) ?_
  rw [ex_add_shift 20#5 20#5 21#5 (by decide) (by decide) (by decide), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  have hb0 := open64F (Satisfies.of_eq hm (Q := memRegion sp 64 ∗ ((r 0#5 ↦ₛ y) ∗ Rest)) (by ac_rfl))
  refine stp_pre_sp hrun hCL hal 5#5 7#5 (by decide) (by decide) _ sp (sp + 8#64) (by simp) (by simp) _ _ hb0
    (fetchAt fB 69 22648 rfl rfl) fun m1 hm1 hCL1 => ?_
  rw [pc4]
  refine stp_pre_sp hrun hCL1 hal 9#5 11#5 (by decide) (by decide) _ (sp + 16#64) (sp + 24#64) rfl
    (by simp [BitVec.add_assoc]) _ _ hm1
    (fetchAt (fetch_block hP sl_nhB d_nhB (by decide) (by decide) r_nhB hCL1) 70 22652 rfl rfl)
    fun m2 hm2 hCL2 => ?_
  rw [pc4]
  refine stp_pre_sp hrun hCL2 hal 13#5 15#5 (by decide) (by decide) _ (sp + 32#64) (sp + 40#64) rfl
    (by simp [BitVec.add_assoc]) _ _ hm2
    (fetchAt (fetch_block hP sl_nhB d_nhB (by decide) (by decide) r_nhB hCL2) 71 22656 rfl rfl)
    fun m3 hm3 hCL3 => ?_
  rw [pc4]
  refine stp_pre_sp hrun hCL3 hal 17#5 20#5 (by decide) (by decide) _ (sp + 48#64) (sp + 56#64) rfl
    (by simp [BitVec.add_assoc]) _ _ hm3
    (fetchAt (fetch_block hP sl_nhB d_nhB (by decide) (by decide) r_nhB hCL3) 72 22660 rfl rfl)
    fun m4 hm4 hCL4 => ?_
  rw [pc4]
  have hm5 := cells8_close hm4
  have hkb : unpack64 (r 5#5 + r 6#5 <<< 32) ++ unpack64 (r 7#5 + r 8#5 <<< 32) ++
      unpack64 (r 9#5 + r 10#5 <<< 32) ++ unpack64 (r 11#5 + r 12#5 <<< 32) ++
      unpack64 (r 13#5 + r 14#5 <<< 32) ++ unpack64 (r 15#5 + r 16#5 <<< 32) ++
      unpack64 (r 17#5 + r 19#5 <<< 32) ++ unpack64 (r 20#5 + r 21#5 <<< 32) = serialize ks := by
    rw [pack_bytes _ _ (hev 5 (by decide)), pack_bytes _ _ (hev 7 (by decide)),
      pack_bytes _ _ (hev 9 (by decide)), pack_bytes _ _ (hev 11 (by decide)),
      pack_bytes _ _ (hev 13 (by decide)), pack_bytes _ _ (hev 15 (by decide)),
      pack_bytes _ _ (hev 17 (by decide)), pack_bytes _ _ (hev 20 (by decide)), ← hst]
    simp only [← serialize_append]
    rfl
  simp (disch := decide) only [upd_ne, upd_same, shift64, Nat.reduceMod] at hm5
  rw [hkb] at hm5
  have hkl : (serialize ks).length = 64 := by
    rw [serialize_length, ← hst]; simp [nhSt, nhRegs]
  have fB4 := fetch_block hP sl_nhB d_nhB (by decide) (by decide) r_nhB hCL4
  refine nh_bytes hP hrun sp ps v (r 0#5) (r 1#5) sp rem hrem xs (serialize ks) y hxl hkl hyl Rest
    (hin (serialize ks) hkl) (r 29#5) ?_ rem 0 _ m4 (by omega) hrem0 ?_ ?_ ?_ ?_ ?_ ?_ hCL4
  rotate_left
  · simp (disch := decide) only [upd_ne, upd_same]; rw [h2, rem_add rem hrem]
  · simp (disch := decide) only [upd_ne, upd_same]; rw [h2, rem_add rem hrem]
  · simp (disch := decide) only [upd_ne, upd_same]; rw [h2, rem_add rem hrem, sub1]
  · simp (disch := decide) only [upd_ne, upd_same]; rw [h2, rem_add rem hrem, neg_rem]
  · simp (disch := decide) only [upd_ne, upd_same]
  · have e : xorBytes (xs.take 0) (serialize ks) ++ y.drop 0 = y := by simp [xorBytes]
    rw [e]; exact Satisfies.of_eq hm5 (by ac_rfl)
  intro r' m' hm' hCL' h29'
  have fB' := fetch_block hP sl_nhB d_nhB (by decide) (by decide) r_nhB hCL'
  have hz := sat_sep_mono (Satisfies.of_eq hm' (Q := (sp ↦ₛ serialize ks) ∗
    ((r 0#5 ↦ₛ xorBytes xs (serialize ks)) ∗ Rest)) (by ac_rfl)) (bytes_entails_memRegion sp _)
  rw [hkl] at hz
  have hz0 := open64F hz
  refine stpz_pre_sp hrun hCL' hal _ sp (sp + 8#64) (by simp) (by simp) _ _ hz0
    (fetchAt fB' 79 22688 rfl rfl) fun m1 hm1 hCL1 => ?_
  rw [pc4]
  refine stpz_pre_sp hrun hCL1 hal _ (sp + 16#64) (sp + 24#64) rfl (by simp [BitVec.add_assoc]) _ _ hm1
    (fetchAt (fetch_block hP sl_nhB d_nhB (by decide) (by decide) r_nhB hCL1) 80 22692 rfl rfl)
    fun m2 hm2 hCL2 => ?_
  rw [pc4]
  refine stpz_pre_sp hrun hCL2 hal _ (sp + 32#64) (sp + 40#64) rfl (by simp [BitVec.add_assoc]) _ _ hm2
    (fetchAt (fetch_block hP sl_nhB d_nhB (by decide) (by decide) r_nhB hCL2) 81 22696 rfl rfl)
    fun m3 hm3 hCL3 => ?_
  rw [pc4]
  refine stpz_pre_sp hrun hCL3 hal _ (sp + 48#64) (sp + 56#64) rfl (by simp [BitVec.add_assoc]) _ _ hm3
    (fetchAt (fetch_block hP sl_nhB d_nhB (by decide) (by decide) r_nhB hCL3) 82 22700 rfl rfl)
    fun m4 hm4 hCL4 => ?_
  rw [pc4]
  have hz5 := sat_sep_mono (cells8_close hm4) (bytes_entails_memRegion sp _)
  simp only [List.length_append, unpack64_length] at hz5
  exact K r' m4 (Satisfies.of_eq hz5 (by ac_rfl)) hCL4 h29'
end

end ChachaPoly2Chacha

end
end

section
section
/-! # The input and output buffers of the ChaCha20 kernels (`IoBuf`, in place or separate) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem readable_drop {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs) (k : Nat) :
    Readable m (a + BitVec.ofNat 64 k) (bs.drop k) := by
  intro j hj
  rw [add_add_ofNat]
  simp only [List.length_drop] at hj
  have := h (k + j) (by omega)
  simpa using this

/-- The buffers of a kernel call: the output region, a frame `G` (the separate input), and how the
input is read at any offset while the output is partly written. -/
theorem io_open (b : IoBuf) (hna : b.NoAlias) (hol : b.o.length = b.x.length) {m : Memory} {F0 : SepProp}
    (h : m ⊨ b.pre ∗ F0) :
    ∃ (ip : Bool) (G : SepProp),
      (m ⊨ (b.out ↦ₛ b.o) ∗ G ∗ F0) ∧ (ip = true → b.o = b.x) ∧
      (∀ (m' : Memory) (k : Nat) (y : List (BitVec 8)) (F' : SepProp),
        (m' ⊨ ((b.out + BitVec.ofNat 64 k) ↦ₛ y) ∗ G ∗ F') → (ip = true → y = b.x.drop k) →
        Readable m' (b.inp + BitVec.ofNat 64 k) (b.x.drop k)) ∧
      (∀ (m' : Memory) (y : List (BitVec 8)) (F' : SepProp),
        (m' ⊨ (b.out ↦ₛ y) ∗ G ∗ F') → m' ⊨ b.post y ∗ F') := by
  unfold IoBuf.pre at h
  rw [sepConj_assoc] at h
  obtain ⟨hok, h⟩ := sat_pure_sep.mp h
  unfold IoBuf.Ok at hok
  unfold IoBuf.NoAlias at hna
  rcases hmode : b.mode with _ | ro | _
  · rw [hmode] at hok h
    obtain ⟨e, hl, ht⟩ := hok
    have hox : b.o = b.x := by
      rw [← ht, List.take_of_length_le (by omega)]
    refine ⟨true, emp, Satisfies.of_eq h (by rw [emp_sepConj]), fun _ => hox, ?_, ?_⟩
    · intro m' k y F' hm hy
      have r := readable_of_rw hm
      rw [e, ← hy rfl]; exact r
    · intro m' y F' hm
      simp only [IoBuf.post, hmode]
      exact Satisfies.of_eq hm (by rw [emp_sepConj])
  · rw [hmode] at h
    refine ⟨false, bytesIn ro b.inp b.x, Satisfies.of_eq h (by ac_rfl), fun h => absurd h (by decide), ?_, ?_⟩
    · intro m' k y F' hm _
      have r : Readable m' b.inp b.x := readable_of_bytesIn (ro := ro)
        (F := ((b.out + BitVec.ofNat 64 k) ↦ₛ y) ∗ F') (Satisfies.of_eq hm (by ac_rfl))
      exact readable_drop r k
    · intro m' y F' hm
      simp only [IoBuf.post, hmode]
      exact Satisfies.of_eq hm (by ac_rfl)
  · exact absurd hmode hna

end ChachaPoly2Chacha

end
end

section
section
/-! # The frame of `ChaCha20_ctr32_nohw` and its epilogue (offsets 22556–22584 and 22704–22732) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

/-- The twelve saved registers at `a` (the frame pointer): `x29`, `x30`, then `x19`–`x28`. -/
def nhCells (a : BitVec 64) (s : BitVec 5 → BitVec 64) : SepProp :=
  (a ↦₆₄ s 29#5) ∗ ((a + 8#64) ↦₆₄ s 30#5) ∗ ((a + 16#64) ↦₆₄ s 19#5) ∗ ((a + 24#64) ↦₆₄ s 20#5) ∗
    ((a + 32#64) ↦₆₄ s 21#5) ∗ ((a + 40#64) ↦₆₄ s 22#5) ∗ ((a + 48#64) ↦₆₄ s 23#5) ∗
    ((a + 56#64) ↦₆₄ s 24#5) ∗ ((a + 64#64) ↦₆₄ s 25#5) ∗ ((a + 72#64) ↦₆₄ s 26#5) ∗
    ((a + 80#64) ↦₆₄ s 27#5) ∗ ((a + 88#64) ↦₆₄ s 28#5)

theorem cells_read {m : Memory} {a : BitVec 64} {s : BitVec 5 → BitVec 64} {F : SepProp}
    (h : m ⊨ nhCells a s ∗ F) :
    m.read64 a = s 29#5 ∧ m.canRead a 8 = true ∧ m.read64 (a + 8#64) = s 30#5 ∧ m.canRead (a + 8#64) 8 = true ∧
    m.read64 (a + 16#64) = s 19#5 ∧ m.canRead (a + 16#64) 8 = true ∧
    m.read64 (a + 24#64) = s 20#5 ∧ m.canRead (a + 24#64) 8 = true ∧
    m.read64 (a + 32#64) = s 21#5 ∧ m.canRead (a + 32#64) 8 = true ∧
    m.read64 (a + 40#64) = s 22#5 ∧ m.canRead (a + 40#64) 8 = true ∧
    m.read64 (a + 48#64) = s 23#5 ∧ m.canRead (a + 48#64) 8 = true ∧
    m.read64 (a + 56#64) = s 24#5 ∧ m.canRead (a + 56#64) 8 = true ∧
    m.read64 (a + 64#64) = s 25#5 ∧ m.canRead (a + 64#64) 8 = true ∧
    m.read64 (a + 72#64) = s 26#5 ∧ m.canRead (a + 72#64) 8 = true ∧
    m.read64 (a + 80#64) = s 27#5 ∧ m.canRead (a + 80#64) 8 = true ∧
    m.read64 (a + 88#64) = s 28#5 ∧ m.canRead (a + 88#64) 8 = true := by
  unfold nhCells at h
  have h1 := h
  rw [sepConj_assoc, sepConj_assoc] at h1
  have p1 := pair_read h1
  have p2 := pair_read (Satisfies.of_eq h (Q := ((a + 16#64) ↦₆₄ s 19#5) ∗ ((a + 24#64) ↦₆₄ s 20#5) ∗
    ((a ↦₆₄ s 29#5) ∗ ((a + 8#64) ↦₆₄ s 30#5) ∗
    ((a + 32#64) ↦₆₄ s 21#5) ∗ ((a + 40#64) ↦₆₄ s 22#5) ∗ ((a + 48#64) ↦₆₄ s 23#5) ∗
    ((a + 56#64) ↦₆₄ s 24#5) ∗ ((a + 64#64) ↦₆₄ s 25#5) ∗ ((a + 72#64) ↦₆₄ s 26#5) ∗
    ((a + 80#64) ↦₆₄ s 27#5) ∗ ((a + 88#64) ↦₆₄ s 28#5)) ∗ F) (by ac_rfl))
  have p3 := pair_read (Satisfies.of_eq h (Q := ((a + 32#64) ↦₆₄ s 21#5) ∗ ((a + 40#64) ↦₆₄ s 22#5) ∗
    ((a ↦₆₄ s 29#5) ∗ ((a + 8#64) ↦₆₄ s 30#5) ∗ ((a + 16#64) ↦₆₄ s 19#5) ∗ ((a + 24#64) ↦₆₄ s 20#5) ∗
    ((a + 48#64) ↦₆₄ s 23#5) ∗
    ((a + 56#64) ↦₆₄ s 24#5) ∗ ((a + 64#64) ↦₆₄ s 25#5) ∗ ((a + 72#64) ↦₆₄ s 26#5) ∗
    ((a + 80#64) ↦₆₄ s 27#5) ∗ ((a + 88#64) ↦₆₄ s 28#5)) ∗ F) (by ac_rfl))
  have p4 := pair_read (Satisfies.of_eq h (Q := ((a + 48#64) ↦₆₄ s 23#5) ∗ ((a + 56#64) ↦₆₄ s 24#5) ∗
    ((a ↦₆₄ s 29#5) ∗ ((a + 8#64) ↦₆₄ s 30#5) ∗ ((a + 16#64) ↦₆₄ s 19#5) ∗ ((a + 24#64) ↦₆₄ s 20#5) ∗
    ((a + 32#64) ↦₆₄ s 21#5) ∗ ((a + 40#64) ↦₆₄ s 22#5) ∗
    ((a + 64#64) ↦₆₄ s 25#5) ∗ ((a + 72#64) ↦₆₄ s 26#5) ∗
    ((a + 80#64) ↦₆₄ s 27#5) ∗ ((a + 88#64) ↦₆₄ s 28#5)) ∗ F) (by ac_rfl))
  have p5 := pair_read (Satisfies.of_eq h (Q := ((a + 64#64) ↦₆₄ s 25#5) ∗ ((a + 72#64) ↦₆₄ s 26#5) ∗
    ((a ↦₆₄ s 29#5) ∗ ((a + 8#64) ↦₆₄ s 30#5) ∗ ((a + 16#64) ↦₆₄ s 19#5) ∗ ((a + 24#64) ↦₆₄ s 20#5) ∗
    ((a + 32#64) ↦₆₄ s 21#5) ∗ ((a + 40#64) ↦₆₄ s 22#5) ∗ ((a + 48#64) ↦₆₄ s 23#5) ∗
    ((a + 56#64) ↦₆₄ s 24#5) ∗
    ((a + 80#64) ↦₆₄ s 27#5) ∗ ((a + 88#64) ↦₆₄ s 28#5)) ∗ F) (by ac_rfl))
  have p6 := pair_read (Satisfies.of_eq h (Q := ((a + 80#64) ↦₆₄ s 27#5) ∗ ((a + 88#64) ↦₆₄ s 28#5) ∗
    ((a ↦₆₄ s 29#5) ∗ ((a + 8#64) ↦₆₄ s 30#5) ∗ ((a + 16#64) ↦₆₄ s 19#5) ∗ ((a + 24#64) ↦₆₄ s 20#5) ∗
    ((a + 32#64) ↦₆₄ s 21#5) ∗ ((a + 40#64) ↦₆₄ s 22#5) ∗ ((a + 48#64) ↦₆₄ s 23#5) ∗
    ((a + 56#64) ↦₆₄ s 24#5) ∗ ((a + 64#64) ↦₆₄ s 25#5) ∗ ((a + 72#64) ↦₆₄ s 26#5)) ∗ F) (by ac_rfl))
  exact ⟨p1.1, p1.2.1, p1.2.2.1, p1.2.2.2, p2.1, p2.2.1, p2.2.2.1, p2.2.2.2, p3.1, p3.2.1, p3.2.2.1,
    p3.2.2.2, p4.1, p4.2.1, p4.2.2.1, p4.2.2.2, p5.1, p5.2.1, p5.2.2.1, p5.2.2.2, p6.1, p6.2.1, p6.2.2.1,
    p6.2.2.2⟩

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
  {s0 : State} {Q : State → Prop}

set_option maxHeartbeats 4000000 in
/-- The epilogue at text offset `E`: restore `x19`–`x28` from the frame at `x29`, drop the buffer,
pop `x29`, `x30`, return. -/
theorem nh_epi (hrun : s0.status = .Running) (E : Nat) (r : BitVec 5 → BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) (A : BitVec 64) (s : BitVec 5 → BitVec 64) (F : SepProp)
    (hA : (A &&& 0b1111#64) = 0#64) (h29 : r 29#5 = A) (hm : m ⊨ nhCells A s ∗ F)
    (f0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 E) =
      some (.ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset (.gpr 29#5) 16#64)))
    (f1 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (E + 4)) =
      some (.addSubImm .W64 .ADD .sp .sp 0x040#12 false))
    (f2 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (E + 4 + 4)) =
      some (.ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset (.gpr 29#5) 32#64)))
    (f3 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (E + 4 + 4 + 4)) =
      some (.ldp .W64 false (.gpr 23#5) (.gpr 24#5) (.Offset (.gpr 29#5) 48#64)))
    (f4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (E + 4 + 4 + 4 + 4)) =
      some (.ldp .W64 false (.gpr 25#5) (.gpr 26#5) (.Offset (.gpr 29#5) 64#64)))
    (f5 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (E + 4 + 4 + 4 + 4 + 4)) =
      some (.ldp .W64 false (.gpr 27#5) (.gpr 28#5) (.Offset (.gpr 29#5) 80#64)))
    (f6 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (E + 4 + 4 + 4 + 4 + 4 + 4)) =
      some (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x60#64)))
    (f7 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (E + 4 + 4 + 4 + 4 + 4 + 4 + 4)) =
      some (.ret (.gpr 30#5)))
    (K : ∀ r' : BitVec 5 → BitVec 64, (∀ i, 19 ≤ i → i ≤ 30 → r' (BitVec.ofNat 5 i) = s (BitVec.ofNat 5 i)) →
      (∀ i, i < 19 → r' (BitVec.ofNat 5 i) = r (BitVec.ofNat 5 i)) →
      Reach cpu (P pl ex) (mkS s0 (s 30#5) r' (A + 96#64) ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 E) r (A - 64#64) ps m v) Q := by
  obtain ⟨q0, c0, q1, c1, q2, c2, q3, c3, q4, c4, q5, c5, q6, c6, q7, c7, q8, c8, q9, c9, q10, c10,
    q11, c11⟩ := cells_read hm
  refine Reach.mk hrun f0 ?_
  rw [ex_ldp64_gpr 19#5 20#5 29#5 (by decide) (by decide) (by decide) _ (by (try simp (disch := decide) only [upd_ne]); rw [h29]; exact c2)
    (by (try simp (disch := decide) only [upd_ne]); rw [h29, BitVec.add_assoc]; exact c3), pc4]
  refine Reach.mk hrun f1 ?_
  rw [ex_addsp, pc4]
  have hsp : A - 64#64 + (0x040#12).zeroExtend 64 = A := by simp; exact BitVec.sub_add_cancel _ _
  rw [hsp]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun f2 ?_
  rw [ex_ldp64_gpr 21#5 22#5 29#5 (by decide) (by decide) (by decide) _ (by (try simp (disch := decide) only [upd_ne]); rw [h29]; exact c4)
    (by (try simp (disch := decide) only [upd_ne]); rw [h29, BitVec.add_assoc]; exact c5), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun f3 ?_
  rw [ex_ldp64_gpr 23#5 24#5 29#5 (by decide) (by decide) (by decide) _ (by (try simp (disch := decide) only [upd_ne]); rw [h29]; exact c6)
    (by (try simp (disch := decide) only [upd_ne]); rw [h29, BitVec.add_assoc]; exact c7), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun f4 ?_
  rw [ex_ldp64_gpr 25#5 26#5 29#5 (by decide) (by decide) (by decide) _ (by (try simp (disch := decide) only [upd_ne]); rw [h29]; exact c8)
    (by (try simp (disch := decide) only [upd_ne]); rw [h29, BitVec.add_assoc]; exact c9), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun f5 ?_
  rw [ex_ldp64_gpr 27#5 28#5 29#5 (by decide) (by decide) (by decide) _ (by (try simp (disch := decide) only [upd_ne]); rw [h29]; exact c10)
    (by (try simp (disch := decide) only [upd_ne]); rw [h29, BitVec.add_assoc]; exact c11), pc4]
  try simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk hrun f6 ?_
  rw [ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) _ hA c0 c1, pc4]
  refine Reach.mk hrun f7 ?_
  rw [ex_ret]
  try simp (disch := decide) only [upd_ne, upd_same]
  rw [h29, BitVec.add_assoc, q1]
  refine K _ ?_ ?_
  · intro i h1 h2
    interval_cases i <;>
      simp (disch := decide) only [upd_ne, upd_same, h29, BitVec.add_assoc, BitVec.reduceAdd,
        BitVec.ofNat_eq_ofNat, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11]
  · intro i hi
    interval_cases i <;> simp (disch := decide) only [upd_ne, BitVec.ofNat_eq_ofNat]
end

end ChachaPoly2Chacha

end
end

section
section
/-! # The block loop of `ChaCha20_ctr32_nohw` (offset 21912 to the epilogues) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem cc64 (x : BitVec 64) : ConditionHolds .CC (cmpFlags x 64) = decide (x.toNat < 64) := by
  simp only [ConditionHolds, cmpFlags, c_eq]
  by_cases h : x.toNat < 64 <;> simp [h] <;> omega

theorem hi64 (x : BitVec 64) : ConditionHolds .HI (cmpFlags x 64) = decide (64 < x.toNat) := by
  unfold cmpFlags; rw [hi_cmp]; simp

theorem block_eq (key nonce : List (BitVec 8)) (c : BitVec 32) :
    chacha20Block key c nonce = serialize (nhOut (initState key c nonce)) := by
  unfold chacha20Block nhOut; dsimp only; rw [foldl_range_iterate]

theorem enc_prefix_length (key nonce : List (BitVec 8)) (ctr : BitVec 32) (x : List (BitVec 8)) :
    ∀ j, 64 * j ≤ x.length → (chacha20Encrypt key ctr nonce (x.take (64 * j))).length = 64 * j
  | 0, _ => by simp [chacha20Encrypt]
  | j + 1, h => by
    rw [enc_take_succ key nonce ctr x j (by omega), List.length_append,
      enc_prefix_length key nonce ctr x j (by omega), xorBytes_length, block_length]
    simp; omega

/-- The last block: the prefix of full blocks and the XOR of what is left. -/
theorem enc_last (key nonce : List (BitVec 8)) (ctr : BitVec 32) (x : List (BitVec 8)) (j : Nat)
    (h1 : 64 * j < x.length) (h2 : x.length ≤ 64 * (j + 1)) :
    chacha20Encrypt key ctr nonce x = chacha20Encrypt key ctr nonce (x.take (64 * j)) ++
      xorBytes (x.drop (64 * j)) (chacha20Block key (ctr + BitVec.ofNat 32 j) nonce) := by
  have e := enc_take_succ key nonce ctr x j h1
  rw [List.take_of_length_le h2] at e
  rw [List.take_of_length_le (l := x.drop (64 * j)) (by simp; omega)] at e
  exact e

theorem take_drop8 (bs : List (BitVec 8)) (k : Nat) (hk : 8 * k + 8 ≤ 64) :
    ((bs.take 64).drop (8 * k)).take 8 = (bs.drop (8 * k)).take 8 := by
  rw [List.drop_take, List.take_take]; congr 1; omega

theorem ofNat_sub64 (a : Nat) (h : 64 ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 64 = BitVec.ofNat 64 (a - 64) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub]
  omega

theorem add64 (X : BitVec 64) (j : Nat) :
    X + BitVec.ofNat 64 (64 * j) + 64#64 = X + BitVec.ofNat 64 (64 * (j + 1)) := by
  rw [show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, add_add_ofNat]; congr 2

theorem add1 (X : BitVec 64) (j : Nat) :
    X + BitVec.ofNat 64 j + 1#64 = X + BitVec.ofNat 64 (j + 1) := by
  rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, add_add_ofNat]

/-- The packed key and nonce registers at block `j`. -/
def PkOk (r P : BitVec 5 → BitVec 64) (j : Nat) : Prop :=
  r 22#5 = P 22#5 ∧ r 23#5 = P 23#5 ∧ r 24#5 = P 24#5 ∧ r 25#5 = P 25#5 ∧ r 26#5 = P 26#5 ∧
    r 27#5 = P 27#5 ∧ r 28#5 = P 28#5 + BitVec.ofNat 64 j ∧ r 30#5 = P 30#5

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
  {s0 : State} {Q : State → Prop}

set_option maxHeartbeats 8000000 in
theorem nh_outer (hP : bsslAeadLib.Placeable pl) (hcpu : CpuHas cbits cpu) (hrun : s0.status = .Running)
    (v : BitVec 5 → BitVec 128) (SP SP1 : BitVec 64) (hal : (SP &&& 0b1111#64) = 0#64)
    (key nonce : List (BitVec 8)) (ctr : BitVec 32) (x : List (BitVec 8)) (X0 X1 : BitVec 64)
    (hn : x.length < 2 ^ 64) (Pv : BitVec 5 → BitVec 64)
    (hinit : ∀ (r : BitVec 5 → BitVec 64) (j : Nat), 64 * j < x.length → PkOk r Pv j →
      nhInit r = initState key (ctr + BitVec.ofNat 32 j) nonce)
    (ip : Bool) (G W : SepProp)
    (hrd : ∀ (m' : Memory) (k : Nat) (y : List (BitVec 8)) (F' : SepProp),
      (m' ⊨ ((X0 + BitVec.ofNat 64 k) ↦ₛ y) ∗ G ∗ F') → (ip = true → y = x.drop k) →
      Readable m' (X1 + BitVec.ofNat 64 k) (x.drop k))
    (K : ∀ (E : Nat) (r' : BitVec 5 → BitVec 64) (m' : Memory) (ps' : PState), (E = 22556 ∨ E = 22704) →
      (m' ⊨ (X0 ↦ₛ chacha20Encrypt key ctr nonce x) ∗ memRegion SP 64 ∗ G ∗ W) →
      (P pl ex).CodeLoaded m' → r' 29#5 = SP1 →
      Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 E) r' SP ps' m' v) Q) :
    ∀ (N j : Nat) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (y : List (BitVec 8)),
      x.length ≤ 64 * (j + N) → 64 * j < x.length →
      r 0#5 = X0 + BitVec.ofNat 64 (64 * j) → r 1#5 = X1 + BitVec.ofNat 64 (64 * j) →
      r 2#5 = BitVec.ofNat 64 (x.length - 64 * j) → PkOk r Pv j → r 29#5 = SP1 →
      y.length = x.length - 64 * j → (ip = true → y = x.drop (64 * j)) →
      (m ⊨ (X0 ↦ₛ chacha20Encrypt key ctr nonce (x.take (64 * j))) ∗
        ((X0 + BitVec.ofNat 64 (64 * j)) ↦ₛ y) ∗ memRegion SP 64 ∗ G ∗ W) →
      (P pl ex).CodeLoaded m →
      Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 21912) r SP ps m v) Q := by
  intro N
  induction N with
  | zero => intro j r ps m y h1 h2; omega
  | succ N ih =>
    intro j r ps m y hN hj h0 h1 h2 hpk h29 hyl hyi hm hCL
    obtain ⟨p22, p23, p24, p25, p26, p27, p28, p30⟩ := hpk
    have hi := hinit r j hj ⟨p22, p23, p24, p25, p26, p27, p28, p30⟩
    have hrd0 : Readable m (X1 + BitVec.ofNat 64 (64 * j)) (x.drop (64 * j)) :=
      hrd m (64 * j) y _ (Satisfies.of_eq hm (Q := ((X0 + BitVec.ofNat 64 (64 * j)) ↦ₛ y) ∗ G ∗
        ((X0 ↦ₛ chacha20Encrypt key ctr nonce (x.take (64 * j))) ∗ memRegion SP 64 ∗ W)) (by ac_rfl)) hyi
    refine nh_block hP hcpu hrun r SP ps m v hCL fun r' hst hev h4 h2' hk => ?_
    rw [hi] at hst
    have k0 : r' 0#5 = X0 + BitVec.ofNat 64 (64 * j) := (hk 0 (by decide)).trans h0
    have k1 : r' 1#5 = X1 + BitVec.ofNat 64 (64 * j) := (hk 1 (by decide)).trans h1
    have k29 : r' 29#5 = SP1 := (hk 29 (by decide)).trans h29
    rw [h2] at h2'
    by_cases hlt : x.length - 64 * j < 64
    · -- the last, partial block
      have hcc : ConditionHolds .CC (cmpFlags (r 2#5) 64) = true := by
        rw [h2, cc64]; simp; rw [Nat.mod_eq_of_lt (by omega)]; omega
      refine nh_tail hP hrun r' SP _ m v hCL hcc hal (x.length - 64 * j) (by omega) hlt h2' (x.drop (64 * j)) y
        (by simp) hyl ((X0 ↦ₛ chacha20Encrypt key ctr nonce (x.take (64 * j))) ∗ G ∗ W) ?_ ?_ _ hst hev ?_
      · rw [k0]; exact Satisfies.of_eq hm (by ac_rfl)
      · intro kb hkb m' t ht hm'
        have hl : (xorBytes ((x.drop (64 * j)).take t) kb).length = t := by
          simp [xorBytes_length]; omega
        rw [k0, pointsToBytes_append, hl, add_add_ofNat] at hm'
        have r := hrd m' (64 * j + t) (y.drop t) _ (Satisfies.of_eq hm'
          (Q := ((X0 + BitVec.ofNat 64 (64 * j + t)) ↦ₛ y.drop t) ∗ G ∗
            (((X0 + BitVec.ofNat 64 (64 * j)) ↦ₛ xorBytes ((x.drop (64 * j)).take t) kb) ∗ (SP ↦ₛ kb) ∗
              (X0 ↦ₛ chacha20Encrypt key ctr nonce (x.take (64 * j))) ∗ W)) (by ac_rfl))
          (fun h => by rw [hyi h, List.drop_drop])
        rw [k1, add_add_ofNat]
        refine ⟨?_, ?_⟩
        · have := canRead_slice r 0 1 (by simp; omega)
          simpa using this
        · have := read8_of r 0 (by simp; omega)
          simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at this
          rw [this]
          simp [List.getElem_drop]
      · intro r'' m' hm' hCL' h29'
        refine K 22704 r'' m' _ (Or.inr rfl) ?_ hCL' (h29'.trans k29)
        rw [enc_last key nonce ctr x j hj (by omega), pointsToBytes_append,
          enc_prefix_length key nonce ctr x j (by omega), block_eq, ← k0]
        exact Satisfies.of_eq hm' (by ac_rfl)
    · -- a full block
      have hcc : ConditionHolds .CC (cmpFlags (r 2#5) 64) = false := by
        rw [h2, cc64]; simp; rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hm1 := hm
      rw [show y = y.take 64 ++ y.drop 64 from (List.take_append_drop _ _).symm, pointsToBytes_append] at hm1
      have hlen : (y.take 64).length = 64 := by simp; omega
      rw [hlen] at hm1
      have hm2 := sat_sep_mono (Satisfies.of_eq hm1 (Q := ((X0 + BitVec.ofNat 64 (64 * j)) ↦ₛ y.take 64) ∗
        (((X0 + BitVec.ofNat 64 (64 * j) + BitVec.ofNat 64 64) ↦ₛ y.drop 64) ∗
          (X0 ↦ₛ chacha20Encrypt key ctr nonce (x.take (64 * j))) ∗ memRegion SP 64 ∗ G ∗ W)) (by ac_rfl))
        (bytes_entails_memRegion _ _)
      rw [hlen, ← k0] at hm2
      refine nh_full hP hrun r' SP _ m v hCL hcc ((x.drop (64 * j)).take 64) (by simp; omega) ?_ _ hm2 _ hst
        hev ?_
      · intro k hk
        rw [k1, take_drop8 _ k (by omega)]
        exact ⟨canRead_slice hrd0 (8 * k) 8 (by simp; omega), unpack64_read hrd0 (8 * k) (by simp; omega)⟩
      intro r'' m' hm' hCL' q0 q1 q28 qk
      rw [hi64, h2]
      have hx : (BitVec.ofNat 64 (x.length - 64 * j)).toNat = x.length - 64 * j := by
        simp; omega
      rw [hx]
      have hblk := enc_take_succ key nonce ctr x j hj
      rw [← block_eq] at hm'
      have hm3 : m' ⊨ (X0 ↦ₛ chacha20Encrypt key ctr nonce (x.take (64 * (j + 1)))) ∗
          ((X0 + BitVec.ofNat 64 (64 * (j + 1))) ↦ₛ y.drop 64) ∗ memRegion SP 64 ∗ G ∗ W := by
        rw [hblk, pointsToBytes_append, enc_prefix_length key nonce ctr x j (by omega), ← k0,
          show X0 + BitVec.ofNat 64 (64 * (j + 1)) = r' 0#5 + BitVec.ofNat 64 64 by
            rw [k0, add_add_ofNat]; congr 2]
        rw [k0] at hm' ⊢
        exact Satisfies.of_eq hm' (by ac_rfl)
      by_cases hgt : 64 < x.length - 64 * j
      · simp only [hgt, decide_true, if_true]
        refine ih (j + 1) r'' _ m' (y.drop 64) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ (by simp; omega)
          (fun h => by rw [hyi h, List.drop_drop, Nat.mul_succ]) hm3 hCL'
        · rw [q0, k0, add64]
        · rw [q1, k1, add64]
        · rw [qk 2 (by decide), h2', ofNat_sub64 _ (by omega) (by omega)]; congr 1
        · have e : ∀ i ∈ [22, 23, 24, 25, 26, 27, 30], r'' (BitVec.ofNat 5 i) = r (BitVec.ofNat 5 i) :=
            fun i hi => (qk i (by simp [nhFullKeep] at hi ⊢; omega)).trans
              (hk i (by simp [nhBlkKeep] at hi ⊢; omega))
          refine ⟨(e 22 (by decide)).trans p22, (e 23 (by decide)).trans p23, (e 24 (by decide)).trans p24,
            (e 25 (by decide)).trans p25, (e 26 (by decide)).trans p26, (e 27 (by decide)).trans p27, ?_,
            (e 30 (by decide)).trans p30⟩
          rw [q28, hk 28 (by decide), p28, add1]
        · rw [qk 29 (by decide), k29]
      · simp only [hgt, decide_false, Bool.false_eq_true, if_false]
        have hxl : x.length = 64 * (j + 1) := by omega
        refine K 22556 r'' m' _ (Or.inl rfl) ?_ hCL' (by rw [qk 29 (by decide), k29])
        have hyd : y.drop 64 = [] := List.drop_eq_nil_of_le (by omega)
        rw [hyd, pointsToBytes_nil, ← hxl, List.take_length] at hm3
        exact Satisfies.of_eq hm3 (by rw [emp_sepConj])
end

end ChachaPoly2Chacha

end
end

section
section
/-! # The packed input state of `ChaCha20_ctr32_nohw` from the loaded words -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem lo32_byte (x : BitVec 64) (j : Nat) (hj : j < 4) :
    (lo32 x).extractLsb' (8 * j) 8 = x.extractLsb' (8 * j) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', lo32, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
  simp [hi]; omega

theorem hi32_byte (x : BitVec 64) (j : Nat) (hj : j < 4) :
    (lo32 (x >>> 32)).extractLsb' (8 * j) 8 = x.extractLsb' (8 * (j + 4)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', lo32, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight]
  simp [hi, show 8 * j + i < 32 by omega]
  congr 1; omega

theorem rd_lo {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs) (i : Nat)
    (hi : 4 * i + 8 ≤ bs.length) :
    lo32 (m.read64 (a + BitVec.ofNat 64 (4 * i))) = leWord bs i := by
  rw [← read32_leWord h i (by omega)]
  apply ChachaPolyPort.eq_of_bytes
  intro j hj
  simp only [ChachaPolyPort.byte]
  rw [lo32_byte _ j (by omega), read64_of h (4 * i) hi j (by omega), read32_of h (4 * i) (by omega) j (by omega)]

theorem rd_hi {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs) (i : Nat)
    (hi : 4 * i + 8 ≤ bs.length) :
    lo32 (m.read64 (a + BitVec.ofNat 64 (4 * i)) >>> 32) = leWord bs (i + 1) := by
  rw [← read32_leWord h (i + 1) (by omega)]
  apply ChachaPolyPort.eq_of_bytes
  intro j hj
  simp only [ChachaPolyPort.byte]
  rw [hi32_byte _ j (by omega), read64_of h (4 * i) hi (j + 4) (by omega),
    read32_of h (4 * (i + 1)) (by omega) j (by omega)]
  congr 1; omega

theorem hi_add (x : BitVec 64) (j : Nat) (h : x.toNat % 2 ^ 32 + j < 2 ^ 32) :
    (x + BitVec.ofNat 64 j) >>> 32 = x >>> 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  omega

theorem leWord_leN (c : BitVec 32) (rest : List (BitVec 8)) : leWord (leN 4 c.toNat ++ rest) 0 = c := by
  simp only [leWord, leN, List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append, Nat.mul_zero, Nat.zero_add]
  simp only [getElem!_pos, List.getElem!_cons_zero, List.getElem!_cons_succ]
  apply ChachaPolyPort.eq_of_bytes
  intro j hj
  simp only [ChachaPolyPort.byte, BitVec.append_eq]
  have hj4 : j < 4 := by omega
  open ChachaPolyPort in
  interval_cases j
  · rw [byte_append_lo _ _ _ (by decide), byte_append_lo _ _ _ (by decide),
      byte_append_lo _ _ _ (by decide)]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb']
  · rw [byte_append_lo _ _ _ (by decide), byte_append_lo _ _ _ (by decide),
      byte_append_hi _ _ _ (by decide)]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
  · rw [byte_append_lo _ _ _ (by decide), byte_append_hi _ _ _ (by decide)]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
  · rw [byte_append_hi _ _ _ (by decide)]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]

theorem sigma_words :
    [leWord bsslAeadPlacedData14 0, leWord bsslAeadPlacedData14 1, leWord bsslAeadPlacedData14 2,
      leWord bsslAeadPlacedData14 3] = constants := by decide

theorem nh_init {m : Memory} {S K C : BitVec 64} {key nonce : List (BitVec 8)} {ctr : BitVec 32}
    (r : BitVec 5 → BitVec 64) (j : Nat)
    (hS : Readable m S bsslAeadPlacedData14) (hK : Readable m K key)
    (hC : Readable m C (leN 4 ctr.toNat ++ nonce)) (hkl : key.length = 32) (hnl : nonce.length = 12)
    (hj : ctr.toNat + j < 2 ^ 32)
    (a22 : r 22#5 = m.read64 S) (a23 : r 23#5 = m.read64 (S + BitVec.ofNat 64 (4 * 2)))
    (a24 : r 24#5 = m.read64 K) (a25 : r 25#5 = m.read64 (K + BitVec.ofNat 64 (4 * 2)))
    (a26 : r 26#5 = m.read64 (K + BitVec.ofNat 64 (4 * 4)))
    (a27 : r 27#5 = m.read64 (K + BitVec.ofNat 64 (4 * 6)))
    (a28 : r 28#5 = m.read64 C + BitVec.ofNat 64 j)
    (a30 : r 30#5 = m.read64 (C + BitVec.ofNat 64 4 + BitVec.ofNat 64 (4 * 1))) :
    nhInit r = initState key (ctr + BitVec.ofNat 32 j) nonce := by
  have hSl : bsslAeadPlacedData14.length = 88 := by decide
  have hCl : (leN 4 ctr.toNat ++ nonce).length = 16 := by simp [leN, hnl]
  have hN : Readable m (C + BitVec.ofNat 64 4) nonce := by
    have := readable_drop hC 4
    rwa [show (leN 4 ctr.toNat ++ nonce).drop 4 = nonce by simp [leN]] at this
  have z : ∀ a : BitVec 64, a = a + BitVec.ofNat 64 (4 * 0) := fun a => by simp
  have c0 : lo32 (m.read64 C) = ctr := by
    rw [z C, rd_lo hC 0 (by omega)]; exact leWord_leN ctr nonce
  have c1 : lo32 (m.read64 C >>> 32) = leWord nonce 0 := by
    rw [z C, rd_hi hC 0 (by omega)]
    rw [← read32_leWord hN 0 (by omega), ← read32_leWord hC 1 (by omega), add_add_ofNat]
  have hcar : (m.read64 C).toNat % 2 ^ 32 + j < 2 ^ 32 := by
    have e : (m.read64 C).toNat % 2 ^ 32 = ctr.toNat := by
      rw [← c0]; simp [lo32]
    omega
  simp only [nhInit, nhPk, List.flatMap_cons, List.flatMap_nil, List.append_nil, initState, leWords,
    List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, List.append_assoc]
  rw [show (BitVec.ofNat 5 22) = 22#5 from rfl, show (BitVec.ofNat 5 23) = 23#5 from rfl,
    show (BitVec.ofNat 5 24) = 24#5 from rfl, show (BitVec.ofNat 5 25) = 25#5 from rfl,
    show (BitVec.ofNat 5 26) = 26#5 from rfl, show (BitVec.ofNat 5 27) = 27#5 from rfl,
    show (BitVec.ofNat 5 28) = 28#5 from rfl, show (BitVec.ofNat 5 30) = 30#5 from rfl]
  rw [a22, a23, a24, a25, a26, a27, a28, a30, hi_add _ _ hcar, lo32_add, c0, c1,
    rd_lo hS 2 (by omega), rd_hi hS 2 (by omega), rd_lo hK 2 (by omega), rd_hi hK 2 (by omega),
    rd_lo hK 4 (by omega), rd_hi hK 4 (by omega), rd_lo hK 6 (by omega), rd_hi hK 6 (by omega),
    rd_lo hN 1 (by omega), rd_hi hN 1 (by omega), z S, rd_lo hS 0 (by omega), rd_hi hS 0 (by omega),
    z K, rd_lo hK 0 (by omega), rd_hi hK 0 (by omega), ← sigma_words]
  simp [lo32]

end ChachaPoly2Chacha

end
end

section
section
/-! # `ChaCha20_ctr32_nohw` from the end of the prologue (offset 21912) to the return -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
  {s0 : State} {Q : State → Prop}

set_option maxHeartbeats 4000000 in
theorem nh_main (hP : bsslAeadLib.Placeable pl) (hcpu : CpuHas cbits cpu) (hrun : s0.status = .Running)
    (v : BitVec 5 → BitVec 128) (A : BitVec 64) (hA : (A &&& 0b1111#64) = 0#64)
    (hSP : ((A - 64#64) &&& 0b1111#64) = 0#64)
    (key nonce : List (BitVec 8)) (ctr : BitVec 32) (x : List (BitVec 8)) (X0 X1 : BitVec 64)
    (hn : x.length < 2 ^ 64) (hpos : 0 < x.length) (hctr : ctr.toNat + (x.length + 63) / 64 ≤ 2 ^ 32)
    (hkl : key.length = 32) (hnl : nonce.length = 12)
    (S K C : BitVec 64) (ip : Bool) (G Wr : SepProp) (s : BitVec 5 → BitVec 64)
    (hrd : ∀ (m' : Memory) (k : Nat) (y : List (BitVec 8)) (F' : SepProp),
      (m' ⊨ ((X0 + BitVec.ofNat 64 k) ↦ₛ y) ∗ G ∗ F') → (ip = true → y = x.drop k) →
      Readable m' (X1 + BitVec.ofNat 64 k) (x.drop k))
    (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (y : List (BitVec 8))
    (hyl : y.length = x.length) (hyi : ip = true → y = x)
    (hm : m ⊨ (X0 ↦ₛ y) ∗ memRegion (A - 64#64) 64 ∗ G ∗ (nhCells A s ∗ Wr))
    (hS : Readable m S bsslAeadPlacedData14) (hK : Readable m K key)
    (hC : Readable m C (leN 4 ctr.toNat ++ nonce))
    (r0 : r 0#5 = X0) (r1 : r 1#5 = X1) (r2 : r 2#5 = BitVec.ofNat 64 x.length) (r29 : r 29#5 = A)
    (a22 : r 22#5 = m.read64 S) (a23 : r 23#5 = m.read64 (S + 8#64))
    (a24 : r 24#5 = m.read64 K) (a25 : r 25#5 = m.read64 (K + 8#64))
    (a26 : r 26#5 = m.read64 (K + 16#64)) (a27 : r 27#5 = m.read64 (K + 24#64))
    (a28 : r 28#5 = m.read64 C) (a30 : r 30#5 = m.read64 (C + 8#64))
    (hCL : (P pl ex).CodeLoaded m)
    (Kf : ∀ (r' : BitVec 5 → BitVec 64) (m' : Memory) (ps' : PState),
      (∀ i, 19 ≤ i → i ≤ 30 → r' (BitVec.ofNat 5 i) = s (BitVec.ofNat 5 i)) →
      (m' ⊨ (X0 ↦ₛ chacha20Encrypt key ctr nonce x) ∗ memRegion (A - 64#64) 64 ∗ G ∗ (nhCells A s ∗ Wr)) →
      Reach cpu (P pl ex) (mkS s0 (s 30#5) r' (A + 96#64) ps' m' v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 21912) r (A - 64#64) ps m v) Q := by
  have z : ∀ a : BitVec 64, a + BitVec.ofNat 64 (64 * 0) = a := fun a => by simp
  refine nh_outer hP hcpu hrun v (A - 64#64) A hSP key nonce ctr x X0 X1 hn r ?_ ip G (nhCells A s ∗ Wr)
    hrd ?_ x.length 0 r ps m y (by omega) (by omega) (by rw [z]; exact r0) (by rw [z]; exact r1)
    (by rw [r2]; simp) ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp, rfl⟩ r29 (by omega) (by simpa using hyi) ?_ hCL
  · intro r' j hj hpk
    obtain ⟨p22, p23, p24, p25, p26, p27, p28, p30⟩ := hpk
    exact nh_init r' j hS hK hC hkl hnl (by omega) (p22.trans a22) (p23.trans a23) (p24.trans a24)
      (p25.trans a25) (p26.trans a26) (p27.trans a27) (by rw [p28, a28])
      (by rw [p30, a30, add_add_ofNat])
  · intro E r' m' ps' hE hm' hCL' h29
    have hm'' : m' ⊨ nhCells A s ∗ ((X0 ↦ₛ chacha20Encrypt key ctr nonce x) ∗ memRegion (A - 64#64) 64 ∗ G ∗ Wr) :=
      Satisfies.of_eq hm' (by ac_rfl)
    have fB := fetch_block hP sl_nhB d_nhB (by decide) (by decide) r_nhB hCL'
    have K' : ∀ r'' : BitVec 5 → BitVec 64,
        (∀ i, 19 ≤ i → i ≤ 30 → r'' (BitVec.ofNat 5 i) = s (BitVec.ofNat 5 i)) →
        (∀ i, i < 19 → r'' (BitVec.ofNat 5 i) = r' (BitVec.ofNat 5 i)) →
        Reach cpu (P pl ex) (mkS s0 (s 30#5) r'' (A + 96#64) ps' m' v) Q :=
      fun r'' hs _ => Kf r'' m' ps' hs (Satisfies.of_eq hm' (by ac_rfl))
    rcases hE with rfl | rfl
    · exact nh_epi hrun 22556 r' ps' m' v A s _ hA h29 hm''
        (fetchAt fB 46 22556 rfl rfl) (fetchAt fB 47 _ rfl rfl) (fetchAt fB 48 _ rfl rfl)
        (fetchAt fB 49 _ rfl rfl) (fetchAt fB 50 _ rfl rfl) (fetchAt fB 51 _ rfl rfl)
        (fetchAt fB 52 _ rfl rfl) (fetchAt fB 53 _ rfl rfl) K'
    · exact nh_epi hrun 22704 r' ps' m' v A s _ hA h29 hm''
        (fetchAt fB 83 22704 rfl rfl) (fetchAt fB 84 _ rfl rfl) (fetchAt fB 85 _ rfl rfl)
        (fetchAt fB 86 _ rfl rfl) (fetchAt fB 87 _ rfl rfl) (fetchAt fB 88 _ rfl rfl)
        (fetchAt fB 89 _ rfl rfl) (fetchAt fB 90 _ rfl rfl) K'
  · have e0 : chacha20Encrypt key ctr nonce (x.take (64 * 0)) = [] := by simp [chacha20Encrypt]
    rw [e0, z, pointsToBytes_nil]
    exact Satisfies.of_eq hm (by rw [emp_sepConj])
end

end ChachaPoly2Chacha

end
end

section
section
/-! # `CRYPTO_hchacha20` (text offset 3996) meets `hchachaSpec 48` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

end ChachaPoly2Chacha

end
end

section
section
/-! # A key read inside the data buffers (second edition: `ChachaG.keyIn`)

When the key lies inside the buffers, its bytes are those of the entry memory; any later memory that
still holds the buffers' entry contents holds the key too. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem kreadBytes_length (m : Memory) : ∀ (n : Nat) (a : BitVec 64), (m.readBytes a n).length = n
  | 0, _ => rfl
  | n + 1, a => by simp [Memory.readBytes, kreadBytes_length m n]

theorem kreadBytes_getElem (m : Memory) : ∀ (n : Nat) (a : BitVec 64) (i : Nat) (hi : i < n),
    (m.readBytes a n)[i]'(by rw [kreadBytes_length]; exact hi) = m.read8 (a + BitVec.ofNat 64 i)
  | n + 1, a, 0, _ => by simp [Memory.readBytes]
  | n + 1, a, i + 1, hi => by
    simp only [Memory.readBytes, List.getElem_cons_succ]
    rw [kreadBytes_getElem m n (a + 1#64) i (by omega), add_add_ofNat, Nat.add_comm 1 i]

theorem koff_eq (out b : BitVec 64) : out + BitVec.ofNat 64 (b - out).toNat = b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub]
  have := out.isLt; have := b.isLt
  rw [Nat.mod_mod_of_dvd _ (by norm_num)]
  omega

/-- Bytes read inside regions that are readable with the same contents in the entry memory and in
`m` are readable in `m`. -/
theorem readable_of_inside {s0 : State} {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)}
    {rs : List (BitVec 64 × Nat)} (h : ReadInside s0 a bs rs)
    (hr : ∀ r ∈ rs, ∃ c : List (BitVec 8), c.length = r.2 ∧ Readable s0.mem r.1 c ∧ Readable m r.1 c) :
    Readable m a bs := by
  intro j hj
  obtain ⟨r, hr', hin⟩ := h.2 j hj
  obtain ⟨c, hc, h1, h2⟩ := hr r hr'
  unfold InRegion at hin
  rw [← hc] at hin
  obtain ⟨e2, p2, l2⟩ := h2 _ hin
  have e1 := (h1 _ hin).1
  rw [koff_eq] at e1 e2 p2 l2
  have e0 := kreadBytes_getElem s0.mem bs.length a j hj
  simp only [h.1] at e0
  exact ⟨by rw [e2, ← e1, ← e0], p2, l2⟩

theorem keyRegions_eq (g : ChachaG) (h : g.ctr.toNat + (g.io.x.length + 63) / 64 ≤ 2 ^ 32) :
    g.keyRegions = g.bufRegions := by
  unfold ChachaG.keyRegions; rw [if_pos h]

/-! ## The key resource of a ChaCha20 call -/

theorem argPre_split {m : Memory} {nin roC : Bool} {s0 : State} {rs : List (BitVec 64 × Nat)}
    {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (h : m ⊨ argPre (if nin then .inside else .own roC) s0 rs a bs ∗ F) :
    (nin = true → ReadInside s0 a bs rs) ∧ (m ⊨ argPost (if nin then .inside else .own roC) a bs ∗ F) := by
  cases nin
  · simp only [Bool.false_eq_true, if_false, argPre, argPost] at h ⊢
    exact ⟨fun h => absurd h (by decide), h⟩
  · simp only [if_true, argPre, argPost] at h ⊢
    obtain ⟨hri, hF⟩ := sat_pure_sep.mp h
    exact ⟨fun _ => hri, Satisfies.of_eq hF (by rw [emp_sepConj])⟩

end ChachaPoly2Chacha

end
end

section
section
/-! # `ChaCha20_ctr32_nohw` (text offset 21856) meets `ctr32Spec 160 1` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem fr_nh : fr "ChaCha20_ctr32_nohw" = 160 := by decide +kernel

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_add_from_sp (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (sp + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd]
end exec

theorem open96 (a : BitVec 64) : memRegion a 96 ⊢
    memRegion a 8 ∗ memRegion (a + 8#64) 8 ∗ memRegion (a + 16#64) 8 ∗ memRegion (a + 24#64) 8 ∗
      memRegion (a + 32#64) 8 ∗ memRegion (a + 40#64) 8 ∗ memRegion (a + 48#64) 8 ∗
      memRegion (a + 56#64) 8 ∗ memRegion (a + 64#64) 8 ∗ memRegion (a + 72#64) 8 ∗
      memRegion (a + 80#64) 8 ∗ memRegion (a + 88#64) 8 := by
  intro h hh
  have h1 := memRegion_split a 48 48 (by norm_num) h hh
  have h2 := sepConj_mono (open48 a) (open48 _) h h1
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] at h2
  exact h2

theorem nhCells_close (a : BitVec 64) (s : BitVec 5 → BitVec 64) : nhCells a s ⊢ memRegion a 96 := by
  have e : nhCells a s = (a ↦ₛ (unpack64 (s 29#5) ++ unpack64 (s 30#5) ++ unpack64 (s 19#5) ++
      unpack64 (s 20#5) ++ unpack64 (s 21#5) ++ unpack64 (s 22#5) ++ unpack64 (s 23#5) ++
      unpack64 (s 24#5) ++ unpack64 (s 25#5) ++ unpack64 (s 26#5) ++ unpack64 (s 27#5) ++
      unpack64 (s 28#5))) := by
    simp only [nhCells, List.append_assoc, pointsToBytes_append, unpack64_length,
      pointsTo64_eq_bytes, BitVec.add_assoc, BitVec.reduceAdd]
  rw [e]
  have h := bytes_entails_memRegion a (unpack64 (s 29#5) ++ unpack64 (s 30#5) ++ unpack64 (s 19#5) ++
      unpack64 (s 20#5) ++ unpack64 (s 21#5) ++ unpack64 (s 22#5) ++ unpack64 (s 23#5) ++
      unpack64 (s 24#5) ++ unpack64 (s 25#5) ++ unpack64 (s 26#5) ++ unpack64 (s 27#5) ++
      unpack64 (s 28#5))
  simpa using h

theorem frame_close (a : BitVec 64) (s : BitVec 5 → BitVec 64) :
    memRegion (a - 64#64) 64 ∗ nhCells a s ⊢ memRegion (a - 64#64) 160 := by
  intro h hh
  have h1 := sepConj_mono (Entails.refl _) (nhCells_close a s) h hh
  exact memRegion_merge (a - 64#64) a 64 96 (BitVec.sub_add_cancel _ _).symm (by norm_num) (by norm_num) h h1

theorem frame_open (a : BitVec 64) : memRegion (a - 64#64) 160 ⊢
    memRegion (a - 64#64) 64 ∗ memRegion a 96 := by
  intro h hh
  have h1 := memRegion_split (a - 64#64) 64 96 (by norm_num) h hh
  rwa [show a - 64#64 + BitVec.ofNat 64 64 = a from BitVec.sub_add_cancel _ _] at h1

theorem negN : -(96#64 : BitVec 64) = 0xffffffffffffffa0#64 := by decide

theorem sp160 (x : BitVec 64) : x - 160#64 = x - 96#64 - 64#64 := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega

theorem sp96 (x : BitVec 64) : x - 96#64 + 96#64 = x := BitVec.sub_add_cancel _ _

end ChachaPoly2Chacha

end
end

section
section
/-! # `ChaCha20_ctr32_nohw` (text offset 21856) meets `ctr32LentSpec 160 1` (`_v3`)

As `NhSol.nohw_ok`, with the lent region carried in the frame; a key inside memory may also lie in it
(the key is loaded into registers at 21900-21904, before any store to the buffers). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

set_option maxHeartbeats 8000000 in
theorem nohw_ok_v3 : internalOkAll "ChaCha20_ctr32_nohw"
    (fun _ _ => ctr32LentSpec (fr "ChaCha20_ctr32_nohw") 1) := by
  refine internalOkAll_of 21856 (by decide +kernel) (by decide +kernel)
    (codeOkAll_of fun cpu env ex g R s0 he => ?_)
  obtain ⟨hE, hpc, hrun, hpre, hal, hCL⟩ := he
  have hP : bsslAeadLib.Placeable env.pl := hE.2.1
  have hcpu : CpuHas cbits cpu := cpuHas_of hE.1
  obtain ⟨⟨io, roK, roC, key, ctr, nonce, keyIn, nonceIn⟩, lentAt, lent, roL⟩ := g
  simp only [ctr32LentSpec, fr_nh] at hpre ⊢
  generalize hX0 : s0.readReg64 .x0 = X0 at hpre ⊢
  generalize hX1 : s0.readReg64 .x1 = X1 at hpre ⊢
  generalize hX2 : s0.readReg64 .x2 = X2 at hpre ⊢
  generalize hX3 : s0.readReg64 .x3 = X3 at hpre ⊢
  generalize hX4 : s0.readReg64 .x4 = X4 at hpre ⊢
  generalize hL : Lent env.pl ∗ R = L at hpre ⊢
  have e0 : s0.regs.regs 0#5 = X0 := by rw [← hX0]; exact (readGpr_eq s0 0#5 (by decide)).symm
  have e1 : s0.regs.regs 1#5 = X1 := by rw [← hX1]; exact (readGpr_eq s0 1#5 (by decide)).symm
  have e2 : s0.regs.regs 2#5 = X2 := by rw [← hX2]; exact (readGpr_eq s0 2#5 (by decide)).symm
  have e3 : s0.regs.regs 3#5 = X3 := by rw [← hX3]; exact (readGpr_eq s0 3#5 (by decide)).symm
  have e4 : s0.regs.regs 4#5 = X4 := by rw [← hX4]; exact (readGpr_eq s0 4#5 (by decide)).symm
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨⟨hna, hkl, hnl, hol, hx2, -, hpos, hctr, hinp, hout⟩, hpre⟩ := hpre
  obtain ⟨hRI, hpre⟩ := argPre_split (Satisfies.of_eq hpre
    (Q := argPre (if keyIn then .inside else .own roK) s0
        (ChachaLentG.keyRegions ⟨⟨io, roK, roC, key, ctr, nonce, keyIn, nonceIn⟩, lentAt, lent, roL⟩) X3 key ∗
      (io.pre ∗ bytesIn roC X4 (leN 4 ctr.toNat ++ nonce) ∗ frame s0 160 ∗ (bytesIn roL lentAt lent ∗ L))) (by ac_rfl))
  have hRI' : keyIn = true → ReadInside s0 X3 key
      [(io.inp, io.x.length), (io.out, io.o.length), (lentAt, lent.length)] := by
    intro hk
    have h := hRI hk
    simp only [ChachaLentG.keyRegions] at h
    rw [keyRegions_eq _ hctr] at h
    exact h
  have eKP : argPost (if keyIn then .inside else .own roK) X3 key =
      ChachaG.keyPost ⟨io, roK, roC, key, ctr, nonce, keyIn, nonceIn⟩ X3 := rfl
  rw [eKP] at hpre
  replace hpre := Satisfies.of_eq hpre (Q := (ChachaG.keyPost ⟨io, roK, roC, key, ctr, nonce, keyIn, nonceIn⟩ X3 ∗
    bytesIn roL lentAt lent) ∗ (io.pre ∗ bytesIn roC X4 (leN 4 ctr.toNat ++ nonce) ∗ frame s0 160 ∗ L)) (by ac_rfl)
  generalize hKP : ChachaG.keyPost ⟨io, roK, roC, key, ctr, nonce, keyIn, nonceIn⟩ X3 ∗
    bytesIn roL lentAt lent = KP at hpre ⊢
  rw [show frame s0 160 = memRegion (s0.sp - 160#64) 160 from rfl, sp160] at hpre
  have halA := al16_sub s0.sp 96 (by decide) (by decide) hal
  have halSP := al16_sub (s0.sp - 96#64) 64 (by decide) (by decide) halA
  generalize hA : s0.sp - 96#64 = A at hpre halA halSP
  -- the read-only sigma constants
  obtain ⟨R', hR'⟩ := roData_chacha env.pl
  -- open the buffers
  obtain ⟨ip, G, hmo, hip, hrd, hpo⟩ := io_open io hna hol (F0 := KP ∗
    bytesIn roC X4 (leN 4 ctr.toNat ++ nonce) ∗ memRegion (A - 64#64) 160 ∗ L) (Satisfies.of_eq hpre (by ac_rfl))
  rw [hout] at hmo hpo
  rw [hinp, hout] at hrd
  have hm0 := sat_sep_mono (Satisfies.of_eq hmo (Q := memRegion (A - 64#64) 160 ∗ ((X0 ↦ₛ io.o) ∗ G ∗
    KP ∗ bytesIn roC X4 (leN 4 ctr.toNat ++ nonce) ∗ L)) (by ac_rfl)) (frame_open A)
  have hm1 := sat_sep_mono (Satisfies.of_eq hm0 (Q := memRegion A 96 ∗ (memRegion (A - 64#64) 64 ∗
    (X0 ↦ₛ io.o) ∗ G ∗ KP ∗ bytesIn roC X4 (leN 4 ctr.toNat ++ nonce) ∗ L))
    (by ac_rfl)) (open96 A)
  simp only [sepConj_assoc] at hm1
  generalize hZ : memRegion (A - 64#64) 64 ∗ (X0 ↦ₛ io.o) ∗ G ∗ KP ∗
    bytesIn roC X4 (leN 4 ctr.toNat ++ nonce) ∗ L = Z at hm1
  have hs : s0 = mkS s0 (env.pl.base + BitVec.ofNat 64 21856) s0.regs.regs s0.sp s0.pstate s0.mem
      s0.vregs.regs := by rw [← hpc]; exact (mkS_self s0).symm
  refine Reach.congr hs.symm ?_
  have fA : s0.sp + 0xffffffffffffffa0#64 = A := by rw [← hA, BitVec.sub_eq_add_neg, negN]
  -- 21856: stp x29, x30, [sp, #-96]!
  obtain ⟨w1, w2, hw⟩ := pair_write hm1 (s0.regs.regs 29#5) (s0.regs.regs 30#5)
  refine Reach.mkC hrun hCL (fetchAt (fetch_block hP sl_nhA0 d_nhA0 (by decide) (by decide) r_nhA0 hCL)
    0 21856 rfl rfl) fun hCL1 => ?_
  rw [ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) _ hal (by rw [fA]; exact w1)
    (by rw [fA]; exact w2), fA] at hCL1 ⊢
  rw [pc4]
  simp only [mkS_mem] at hCL1
  rw [← sepConj_assoc] at hw
  generalize hm1e : (s0.mem.write64 A (s0.regs.regs 29#5)).write64 (A + 8#64) (s0.regs.regs 30#5) = m1
    at hw hCL1 ⊢
  -- 21860: add x29, sp, #0
  refine Reach.mk hrun (fetchAt (fetch_block hP sl_nhA0 d_nhA0 (by decide) (by decide) r_nhA0 hCL1)
    1 21860 rfl rfl) ?_
  rw [ex_add_from_sp 29#5 (by decide), pc4]
  -- 21864: adrp x5 / add x5 (the sigma constants)
  have h1 : bsslAeadText.relocAt? 21864 = some ⟨21864, .adrpHi21, rodataSym, 0, false⟩ := by
    decide +kernel
  have h2 : bsslAeadText.relocAt? (21864 + 4) = some ⟨21868, .addLo12, rodataSym, 0, false⟩ := by
    decide +kernel
  have ht : bsslAeadText.target env.pl ⟨21864, .adrpHi21, rodataSym, 0, false⟩ = env.pl.ρ rodataSym :=
    target_extern rfl rfl (by decide +kernel)
  refine adrp_add (n := 0x05#5) (w1 := 0x90000005#32) (w2 := 0x910000a5#32) hP h1 h2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) hrun hCL1 ?_
  rw [ht]
  have fP := fetch_block hP sl_nhA d_nhA (by decide) (by decide) r_nhA hCL1
  have a24 : A + 16#64 + 8#64 = A + 24#64 := by rw [BitVec.add_assoc]; rfl
  have a40 : A + 32#64 + 8#64 = A + 40#64 := by rw [BitVec.add_assoc]; rfl
  have a56 : A + 48#64 + 8#64 = A + 56#64 := by rw [BitVec.add_assoc]; rfl
  have a72 : A + 64#64 + 8#64 = A + 72#64 := by rw [BitVec.add_assoc]; rfl
  have a88 : A + 80#64 + 8#64 = A + 88#64 := by rw [BitVec.add_assoc]; rfl
  -- 21872..21888: save x19..x28
  refine stp_pre_sp hrun hCL1 halA 19#5 20#5 (by decide) (by decide) _ (A + 16#64) (A + 24#64) rfl a24 _ _ hw
    (fetchAt fP 0 21872 rfl rfl) fun m2 hw2 hCL2 => ?_
  rw [pc4]
  have fP2 := fetch_block hP sl_nhA d_nhA (by decide) (by decide) r_nhA hCL2
  refine stp_pre_sp hrun hCL2 halA 21#5 22#5 (by decide) (by decide) _ (A + 32#64) (A + 40#64) rfl a40 _ _ hw2
    (fetchAt fP2 1 21876 rfl rfl) fun m3 hw3 hCL3 => ?_
  rw [pc4]
  have fP3 := fetch_block hP sl_nhA d_nhA (by decide) (by decide) r_nhA hCL3
  refine stp_pre_sp hrun hCL3 halA 23#5 24#5 (by decide) (by decide) _ (A + 48#64) (A + 56#64) rfl a56 _ _ hw3
    (fetchAt fP3 2 21880 rfl rfl) fun m4 hw4 hCL4 => ?_
  rw [pc4]
  have fP4 := fetch_block hP sl_nhA d_nhA (by decide) (by decide) r_nhA hCL4
  refine stp_pre_sp hrun hCL4 halA 25#5 26#5 (by decide) (by decide) _ (A + 64#64) (A + 72#64) rfl a72 _ _ hw4
    (fetchAt fP4 3 21884 rfl rfl) fun m5 hw5 hCL5 => ?_
  rw [pc4]
  have fP5 := fetch_block hP sl_nhA d_nhA (by decide) (by decide) r_nhA hCL5
  refine stp_pre_sp hrun hCL5 halA 27#5 28#5 (by decide) (by decide) _ (A + 80#64) (A + 88#64) rfl a88 _ _ hw5
    (fetchAt fP5 4 21888 rfl rfl) fun m6 hw6 hCL6 => ?_
  rw [pc4]
  have fP6 := fetch_block hP sl_nhA d_nhA (by decide) (by decide) r_nhA hCL6
  simp (disch := decide) only [upd_ne] at hw6
  have hm6 : m6 ⊨ nhCells A s0.regs.regs ∗ Z := Satisfies.of_eq hw6 (by simp only [nhCells, sepConj_assoc])
  rw [← hZ] at hm6
  -- 21892: sub sp, sp, #64
  refine Reach.mk hrun (fetchAt fP6 5 21892 rfl rfl) ?_
  rw [ex_subsp, pc4, show (0x040#12 : BitVec 12).zeroExtend 64 = 64#64 from rfl]
  -- the readable inputs
  have hS : Readable m6 (env.pl.ρ rodataSym) bsslAeadPlacedData14 := by
    have h := hm6
    rw [← hL, show Lent env.pl = roData env.pl ∗ weakGot env.pl from rfl, hR'] at h
    exact readable_of_ro (Satisfies.of_eq h (Q := (env.pl.ρ rodataSym ↦ᵣ bsslAeadPlacedData14) ∗
      (R' ∗ weakGot env.pl ∗ R ∗ nhCells A s0.regs.regs ∗ memRegion (A - 64#64) 64 ∗ (X0 ↦ₛ io.o) ∗ G ∗
        KP ∗ bytesIn roC X4 (leN 4 ctr.toNat ++ nonce))) (by ac_rfl))
  have hK : Readable m6 X3 key := by
    cases keyIn
    · have e : KP = bytesIn roK X3 key ∗ bytesIn roL lentAt lent := by rw [← hKP]; rfl
      subst e
      exact readable_of_bytesIn (Satisfies.of_eq hm6 (Q := bytesIn roK X3 key ∗
        (bytesIn roL lentAt lent ∗ nhCells A s0.regs.regs ∗ memRegion (A - 64#64) 64 ∗
          (X0 ↦ₛ io.o) ∗ G ∗ bytesIn roC X4 (leN 4 ctr.toNat ++ nonce) ∗ L)) (by ac_rfl))
    · have e : KP = argPost .inside X3 key ∗ bytesIn roL lentAt lent := by rw [← hKP]; rfl
      refine readable_of_inside (hRI' rfl) ?_
      intro r hr
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      have z0 : X0 + BitVec.ofNat 64 0 = X0 := by simp
      have hy : ip = true → io.o = io.x.drop 0 := fun h => by rw [List.drop_zero]; exact hip h
      rcases hr with rfl | rfl | rfl
      · refine ⟨io.x, rfl, ?_, ?_⟩
        · have h := hrd s0.mem 0 io.o (KP ∗ bytesIn roC X4 (leN 4 ctr.toNat ++ nonce) ∗
            memRegion (A - 64#64) 160 ∗ L) (by rw [z0]; exact hmo) hy
          rw [hinp]; simpa using h
        · have h := hrd m6 0 io.o (nhCells A s0.regs.regs ∗ memRegion (A - 64#64) 64 ∗ KP ∗
            bytesIn roC X4 (leN 4 ctr.toNat ++ nonce) ∗ L) (by rw [z0]; exact Satisfies.of_eq hm6 (by ac_rfl)) hy
          rw [hinp]; simpa using h
      · refine ⟨io.o, rfl, ?_, ?_⟩
        · rw [hout]; exact readable_of_rw hmo
        · rw [hout]; exact readable_of_rw (Satisfies.of_eq hm6 (Q := (X0 ↦ₛ io.o) ∗
            (nhCells A s0.regs.regs ∗ memRegion (A - 64#64) 64 ∗ G ∗ KP ∗
              bytesIn roC X4 (leN 4 ctr.toNat ++ nonce) ∗ L)) (by ac_rfl))
      · subst e
        refine ⟨lent, rfl, ?_, ?_⟩
        · exact readable_of_bytesIn (Satisfies.of_eq hmo (Q := bytesIn roL lentAt lent ∗
            ((X0 ↦ₛ io.o) ∗ G ∗ argPost .inside X3 key ∗ bytesIn roC X4 (leN 4 ctr.toNat ++ nonce) ∗
              memRegion (A - 64#64) 160 ∗ L)) (by ac_rfl))
        · exact readable_of_bytesIn (Satisfies.of_eq hm6 (Q := bytesIn roL lentAt lent ∗
            (argPost .inside X3 key ∗ nhCells A s0.regs.regs ∗
              memRegion (A - 64#64) 64 ∗ (X0 ↦ₛ io.o) ∗ G ∗ bytesIn roC X4 (leN 4 ctr.toNat ++ nonce) ∗ L))
            (by ac_rfl))
  have hC : Readable m6 X4 (leN 4 ctr.toNat ++ nonce) := readable_of_bytesIn (Satisfies.of_eq hm6
    (Q := bytesIn roC X4 (leN 4 ctr.toNat ++ nonce) ∗ (nhCells A s0.regs.regs ∗ memRegion (A - 64#64) 64 ∗
      (X0 ↦ₛ io.o) ∗ G ∗ KP ∗ L)) (by ac_rfl))
  have hSl : bsslAeadPlacedData14.length = 88 := by decide
  have hCl : (leN 4 ctr.toNat ++ nonce).length = 16 := by simp [leN, hnl]
  have cS := canRead_slice hS
  have cK := canRead_slice hK
  have cC := canRead_slice hC
  -- 21896..21908: ldp x22, x23, [x5]; ldp x24, x25, [x3]; ldp x26, x27, [x3, #16]; ldp x28, x30, [x4]
  refine Reach.mk hrun (fetchAt fP6 6 21896 rfl rfl) ?_
  rw [ex_ldp64_gpr 22#5 23#5 5#5 (by decide) (by decide) (by decide) _
    (by simp (disch := decide) only [upd_ne, upd_same]; exact cS 0 8 (by omega))
    (by simp (disch := decide) only [upd_ne, upd_same]; rw [BitVec.add_assoc]; exact cS 8 8 (by omega)), pc4]
  refine Reach.mk hrun (fetchAt fP6 7 21900 rfl rfl) ?_
  rw [ex_ldp64_gpr 24#5 25#5 3#5 (by decide) (by decide) (by decide) _
    (by simp (disch := decide) only [upd_ne]; rw [e3]; exact cK 0 8 (by omega))
    (by simp (disch := decide) only [upd_ne]; rw [e3, BitVec.add_assoc]; exact cK 8 8 (by omega)), pc4]
  refine Reach.mk hrun (fetchAt fP6 8 21904 rfl rfl) ?_
  rw [ex_ldp64_gpr 26#5 27#5 3#5 (by decide) (by decide) (by decide) _
    (by simp (disch := decide) only [upd_ne]; rw [e3]; exact cK 16 8 (by omega))
    (by simp (disch := decide) only [upd_ne]; rw [e3, BitVec.add_assoc]; exact cK 24 8 (by omega)), pc4]
  refine Reach.mk hrun (fetchAt fP6 9 21908 rfl rfl) ?_
  rw [ex_ldp64_gpr 28#5 30#5 4#5 (by decide) (by decide) (by decide) _
    (by simp (disch := decide) only [upd_ne]; rw [e4]; exact cC 0 8 (by omega))
    (by simp (disch := decide) only [upd_ne]; rw [e4, BitVec.add_assoc]; exact cC 8 8 (by omega)), pc4]
  have hn : io.x.length < 2 ^ 64 := by rw [← hx2]; exact X2.isLt
  have hxl : X2 = BitVec.ofNat 64 io.x.length := by
    apply BitVec.eq_of_toNat_eq; rw [hx2]; simp; omega
  refine nh_main hP hcpu hrun _ A halA halSP key nonce ctr io.x X0 X1 hn hpos hctr hkl hnl
    (env.pl.ρ rodataSym) X3 X4 ip G (KP ∗ bytesIn roC X4 (leN 4 ctr.toNat ++ nonce) ∗ L)
    s0.regs.regs hrd _ _ m6 io.o hol hip (Satisfies.of_eq hm6 (by ac_rfl)) hS hK hC ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ hCL6 ?_
  all_goals try simp (disch := decide) only [upd_ne, upd_same]
  · exact e0
  · exact e1
  · rw [e2, hxl]
  · simp
  · simp
  · simp
  · rw [e3]; simp
  · rw [e3]; simp [BitVec.add_assoc]
  · rw [e3]
  · rw [e3, BitVec.add_assoc]; rfl
  · rw [e4]; simp
  · rw [e4]; simp [BitVec.add_assoc]
  intro r' m' ps' hs hm'
  refine Reach.done (done_of_mkS (s1 := s0) hrun rfl (by rw [← hA]; exact sp96 _) ?_ (fun _ _ _ => rfl) ?_)
  · intro k h1 h2
    obtain ⟨n, hn, rfl⟩ : ∃ n, n < 32 ∧ k = BitVec.ofNat 5 n := ⟨k.toNat, k.isLt, by simp⟩
    rw [toNat_ofNat5' n hn] at h1 h2
    exact hs n (by omega) (by omega)
  · have hp := hpo m' (chacha20Encrypt key ctr nonce io.x)
      (memRegion (A - 64#64) 64 ∗ nhCells A s0.regs.regs ∗ (KP ∗
        bytesIn roC X4 (leN 4 ctr.toNat ++ nonce) ∗ L)) (Satisfies.of_eq hm' (by ac_rfl))
    have hq := sat_sep_mono (Satisfies.of_eq hp (Q := (memRegion (A - 64#64) 64 ∗ nhCells A s0.regs.regs) ∗
      (io.post (chacha20Encrypt key ctr nonce io.x) ∗ KP ∗
        bytesIn roC X4 (leN 4 ctr.toNat ++ nonce) ∗ L)) (by ac_rfl)) (frame_close A s0.regs.regs)
    show m' ⊨ (io.post (chacha20Encrypt key ctr nonce io.x) ∗
      ChachaG.keyPost ⟨io, roK, roC, key, ctr, nonce, keyIn, nonceIn⟩ (s0.readReg64 .x3) ∗
      bytesIn roL lentAt lent ∗ bytesIn roC (s0.readReg64 .x4) (leN 4 ctr.toNat ++ nonce) ∗ frame s0 160) ∗ Lent env.pl ∗ R
    rw [hX3, ← sepConj_assoc (ChachaG.keyPost ⟨io, roK, roC, key, ctr, nonce, keyIn, nonceIn⟩ X3), hKP, hX4, hL, show frame s0 160 = memRegion (s0.sp - 160#64) 160 from rfl, sp160, hA]
    exact Satisfies.of_eq hq (by ac_rfl)

end ChachaPoly2Chacha

theorem ChachaPolyBoringssl.internalOkAll_ChaCha20_ctr32_nohw_v3_dev :
    ChachaPolyBoringsslV2.internalOkAll "ChaCha20_ctr32_nohw"
      (fun _ _ => ChachaPolyBoringsslV2.ctr32LentSpec (ChachaPolyBoringsslV2.fr "ChaCha20_ctr32_nohw") 1) :=
  ChachaPoly2Chacha.nohw_ok_v3

end
end

section
open ChachaPolyBoringssl

open ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem solution :
    internalOkAll "ChaCha20_ctr32_nohw" (fun _ _ => ctr32LentSpec (fr "ChaCha20_ctr32_nohw") 1) := by
  apply ChachaPolyBoringssl.internalOkAll_ChaCha20_ctr32_nohw_v3_dev <;> assumption

end
