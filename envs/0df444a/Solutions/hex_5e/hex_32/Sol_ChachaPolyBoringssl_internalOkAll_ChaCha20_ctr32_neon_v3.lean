-- Prove2me | solution 1 for ChachaPolyBoringssl.internalOkAll_ChaCha20_ctr32_neon_v3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T18:26:14.417741+00:00
-- url     : https://prove2.me/submissions/978bf4bc-f60e-4f6a-bad5-e47be59a97b2

import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Mathlib.Data.List.Induction
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_39.hex_2e.Def_ChachaPolyBoringssl_Rfc8439
import Theorems.hex_b5.hex_3a.Thm_ChachaPolyBoringssl_ctr32_neon_loop256_from_block
import Theorems.hex_e1.hex_71.Thm_ChachaPolyBoringssl_ctr32_neon_path512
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

theorem ex_ldp64_gpr (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5)
    (off : BitVec 64) (hr1 : m.canRead (r n + off) 8 = true)
    (hr2 : m.canRead (r n + off + 8#64) 8 = true) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.Offset (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a (m.read64 (r n + off))) b (m.read64 (r n + off + 8#64)))
        sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr1, hr2, ha, hb, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_add_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd, hn]

theorem ex_cmp_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, hn]

theorem ex_bcond (c : CondCode) (off : BitVec 64) :
    execInstWithSvc svc (.bCond c off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if ConditionHolds c ps then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : ConditionHolds c ps <;> simp [execInstWithSvc, h]

theorem ex_nop :
    execInstWithSvc svc .nop (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc]

end exec

/-! ## Flags of `cmp` -/

theorem c_eq (x y : BitVec 64) : ((AddWithCarry64 x (~~~y) true).2.c) = decide (y.toNat ≤ x.toNat) := by
  simp only [AddWithCarry64, if_true]
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.msb_eq_decide]
  simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not]
  omega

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

/-- The low word of a register. -/
abbrev lo32 (a : BitVec 64) : BitVec 32 := a.truncate 32

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

/-- The flags of `cmp x, #imm`. -/
def cmpFlags (x : BitVec 64) (imm : Nat) : PState :=
  (AddWithCarry64 x (~~~(BitVec.ofNat 64 imm)) true).2

theorem ex_cmpx_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (cmpFlags (r n) imm.toNat) m v := by
  have : imm.zeroExtend 64 = BitVec.ofNat 64 imm.toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [cmpFlags, ← this]; exact ex_cmp_imm n hn imm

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

/-! ## Agreement with a concrete state -/

/-- The lanes of a vector register. -/
def lane (x : BitVec 128) (j : Nat) : BitVec 32 := x.extractLsb' (32 * j) 32

def ofLanes (a b c d : BitVec 32) : BitVec 128 := d ++ c ++ b ++ a

section den
variable (g : Nat → BitVec 32) (gv : Nat → Nat → BitVec 32) (g64 : Nat → BitVec 64)

end den

theorem ofLanes_lane (x : BitVec 128) : ofLanes (lane x 0) (lane x 1) (lane x 2) (lane x 3) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ofLanes, lane, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  have h4 : i - 32 - 32 - 32 < 32 := by omega
  split_ifs <;> rename_i h <;> (try simp only [h, h4, decide_true, Bool.true_and]) <;>
    (try simp only [Nat.zero_add, Nat.mul_zero]) <;> congr 1 <;> omega

section sound
variable {g : Nat → BitVec 32} {gv : Nat → Nat → BitVec 32} {g64 : Nat → BitVec 64} {ps0 : PState}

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

/-- The capability bits of ChaCha's code: FP and Advanced SIMD. -/
abbrev cbits : List V2.HwcapBit := [V2.Hwcap.FP, V2.Hwcap.ASIMD]

theorem cpuHas_of {cpu : V2.Cpu} (h : CpuOk cpu) : CpuHas cbits cpu := by
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact h.1
  · exact h.2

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
/-! # The shared stepping library for Debian's AArch64 AES-GCM (everything)

Import this module, or the parts: `MkS` (abstract states), `Exec` (`Reach`, loop rules),
`Program` (environment, hooks, fetch through code slices), `Int` / `Vec` (instruction lemmas),
`Reloc` (relocated instructions), `Mem` (loads and stores in owned bytes), `Call` (judgments,
calls, hooks). Namespace `ChachaPoly2Fw` (heap and separation-logic lemmas are in `Arm64`). -/

end
end

section
section
/-! # Named operations of the ChaCha20-Poly1305 AArch64 kernels, definitionally what the semantics computes

Shared by the seal (q724) and open (q725) kernel proofs. The symbolic executor (`Sym.lean`) states the
register results of a straight-line segment with these, over the entry values `s.vregs.regs k : BitVec 128`
and `s.regs.regs n : BitVec 64`; the math (`ChachaMath`, `PolyMath`) is stated about them.
Each definition is the semantics' own expression for the concrete instruction shape (copied from
`Arm64.execInstWithSvc` with the encoding's parameters), so the executor's soundness holds by `rfl`. -/

set_option autoImplicit false

namespace ChachaPolyKern

open Arm64

/-- 32-bit lane `j` of a vector. -/
def lane32 (j : Nat) (v : BitVec 128) : BitVec 32 := v.extractLsb' (32 * j) 32

/-! ## Vector -/

/-- `ADD Vd.4S, Vn.4S, Vm.4S`. -/
def add4s (vn vm : BitVec 128) : BitVec 128 := zipSimdLanes true 32 vn vm (fun a b => a + b)

/-! ## Scalar -/

end ChachaPolyKern

end
end

section
section
/-! # Four 32-bit lanes of a 128-bit vector register

`v4 a b c d` is the vector whose lane 0 (bits 0-31) is `a`, lane 1 `b`, lane 2 `c`, lane 3 `d`.
Each lemma below computes one of the semantics' AdvSIMD expressions (as written in
`Arm64.execInstWithSvc`) on `v4` arguments, lane by lane. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace ChachaPolyKern

open Arm64

/-- The vector with lanes `a` (lane 0, low bits), `b`, `c`, `d`. -/
def v4 (a b c d : BitVec 32) : BitVec 128 := d ++ c ++ b ++ a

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

/-! ## Lane-wise maps (`zipSimdLanes`, `mapSimdLanes` at 32 bits) -/

/-- The mask of one 32-bit lane. -/
abbrev M32 : BitVec 128 := (1#128 <<< 32) - 1#128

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

/-! ## `EXT` of a register with itself: lane rotations -/

/-! ## `ZIP1`/`ZIP2`, `DUP`, `INS` -/

end ChachaPolyKern

end
end

section
section
/-! # The symbolic executor with ChaCha's AdvSIMD instructions, lane by lane

`nstep` extends `sstep` with the vector instructions of `ChaCha20_ctr32_neon`'s rounds, on `V4`
(four symbolic 32-bit lanes): `add .4s`, `eor .16b`, `mov .16b` (`orr` of a register with itself),
`rev32 .8h` (rotation by 16), `ushr .4s #(32-k)` followed by `sli .4s #k` (fused into a rotation:
`sli` is modelled only when its destination's lanes are the `ushr` of its source's), and `ext .16b`
of a register with itself by 4, 8, 12 bytes (lane rotations). The lane lemmas are q724/q725's
(`ChachaPolyKern.Lanes`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

/-! ## Soundness -/

section sound
variable {g : Nat → BitVec 32} {gv : Nat → Nat → BitVec 32} {g64 : Nat → BitVec 64} {ps0 : PState}

variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
  {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem vstep {i : Instr} {d : BitVec 5} {x : BitVec 128}
    (he : execInstWithSvc svc i (mkS s0 pc r sp ps m v) =
      ((mkS s0 pc r sp ps m v).writeVReg128 d x).advancePC) :
    execInstWithSvc svc i (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m (upd v d x) := by
  rw [he, mkS_writeV, mkS_advancePC]

end sound

section
variable {g : Nat → BitVec 32} {gv : Nat → Nat → BitVec 32} {g64 : Nat → BitVec 64} {ps0 : PState}

end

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

section
variable (g : Nat → BitVec 32) (gv : Nat → Nat → BitVec 32)

end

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
/-! # `ChaCha20_ctr32_neon`: the round body (text 22968–23788), decoded -/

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

theorem ex_subsp (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUB .sp .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r (sp - imm.zeroExtend 64) ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub]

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

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
  {s0 : State} {Q : State → Prop}

end

end ChachaPoly2Chacha

end
end

section
section
/-! # The round loop of `ChaCha20_ctr32_neon` (text 22968–23788): ten double rounds on four blocks

One scalar block in `nhRegs` (as in `ChaCha20_ctr32_nohw`) and three horizontal NEON blocks, each in
four vector registers holding one row of the state (`v0`–`v3`, `v4`–`v7`, `v16`–`v19`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

/-- The sixteen state words of the NEON block held (one row each) in `a, b, c, d`. -/
def neSt (v : BitVec 5 → BitVec 128) (a b c d : Nat) : List (BitVec 32) :=
  [a, b, c, d].flatMap fun i =>
    [lane (v (BitVec.ofNat 5 i)) 0, lane (v (BitVec.ofNat 5 i)) 1, lane (v (BitVec.ofNat 5 i)) 2,
      lane (v (BitVec.ofNat 5 i)) 3]

@[simp] theorem lane_ofLanes0 (a b c d : BitVec 32) : lane (ofLanes a b c d) 0 = a :=
  ChachaPolyKern.lane32_v4_0 a b c d
@[simp] theorem lane_ofLanes1 (a b c d : BitVec 32) : lane (ofLanes a b c d) 1 = b :=
  ChachaPolyKern.lane32_v4_1 a b c d
@[simp] theorem lane_ofLanes2 (a b c d : BitVec 32) : lane (ofLanes a b c d) 2 = c :=
  ChachaPolyKern.lane32_v4_2 a b c d
@[simp] theorem lane_ofLanes3 (a b c d : BitVec 32) : lane (ofLanes a b c d) 3 = d :=
  ChachaPolyKern.lane32_v4_3 a b c d

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
  {s0 : State} {Q : State → Prop}

end

end ChachaPoly2Chacha

end
end

section
section
/-! # `ChaCha20_ctr32_neon`: the 256-byte store (text 23904–24104), decoded -/

set_option maxRecDepth 100000
namespace ChachaPoly2Chacha
open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

end ChachaPoly2Chacha

end
end

section
section
/-! # `ChaCha20_ctr32_neon`: the setup (text 22848–22968) and the feed-forward (23792–23908), decoded -/

set_option maxRecDepth 100000
namespace ChachaPoly2Chacha
open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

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

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
  {s0 : State} {Q : State → Prop}

theorem lo32_add (a b : BitVec 64) : lo32 (a + b) = lo32 a + lo32 b := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

end

end ChachaPoly2Chacha

end
end

section
section
/-! # Four ChaCha20 blocks of `ChaCha20_ctr32_neon` in registers (text 22848–23904)

The loop head copies the packed state `x22`–`x28`, `x30` into sixteen W registers (block 0) and the
state rows `v24`–`v26` with the counter rows `v27`, `v28`, `v29` into `v0`–`v3`, `v4`–`v7`,
`v16`–`v19` (blocks 1–3), sets `x4 = 10`, `subs x2, x2, #256`, runs ten double rounds on all four
(`ne_loop`) and adds the input back. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

section
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
  {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_add4s (d n k : BitVec 5) :
    execInstWithSvc svc (.simdThreeSame true false 2#2 k 16#5 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v d (ChachaPolyKern.add4s (v n) (v k))) := vstep rfl
end

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
  {s0 : State} {Q : State → Prop}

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

end ChachaPoly2Chacha

namespace ChachaPoly2Chacha
open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

end ChachaPoly2Chacha

namespace ChachaPoly2Chacha
open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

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

end

end ChachaPoly2Chacha

end
end

section
section
/-! # ChaCha20 (RFC 8439) facts for the AArch64 AEAD kernels

The double round on sixteen named words, the block function as rows of four lanes, the bytes of a
vector register, and how `chacha20_encrypt` splits into 64-byte blocks and 16-byte rows. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace ChachaPolyKern

open Arm64 ChachaPolyBoringssl ChachaPolyBoringsslV2

/-! ## The double round -/

/-! ## Bytes of a vector register (little-endian, as `ST1`/`STR Q` store it) -/

/-! ## `chacha20_encrypt` by blocks -/

/-! ## The NEON rounds

`qrH`: one quarter round on rows `A B C D` of one block held horizontally (one row per register),
then the `ext` rotations of the source (`sb`, `sd`: 4/12 for the column half, 12/4 for the diagonal
half). `qr4`: one quarter round on four blocks held vertically (lane `j` of every register is block
`j`); `vdbl`: a double round on sixteen such registers. -/

end ChachaPolyKern

end
end

section
section
/-! # `ChaCha20_ctr32_neon`: 64-byte NEON loads and stores (`ld1`/`st1` of four registers) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

end ChachaPoly2Chacha

end
end

section
section
/-! # The 256-byte store of `ChaCha20_ctr32_neon` (text 23904–24104)

`b.lo` not taken: the scalar block (packed as in `ChaCha20_ctr32_nohw`) is xored with input bytes 0–63
(`ldp`) and stored with `stp`; the NEON blocks with input bytes 64–255 (`ld1` of four registers) and
stored with `st1`. Every input chunk is loaded before any store that could alias it in place: bytes
0–191 before the first store, bytes 192–255 after the stores to output bytes 0–127 only. The
counters advance by 4 (`x28`, `v27`–`v29` by `v31`); `b.hi` loops. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

section
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
  {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

end

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
  {s0 : State} {Q : State → Prop}

section
variable {m : Memory} {a b c d e : SepProp}
end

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

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
  {s0 : State} {Q : State → Prop}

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

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
  {s0 : State} {Q : State → Prop}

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

/-- The packed key and nonce registers at block `j`. -/
def PkOk (r P : BitVec 5 → BitVec 64) (j : Nat) : Prop :=
  r 22#5 = P 22#5 ∧ r 23#5 = P 23#5 ∧ r 24#5 = P 24#5 ∧ r 25#5 = P 25#5 ∧ r 26#5 = P 26#5 ∧
    r 27#5 = P 27#5 ∧ r 28#5 = P 28#5 + BitVec.ofNat 64 j ∧ r 30#5 = P 30#5

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
  {s0 : State} {Q : State → Prop}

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
/-! # `ChaCha20_ctr32_neon`: the NEON blocks' initial state from the loaded rows -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem lane_byte (x : BitVec 128) (k j : Nat) (hj : j < 4) :
    (lane x k).extractLsb' (8 * j) 8 = x.extractLsb' (8 * (4 * k + j)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lane, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    show 8 * j + i < 32 by omega]
  congr 1; omega

/-- Lane `k` of a 16-byte load at word `i` is the `i + k`-th little-endian word. -/
theorem rd_lane {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs) (i k : Nat)
    (hk : k < 4) (hi : 4 * i + 16 ≤ bs.length) :
    lane (m.read128 (a + BitVec.ofNat 64 (4 * i))) k = leWord bs (i + k) := by
  rw [← read32_leWord h (i + k) (by omega)]
  apply ChachaPolyPort.eq_of_bytes
  intro j hj
  simp only [ChachaPolyPort.byte]
  rw [lane_byte _ _ _ (by omega), read128_of h (4 * i) hi (4 * k + j) (by omega),
    show 4 * (i + k) = 4 * i + 4 * k by omega, read32_of h (4 * i + 4 * k) (by omega) j (by omega)]
  congr 1; omega

/-- The NEON block with rows `v24`–`v26` (constants and key, as loaded) and the counter row `v27`. -/
theorem ne_init {m : Memory} {S K : BitVec 64} {key nonce : List (BitVec 8)} (c : BitVec 32)
    (v : BitVec 5 → BitVec 128) (d : Nat)
    (hS : Readable m S bsslAeadPlacedData14) (hK : Readable m K key) (hkl : key.length = 32)
    (h24 : v 24#5 = m.read128 S) (h25 : v 25#5 = m.read128 K)
    (h26 : v 26#5 = m.read128 (K + BitVec.ofNat 64 (4 * 4)))
    (hd : v (BitVec.ofNat 5 d) = ofLanes c (leWord nonce 0) (leWord nonce 1) (leWord nonce 2)) :
    neSt v 24 25 26 d = initState key c nonce := by
  have hSl : bsslAeadPlacedData14.length = 88 := by decide
  have z : ∀ a : BitVec 64, a = a + BitVec.ofNat 64 (4 * 0) := fun a => by simp
  have l : ∀ (a : BitVec 64) (bs : List (BitVec 8)), Readable m a bs → 16 ≤ bs.length → ∀ k, k < 4 →
      lane (m.read128 a) k = leWord bs k := by
    intro a bs hr hl k hk
    have := rd_lane hr 0 k hk (by omega)
    simpa using this
  simp only [neSt, List.flatMap_cons, List.flatMap_nil, List.append_nil, initState, leWords,
    List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, List.append_assoc]
  rw [show (BitVec.ofNat 5 24) = 24#5 from rfl, show (BitVec.ofNat 5 25) = 25#5 from rfl,
    show (BitVec.ofNat 5 26) = 26#5 from rfl, hd, h24, h25, h26,
    l S _ hS (by omega) 0 (by decide), l S _ hS (by omega) 1 (by decide), l S _ hS (by omega) 2 (by decide),
    l S _ hS (by omega) 3 (by decide), l K _ hK (by omega) 0 (by decide), l K _ hK (by omega) 1 (by decide),
    l K _ hK (by omega) 2 (by decide), l K _ hK (by omega) 3 (by decide),
    rd_lane hK 4 0 (by decide) (by omega), rd_lane hK 4 1 (by decide) (by omega),
    rd_lane hK 4 2 (by decide) (by omega), rd_lane hK 4 3 (by decide) (by omega), ← sigma_words]
  simp

end ChachaPoly2Chacha

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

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

theorem sp96 (x : BitVec 64) : x - 96#64 + 96#64 = x := BitVec.sub_add_cancel _ _

end ChachaPoly2Chacha

end
end

section
section
/-! # Code slices: the prologue of `ChaCha20_ctr32_neon` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

def w_nePro0 : List (BitVec 32) := [
  0xa9ba7bfd#32,
  0x910003fd#32]

theorem sl_nePro0 : Slice 22752 w_nePro0 := by unfold Slice w_nePro0; decide +kernel

def i_nePro0 : List Instr := [
  Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xffffffffffffffa0#64),
  Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.sp) 0x000#12 false]

theorem d_nePro0 : w_nePro0.map decode = i_nePro0.map some := by decide +kernel

theorem r_nePro0 : (bsslAeadText.relocs.all fun r => decide (r.off < 22752 ∨ 22752 + 4 * w_nePro0.length ≤ r.off)) = true := by decide +kernel

def w_nePro : List (BitVec 32) := [
  0xa90153f3#32,
  0xa9025bf5#32,
  0xa90363f7#32,
  0xa9046bf9#32,
  0xa90573fb#32,
  0xf108005f#32,
  0x540035e2#32]

theorem sl_nePro : Slice 22768 w_nePro := by unfold Slice w_nePro; decide +kernel

def i_nePro : List Instr := [
  Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x14#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64),
  Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x16#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64),
  Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x18#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000030#64),
  Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x19#5) (Arm64.Reg.gpr 0x1a#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000040#64),
  Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x1b#5) (Arm64.Reg.gpr 0x1c#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000050#64),
  Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) 0x200#12 false,
  Arm64.Instr.bCond (Arm64.CondCode.CS) 0x00000000000006bc#64]

theorem d_nePro : w_nePro.map decode = i_nePro.map some := by decide +kernel

theorem r_nePro : (bsslAeadText.relocs.all fun r => decide (r.off < 22768 ∨ 22768 + 4 * w_nePro.length ≤ r.off)) = true := by decide +kernel

end ChachaPoly2Chacha

end
end

section
section
/-! # Definitions for the Blueprint: `ChaCha20_ctr32_neon` (text 22752) meets `ctr32Spec 288 1`

Interfaces (each `sorry` here, proved in its own Part module):
- `nh_run`: the scalar loop of `ChaCha20_ctr32_nohw` (text 21912) entered at block `j`, to the return;
- `ne_run`: the 256-byte loop of `ChaCha20_ctr32_neon` (text 22848) entered at block `j`, to the return
  (tail at 24136, which may jump to `nohw`'s byte tail at 22596; epilogues 24104, 24428, 22704);
- `ne_main`: the setup of the 256-byte path (text 22796, after `b.hs` not taken) and `ne_run` at `j = 0`;
- `n5_run`: the 512-byte path (`ChaCha20_512_neon + 0x24`, text 24516) to the return.
`neon_ok`: the prologue (22752–22792) and the split on `x2 ≥ 512`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

/-- The counter row of a NEON block: lanes `c` and the three nonce words. -/
def ctrRow (nonce : List (BitVec 8)) (c : BitVec 32) : BitVec 128 :=
  ofLanes c (leWord nonce 0) (leWord nonce 1) (leWord nonce 2)

/-- The low halves of `v8`–`v15` (callee-saved) agree. -/
def VKeep (v V : BitVec 5 → BitVec 128) : Prop :=
  ∀ i, 8 ≤ i → i < 16 → (v (BitVec.ofNat 5 i)).truncate 64 = (V (BitVec.ofNat 5 i)).truncate 64

end ChachaPoly2Chacha

end
end

section
section
/-! # The published statement `ctr32_neon_loop256_from_block` in the development's vocabulary (identical definitions) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha.L

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Chacha

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
  {s0 : State} {Q : State → Prop}

/-- The 256-byte loop of `ChaCha20_ctr32_neon` (text 22848) entered at block `j`, to the return. -/
theorem ne_run (hP : bsslAeadLib.Placeable pl) (hcpu : CpuHas cbits cpu) (hrun : s0.status = .Running)
    (A : BitVec 64) (hA : (A &&& 0b1111#64) = 0#64) (hSP : ((A - 64#64) &&& 0b1111#64) = 0#64)
    (key nonce : List (BitVec 8)) (ctr : BitVec 32) (x : List (BitVec 8)) (X0 X1 : BitVec 64)
    (hn : x.length < 2 ^ 64) (Pv : BitVec 5 → BitVec 64)
    (hinit : ∀ (r : BitVec 5 → BitVec 64) (j : Nat), 64 * j < x.length → PkOk r Pv j →
      nhInit r = initState key (ctr + BitVec.ofNat 32 j) nonce)
    (R24 R25 R26 : BitVec 128)
    (hvinit : ∀ (v : BitVec 5 → BitVec 128) (c : BitVec 32) (d : Nat), d < 32 → v 24#5 = R24 →
      v 25#5 = R25 → v 26#5 = R26 → v (BitVec.ofNat 5 d) = ctrRow nonce c →
      neSt v 24 25 26 d = initState key c nonce)
    (ip : Bool) (G Wr : SepProp) (s : BitVec 5 → BitVec 64)
    (hrd : ∀ (m' : Memory) (k : Nat) (y : List (BitVec 8)) (F' : SepProp),
      (m' ⊨ ((X0 + BitVec.ofNat 64 k) ↦ₛ y) ∗ G ∗ F') → (ip = true → y = x.drop k) →
      Readable m' (X1 + BitVec.ofNat 64 k) (x.drop k))
    (V : BitVec 5 → BitVec 128)
    (Kf : ∀ (r' : BitVec 5 → BitVec 64) (m' : Memory) (ps' : PState) (v' : BitVec 5 → BitVec 128),
      (∀ i, 19 ≤ i → i ≤ 30 → r' (BitVec.ofNat 5 i) = s (BitVec.ofNat 5 i)) → VKeep v' V →
      (m' ⊨ (X0 ↦ₛ chacha20Encrypt key ctr nonce x) ∗ memRegion (A - 64#64) 64 ∗ G ∗ (nhCells A s ∗ Wr)) →
      Reach cpu (P pl ex) (mkS s0 (s 30#5) r' (A + 96#64) ps' m' v') Q) :
    ∀ (j : Nat) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128)
      (y : List (BitVec 8)),
      64 * j < x.length →
      r 0#5 = X0 + BitVec.ofNat 64 (64 * j) → r 1#5 = X1 + BitVec.ofNat 64 (64 * j) →
      r 2#5 = BitVec.ofNat 64 (x.length - 64 * j) → PkOk r Pv j → r 29#5 = A →
      y.length = x.length - 64 * j → (ip = true → y = x.drop (64 * j)) →
      v 24#5 = R24 → v 25#5 = R25 → v 26#5 = R26 →
      v 27#5 = ctrRow nonce (ctr + BitVec.ofNat 32 (j + 1)) →
      v 28#5 = ctrRow nonce (ctr + BitVec.ofNat 32 (j + 2)) →
      v 29#5 = ctrRow nonce (ctr + BitVec.ofNat 32 (j + 3)) →
      v 31#5 = ofLanes 4#32 0#32 0#32 0#32 → VKeep v V →
      (m ⊨ (X0 ↦ₛ chacha20Encrypt key ctr nonce (x.take (64 * j))) ∗
        ((X0 + BitVec.ofNat 64 (64 * j)) ↦ₛ y) ∗ memRegion (A - 64#64) 64 ∗ G ∗ (nhCells A s ∗ Wr)) →
      (P pl ex).CodeLoaded m →
      Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 22848) r (A - 64#64) ps m v) Q :=
  ChachaPolyBoringssl.ctr32_neon_loop256_from_block hP hcpu hrun A hA hSP key nonce ctr x X0 X1 hn Pv hinit R24 R25 R26 hvinit ip G Wr s hrd V Kf

end

end ChachaPoly2Chacha.L

end
end

section
section
/-! # Code slices: the setup of `ChaCha20_ctr32_neon`'s 256-byte path (text 22796–22848) and the
epilogue, tail and second epilogue (text 24104–24460) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha.PA

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Chacha

def w_neM : List (BitVec 32) := [
  0xd10103ff#32,
  0xa9405cb6#32,
  0x4cdf78b8#32,
  0xa9406478#32,
  0xa9416c7a#32,
  0x4c40a879#32,
  0xa940789c#32,
  0x4c40789b#32,
  0x4c4078bf#32,
  0x4ebf877b#32,
  0x4ebf877c#32,
  0x4ebf879d#32,
  0x4f2257ff#32]

theorem sl_neM : Slice 22796 w_neM := by unfold Slice w_neM; decide +kernel

def i_neM : List Instr := [
  Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.sp) (Arm64.Reg.sp) 0x040#12 false,
  Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x17#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x05#5) 0x0000000000000000#64),
  Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x05#5) true 0x1f#5 0x18#5,
  Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x19#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000000#64),
  Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x1a#5) (Arm64.Reg.gpr 0x1b#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000010#64),
  Arm64.Instr.simdLdSt1Multi true true 0x2#2 2 (Arm64.Reg.gpr 0x03#5) false 0x00#5 0x19#5,
  Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x1c#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x04#5) 0x0000000000000000#64),
  Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x04#5) false 0x00#5 0x1b#5,
  Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x05#5) false 0x00#5 0x1f#5,
  Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1b#5 0x1b#5,
  Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1b#5 0x1c#5,
  Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1c#5 0x1d#5,
  Arm64.Instr.simdImmShift true false 0x4#4 0x2#3 0x0a#5 0x1f#5 0x1f#5]

theorem d_neM : w_neM.map decode = i_neM.map some := by decide +kernel

theorem r_neM : (bsslAeadText.relocs.all fun r => decide (r.off < 22796 ∨ 22796 + 4 * w_neM.length ≤ r.off)) = true := by decide +kernel

end ChachaPoly2Chacha.PA

end
end

section
section
/-! # `PA.ne_main`: the setup of the 256-byte path (text 22796–22848) and the loop from block 0 -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha.PA

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Chacha

/-- `SHL Vd.4S, Vn.4S, #k`. -/
def shl4s (k : Nat) (vn : BitVec 128) : BitVec 128 := mapSimdLanes true 32 vn (fun lane => lane <<< k)

section
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
  {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_shl2 (d n : BitVec 5) :
    execInstWithSvc svc (.simdImmShift true false 0x4#4 0x2#3 0x0a#5 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v d (shl4s 2 (v n))) := vstep rfl
end

theorem shl_one : shl4s 2 (ofLanes 1#32 0#32 0#32 0#32) = ofLanes 4#32 0#32 0#32 0#32 := by decide +kernel

theorem data14_lanes : [leWord bsslAeadPlacedData14 4, leWord bsslAeadPlacedData14 5,
    leWord bsslAeadPlacedData14 6, leWord bsslAeadPlacedData14 7] = [1#32, 0#32, 0#32, 0#32] := by decide

theorem one_val {m : Memory} {S : BitVec 64} (hS : Readable m S bsslAeadPlacedData14) :
    m.read128 (S + 16#64) = ofLanes 1#32 0#32 0#32 0#32 := by
  have hSl : bsslAeadPlacedData14.length = 88 := by decide
  have e : S + 16#64 = S + BitVec.ofNat 64 (4 * 4) := rfl
  have L := data14_lanes
  simp only [List.cons.injEq, and_true] at L
  rw [← ofLanes_lane (m.read128 (S + 16#64)), e, rd_lane hS 4 0 (by decide) (by omega),
    rd_lane hS 4 1 (by decide) (by omega), rd_lane hS 4 2 (by decide) (by omega),
    rd_lane hS 4 3 (by decide) (by omega)]
  rw [L.1, L.2.1, L.2.2.1, L.2.2.2]

theorem ctr_val {m : Memory} {C : BitVec 64} {ctr : BitVec 32} {nonce : List (BitVec 8)}
    (hC : Readable m C (leN 4 ctr.toNat ++ nonce)) (hnl : nonce.length = 12) :
    m.read128 C = ctrRow nonce ctr := by
  have hCl : (leN 4 ctr.toNat ++ nonce).length = 16 := by simp [leN, hnl]
  have hN : Readable m (C + BitVec.ofNat 64 4) nonce := by
    have := readable_drop hC 4
    rwa [show (leN 4 ctr.toNat ++ nonce).drop 4 = nonce by simp [leN]] at this
  have z : C = C + BitVec.ofNat 64 (4 * 0) := by simp
  have w : ∀ k, k < 3 → leWord (leN 4 ctr.toNat ++ nonce) (k + 1) = leWord nonce k := by
    intro k hk
    rw [← read32_leWord hC (k + 1) (by omega), ← read32_leWord hN k (by omega), add_add_ofNat,
      show 4 + 4 * k = 4 * (k + 1) by omega]
  rw [← ofLanes_lane (m.read128 C), z, rd_lane hC 0 0 (by decide) (by omega),
    rd_lane hC 0 1 (by decide) (by omega), rd_lane hC 0 2 (by decide) (by omega),
    rd_lane hC 0 3 (by decide) (by omega)]
  simp only [Nat.zero_add]
  rw [leWord_leN, w 0 (by decide), w 1 (by decide), w 2 (by decide)]
  rfl

theorem ctrRow_add1 (nonce : List (BitVec 8)) (c : BitVec 32) :
    ChachaPolyKern.add4s (ctrRow nonce c) (ofLanes 1#32 0#32 0#32 0#32) = ctrRow nonce (c + 1#32) := by
  show ChachaPolyKern.add4s (ChachaPolyKern.v4 _ _ _ _) (ChachaPolyKern.v4 _ _ _ _) = ChachaPolyKern.v4 _ _ _ _
  rw [ChachaPolyKern.add4s_v4]; simp

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
  {s0 : State} {Q : State → Prop}

/-- `ne_run` at block 0 with the packed registers of the entry state. -/
theorem ne_run0 (hP : bsslAeadLib.Placeable pl) (hcpu : CpuHas cbits cpu) (hrun : s0.status = .Running)
    (A : BitVec 64) (hA : (A &&& 0b1111#64) = 0#64) (hSP : ((A - 64#64) &&& 0b1111#64) = 0#64)
    (key nonce : List (BitVec 8)) (ctr : BitVec 32) (x : List (BitVec 8)) (X0 X1 : BitVec 64)
    (hn : x.length < 2 ^ 64) (hpos : 0 < x.length) (r : BitVec 5 → BitVec 64)
    (hinit : ∀ (r' : BitVec 5 → BitVec 64) (j : Nat), 64 * j < x.length → PkOk r' r j →
      nhInit r' = initState key (ctr + BitVec.ofNat 32 j) nonce)
    (R24 R25 R26 : BitVec 128)
    (hvinit : ∀ (v : BitVec 5 → BitVec 128) (c : BitVec 32) (d : Nat), d < 32 → v 24#5 = R24 →
      v 25#5 = R25 → v 26#5 = R26 → v (BitVec.ofNat 5 d) = ctrRow nonce c →
      neSt v 24 25 26 d = initState key c nonce)
    (ip : Bool) (G Wr : SepProp) (s : BitVec 5 → BitVec 64)
    (hrd : ∀ (m' : Memory) (k : Nat) (y : List (BitVec 8)) (F' : SepProp),
      (m' ⊨ ((X0 + BitVec.ofNat 64 k) ↦ₛ y) ∗ G ∗ F') → (ip = true → y = x.drop k) →
      Readable m' (X1 + BitVec.ofNat 64 k) (x.drop k))
    (V : BitVec 5 → BitVec 128)
    (Kf : ∀ (r' : BitVec 5 → BitVec 64) (m' : Memory) (ps' : PState) (v' : BitVec 5 → BitVec 128),
      (∀ i, 19 ≤ i → i ≤ 30 → r' (BitVec.ofNat 5 i) = s (BitVec.ofNat 5 i)) → VKeep v' V →
      (m' ⊨ (X0 ↦ₛ chacha20Encrypt key ctr nonce x) ∗ memRegion (A - 64#64) 64 ∗ G ∗ (nhCells A s ∗ Wr)) →
      Reach cpu (P pl ex) (mkS s0 (s 30#5) r' (A + 96#64) ps' m' v') Q)
    (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (y : List (BitVec 8))
    (h0 : r 0#5 = X0) (h1 : r 1#5 = X1) (h2 : r 2#5 = BitVec.ofNat 64 x.length) (h29 : r 29#5 = A)
    (hyl : y.length = x.length) (hyi : ip = true → y = x)
    (v24 : v 24#5 = R24) (v25 : v 25#5 = R25) (v26 : v 26#5 = R26)
    (v27 : v 27#5 = ctrRow nonce (ctr + 1#32)) (v28 : v 28#5 = ctrRow nonce (ctr + 1#32 + 1#32))
    (v29 : v 29#5 = ctrRow nonce (ctr + 1#32 + 1#32 + 1#32))
    (v31 : v 31#5 = ofLanes 4#32 0#32 0#32 0#32) (hV : VKeep v V)
    (hm : m ⊨ (X0 ↦ₛ y) ∗ memRegion (A - 64#64) 64 ∗ G ∗ (nhCells A s ∗ Wr))
    (hCL : (P pl ex).CodeLoaded m) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 22848) r (A - 64#64) ps m v) Q := by
  have z : ∀ a : BitVec 64, a + BitVec.ofNat 64 (64 * 0) = a := fun a => by simp
  refine L.ne_run hP hcpu hrun A hA hSP key nonce ctr x X0 X1 hn r hinit R24 R25 R26 hvinit ip G Wr s hrd V Kf
    0 r ps m v y hpos (by rw [z]; exact h0) (by rw [z]; exact h1) (by rw [h2]; simp)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp, rfl⟩ h29 (by omega) (by simpa using hyi) v24 v25 v26
    (by rw [v27]; try rfl) (by rw [v28, BitVec.add_assoc]; try rfl)
    (by rw [v29, BitVec.add_assoc, BitVec.add_assoc]; try rfl)
    v31 hV ?_ hCL
  have e0 : chacha20Encrypt key ctr nonce (x.take (64 * 0)) = [] := by simp [chacha20Encrypt]
  rw [e0, z, pointsToBytes_nil]
  exact Satisfies.of_eq hm (by rw [emp_sepConj])

set_option maxHeartbeats 8000000 in
/-- The setup of the 256-byte path (text 22796: `sub sp, sp, #64`, loads of the key, constants,
counter rows) and the loop from block 0, to the return. -/
theorem ne_main (hP : bsslAeadLib.Placeable pl) (hcpu : CpuHas cbits cpu) (hrun : s0.status = .Running)
    (A : BitVec 64) (hA : (A &&& 0b1111#64) = 0#64) (hSP : ((A - 64#64) &&& 0b1111#64) = 0#64)
    (key nonce : List (BitVec 8)) (ctr : BitVec 32) (x : List (BitVec 8)) (X0 X1 : BitVec 64)
    (hn : x.length < 2 ^ 64) (hpos : 0 < x.length) (hctr : ctr.toNat + (x.length + 63) / 64 ≤ 2 ^ 32)
    (hkl : key.length = 32) (hnl : nonce.length = 12)
    (S K C : BitVec 64) (ip : Bool) (G Wr : SepProp) (s : BitVec 5 → BitVec 64)
    (hrd : ∀ (m' : Memory) (k : Nat) (y : List (BitVec 8)) (F' : SepProp),
      (m' ⊨ ((X0 + BitVec.ofNat 64 k) ↦ₛ y) ∗ G ∗ F') → (ip = true → y = x.drop k) →
      Readable m' (X1 + BitVec.ofNat 64 k) (x.drop k))
    (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128)
    (y : List (BitVec 8)) (hyl : y.length = x.length) (hyi : ip = true → y = x)
    (hm : m ⊨ (X0 ↦ₛ y) ∗ memRegion (A - 64#64) 64 ∗ G ∗ (nhCells A s ∗ Wr))
    (hS : Readable m S bsslAeadPlacedData14) (hK : Readable m K key)
    (hC : Readable m C (leN 4 ctr.toNat ++ nonce))
    (r0 : r 0#5 = X0) (r1 : r 1#5 = X1) (r2 : r 2#5 = BitVec.ofNat 64 x.length)
    (r3 : r 3#5 = K) (r4 : r 4#5 = C) (r5 : r 5#5 = S) (r29 : r 29#5 = A)
    (hCL : (P pl ex).CodeLoaded m)
    (Kf : ∀ (r' : BitVec 5 → BitVec 64) (m' : Memory) (ps' : PState) (v' : BitVec 5 → BitVec 128),
      (∀ i, 19 ≤ i → i ≤ 30 → r' (BitVec.ofNat 5 i) = s (BitVec.ofNat 5 i)) → VKeep v' v →
      (m' ⊨ (X0 ↦ₛ chacha20Encrypt key ctr nonce x) ∗ memRegion (A - 64#64) 64 ∗ G ∗ (nhCells A s ∗ Wr)) →
      Reach cpu (P pl ex) (mkS s0 (s 30#5) r' (A + 96#64) ps' m' v') Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 22796) r A ps m v) Q := by
  have fM := fetch_block hP sl_neM d_neM (by decide) (by decide) r_neM hCL
  have hSl : bsslAeadPlacedData14.length = 88 := by decide
  have hCl : (leN 4 ctr.toNat ++ nonce).length = 16 := by simp [leN, hnl]
  have one := one_val hS
  have cv := ctr_val hC hnl
  refine Reach.mk hrun (fetchAt fM 0 22796 rfl rfl) ?_
  rw [ex_subsp, pc4, show A - (0x040#12 : BitVec 12).zeroExtend 64 = A - 64#64 from rfl]
  refine Reach.mk hrun (fetchAt fM 1 _ rfl rfl) ?_
  rw [ex_ldp64_gpr 22#5 23#5 5#5 (by decide) (by decide) (by decide) _
    (by rw [r5]; simpa using canRead_slice hS 0 8 (by omega))
    (by rw [r5]; simpa using canRead_slice hS 8 8 (by omega)), pc4]
  refine Reach.mk hrun (fetchAt fM 2 _ rfl rfl) ?_
  rw [ex_ld1_1_post _ 5#5 24#5 (by decide)
    (by simp (disch := decide) only [upd_ne]; rw [r5]; simpa using canRead_slice hS 0 16 (by omega)), pc4]
  refine Reach.mk hrun (fetchAt fM 3 _ rfl rfl) ?_
  rw [ex_ldp64_gpr 24#5 25#5 3#5 (by decide) (by decide) (by decide) _
    (by simp (disch := decide) only [upd_ne]; rw [r3]; simpa using canRead_slice hK 0 8 (by omega))
    (by simp (disch := decide) only [upd_ne]; rw [r3]; simpa using canRead_slice hK 8 8 (by omega)), pc4]
  refine Reach.mk hrun (fetchAt fM 4 _ rfl rfl) ?_
  rw [ex_ldp64_gpr 26#5 27#5 3#5 (by decide) (by decide) (by decide) _
    (by simp (disch := decide) only [upd_ne]; rw [r3]; simpa using canRead_slice hK 16 8 (by omega))
    (by simp (disch := decide) only [upd_ne]; rw [r3, BitVec.add_assoc]; simpa using canRead_slice hK 24 8 (by omega)),
    pc4]
  refine Reach.mk hrun (fetchAt fM 5 _ rfl rfl) ?_
  rw [ex_ld1_2 _ 3#5 0#5 25#5 (by decide)
    (by simp (disch := decide) only [upd_ne]; rw [r3]; simpa using canRead_slice hK 0 32 (by omega)), pc4]
  refine Reach.mk hrun (fetchAt fM 6 _ rfl rfl) ?_
  rw [ex_ldp64_gpr 28#5 30#5 4#5 (by decide) (by decide) (by decide) _
    (by simp (disch := decide) only [upd_ne]; rw [r4]; simpa using canRead_slice hC 0 8 (by omega))
    (by simp (disch := decide) only [upd_ne]; rw [r4]; simpa using canRead_slice hC 8 8 (by omega)), pc4]
  refine Reach.mk hrun (fetchAt fM 7 _ rfl rfl) ?_
  rw [ex_ld1_1 _ 4#5 0#5 27#5 (by decide)
    (by simp (disch := decide) only [upd_ne]; rw [r4]; simpa using canRead_slice hC 0 16 (by omega)), pc4]
  refine Reach.mk hrun (fetchAt fM 8 _ rfl rfl) ?_
  rw [ex_ld1_1 _ 5#5 0#5 31#5 (by decide)
    (by simp (disch := decide) only [upd_ne, upd_same]; rw [r5]; simpa using canRead_slice hS 16 16 (by omega)),
    pc4]
  refine Reach.mk hrun (fetchAt fM 9 _ rfl rfl) ?_
  rw [ex_add4s, pc4]
  refine Reach.mk hrun (fetchAt fM 10 _ rfl rfl) ?_
  rw [ex_add4s, pc4]
  refine Reach.mk hrun (fetchAt fM 11 _ rfl rfl) ?_
  rw [ex_add4s, pc4]
  refine Reach.mk hrun (fetchAt fM 12 _ rfl rfl) ?_
  rw [ex_shl2, pc4]
  simp (disch := decide) only [upd_ne, upd_same, BitVec.reduceAdd, r3, r4, r5, one, cv, BitVec.add_zero]
  refine ne_run0 hP hcpu hrun A hA hSP key nonce ctr x X0 X1 hn hpos _ ?_ (m.read128 S) (m.read128 K)
    (m.read128 (K + 16#64)) (fun v c d _ a b e f => ne_init c v d hS hK hkl a b e f) ip G Wr s hrd v Kf
    ps m _ y ?_ ?_ ?_ ?_ hyl hyi ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hm hCL
  · intro r' j hj hpk
    obtain ⟨p22, p23, p24, p25, p26, p27, p28, p30⟩ := hpk
    simp (disch := decide) only [upd_ne, upd_same] at p22 p23 p24 p25 p26 p27 p28 p30
    exact nh_init r' j hS hK hC hkl hnl (by omega) p22 p23 p24 p25 p26 (by rw [p27, BitVec.add_assoc]; try rfl)
      p28 (by rw [p30, add_add_ofNat]; try rfl)
  · simp (disch := decide) only [upd_ne]; exact r0
  · simp (disch := decide) only [upd_ne]; exact r1
  · simp (disch := decide) only [upd_ne]; exact r2
  · simp (disch := decide) only [upd_ne]; exact r29
  · simp (disch := decide) only [upd_ne, upd_same]
  · simp (disch := decide) only [upd_ne, upd_same]
  · simp (disch := decide) only [upd_ne, upd_same]
  · simp (disch := decide) only [upd_ne, upd_same]; rw [ctrRow_add1]
  · simp (disch := decide) only [upd_ne, upd_same]; rw [ctrRow_add1, ctrRow_add1]
  · simp (disch := decide) only [upd_ne, upd_same]; rw [ctrRow_add1, ctrRow_add1, ctrRow_add1]
  · simp (disch := decide) only [upd_ne, upd_same]; exact shl_one
  · intro i a b
    interval_cases i <;> simp (disch := decide) only [upd_ne]
end

end ChachaPoly2Chacha.PA

end
end

section
section
/-! # The published statement `ctr32_neon_path512` in the development's vocabulary (identical definitions) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha.L

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Chacha

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
  {s0 : State} {Q : State → Prop}

/-- The 512-byte path (`ChaCha20_512_neon + 0x24`, text 24516, reached by `b.hs` with `x2 ≥ 512`),
to the return; it uses 192 bytes below `A` (`A - 192 … A`). -/
theorem n5_run (hP : bsslAeadLib.Placeable pl) (hcpu : CpuHas cbits cpu) (hrun : s0.status = .Running)
    (A : BitVec 64) (hA : (A &&& 0b1111#64) = 0#64) (hSP : ((A - 64#64) &&& 0b1111#64) = 0#64)
    (hB : ((A - 192#64) &&& 0b1111#64) = 0#64)
    (key nonce : List (BitVec 8)) (ctr : BitVec 32) (x : List (BitVec 8)) (X0 X1 : BitVec 64)
    (hn : x.length < 2 ^ 64) (h512 : 512 ≤ x.length) (hctr : ctr.toNat + (x.length + 63) / 64 ≤ 2 ^ 32)
    (hkl : key.length = 32) (hnl : nonce.length = 12)
    (S K C : BitVec 64) (ip : Bool) (G Wr : SepProp) (s : BitVec 5 → BitVec 64)
    (hrd : ∀ (m' : Memory) (k : Nat) (y : List (BitVec 8)) (F' : SepProp),
      (m' ⊨ ((X0 + BitVec.ofNat 64 k) ↦ₛ y) ∗ G ∗ F') → (ip = true → y = x.drop k) →
      Readable m' (X1 + BitVec.ofNat 64 k) (x.drop k))
    (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128)
    (y : List (BitVec 8)) (hyl : y.length = x.length) (hyi : ip = true → y = x)
    (hm : m ⊨ (X0 ↦ₛ y) ∗ memRegion (A - 192#64) 128 ∗ memRegion (A - 64#64) 64 ∗ G ∗ (nhCells A s ∗ Wr))
    (hS : Readable m S bsslAeadPlacedData14) (hK : Readable m K key)
    (hC : Readable m C (leN 4 ctr.toNat ++ nonce))
    (r0 : r 0#5 = X0) (r1 : r 1#5 = X1) (r2 : r 2#5 = BitVec.ofNat 64 x.length)
    (r3 : r 3#5 = K) (r4 : r 4#5 = C) (r5 : r 5#5 = S) (r29 : r 29#5 = A)
    (hCL : (P pl ex).CodeLoaded m)
    (Kf : ∀ (r' : BitVec 5 → BitVec 64) (m' : Memory) (ps' : PState) (v' : BitVec 5 → BitVec 128),
      (∀ i, 19 ≤ i → i ≤ 30 → r' (BitVec.ofNat 5 i) = s (BitVec.ofNat 5 i)) → VKeep v' v →
      (m' ⊨ (X0 ↦ₛ chacha20Encrypt key ctr nonce x) ∗ memRegion (A - 192#64) 128 ∗
        memRegion (A - 64#64) 64 ∗ G ∗ (nhCells A s ∗ Wr)) →
      Reach cpu (P pl ex) (mkS s0 (s 30#5) r' (A + 96#64) ps' m' v') Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 24516) r A ps m v) Q :=
  ChachaPolyBoringssl.ctr32_neon_path512 hP hcpu hrun A hA hSP hB key nonce ctr x X0 X1 hn h512 hctr hkl hnl S K C ip G Wr s hrd r ps m v y hyl hyi hm hS hK hC r0 r1 r2 r3 r4 r5 r29 hCL Kf

end

end ChachaPoly2Chacha.L

end
end

section
section
/-! # `ChaCha20_ctr32_neon` (text offset 22752) meets `ctr32LentSpec 288 1` (draft `_v3`)

The prologue (22752–22792: frame record, `x5` = the constants, `x19`–`x28` saved, `cmp x2, #512`,
`b.hs`), then the 512-byte path (`n5_run`) or the 256-byte path (`ne_main`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2Chacha

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem fr_ne3 : fr "ChaCha20_ctr32_neon" = 288 := by decide +kernel

theorem sp288_3 (x : BitVec 64) : x - 288#64 = x - 96#64 - 192#64 := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega

theorem frame288_open3 (a : BitVec 64) : memRegion (a - 192#64) 288 ⊢
    memRegion (a - 192#64) 128 ∗ memRegion (a - 64#64) 64 ∗ memRegion a 96 := by
  intro h hh
  have h1 := memRegion_split (a - 192#64) 128 160 (by norm_num) h hh
  have e : a - 192#64 + BitVec.ofNat 64 128 = a - 64#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega
  rw [e] at h1
  exact sepConj_mono (Entails.refl _) (frame_open a) h h1

theorem frame288_close3 (a : BitVec 64) (s : BitVec 5 → BitVec 64) :
    memRegion (a - 192#64) 128 ∗ memRegion (a - 64#64) 64 ∗ nhCells a s ⊢ memRegion (a - 192#64) 288 := by
  intro h hh
  have h1 := sepConj_mono (Entails.refl _) (frame_close a s) h hh
  have e : a - 64#64 = a - 192#64 + BitVec.ofNat 64 128 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega
  exact memRegion_merge (a - 192#64) (a - 64#64) 128 160 e (by norm_num) (by norm_num) h h1

theorem cs512_3 (x : BitVec 64) : ConditionHolds .CS (cmpFlags x 512) = decide (512 ≤ x.toNat) := by
  simp only [cmpFlags, ConditionHolds, c_eq]
  simp

set_option maxHeartbeats 8000000 in
theorem neon_ok_v3 : internalOkAll "ChaCha20_ctr32_neon"
    (fun _ _ => ctr32LentSpec (fr "ChaCha20_ctr32_neon") 1) := by
  refine internalOkAll_of 22752 (by decide +kernel) (by decide +kernel)
    (codeOkAll_of fun cpu env ex g R s0 he => ?_)
  obtain ⟨hE, hpc, hrun, hpre, hal, hCL⟩ := he
  have hP : bsslAeadLib.Placeable env.pl := hE.2.1
  have hcpu : CpuHas cbits cpu := cpuHas_of hE.1
  obtain ⟨⟨io, roK, roC, key, ctr, nonce, keyIn, nonceIn⟩, lentAt, lent, roL⟩ := g
  simp only [ctr32LentSpec, fr_ne3] at hpre ⊢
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
      (io.pre ∗ bytesIn roC X4 (leN 4 ctr.toNat ++ nonce) ∗ frame s0 288 ∗ (bytesIn roL lentAt lent ∗ L))) (by ac_rfl))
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
    bytesIn roL lentAt lent) ∗ (io.pre ∗ bytesIn roC X4 (leN 4 ctr.toNat ++ nonce) ∗ frame s0 288 ∗ L)) (by ac_rfl)
  generalize hKP : ChachaG.keyPost ⟨io, roK, roC, key, ctr, nonce, keyIn, nonceIn⟩ X3 ∗
    bytesIn roL lentAt lent = KP at hpre ⊢
  rw [show frame s0 288 = memRegion (s0.sp - 288#64) 288 from rfl, sp288_3] at hpre
  have halA := al16_sub s0.sp 96 (by decide) (by decide) hal
  have halSP := al16_sub (s0.sp - 96#64) 64 (by decide) (by decide) halA
  have halB := al16_sub (s0.sp - 96#64) 192 (by decide) (by decide) halA
  generalize hA : s0.sp - 96#64 = A at hpre halA halSP halB
  obtain ⟨R', hR'⟩ := roData_chacha env.pl
  obtain ⟨ip, G, hmo, hip, hrd, hpo⟩ := io_open io hna hol (F0 := KP ∗
    bytesIn roC X4 (leN 4 ctr.toNat ++ nonce) ∗ memRegion (A - 192#64) 288 ∗ L) (Satisfies.of_eq hpre (by ac_rfl))
  rw [hout] at hmo hpo
  rw [hinp, hout] at hrd
  have hm0 := sat_sep_mono (Satisfies.of_eq hmo (Q := memRegion (A - 192#64) 288 ∗ ((X0 ↦ₛ io.o) ∗ G ∗
    KP ∗ bytesIn roC X4 (leN 4 ctr.toNat ++ nonce) ∗ L)) (by ac_rfl)) (frame288_open3 A)
  have hm1 := sat_sep_mono (Satisfies.of_eq hm0 (Q := memRegion A 96 ∗ (memRegion (A - 192#64) 128 ∗
    memRegion (A - 64#64) 64 ∗ (X0 ↦ₛ io.o) ∗ G ∗ KP ∗
    bytesIn roC X4 (leN 4 ctr.toNat ++ nonce) ∗ L)) (by ac_rfl)) (open96 A)
  simp only [sepConj_assoc] at hm1
  generalize hZ : memRegion (A - 192#64) 128 ∗ memRegion (A - 64#64) 64 ∗ (X0 ↦ₛ io.o) ∗ G ∗
    KP ∗ bytesIn roC X4 (leN 4 ctr.toNat ++ nonce) ∗ L = Z at hm1
  have hs : s0 = mkS s0 (env.pl.base + BitVec.ofNat 64 22752) s0.regs.regs s0.sp s0.pstate s0.mem
      s0.vregs.regs := by rw [← hpc]; exact (mkS_self s0).symm
  refine Reach.congr hs.symm ?_
  have fA : s0.sp + 0xffffffffffffffa0#64 = A := by rw [← hA, BitVec.sub_eq_add_neg, negN]
  -- 22752: stp x29, x30, [sp, #-96]!
  obtain ⟨w1, w2, hw⟩ := pair_write hm1 (s0.regs.regs 29#5) (s0.regs.regs 30#5)
  refine Reach.mkC hrun hCL (fetchAt (fetch_block hP sl_nePro0 d_nePro0 (by decide) (by decide) r_nePro0 hCL)
    0 22752 rfl rfl) fun hCL1 => ?_
  rw [ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) _ hal (by rw [fA]; exact w1)
    (by rw [fA]; exact w2), fA] at hCL1 ⊢
  rw [pc4]
  simp only [mkS_mem] at hCL1
  rw [← sepConj_assoc] at hw
  generalize hm1e : (s0.mem.write64 A (s0.regs.regs 29#5)).write64 (A + 8#64) (s0.regs.regs 30#5) = m1
    at hw hCL1 ⊢
  -- 22756: add x29, sp, #0
  refine Reach.mk hrun (fetchAt (fetch_block hP sl_nePro0 d_nePro0 (by decide) (by decide) r_nePro0 hCL1)
    1 22756 rfl rfl) ?_
  rw [ex_add_from_sp 29#5 (by decide), pc4]
  -- 22760: adrp x5 / add x5 (the constants)
  have h1 : bsslAeadText.relocAt? 22760 = some ⟨22760, .adrpHi21, rodataSym, 0, false⟩ := by
    decide +kernel
  have h2 : bsslAeadText.relocAt? (22760 + 4) = some ⟨22764, .addLo12, rodataSym, 0, false⟩ := by
    decide +kernel
  have ht : bsslAeadText.target env.pl ⟨22760, .adrpHi21, rodataSym, 0, false⟩ = env.pl.ρ rodataSym :=
    target_extern rfl rfl (by decide +kernel)
  refine adrp_add (n := 0x05#5) (w1 := 0x90000005#32) (w2 := 0x910000a5#32) hP h1 h2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) hrun hCL1 ?_
  rw [ht]
  have a24 : A + 16#64 + 8#64 = A + 24#64 := by rw [BitVec.add_assoc]; rfl
  have a40 : A + 32#64 + 8#64 = A + 40#64 := by rw [BitVec.add_assoc]; rfl
  have a56 : A + 48#64 + 8#64 = A + 56#64 := by rw [BitVec.add_assoc]; rfl
  have a72 : A + 64#64 + 8#64 = A + 72#64 := by rw [BitVec.add_assoc]; rfl
  have a88 : A + 80#64 + 8#64 = A + 88#64 := by rw [BitVec.add_assoc]; rfl
  have fP := fetch_block hP sl_nePro d_nePro (by decide) (by decide) r_nePro hCL1
  -- 22768..22784: save x19..x28
  refine stp_pre_sp hrun hCL1 halA 19#5 20#5 (by decide) (by decide) _ (A + 16#64) (A + 24#64) rfl a24 _ _ hw
    (fetchAt fP 0 22768 rfl rfl) fun m2 hw2 hCL2 => ?_
  rw [pc4]
  have fP2 := fetch_block hP sl_nePro d_nePro (by decide) (by decide) r_nePro hCL2
  refine stp_pre_sp hrun hCL2 halA 21#5 22#5 (by decide) (by decide) _ (A + 32#64) (A + 40#64) rfl a40 _ _ hw2
    (fetchAt fP2 1 22772 rfl rfl) fun m3 hw3 hCL3 => ?_
  rw [pc4]
  have fP3 := fetch_block hP sl_nePro d_nePro (by decide) (by decide) r_nePro hCL3
  refine stp_pre_sp hrun hCL3 halA 23#5 24#5 (by decide) (by decide) _ (A + 48#64) (A + 56#64) rfl a56 _ _ hw3
    (fetchAt fP3 2 22776 rfl rfl) fun m4 hw4 hCL4 => ?_
  rw [pc4]
  have fP4 := fetch_block hP sl_nePro d_nePro (by decide) (by decide) r_nePro hCL4
  refine stp_pre_sp hrun hCL4 halA 25#5 26#5 (by decide) (by decide) _ (A + 64#64) (A + 72#64) rfl a72 _ _ hw4
    (fetchAt fP4 3 22780 rfl rfl) fun m5 hw5 hCL5 => ?_
  rw [pc4]
  have fP5 := fetch_block hP sl_nePro d_nePro (by decide) (by decide) r_nePro hCL5
  refine stp_pre_sp hrun hCL5 halA 27#5 28#5 (by decide) (by decide) _ (A + 80#64) (A + 88#64) rfl a88 _ _ hw5
    (fetchAt fP5 4 22784 rfl rfl) fun m6 hw6 hCL6 => ?_
  rw [pc4]
  have fP6 := fetch_block hP sl_nePro d_nePro (by decide) (by decide) r_nePro hCL6
  simp (disch := decide) only [upd_ne] at hw6
  have hm6 : m6 ⊨ nhCells A s0.regs.regs ∗ Z := Satisfies.of_eq hw6 (by simp only [nhCells, sepConj_assoc])
  rw [← hZ] at hm6
  -- the readable inputs
  have hS : Readable m6 (env.pl.ρ rodataSym) bsslAeadPlacedData14 := by
    have h := hm6
    rw [← hL, show Lent env.pl = roData env.pl ∗ weakGot env.pl from rfl, hR'] at h
    exact readable_of_ro (Satisfies.of_eq h (Q := (env.pl.ρ rodataSym ↦ᵣ bsslAeadPlacedData14) ∗
      (R' ∗ weakGot env.pl ∗ R ∗ nhCells A s0.regs.regs ∗ memRegion (A - 192#64) 128 ∗
        memRegion (A - 64#64) 64 ∗ (X0 ↦ₛ io.o) ∗ G ∗
        KP ∗ bytesIn roC X4 (leN 4 ctr.toNat ++ nonce))) (by ac_rfl))
  have hK : Readable m6 X3 key := by
    cases keyIn
    · have e : KP = bytesIn roK X3 key ∗ bytesIn roL lentAt lent := by rw [← hKP]; rfl
      subst e
      exact readable_of_bytesIn (Satisfies.of_eq hm6 (Q := bytesIn roK X3 key ∗
        (bytesIn roL lentAt lent ∗ nhCells A s0.regs.regs ∗ memRegion (A - 192#64) 128 ∗ memRegion (A - 64#64) 64 ∗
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
            memRegion (A - 192#64) 288 ∗ L) (by rw [z0]; exact hmo) hy
          rw [hinp]; simpa using h
        · have h := hrd m6 0 io.o (nhCells A s0.regs.regs ∗ memRegion (A - 192#64) 128 ∗
            memRegion (A - 64#64) 64 ∗ KP ∗ bytesIn roC X4 (leN 4 ctr.toNat ++ nonce) ∗ L)
            (by rw [z0]; exact Satisfies.of_eq hm6 (by ac_rfl)) hy
          rw [hinp]; simpa using h
      · refine ⟨io.o, rfl, ?_, ?_⟩
        · rw [hout]; exact readable_of_rw hmo
        · rw [hout]; exact readable_of_rw (Satisfies.of_eq hm6 (Q := (X0 ↦ₛ io.o) ∗
            (nhCells A s0.regs.regs ∗ memRegion (A - 192#64) 128 ∗ memRegion (A - 64#64) 64 ∗ G ∗ KP ∗
              bytesIn roC X4 (leN 4 ctr.toNat ++ nonce) ∗ L)) (by ac_rfl))
      · subst e
        refine ⟨lent, rfl, ?_, ?_⟩
        · exact readable_of_bytesIn (Satisfies.of_eq hmo (Q := bytesIn roL lentAt lent ∗
            ((X0 ↦ₛ io.o) ∗ G ∗ argPost .inside X3 key ∗ bytesIn roC X4 (leN 4 ctr.toNat ++ nonce) ∗
              memRegion (A - 192#64) 288 ∗ L)) (by ac_rfl))
        · exact readable_of_bytesIn (Satisfies.of_eq hm6 (Q := bytesIn roL lentAt lent ∗
            (argPost .inside X3 key ∗ nhCells A s0.regs.regs ∗ memRegion (A - 192#64) 128 ∗
              memRegion (A - 64#64) 64 ∗ (X0 ↦ₛ io.o) ∗ G ∗ bytesIn roC X4 (leN 4 ctr.toNat ++ nonce) ∗ L))
            (by ac_rfl))
  have hC : Readable m6 X4 (leN 4 ctr.toNat ++ nonce) := readable_of_bytesIn (Satisfies.of_eq hm6
    (Q := bytesIn roC X4 (leN 4 ctr.toNat ++ nonce) ∗ (nhCells A s0.regs.regs ∗ memRegion (A - 192#64) 128 ∗
      memRegion (A - 64#64) 64 ∗ (X0 ↦ₛ io.o) ∗ G ∗ KP ∗ L)) (by ac_rfl))
  have hn : io.x.length < 2 ^ 64 := by rw [← hx2]; exact X2.isLt
  have hxl : X2 = BitVec.ofNat 64 io.x.length := by
    apply BitVec.eq_of_toNat_eq; rw [hx2]; simp; omega
  -- 22788: cmp x2, #512; 22792: b.hs
  refine Reach.mk hrun (fetchAt fP6 5 22788 rfl rfl) ?_
  rw [ex_cmpx_imm 2#5 (by decide), pc4]
  simp (disch := decide) only [upd_ne]
  rw [e2, show (512#12 : BitVec 12).toNat = 512 from rfl]
  refine Reach.mk hrun (fetchAt fP6 6 22792 rfl rfl) ?_
  rw [ex_bcond, cs512_3]
  have pcB : env.pl.base + BitVec.ofNat 64 (22760 + 8 + 4 + 4 + 4 + 4 + 4 + 4) + 1724#64 =
      env.pl.base + BitVec.ofNat 64 24516 := by rw [BitVec.add_assoc]; rfl
  have pcA : env.pl.base + BitVec.ofNat 64 (22760 + 8 + 4 + 4 + 4 + 4 + 4 + 4) + 4#64 =
      env.pl.base + BitVec.ofNat 64 22796 := by rw [BitVec.add_assoc]; rfl
  have hB : ((A - 192#64) &&& 0b1111#64) = 0#64 := by
    have := al16_sub A 192 (by decide) (by decide) halA; simpa using this
  have hSP' : ((A - 64#64) &&& 0b1111#64) = 0#64 := by
    have := al16_sub A 64 (by decide) (by decide) halA; simpa using this
  by_cases h512 : 512 ≤ X2.toNat
  on_goal 1 =>
    simp only [h512, decide_true, if_true]
    rw [pcB]
    refine ChachaPoly2Chacha.L.n5_run hP hcpu hrun A halA hSP' hB key nonce ctr io.x X0 X1 hn (by omega) hctr hkl hnl
      (env.pl.ρ rodataSym) X3 X4 ip G (KP ∗ bytesIn roC X4 (leN 4 ctr.toNat ++ nonce) ∗ L)
      s0.regs.regs hrd _ _ m6 _ io.o hol hip (Satisfies.of_eq hm6 (by ac_rfl)) hS hK hC ?_ ?_ ?_ ?_ ?_ ?_ ?_
      hCL6 ?_
    all_goals try simp (disch := decide) only [upd_ne, upd_same]
    · exact e0
    · exact e1
    · rw [e2, hxl]
    · exact e3
    · exact e4
    · simp
  on_goal 2 =>
    simp only [h512, decide_false, Bool.false_eq_true, if_false]
    rw [pcA]
    refine PA.ne_main hP hcpu hrun A halA hSP' key nonce ctr io.x X0 X1 hn hpos hctr hkl hnl
      (env.pl.ρ rodataSym) X3 X4 ip G (memRegion (A - 192#64) 128 ∗ KP ∗
        bytesIn roC X4 (leN 4 ctr.toNat ++ nonce) ∗ L)
      s0.regs.regs hrd _ _ m6 _ io.o hol hip (Satisfies.of_eq hm6 (by ac_rfl)) hS hK hC ?_ ?_ ?_ ?_ ?_ ?_ ?_
      hCL6 ?_
    all_goals try simp (disch := decide) only [upd_ne, upd_same]
    · exact e0
    · exact e1
    · rw [e2, hxl]
    · exact e3
    · exact e4
    · simp
  all_goals
    intro r' m' ps' v' hs hv hm'
    refine Reach.done (done_of_mkS (s1 := s0) hrun rfl (by rw [← hA]; exact sp96 _) ?_ ?_ ?_)
    · intro k h1 h2
      obtain ⟨n, hn, rfl⟩ : ∃ n, n < 32 ∧ k = BitVec.ofNat 5 n := ⟨k.toNat, k.isLt, by simp⟩
      rw [toNat_ofNat5' n hn] at h1 h2
      exact hs n (by omega) (by omega)
    · intro k h1 h2
      obtain ⟨n, hn, rfl⟩ : ∃ n, n < 32 ∧ k = BitVec.ofNat 5 n := ⟨k.toNat, k.isLt, by simp⟩
      rw [toNat_ofNat5' n hn] at h1 h2
      exact hv n h1 h2
    · have hp := hpo m' (chacha20Encrypt key ctr nonce io.x)
        (memRegion (A - 192#64) 128 ∗ memRegion (A - 64#64) 64 ∗ nhCells A s0.regs.regs ∗
          (KP ∗ bytesIn roC X4 (leN 4 ctr.toNat ++ nonce) ∗ L)) (Satisfies.of_eq hm' (by ac_rfl))
      have hq := sat_sep_mono (Satisfies.of_eq hp (Q := (memRegion (A - 192#64) 128 ∗
        memRegion (A - 64#64) 64 ∗ nhCells A s0.regs.regs) ∗
        (io.post (chacha20Encrypt key ctr nonce io.x) ∗ KP ∗
          bytesIn roC X4 (leN 4 ctr.toNat ++ nonce) ∗ L)) (by ac_rfl)) (frame288_close3 A s0.regs.regs)
      show m' ⊨ (io.post (chacha20Encrypt key ctr nonce io.x) ∗
        ChachaG.keyPost ⟨io, roK, roC, key, ctr, nonce, keyIn, nonceIn⟩ (s0.readReg64 .x3) ∗
        bytesIn roL lentAt lent ∗ bytesIn roC (s0.readReg64 .x4) (leN 4 ctr.toNat ++ nonce) ∗ frame s0 288) ∗ Lent env.pl ∗ R
      rw [hX3, ← sepConj_assoc (ChachaG.keyPost ⟨io, roK, roC, key, ctr, nonce, keyIn, nonceIn⟩ X3), hKP, hX4, hL, show frame s0 288 = memRegion (s0.sp - 288#64) 288 from rfl, sp288_3, hA]
      exact Satisfies.of_eq hq (by ac_rfl)

end ChachaPoly2Chacha

theorem ChachaPolyBoringssl.internalOkAll_ChaCha20_ctr32_neon_v3_dev :
    ChachaPolyBoringsslV2.internalOkAll "ChaCha20_ctr32_neon"
      (fun _ _ => ChachaPolyBoringsslV2.ctr32LentSpec (ChachaPolyBoringsslV2.fr "ChaCha20_ctr32_neon") 1) :=
  ChachaPoly2Chacha.neon_ok_v3

end
end

section
open ChachaPolyBoringssl

open ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem solution :
    internalOkAll "ChaCha20_ctr32_neon" (fun _ _ => ctr32LentSpec (fr "ChaCha20_ctr32_neon") 1) := by
  apply ChachaPolyBoringssl.internalOkAll_ChaCha20_ctr32_neon_v3_dev <;> assumption

end
