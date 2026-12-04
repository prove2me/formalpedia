-- Prove2me | solution 1 for ChachaPolyBoringssl.publicOk_open_family_detached_open_gather_v2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T18:55:09.943942+00:00
-- url     : https://prove2.me/submissions/6a9742ac-0069-42ca-8912-9ced274393ba

import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Mathlib.Data.List.Induction
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Theorems.hex_02.hex_22.Thm_UserSpace_range_of_owns
import Theorems.hex_b3.hex_69.Thm_ChachaPolyBoringssl_internalOkAll_ERR_put_error_v2
import Theorems.hex_de.hex_f3.Thm_ChachaPolyBoringssl_internalOkAll_chacha20_poly1305_openv_detached_readRun_v2
import Theorems.hex_b4.hex_02.Thm_ChachaPolyBoringssl_internalOkAll_aead_xchacha20_poly1305_openv_detached_readRun_v2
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

theorem Entails.trans {P Q R : SepProp} (h1 : P ⊢ Q) (h2 : Q ⊢ R) : P ⊢ R :=
  SepProp.entails_iff.mpr fun h hp => SepProp.entails_iff.mp h2 h (SepProp.entails_iff.mp h1 h hp)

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
theorem pointsToBytesRO_cons (a : BitVec 64) (b : BitVec 8) (bs : List (BitVec 8)) :
    (a ↦ᵣ (b :: bs)) = (a ↦₈ᵣ b) ∗ ((a + 1#64) ↦ᵣ bs) := rfl
theorem pointsToBytesRO_nil (a : BitVec 64) : (a ↦ᵣ ([] : List (BitVec 8))) = emp := rfl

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

theorem pointsToBytesRO_append (a : BitVec 64) (xs ys : List (BitVec 8)) :
    (a ↦ᵣ (xs ++ ys)) = (a ↦ᵣ xs) ∗ ((a + BitVec.ofNat 64 xs.length) ↦ᵣ ys) := by
  induction xs generalizing a with
  | nil => simp [pointsToBytesRO_nil]
  | cons x xs ih =>
    rw [List.cons_append, pointsToBytesRO_cons, pointsToBytesRO_cons, ih, sepConj_assoc]
    have e : a + 1#64 + BitVec.ofNat 64 xs.length = a + BitVec.ofNat 64 (x :: xs).length := by
      simp only [List.length_cons]; rw [BitVec.add_assoc]; congr 1; bv_omega
    rw [e]

theorem pointsToBytes_split (a : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (hn : n ≤ bs.length) :
    (a ↦ₛ bs) = (a ↦ₛ bs.take n) ∗ ((a + BitVec.ofNat 64 n) ↦ₛ bs.drop n) := by
  have h := pointsToBytes_append a (bs.take n) (bs.drop n)
  rw [List.take_append_drop, List.length_take_of_le hn] at h
  exact h

theorem pointsToBytesRO_split (a : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (hn : n ≤ bs.length) :
    (a ↦ᵣ bs) = (a ↦ᵣ bs.take n) ∗ ((a + BitVec.ofNat 64 n) ↦ᵣ bs.drop n) := by
  have h := pointsToBytesRO_append a (bs.take n) (bs.drop n)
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

theorem pure_sepConj_eq (φ : Prop) (hφ : φ) (P : SepProp) : (⌜φ⌝ ∗ P) = P := by
  ext h; rw [pure_sepConj_holds]; exact ⟨fun h => h.2, fun h => ⟨hφ, h⟩⟩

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

namespace ChachaPolyFw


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

end ChachaPolyFw
end

section
/-! # Execution by backward chaining, and the loop rules

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` on `cpu`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace ChachaPolyFw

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

end ChachaPolyFw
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

namespace ChachaPolyFw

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

/-! ## Function addresses -/

theorem fnAddr_of {pl : Placement} {name : String} {off : Nat}
    (h : lookup name bsslAeadText.symbols = some off) :
    bsslAeadLib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := by
  simp only [PlacedLib.fnAddr, lib_text, h, Option.getD_some]

end ChachaPolyFw
end

section
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyFw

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

theorem ex_ldp64_gpr (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5)
    (off : BitVec 64) (hr1 : m.canRead (r n + off) 8 = true)
    (hr2 : m.canRead (r n + off + 8#64) 8 = true) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.Offset (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a (m.read64 (r n + off))) b (m.read64 (r n + off + 8#64)))
        sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr1, hr2, ha, hb, hn,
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

theorem ex_cmp_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, hn]

theorem ex_movz32 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W32 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((imm.zeroExtend 64).truncate 32 |>.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, State.writeReg, hd]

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

theorem ex_str64_gpr (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr a) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (r n + off) (r a)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ha, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_str64_xzr (n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 8 = true) :
    execInstWithSvc svc (.str .X64 .xzr (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (r n + off) 0#64) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, hn,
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
theorem ne_cmp (x y : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = decide (x ≠ y) := by
  simp only [ConditionHolds, res_eq]; simp

theorem z12 (k : Nat) (hk : k < 2 ^ 12) :
    (BitVec.ofNat 12 k).zeroExtend 64 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem sat_false {m : Memory} {F : SepProp} (h : m ⊨ ⌜False⌝ ∗ F) : False :=
  (sat_pure_sep.mp h).1

theorem readGpr_unfold (s : State) (i : BitVec 5) :
    s.readReg64 (.gpr i) = if i = 31#5 then 0#64 else s.regs.regs i := by
  simp [State.readReg64, RegFile.read]

end ChachaPolyFw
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

namespace ChachaPolyFw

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

end ChachaPolyFw
end

section
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyFw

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

/-! ## Writing -/

end ChachaPolyFw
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

namespace ChachaPolyFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 VerifiedLibraries.Musl

theorem ex_blr (svc : State → State) (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64)
    (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (n : BitVec 5)
    (hn : n ≠ 31#5) :
    execInstWithSvc svc (.blr (.gpr n)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r n) (upd r 30#5 (pc + 4#64)) sp ps m v := by
  simp [execInstWithSvc, hn]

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

/-- `codeOk` (bytes below `2^48`) from runs reaching any allowed outcome; the run may use `HeapOk`
of the precondition and the lent data (`UserSpace.within`). -/
theorem codeOk_of' {α : Type} {entry : Placement → BitVec 64} {spec : V2.Cpu → LibEnv → Spec α}
    (h : ∀ (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State)) (x : α) (R : SepProp)
      (s0 : State), EntryOk cpu env ex (entry env.pl) (spec cpu env) x R s0 →
        (s0.mem ⊨ UserSpace.within ((spec cpu env).pre x s0 ∗ Lent env.pl) ∗ R) →
        Reach cpu (P env.pl ex) s0 (Outcome env.pl (spec cpu env) x R s0)) :
    codeOk entry spec := by
  intro cpu env ex hE x R s0 hpc hrun hpre hal hCL
  have hw : s0.mem ⊨ UserSpace.within ((spec cpu env).pre x s0 ∗ Lent env.pl) ∗ R := by
    simpa only [UserSpace.Spec.within, withData, Lent, sepConj_assoc] using hpre
  have h2 := sat_sep_mono hw (show UserSpace.within ((spec cpu env).pre x s0 ∗ Lent env.pl) ⊢
      ((spec cpu env).pre x s0 ∗ Lent env.pl) from SepProp.entails_iff.mpr fun _ hh => hh.1)
  obtain ⟨sf, hst, ho⟩ := h cpu env ex x R s0 ⟨hE, hpc, hrun,
    Satisfies.of_eq h2 (by simp only [sepConj_assoc]),
    by simpa [State.spAligned] using hal, hCL⟩ hw
  refine ⟨sf, hst, ?_⟩
  simpa only [Outcome, UserSpace.Spec.within, SubroutineOutcome] using ho

/-- The entry address of a symbol of the block. -/
theorem fnAddr_entry {name : String} {off : Nat} (hsym : lookup name bsslAeadText.symbols = some off) :
    (fun pl => bsslAeadLib.fnAddr pl name) = fun pl => pl.base + BitVec.ofNat 64 off := by
  funext pl; exact fnAddr_of hsym

theorem internalOk_of {α : Type} {name : String} {spec : V2.Cpu → LibEnv → Spec α} (off : Nat)
    (hsym : lookup name bsslAeadText.symbols = some off)
    (hmem : name ∈ bsslAeadText.symbols.map Prod.fst)
    (h : codeOk (fun pl => pl.base + BitVec.ofNat 64 off) spec) :
    internalOk name spec :=
  ⟨hmem, by rw [show (fun pl => lib.fnAddr pl name) = _ from fnAddr_entry hsym]; exact h⟩

theorem publicOk_of {α : Type} {name : String} {spec : V2.Cpu → LibEnv → Spec α} (off : Nat)
    (hexp : name ∈ bsslAeadLib.exports)
    (hsym : lookup name bsslAeadText.symbols = some off)
    (hmem : name ∈ bsslAeadText.symbols.map Prod.fst)
    (h : codeOk (fun pl => pl.base + BitVec.ofNat 64 off) spec) :
    publicOk name spec :=
  ⟨hexp, internalOk_of off hsym hmem h⟩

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

theorem memset_hook (h : HooksOk env ex) : HookSat ex "memset" cryptoMemsetSpec := h.1

end

theorem extern_memset : "memset" ∈ bsslAeadText.externs := by rw [text_externs]; decide

end ChachaPolyFw
end

section
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyFw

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

end ChachaPolyFw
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
open ChachaPolyFw (P)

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
open ChachaPolyFw (P lo hi pm revD trunc64_eq_lo ext8_eq)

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
  have _ := (@ChachaPolyFw.lo, @ChachaPolyFw.hi, @ChachaPolyFw.pm, @ChachaPolyFw.revD)
  have _ := @ChachaPolyFw.trunc64_eq_lo
  have _ := @ChachaPolyFw.ext8_eq
  have _ := @ChachaPolyFw.lo_append
  have _ := @ChachaPolyFw.hi_append
  have _ := @ChachaPolyFw.hi_lo_self
  ⟨()⟩

end ChachaPolyPort
end

section
/-! # Bytes of 128-bit values: memory loads, byte reversal, SP 800-38D block conversion -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPort

open Arm64 Arm64.Obj
open ChachaPolyFw (lo hi revD lo_append hi_append)

/-- Byte `j` (little-endian) of `v`. -/
abbrev byte {w : Nat} (v : BitVec w) (j : Nat) : BitVec 8 := v.extractLsb' (8 * j) 8

theorem eq_of_bytes {w : Nat} {v u : BitVec w} (h : ∀ j, 8 * j < w → byte v j = byte u j) : v = u := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) (h (i / 8) (by omega))
  simp only [byte, BitVec.getLsbD_extractLsb'] at this
  have e : 8 * (i / 8) + i % 8 = i := by omega
  simpa [show i % 8 < 8 by omega, e] using this

end ChachaPolyPort
end

section
/-! # The shared stepping library for Debian's AArch64 AES-GCM (everything)

Import this module, or the parts: `MkS` (abstract states), `Exec` (`Reach`, loop rules),
`Program` (environment, hooks, fetch through code slices), `Int` / `Vec` (instruction lemmas),
`Reloc` (relocated instructions), `Mem` (loads and stores in owned bytes), `Call` (judgments,
calls, hooks). Namespace `ChachaPolyFw` (heap and separation-logic lemmas are in `Arm64`). -/
end

section
set_option autoImplicit false
namespace ChachaPolyPubfam.Frozen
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

end ChachaPolyPubfam.Frozen
end

section
/-! # Rules shared by the error and allocation layer proofs: 32-bit memory, `ldst32` and
non-adjacent GOT relocations, a few instructions, and calls to functions that may end the process
for lack of memory. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPubfam

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl

variable {cpu : V2.Cpu}

theorem steps_cl {p : Program} {s sf : State} (h : V2.Steps V2.isa cpu p s sf)
    (hL : p.CodeLoaded s.mem) : p.CodeLoaded sf.mem := Frozen.steps_cl h p hL

/-! ## 32-bit points-to -/

def unpack32 (v : BitVec 32) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]

@[simp] theorem unpack32_length (v : BitVec 32) : (unpack32 v).length = 4 := rfl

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

end exec

/-! ## Calls to hooks that may end the process for lack of memory -/

end ChachaPolyPubfam
end

section
/-! # The bound `UserSpace.within` through separating conjunctions and the stack region

A callee's precondition is stated under `UserSpace.within`, which bounds the heap of the
precondition below `2^48`. A caller that owns the buffers inside its own `within` assertion keeps the
bound by splitting it with the conjunction (`within_split`, `within_merge`), and recovers it for a
region it has written to from the region's range (`memRegion_within`). -/

set_option autoImplicit false

namespace ChachaPolyPubfam.Arm

open Arm64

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

theorem within_mono {P Q : SepProp} (h : P ⊢ Q) : UserSpace.within P ⊢ UserSpace.within Q :=
  fun x hx => ⟨h x hx.1, hx.2⟩


theorem memRegion_range (a : BitVec 64) (n : Nat) :
    UserSpace.within (memRegion a n) ⊢ ⌜0 < n → UserSpace.Range a n⌝ ∗ memRegion a n := by
  intro h ⟨hh, hok⟩
  obtain ⟨m, hm⟩ := SepProp.holds_sepExists_iff.mp hh
  have hr : h = regionHeap a n m := hm
  refine SepProp.holds_sepConj_iff.mpr ⟨Heap.empty, h, Heap.disjoint_empty_left h,
    (Heap.union_empty_left h).symm, ⟨rfl, fun hn => ?_⟩, SepProp.holds_sepExists_iff.mpr ⟨m, hm⟩⟩
  refine UserSpace.range_of_owns hok hn fun i hi => ?_
  rw [hr]
  simp only [regionHeap]
  have : InRegion a n (a + BitVec.ofNat 64 i) := by
    unfold InRegion
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact lt_of_le_of_lt (Nat.mod_le _ _) hi
  simp [this]

theorem memRegion_within (a : BitVec 64) (n : Nat) :
    ⌜UserSpace.Range a n⌝ ∗ memRegion a n ⊢ UserSpace.within (memRegion a n) := by
  intro h hh
  obtain ⟨h₁, h₂, hd, rfl, ⟨he, hr⟩, hm⟩ := SepProp.holds_sepConj_iff.mp hh
  obtain ⟨m, hm⟩ := SepProp.holds_sepExists_iff.mp hm
  have e1 : h₁ = Heap.empty := he
  subst e1
  rw [Heap.union_empty_left]
  refine ⟨SepProp.holds_sepExists_iff.mpr ⟨m, hm⟩, ?_⟩
  have hr' : h₂ = regionHeap a n m := hm
  intro x hx
  rcases hx with hx | hx
  · rw [hr'] at hx
    simp only [regionHeap] at hx
    by_cases hin : InRegion a n x
    · unfold UserSpace.Addr
      unfold InRegion at hin
      unfold UserSpace.Range at hr
      have hxa : x = a + (x - a) := by bv_omega
      have := congrArg BitVec.toNat hxa
      rw [BitVec.toNat_add] at this
      have hlt := (x - a).isLt
      have ha := a.isLt
      omega
    · simp [hin] at hx
  · rw [hr'] at hx; simp [regionHeap] at hx

end ChachaPolyPubfam.Arm


/-! # Bounded assertions: the `UserSpace.within` side of a call

A callee's precondition is stated under `UserSpace.within`. `Bnd P` says every heap satisfying `P` has
all its bytes below `2^48`; it is closed under `∗` and holds for owned bytes in a `UserSpace.Range`.
`within_pre` turns `P ∗ F` and `Bnd P` into `within P ∗ F`. At a function entry, `Rng_of_within`
recovers the `Range` of an owned block from `within`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPubfam.B

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw

open ChachaPolyPubfam.Arm in
/-- Every heap satisfying `P` is below `2^48`. -/
def Bnd (P : SepProp) : Prop := ∀ h : Heap, P.holds h → UserSpace.HeapOk h

theorem Bnd_sep {P Q : SepProp} (hp : Bnd P) (hq : Bnd Q) : Bnd (P ∗ Q) := by
  intro h hh
  obtain ⟨h₁, h₂, hd, rfl, hp', hq'⟩ := SepProp.holds_sepConj_iff.mp hh
  exact ChachaPolyPubfam.Arm.heapOk_union.mpr ⟨hp _ hp', hq _ hq'⟩

theorem Bnd_emp : Bnd emp := by
  intro h hh
  rw [hh]; exact ChachaPolyPubfam.Arm.heapOk_empty

theorem Range_add_ofNat {a : BitVec 64} {n o k : Nat} (h : UserSpace.Range a n) (hk : o + k ≤ n) :
    UserSpace.Range (a + BitVec.ofNat 64 o) k := by
  unfold UserSpace.Range at *
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 := a.isLt
  have : o % 2 ^ 64 = o := Nat.mod_eq_of_lt (by omega)
  rw [this, Nat.mod_eq_of_lt (by omega)]
  omega

theorem Range_mono {a : BitVec 64} {n k : Nat} (h : UserSpace.Range a n) (hk : k ≤ n) :
    UserSpace.Range a k := by
  unfold UserSpace.Range at *; omega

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

theorem heapOk_singletonRO (a : BitVec 64) (b : BitVec 8) (h : UserSpace.Addr a) :
    UserSpace.HeapOk (Heap.singletonRO a b) := by
  intro x hx
  simp only [Heap.singletonRO] at hx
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

theorem Bnd_bytesRO : ∀ (bs : List (BitVec 8)) (a : BitVec 64), UserSpace.Range a bs.length →
    Bnd (a ↦ᵣ bs)
  | [], a, _ => by
    unfold pointsToBytesRO; exact Bnd_emp
  | b :: bs, a, h => by
    unfold pointsToBytesRO
    refine Bnd_sep ?_ (Bnd_bytesRO bs (a + 1#64) ?_)
    · intro x hx
      have : x = Heap.singletonRO a b := hx
      rw [this]
      exact heapOk_singletonRO _ _ (Addr_of_range h (by simp))
    · have := Range_add_ofNat h (o := 1) (k := bs.length) (by simp only [List.length_cons]; omega)
      simpa using this

theorem Bnd_memRegion (a : BitVec 64) (n : Nat) (h : UserSpace.Range a n) : Bnd (memRegion a n) := by
  intro x hx
  have := ChachaPolyPubfam.Arm.memRegion_within a n x
    (SepProp.holds_sepConj_iff.mpr ⟨Heap.empty, x, Heap.disjoint_empty_left x,
      (Heap.union_empty_left x).symm, ⟨rfl, h⟩, hx⟩)
  exact this.2


theorem within_pre {P F : SepProp} {m : Memory} (hb : Bnd P) (h : m ⊨ P ∗ F) :
    m ⊨ UserSpace.within P ∗ F := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, hp, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  exact ⟨_, SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, ⟨hp, hb _ hp⟩, hf⟩, hm⟩

theorem unwithin {X R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within X ∗ R) : m ⊨ X ∗ R :=
  sat_sep_mono h (ChachaPolyPubfam.Arm.within_elim X)

theorem within_split' {P Q R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within (P ∗ Q) ∗ R) :
    m ⊨ UserSpace.within P ∗ UserSpace.within Q ∗ R := by
  have := sat_sep_mono h (ChachaPolyPubfam.Arm.within_split P Q)
  exact Satisfies.of_eq this (by ac_rfl)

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

theorem bytesRO_phys : ∀ (bs : List (BitVec 8)) (a : BitVec 64) (h : Heap), (a ↦ᵣ bs).holds h →
    ∀ i < bs.length, (h.phys (a + BitVec.ofNat 64 i)).isSome = true
  | [], a, h, _, i, hi => by simp at hi
  | b :: bs, a, h, hh, i, hi => by
    unfold pointsToBytesRO at hh
    obtain ⟨h₁, h₂, hd, rfl, hp, hq⟩ := SepProp.holds_sepConj_iff.mp hh
    have e1 : h₁ = Heap.singletonRO a b := hp
    rcases i with _ | i
    · simp [Heap.union, e1, Heap.singletonRO]
    · have := bytesRO_phys bs (a + 1#64) h₂ hq i (by simp at hi; omega)
      have e : a + BitVec.ofNat 64 (i + 1) = a + 1#64 + BitVec.ofNat 64 i := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      rw [e]
      simp only [Heap.union]
      rcases hs : h₁.phys (a + 1#64 + BitVec.ofNat 64 i) with _ | c
      · simpa using this
      · simp

/-- The `Range` of an owned block, from `within`. -/
theorem rng_bytes {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (a ↦ₛ bs) ∗ F) (hn : 0 < bs.length) :
    UserSpace.Range a bs.length := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, ⟨hp, hok⟩, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  exact UserSpace.range_of_owns hok hn (bytes_phys bs a h₁ hp)

theorem rng_bytesIn {ro : Bool} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (bytesIn ro a bs) ∗ F) (hn : 0 < bs.length) :
    UserSpace.Range a bs.length := by
  unfold bytesIn at h
  cases ro
  · exact rng_bytes h hn
  · obtain ⟨h0, hh, hm⟩ := h
    obtain ⟨h₁, h₂, hd, rfl, ⟨hp, hok⟩, hf⟩ := SepProp.holds_sepConj_iff.mp hh
    exact UserSpace.range_of_owns hok hn (bytesRO_phys bs a h₁ hp)

theorem rng_memRegion {a : BitVec 64} {n : Nat} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (memRegion a n) ∗ F) (hn : 0 < n) : UserSpace.Range a n := by
  have := sat_sep_mono h (ChachaPolyPubfam.Arm.memRegion_range a n)
  rw [sepConj_assoc, sat_pure_sep] at this
  exact this.1 hn

theorem rng_stack {s : State} {n : Nat} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (stackFrame s n) ∗ F) (hn : 0 < n) :
    UserSpace.Range (s.sp - BitVec.ofNat 64 n) n := rng_memRegion h hn

theorem within_pure {p : Prop} {R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within ⌜p⌝ ∗ R) :
    p ∧ m ⊨ R := by
  have := unwithin h
  rw [sat_pure_sep] at this
  exact this


theorem sepAll_cons (p : SepProp) (ps : List SepProp) : sepAll (p :: ps) = p ∗ sepAll ps := by
  cases ps with
  | nil => simp only [sepAll]; rw [sepConj_emp]
  | cons q qs => rfl

theorem Bnd_sepAll_map {β : Type} (l : List β) (g : β → BitVec 64) (f : β → List (BitVec 8))
    (h : ∀ d ∈ l, 0 < (f d).length → UserSpace.Range (g d) (f d).length) :
    Bnd (sepAll (l.map fun d => g d ↦ᵣ f d)) := by
  induction l with
  | nil => simp only [List.map_nil, sepAll]; exact Bnd_emp
  | cons d l ih =>
    simp only [List.map_cons, sepAll_cons]
    refine Bnd_sep ?_ (ih fun e he => h e (List.mem_cons_of_mem _ he))
    cases hf : f d with
    | nil => simp only [pointsToBytesRO]; exact Bnd_emp
    | cons b bs =>
      refine Bnd_bytesRO _ _ ?_
      have := h d (List.mem_cons_self) (by rw [hf]; simp)
      rwa [hf] at this

theorem rng_bytesRO {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (a ↦ᵣ bs) ∗ F) (hn : 0 < bs.length) :
    UserSpace.Range a bs.length := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, ⟨hp, hok⟩, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  exact UserSpace.range_of_owns hok hn (bytesRO_phys bs a h₁ hp)

theorem rng_sepAll_map {β : Type} (l : List β) (g : β → BitVec 64) (f : β → List (BitVec 8))
    {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (sepAll (l.map fun d => g d ↦ᵣ f d)) ∗ F) :
    ∀ d ∈ l, 0 < (f d).length → UserSpace.Range (g d) (f d).length := by
  induction l generalizing F with
  | nil => intro d hd; simp at hd
  | cons d l ih =>
    simp only [List.map_cons, sepAll_cons] at h
    have h2 := within_split' h
    intro e he hl
    rcases List.mem_cons.mp he with rfl | he
    · exact rng_bytesRO (Satisfies.of_eq h2 rfl) hl
    · exact ih (F := (UserSpace.within (g d ↦ᵣ f d)) ∗ F)
        (Satisfies.of_eq h2 (by ac_rfl)) e he hl

end ChachaPolyPubfam.B
end



section
/-! # The `internalOk` forms of the two `_readRun` glue contracts

The published statements are `internalOkAll` with `UserSpace.within` on everything but the library
state and with the library's read-only data and weak GOT slots below `2^48` as hypotheses; these are
the weaker `internalOk` forms (the whole precondition, the lent data included, below `2^48`), which
the Part E proof uses. -/

set_option autoImplicit false
set_option maxRecDepth 100000

open ChachaPolyBoringssl ChachaPolyBoringsslV2 Arm64 Arm64.Obj

namespace ChachaPolyPubfam.RxB

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyPubfam.Arm

/-- `subroutine_ok` for a stronger precondition (in every memory), the outcomes unchanged. -/
theorem sub_pre_mono' {α : Type} {E : V2.Ext} {cpu : V2.Cpu} {prog : Program} {pc : BitVec 64}
    {S1 S2 : Spec α} (h : V2.subroutine_ok E cpu prog pc S1)
    (hpre : ∀ x s0 R (m : Memory), (m ⊨ S2.pre x s0 ∗ R) → m ⊨ S1.pre x s0 ∗ R) (hpo : S1.post = S2.post)
    (hpa : S1.onPanic = S2.onPanic) (hex : S1.onExit = S2.onExit) (hoo : S1.onOom = S2.onOom) :
    V2.subroutine_ok E cpu prog pc S2 := by
  obtain ⟨p1, q1, a1, b1, c1⟩ := S1
  obtain ⟨p2, q2, a2, b2, c2⟩ := S2
  simp only at hpo hpa hex hoo
  subst hpo hpa hex hoo
  intro x R s0 hpc hrun hp hal
  exact h x R s0 hpc hrun (hpre _ _ _ _ hp) hal

/-- The lent read-only data and weak GOT slots lie below `2^48`. -/
theorem lent_rng {pl : Placement} {X R : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (X ∗ roData pl ∗ weakGot pl) ∗ R) :
    (∀ d ∈ lib.data, d.readOnly = true → 0 < (lib.patchedData pl d).length →
      UserSpace.Range (pl.ρ d.sym) (lib.patchedData pl d).length) ∧
    UserSpace.Range (pl.ρ "OPENSSL_memory_alloc") 8 ∧ UserSpace.Range (pl.ρ "OPENSSL_memory_free") 8 := by
  have h1 := B.within_split' h
  have h2 : m ⊨ UserSpace.within (roData pl ∗ weakGot pl) ∗ (UserSpace.within X ∗ R) :=
    Satisfies.of_eq h1 (by ac_rfl)
  have h3 := B.within_split' h2
  refine ⟨?_, ?_, ?_⟩
  · intro d hd hro hl
    unfold roData at h3
    exact B.rng_sepAll_map _ _ _ h3 d (List.mem_filter.mpr ⟨hd, hro⟩) hl
  · have h4 : m ⊨ UserSpace.within (weakGot pl) ∗ (UserSpace.within (roData pl) ∗ UserSpace.within X ∗ R) :=
      Satisfies.of_eq h3 (by ac_rfl)
    unfold weakGot at h4
    exact B.rng_bytesRO (B.within_split' h4) (by decide)
  · have h4 : m ⊨ UserSpace.within (weakGot pl) ∗ (UserSpace.within (roData pl) ∗ UserSpace.within X ∗ R) :=
      Satisfies.of_eq h3 (by ac_rfl)
    unfold weakGot at h4
    have h5 := B.within_split' h4
    exact B.rng_bytesRO (Satisfies.of_eq h5 (by ac_rfl) :
      m ⊨ UserSpace.within (pl.ρ "OPENSSL_memory_free" ↦ᵣ zeros 8) ∗
        (UserSpace.within (pl.ρ "OPENSSL_memory_alloc" ↦ᵣ zeros 8) ∗
          (UserSpace.within (roData pl) ∗ UserSpace.within X ∗ R))) (by decide)

/-- The rearrangement: `within` of everything gives `within` of everything but the library state,
with the bounds of the lent data added to the pure part. -/
theorem rearr' {p q : Prop} {pl : Placement} {k ar io aad arg t ex L fr R : SepProp} {m : Memory}
    (hpq : p → (∀ d ∈ lib.data, d.readOnly = true → 0 < (lib.patchedData pl d).length →
      UserSpace.Range (pl.ρ d.sym) (lib.patchedData pl d).length) →
      UserSpace.Range (pl.ρ "OPENSSL_memory_alloc") 8 → UserSpace.Range (pl.ρ "OPENSSL_memory_free") 8 → q)
    (h : m ⊨ UserSpace.within ((⌜p⌝ ∗ k ∗ ar ∗ io ∗ aad ∗ arg ∗ t ∗ ex ∗ L ∗ fr) ∗ roData pl ∗ weakGot pl) ∗ R) :
    m ⊨ ((UserSpace.within (⌜q⌝ ∗ k ∗ ar ∗ io ∗ aad ∗ arg ∗ t ∗ ex ∗ fr) ∗ L) ∗ roData pl ∗ weakGot pl) ∗ R := by
  obtain ⟨hd, ha, hf⟩ := lent_rng h
  have e : ∀ P : SepProp, (⌜p⌝ ∗ P) ⊢ (⌜q⌝ ∗ P) := fun P =>
    sepConj_mono (fun x hx => ⟨hx.1, hpq hx.2 hd ha hf⟩) (Entails.refl _)
  refine sat_sep_mono h ?_
  refine Entails.trans (within_mono (Entails.trans (sepConj_mono (e _) (Entails.refl _)) (Entails.of_eq (Q :=
    ((⌜q⌝ ∗ k ∗ ar ∗ io ∗ aad ∗ arg ∗ t ∗ ex ∗ fr) ∗ L) ∗ roData pl ∗ weakGot pl) (by ac_rfl)))) ?_
  refine Entails.trans (within_split _ _) (sepConj_mono ?_ (within_elim _))
  exact Entails.trans (within_split _ _) (sepConj_mono (Entails.refl _) (within_elim _))

end ChachaPolyPubfam.RxB
/-- Bridge (internalOkAll with partial `within` ⇒ internalOk). -/
theorem ChachaPolyPubfam.rx_chacha20_poly1305 :
    internalOk glueOpenvSym (fun (_cpu : V2.Cpu) (env : LibEnv) =>
      Spec.allowOomWhen
      { pre := fun (((key, roK, tl, g), (tb, eb)) :
            (List (BitVec 8) × Bool × Nat × VecG) × Bool × List (BitVec 8)) s0 =>
          let t := if tb then g.tagBuf.length else 0
          let rs := match g.vs with
            | [v] => [(v.out, v.o.length + t + eb.length)]
            | _ => outRegions g.vs
          let ea := match g.vs with
            | [v] => v.out + BitVec.ofNat 64 (v.o.length + t)
            | _ => 0#64
          ⌜key.length = 32 ∧ 1 ≤ tl ∧ tl ≤ 16 ∧ (∀ v ∈ g.vs, v.NoAlias) ∧ g.InsideShape ∧ g.Sized ∧
            (s0.readReg64 .x2).toNat = g.vs.length ∧ (s0.readReg64 .x4).toNat = g.nonce.length ∧
            (s0.readReg64 .x6).toNat = g.tagBuf.length ∧
            (tb = true → g.roT = false ∧
              ∃ v, g.vs = [v] ∧ s0.readReg64 .x5 = v.out + BitVec.ofNat 64 v.o.length)⌝ ∗
          bytesIn roK (s0.readReg64 .x0) key ∗
          (∃∗ av : BitVec 64, wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 tl] ∗
            arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
          iovecsPre g.vs ∗ aadPre s0 rs g.as ∗ argPre g.nonceAt s0 rs (s0.readReg64 .x3) g.nonce ∗
          bytesIn g.roT (s0.readReg64 .x5) g.tagBuf ∗ (ea ↦ₛ eb) ∗
          libState repC env g.q ∗ frame s0 (fr "chacha20_poly1305_openv_detached")
        post := fun ((key, roK, tl, g), (tb, eb)) s0 sf =>
          let t := if tb then g.tagBuf.length else 0
          let ea := match g.vs with
            | [v] => v.out + BitVec.ofNat 64 (v.o.length + t)
            | _ => 0#64
          let ct := inputs g.vs
          let pt := chacha20Encrypt key 1#32 g.nonce ct
          let tag := aeadTag key g.nonce (aadOf g.as) ct
          bytesIn roK (s0.readReg64 .x0) key ∗
          (let av := s0.mem.read64 s0.sp; wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 tl] ∗
            arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
          aadPost g.as ∗ argPost g.nonceAt (s0.readReg64 .x3) g.nonce ∗
          bytesIn g.roT (s0.readReg64 .x5) g.tagBuf ∗ (ea ↦ₛ eb) ∗
          frame s0 (fr "chacha20_poly1305_openv_detached") ∗
          match openErrChacha tl g.nonce.length g.tagBuf.length ct.length with
          | some c =>
            ⌜sf.readReg32 .x0 = 0#32⌝ ∗ iovecsPost g.vs (g.vs.map (·.o)) ∗ libPushed repC env g.q c
          | none =>
            iovecsPost g.vs (cutLike g.vs pt) ∗
              if tag.take tl = g.tagBuf then ⌜sf.readReg32 .x0 = 1#32⌝ ∗ libState repC env g.q
              else ⌜sf.readReg32 .x0 = 0#32⌝ ∗ libPushed repC env g.q eBadDecrypt }
      (fun ((key, _, tl, g), _) _ _ => g.q = none ∧ gOpenvFails key tl g)) := by
  refine ⟨internalOkAll_chacha20_poly1305_openv_detached_readRun_v2.1, ?_⟩
  intro cpu env exts hE
  refine ChachaPolyPubfam.RxB.sub_pre_mono'
    (internalOkAll_chacha20_poly1305_openv_detached_readRun_v2.2 cpu env exts hE) ?_ rfl rfl rfl rfl
  intro x s0 R m h
  exact ChachaPolyPubfam.RxB.rearr' (fun ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ hd ha hf => ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, hd, ha, hf⟩) h

/-- Bridge (internalOkAll with partial `within` ⇒ internalOk). -/
theorem ChachaPolyPubfam.rx_aead_xchacha20_poly1305 :
    internalOk xOpenvSym (fun (_cpu : V2.Cpu) (env : LibEnv) =>
      Spec.allowOomWhen
      { pre := fun (((c, key, tl, roC, g), (tb, eb)) :
            (List (BitVec 8) × List (BitVec 8) × Nat × Bool × VecG) × Bool × List (BitVec 8)) s0 =>
          let t := if tb then g.tagBuf.length else 0
          let rs := match g.vs with
            | [v] => [(v.out, v.o.length + t + eb.length)]
            | _ => outRegions g.vs
          let ea := match g.vs with
            | [v] => v.out + BitVec.ofNat 64 (v.o.length + t)
            | _ => 0#64
          ⌜CtxOk env.pl .xchacha key tl c ∧ (∀ v ∈ g.vs, v.NoAlias) ∧ g.InsideShape ∧ g.Sized ∧
            (s0.readReg64 .x2).toNat = g.vs.length ∧ (s0.readReg64 .x4).toNat = g.nonce.length ∧
            (s0.readReg64 .x6).toNat = g.tagBuf.length ∧
            (tb = true → g.roT = false ∧
              ∃ v, g.vs = [v] ∧ s0.readReg64 .x5 = v.out + BitVec.ofNat 64 v.o.length)⌝ ∗
          bytesIn roC (s0.readReg64 .x0) c ∗
          (∃∗ av : BitVec 64, wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
            arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
          iovecsPre g.vs ∗ aadPre s0 rs g.as ∗ argPre g.nonceAt s0 rs (s0.readReg64 .x3) g.nonce ∗
          bytesIn g.roT (s0.readReg64 .x5) g.tagBuf ∗ (ea ↦ₛ eb) ∗
          libState repC env g.q ∗ frame s0 (fr "aead_xchacha20_poly1305_openv_detached")
        post := fun ((c, key, tl, roC, g), (tb, eb)) s0 sf =>
          let t := if tb then g.tagBuf.length else 0
          let ea := match g.vs with
            | [v] => v.out + BitVec.ofNat 64 (v.o.length + t)
            | _ => 0#64
          let ct := inputs g.vs
          let pt := Kind.stream .xchacha key g.nonce ct
          let tag := Kind.tag .xchacha key g.nonce (aadOf g.as) ct
          bytesIn roC (s0.readReg64 .x0) c ∗
          (let av := s0.mem.read64 s0.sp; wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
            arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
          aadPost g.as ∗ argPost g.nonceAt (s0.readReg64 .x3) g.nonce ∗
          bytesIn g.roT (s0.readReg64 .x5) g.tagBuf ∗ (ea ↦ₛ eb) ∗
          frame s0 (fr "aead_xchacha20_poly1305_openv_detached") ∗
          match openErr .xchacha tl g.nonce.length g.tagBuf.length ct.length with
          | some e =>
            ⌜sf.readReg32 .x0 = 0#32⌝ ∗ iovecsPost g.vs (g.vs.map (·.o)) ∗ libPushed repC env g.q e
          | none =>
            iovecsPost g.vs (cutLike g.vs pt) ∗
              if tag.take tl = g.tagBuf then ⌜sf.readReg32 .x0 = 1#32⌝ ∗ libState repC env g.q
              else ⌜sf.readReg32 .x0 = 0#32⌝ ∗ libPushed repC env g.q eBadDecrypt }
      (fun ((_, key, tl, _, g), _) _ _ => g.q = none ∧ xOpenvFails key tl g)) := by
  refine ⟨internalOkAll_aead_xchacha20_poly1305_openv_detached_readRun_v2.1, ?_⟩
  intro cpu env exts hE
  refine ChachaPolyPubfam.RxB.sub_pre_mono'
    (internalOkAll_aead_xchacha20_poly1305_openv_detached_readRun_v2.2 cpu env exts hE) ?_ rfl rfl rfl rfl
  intro x s0 R m h
  exact ChachaPolyPubfam.RxB.rearr' (fun ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ hd ha hf => ⟨a0, a1, a2, a3, a4, a5, a6, a7, hd, ha, hf⟩) h

end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
/-! # Blueprint: the open family of the public `EVP_AEAD` API

`EVP_AEAD_CTX_open` and `EVP_AEAD_CTX_open_gather` call `EVP_AEAD_CTX_openv_detached` (text offset
`0x1e60`) with one iovec and one AAD chunk built on their own stacks; `EVP_AEAD_CTX_openv` copies the
iovec array (`MaybeInplaceArray::CopyFrom`, on the heap beyond 16 iovecs), takes the tag off the end
of the inputs (`GetAndRemoveSuffix`) and calls the method's `openv_detached` itself. Two internal
contracts of `EVP_AEAD_CTX_openv_detached`, proved once:

* `openvDetCoreSpec k`: the public contract `ctxOpenvDetachedSpec` generalised the way the glue
  contracts `..._readRun` are: with one iovec, the nonce and an AAD chunk may lie inside one run of
  caller-owned memory starting at the iovec's output: the output, then the tag when it is owned and
  adjacent, then extra bytes the caller owns and gets back unchanged (`EVP_AEAD_CTX_open`: an AD inside
  its output region, beyond the `in_len - tl` bytes the iovec covers).
* `openvDetOverlapSpec`: one iovec whose input and output overlap inside an owned buffer (`_open`,
  `_open_gather` with overlapping buffers). `EVP_AEAD_CTX_openv_detached` fails before reading the
  context, nonce, tag or AAD: `CIPHER_R_UNSUPPORTED_TAG_SIZE` beyond 320 tag bytes, else
  `CIPHER_R_OUTPUT_ALIASES_INPUT`, and zeroes the output.

Stubs: `openvDetCore_ok`, `openvDetOverlap_ok` (Part E); `openvDet_pub`, `open_pub`, `gather_pub`
(Part F); `openv_pub` (Part G). -/
/-- The ghost of the run after a single iovec's output, as in the `_readRun` contracts: whether the
tag follows the output, and the extra bytes after that, owned and passed through unchanged. -/
abbrev Extra : Type := Bool × List (BitVec 8)

/-- The tag's share of the run. -/
def Extra.tlen (g : VecG) (ex : Extra) : Nat := if ex.1 then g.tagBuf.length else 0

/-- The address of the extra bytes. -/
def Extra.at (g : VecG) (ex : Extra) : BitVec 64 :=
  match g.vs with
  | [v] => v.out + BitVec.ofNat 64 (v.o.length + Extra.tlen g ex)
  | _ => 0#64

/-- The extra bytes as owned memory. -/
def Extra.own (g : VecG) (ex : Extra) : SepProp := Extra.at g ex ↦ₛ ex.2

/-- The regions the nonce and the AAD may lie inside: the run, with one iovec; else the outputs. -/
def Extra.regions (g : VecG) (ex : Extra) : List (BitVec 64 × Nat) :=
  match g.vs with
  | [v] => [(v.out, v.o.length + Extra.tlen g ex + ex.2.length)]
  | _ => outRegions g.vs

/-- The tag is in the run only when it is owned and follows the output of a single iovec. -/
def Extra.Ok (g : VecG) (tag : BitVec 64) (ex : Extra) : Prop :=
  ex.1 = true → g.roT = false ∧ ∃ v, g.vs = [v] ∧ tag = v.out + BitVec.ofNat 64 v.o.length

/-- The general internal contract of `EVP_AEAD_CTX_openv_detached` (see the module docstring).
Registers as in `ctxOpenvDetachedSpec`: `x0` ctx, `x1`/`x2` iovecs, `x3`/`x4` nonce, `x5`/`x6` tag,
`x7` the AAD array, its length on the stack. -/
def openvDetCoreSpec (k : Kind) (_cpu : V2.Cpu) (env : LibEnv) : Spec ((CtxG × VecG) × Extra) :=
  Spec.allowOomWhen
  { pre := fun ((x, g), ex) s0 =>
      let rs := Extra.regions g ex
      ⌜CtxOk env.pl k x.key x.tl x.c ∧ (s0.readReg64 .x2).toNat = g.vs.length ∧
        (s0.readReg64 .x4).toNat = g.nonce.length ∧ (s0.readReg64 .x6).toNat = g.tagBuf.length ∧
        g.InsideShape ∧ Extra.Ok g (s0.readReg64 .x5) ex⌝ ∗
      bytesIn x.ro (s0.readReg64 .x0) x.c ∗
      wordsAt s0.sp [BitVec.ofNat 64 g.as.length] ∗
      arraysPre g.roI g.roA (s0.readReg64 .x1) (s0.readReg64 .x7) g.vs g.as ∗
      iovecsPre g.vs ∗ aadPre s0 rs g.as ∗ argPre g.nonceAt s0 rs (s0.readReg64 .x3) g.nonce ∗
      bytesIn g.roT (s0.readReg64 .x5) g.tagBuf ∗ Extra.own g ex ∗ libState repC env g.q ∗
      frame s0 (fr "EVP_AEAD_CTX_openv_detached")
    post := fun ((x, g), ex) s0 sf =>
      bytesIn x.ro (s0.readReg64 .x0) x.c ∗ wordsAt s0.sp [BitVec.ofNat 64 g.as.length] ∗
      arraysPre g.roI g.roA (s0.readReg64 .x1) (s0.readReg64 .x7) g.vs g.as ∗
      aadPost g.as ∗ argPost g.nonceAt (s0.readReg64 .x3) g.nonce ∗ bytesIn g.roT (s0.readReg64 .x5) g.tagBuf ∗
      Extra.own g ex ∗ frame s0 (fr "EVP_AEAD_CTX_openv_detached") ∗
      match ctxOpenvDetErr k x g with
      | some e =>
        ⌜sf.readReg32 .x0 = 0#32⌝ ∗ iovecsPost g.vs (zerosLike g.vs) ∗ libPushed repC env g.q e
      | none =>
        ⌜sf.readReg32 .x0 = 1#32⌝ ∗ iovecsPost g.vs (cutLike g.vs (k.stream x.key g.nonce (inputs g.vs))) ∗
          libState repC env g.q }
  (fun ((x, g), _) _ _ => g.q = none ∧ (ctxOpenvDetErr k x g).isSome)

/-- Ghost of `openvDetOverlapSpec`: the arrays' read-only flags, the input and output pointers, the
owned buffer `buf` at `base` holding both, the iovec length `n`, the AAD chunk's address and length,
the error state. -/
structure OvO where
  roI : Bool
  roA : Bool
  inp : BitVec 64
  out : BitVec 64
  base : BitVec 64
  buf : List (BitVec 8)
  n : Nat
  adAddr : BitVec 64
  adLen : Nat
  q : ErrQ

/-- The 24 bytes of the single iovec `{out, in, n}`. -/
def OvO.iovec (g : OvO) : List (BitVec 8) := leN 8 g.out.toNat ++ leN 8 g.inp.toNat ++ leN 8 g.n

/-- The 16 bytes of the single AAD chunk. -/
def OvO.ivec (g : OvO) : List (BitVec 8) := leN 8 g.adAddr.toNat ++ leN 8 g.adLen

/-- `buf` with the `n` bytes at `out` zero. -/
def OvO.zeroed (g : OvO) : List (BitVec 8) :=
  let j := (g.out - g.base).toNat
  g.buf.take j ++ zeros g.n ++ g.buf.drop (j + g.n)

/-- The error of the overlapping call: the tag length first. -/
def OvO.err (s0 : State) : BitVec 32 :=
  if 320 < (s0.readReg64 .x6).toNat then eUnsupportedTagSize else eOutputAliasesInput

/-- The contract of `EVP_AEAD_CTX_openv_detached` for one iovec `{out, in, n}` whose input and output
overlap inside the owned buffer `buf` at `base`, and one AAD chunk: it returns 0 with
`CIPHER_R_UNSUPPORTED_TAG_SIZE` (more than 320 tag bytes) or `CIPHER_R_OUTPUT_ALIASES_INPUT` pushed and
the `n` bytes at `out` zero; or, when the thread has no error state yet, the process ends for lack
of memory. -/
def openvDetOverlapSpec (_cpu : V2.Cpu) (env : LibEnv) : Spec OvO :=
  Spec.allowOomWhen
  { pre := fun g s0 =>
      ⌜(s0.readReg64 .x2).toNat = 1 ∧ g.inp ≠ g.out ∧ RangesMeet g.inp g.out g.n ∧
        g.base.toNat ≤ g.inp.toNat ∧ g.base.toNat ≤ g.out.toNat ∧
        g.inp.toNat + g.n ≤ g.base.toNat + g.buf.length ∧
        g.out.toNat + g.n ≤ g.base.toNat + g.buf.length⌝ ∗
      wordsAt s0.sp [1#64] ∗ bytesIn g.roI (s0.readReg64 .x1) g.iovec ∗
      bytesIn g.roA (s0.readReg64 .x7) g.ivec ∗
      (g.base ↦ₛ g.buf) ∗ libState repC env g.q ∗ frame s0 (fr "EVP_AEAD_CTX_openv_detached")
    post := fun g s0 sf =>
      ⌜sf.readReg32 .x0 = 0#32⌝ ∗
      wordsAt s0.sp [1#64] ∗ bytesIn g.roI (s0.readReg64 .x1) g.iovec ∗
      bytesIn g.roA (s0.readReg64 .x7) g.ivec ∗
      (g.base ↦ₛ g.zeroed) ∗ libPushed repC env g.q (OvO.err s0) ∗
      frame s0 (fr "EVP_AEAD_CTX_openv_detached") }
  (fun g _ _ => g.q = none)

end ChachaPolyPubfam.Open
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartE
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
/-! # Part E: the code of `EVP_AEAD_CTX_openv_detached` and of the ChaCha20-Poly1305 method wrapper

Code slices (text offsets `0x1e60`, 106 words, and `0xb8`, 12 words), stepping helpers (copied from
Part A, after the ccp-api group's `ChachaPolyApi/Common.lean`), and instruction lemmas the framework
lacks. -/
/-! ## Words -/
def wO : List (BitVec 32) :=
  [0xd10103ff#32, 0x8b020448#32, 0xf90013f5#32, 0xa9034ff4#32, 0xaa0203f3#32, 0xaa0103f4#32, 
   0xd37df115#32, 0xa9017bfd#32, 0x910043fd#32, 0xb4000122#32, 0x91004288#32, 0x92800009#32, 
   0xaa1503ea#32, 0xf841850b#32, 0xeb0b0129#32, 0x540002c3#32, 0xf100614a#32, 0x54ffff81#32, 
   0xf9401ba8#32, 0xb4000128#32, 0xd37ced09#32, 0x910020ea#32, 0x9280000b#32, 0xf841054c#32, 
   0xeb0c016b#32, 0x54000183#32, 0xf1004129#32, 0x54ffff81#32, 0xf10504df#32, 0x54000423#32, 
   0x90000003#32, 0x91000063#32, 0x528003c0#32, 0x2a1f03e1#32, 0x52800f42#32, 0x52804544#32, 
   0x14000007#32, 0x90000003#32, 0x91000063#32, 0x528003c0#32, 0x2a1f03e1#32, 0x52800ea2#32, 
   0x528044c4#32, 0x94000000#32, 0xb4000193#32, 0x91004293#32, 0x14000004#32, 0xf10062b5#32, 
   0x91006273#32, 0x540000e0#32, 0xf9400262#32, 0xb4ffff82#32, 0xf85f0260#32, 0x2a1f03e1#32, 
   0x94000000#32, 0x17fffff8#32, 0x2a1f03e0#32, 0xa9434ff4#32, 0xf94013f5#32, 0xa9417bfd#32, 
   0x910103ff#32, 0xd65f03c0#32, 0xb4000313#32, 0x91004289#32, 0xaa1303ea#32, 0x14000004#32, 
   0xf100054a#32, 0x91006129#32, 0x54000240#32, 0xa97f2d2c#32, 0xeb0c017f#32, 0x54ffff60#32, 
   0xf940012d#32, 0x8b0b01ae#32, 0xeb0c01df#32, 0x54fffee9#32, 0x8b0c01ac#32, 0xeb0b019f#32, 
   0x54fffe89#32, 0x90000003#32, 0x91000063#32, 0x528003c0#32, 0x2a1f03e1#32, 0x52800e62#32, 
   0x52804664#32, 0x17ffffd6#32, 0xf9400009#32, 0xf9401929#32, 0xb4000169#32, 0xaa1403e1#32, 
   0xaa1303e2#32, 0xa90023e7#32, 0xd63f0120#32, 0x7100001f#32, 0x2a0003e8#32, 0x1a9f07e0#32, 
   0x35fffb28#32, 0xb5fff993#32, 0x17ffffd7#32, 0x90000003#32, 0x91000063#32, 0x528003c0#32, 
   0x2a1f03e1#32, 0x52800d02#32, 0x528047a4#32, 0x17ffffc2#32]

theorem sl_O : Slice 0x1e60 wO := by unfold Slice wO; decide +kernel

def wW : List (BitVec 32) :=
  [0xd100c3ff#32, 0xa9027bfd#32, 0x910083fd#32, 0x3948e00a#32, 0xa94127a8#32, 0x91002000#32, 
   0xa900abe9#32, 0xf90003e8#32, 0x94000000#32, 0xa9427bfd#32, 0x9100c3ff#32, 0xd65f03c0#32]

theorem sl_W : Slice 0xb8 wW := by unfold Slice wW; decide +kernel

/-! ## Addresses and states -/
/-- The address of block offset `off`. -/
def A (pl : Placement) (off : Nat) : BitVec 64 := pl.base + BitVec.ofNat 64 off

theorem A4 (pl : Placement) (off : Nat) : A pl off + 4#64 = A pl (off + 4) := by
  unfold A; exact pc4 _ _

theorem Abr (pl : Placement) (off off' : Nat) (d : BitVec 64)
    (h : BitVec.ofNat 64 off + d = BitVec.ofNat 64 off') : A pl off + d = A pl off' := by
  unfold A; rw [BitVec.add_assoc, h]

/-- The state at block offset `off`. -/
abbrev St (pl : Placement) (s0 : State) (off : Nat) (r : BitVec 5 → BitVec 64) (sp : BitVec 64)
    (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) : State :=
  mkS s0 (A pl off) r sp ps m v

end ChachaPolyPubfam.Open.PartE
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartE
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
theorem go (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    (i : Nat) {off : Nat} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (ins : Instr)
    (hd : W[i]?.bind decode = some ins) {s' : State}
    (he : execInstWithSvc (evalSvc (P pl ex).svc) ins (St pl s0 off r sp ps m v) = s')
    (h : Reach cpu (P pl ex) s' Q)
    (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 28888 := by omega)
    (hr : bsslAeadText.relocAt? off = none := by decide +kernel)
    (hg : Gate cpu ins := by
      exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (St pl s0 off r sp ps m v) Q := by
  cases hw : W[i]? with
  | none => rw [hw] at hd; cases hd
  | some w =>
    rw [hw] at hd
    exact Reach.step hrun (fetch_slice hP hC S i off hw hoff hr hd) he h hg

theorem goC (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    (i : Nat) {off : Nat} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (ins : Instr)
    (hd : W[i]?.bind decode = some ins) {pc' : BitVec 64} {r' : BitVec 5 → BitVec 64}
    {sp' : BitVec 64} {ps' : PState} {m' : Memory} {v' : BitVec 5 → BitVec 128}
    (he : execInstWithSvc (evalSvc (P pl ex).svc) ins (St pl s0 off r sp ps m v) =
      mkS s0 pc' r' sp' ps' m' v')
    (h : (P pl ex).CodeLoaded m' → Reach cpu (P pl ex) (mkS s0 pc' r' sp' ps' m' v') Q)
    (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 28888 := by omega)
    (hr : bsslAeadText.relocAt? off = none := by decide +kernel)
    (hg : Gate cpu ins := by
      exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (St pl s0 off r sp ps m v) Q := by
  cases hw : W[i]? with
  | none => rw [hw] at hd; cases hd
  | some w =>
    rw [hw] at hd
    have hf := fetch_slice hP hC S i off hw hoff hr hd
    refine Reach.mkC hrun hC hf (fun hc => ?_) hg
    unfold St at he
    rw [he] at hc ⊢
    exact h hc

/-- What the relocation at `off` is: its kind, symbol, addend and that it is not retargeted. -/
def relInfo (off : Nat) (k : RelocKind) : Option (Bool × String × Int × Bool) :=
  (bsslAeadText.relocAt? off).map fun r =>
    (decide (r.kind = k), r.sym, r.addend, (bsslAeadText.b2bNext? r).isNone)

theorem relInfo_elim {off : Nat} {k : RelocKind} {sym : String}
    (h : relInfo off k = some (true, sym, 0, true)) :
    ∃ r, bsslAeadText.relocAt? off = some r ∧ r.kind = k ∧ r.sym = sym ∧ r.addend = 0 ∧
      bsslAeadText.b2bNext? r = none := by
  unfold relInfo at h
  cases e : bsslAeadText.relocAt? off with
  | none => rw [e] at h; cases h
  | some r =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq,
      Option.isNone_iff_eq_none] at h
    exact ⟨r, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem go_bl (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    (i : Nat) {off : Nat} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} {re : RelocEntry} {tgt : BitVec 64}
    (hre : bsslAeadText.relocAt? off = some re) (hk : re.kind = .call26)
    (hb : bsslAeadText.b2bNext? re = none) (hnw : bsslAeadText.weakRefs.contains re.sym = false)
    (htg : bsslAeadText.target pl re = tgt)
    (h : Reach cpu (P pl ex) (mkS s0 tgt (upd r 30#5 (A pl (off + 4))) sp ps m v) Q)
    (hw : W[i]? = some 0x94000000#32 := by rfl)
    (hoff : off = F + 4 * i := by omega) (hi : i < W.length := by decide) :
    Reach cpu (P pl ex) (St pl s0 off r sp ps m v) Q := by
  have hwa : bsslAeadText.wordAt off = 0x94000000#32 := by
    rw [hoff, wordAt_of_slice S i hi]
    exact (List.getElem?_eq_some_iff.mp hw).2
  have hf := fetch_bl (ex := ex) hP hC hre hk hb hnw hwa
  rw [htg] at hf
  refine Reach.step hrun hf (ex_bl _) ?_
    (Gate.of_has (cpuHas_nil cpu) (by intro b hb; simp [Arm64.V2.baseReqs] at hb) (fun rt h => by cases h))
  have e : pl.base + BitVec.ofNat 64 off + (tgt - (pl.base + BitVec.ofNat 64 off)) = tgt := by
    bv_omega
  have e2 : pl.base + BitVec.ofNat 64 off + 4#64 = A pl (off + 4) := A4 pl off
  show Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off + (tgt - (pl.base + BitVec.ofNat 64 off)))
    (upd r 30#5 (pl.base + BitVec.ofNat 64 off + 4#64)) sp ps m v) Q
  rw [e, e2]; exact h

/-- `bl` to a function of the block at offset `o`. -/
theorem go_call (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    (i : Nat) (off o : Nat) (sym : String) {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hr : relInfo off .call26 = some (true, sym, 0, true))
    (hnw : bsslAeadText.weakRefs.contains sym = false)
    (hx : lookup sym bsslAeadText.symbols = some o)
    (h : Reach cpu (P pl ex) (mkS s0 (A pl o) (upd r 30#5 (A pl (off + 4))) sp ps m v) Q)
    (hw : W[i]? = some 0x94000000#32 := by rfl)
    (hoff : off = F + 4 * i := by omega) (hi : i < W.length := by decide) :
    Reach cpu (P pl ex) (St pl s0 off r sp ps m v) Q := by
  obtain ⟨re, e, hk, hs, ha, hb⟩ := relInfo_elim hr
  exact go_bl hP hrun hC S i e hk hb (by rw [hs]; exact hnw) (target_symbol hs ha hx) h hw hoff hi

/-- `bl` to an external function. -/
theorem go_hook (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    (i : Nat) (off : Nat) (sym : String) {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hr : relInfo off .call26 = some (true, sym, 0, true))
    (hnw : bsslAeadText.weakRefs.contains sym = false)
    (hx : lookup sym bsslAeadText.symbols = none)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.ρ sym) (upd r 30#5 (A pl (off + 4))) sp ps m v) Q)
    (hw : W[i]? = some 0x94000000#32 := by rfl)
    (hoff : off = F + 4 * i := by omega) (hi : i < W.length := by decide) :
    Reach cpu (P pl ex) (St pl s0 off r sp ps m v) Q := by
  obtain ⟨re, e, hk, hs, ha, hb⟩ := relInfo_elim hr
  exact go_bl hP hrun hC S i e hk hb (by rw [hs]; exact hnw) (target_extern hs ha hx) h hw hoff hi

theorem reloc_some {off : Nat} (h : (bsslAeadText.relocAt? off).isSome = true) :
    ∃ r, bsslAeadText.relocAt? off = some r := Option.isSome_iff_exists.mp h

/-- An `adrp xN; add xN, :lo12:` pair whose value is not used. -/
theorem go_adrp (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    (i : Nat) (off : Nat) (n : BitVec 5) {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} {w1 w2 : BitVec 32}
    (h1 : (bsslAeadText.relocAt? off).isSome = true)
    (h2 : (bsslAeadText.relocAt? (off + 4)).isSome = true)
    (hg : bsslAeadText.relaxableAt off = true)
    (h : ∀ t : BitVec 64, Reach cpu (P pl ex) (St pl s0 (off + 8) (upd r n t) sp ps m v) Q)
    (hw1 : W[i]? = some w1 := by rfl) (hw2 : W[i + 1]? = some w2 := by rfl)
    (hrd : w1.extractLsb' 0 5 = n := by decide)
    (hoff : off = F + 4 * i := by omega) :
    Reach cpu (P pl ex) (St pl s0 off r sp ps m v) Q := by
  obtain ⟨r1, e1⟩ := reloc_some h1
  obtain ⟨r2, e2⟩ := reloc_some h2
  obtain ⟨hi1, hv1⟩ := List.getElem?_eq_some_iff.mp hw1
  obtain ⟨hi2, hv2⟩ := List.getElem?_eq_some_iff.mp hw2
  have a1 : bsslAeadText.wordAt off = w1 := by rw [hoff, wordAt_of_slice S i hi1, hv1]
  have a2 : bsslAeadText.wordAt (off + 4) = w2 := by
    rw [show off + 4 = F + 4 * (i + 1) by omega, wordAt_of_slice S (i + 1) hi2, hv2]
  exact adrp_add hP e1 e2 hg a1 a2 hrd hrun hC (h _)

theorem start {s0 : State} {off : Nat} (h : s0.pc = pl.base + BitVec.ofNat 64 off) :
    s0 = St pl s0 off s0.regs.regs s0.sp s0.pstate s0.mem s0.vregs.regs := by
  unfold St A
  rw [← h]; exact (mkS_self s0).symm

end ChachaPolyPubfam.Open.PartE
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartE
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
/-! ## Instructions -/
theorem ex_sub_sp (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUB .sp .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r (sp - imm.zeroExtend 64) ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub]

theorem ex_add_sp (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD .sp .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r (sp + imm.zeroExtend 64) ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst]

theorem ex_movn (d : BitVec 5) (hd : d ≠ 31#5) :
    execInstWithSvc svc (.moveWide .W64 .MOVN (.gpr d) 0#16 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (-1#64)) sp ps m v := by
  simp [execInstWithSvc, execMoveWide, State.writeReg, hd]

theorem ex_ldr64_post (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (_htn : t ≠ n)
    (off : BitVec 64) (hr : m.canRead (r n) 8 = true) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr t) (.PostIndex (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r n (r n + off)) t (m.read64 (r n))) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldur64 (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 8 = true) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr t) (.UnscaledOffset (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t (m.read64 (r n + off))) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_subs_shift0 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUBS (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - r k)) sp (AddWithCarry64 (r n) (~~~(r k)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, awc_sub,
    hd, hn, hk]

theorem ex_subs_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - imm.zeroExtend 64)) sp
        (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub, hd, hn]

theorem ex_mov_wzr (d : BitVec 5) (hd : d ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) .xzr .xzr .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d 0#64) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift32, State.readReg32, hd]

theorem ex_ldrb_off (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 1 = true) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read8 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_cmp32_0 (n : BitVec 5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.addSubImm .W32 .SUBS .xzr (.gpr n) 0#12 false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry32 ((r n).truncate 32) 4294967295#32 true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, State.readReg32, hn]

theorem ex_mov32 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) .xzr (.gpr n) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift32, State.readReg32, hd, hn]

theorem ex_csinc_zr (d : BitVec 5) (hd : d ≠ 31#5) (c : CondCode) :
    execInstWithSvc svc (.condSelect .W32 .CSINC (.gpr d) .xzr .xzr c) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (if ConditionHolds c ps then 0#64 else 1#64)) sp ps m v := by
  by_cases h : ConditionHolds c ps = true <;>
    simp [execInstWithSvc, State.readReg, State.writeReg, State.readReg32, hd, h]

theorem ex_cbnz32 (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W32 true (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if (r t).truncate 32 = 0#32 then pc + 4#64 else pc + off) r sp ps m v := by
  by_cases h : (r t).truncate 32 = 0#32
  · simp [execInstWithSvc, State.readReg, State.readReg32, ht, h]
  · simp [execInstWithSvc, State.readReg, State.readReg32, ht, h]
    intro e; exfalso; apply h
    have := congrArg (BitVec.setWidth 32) e
    simpa using this

theorem ex_cbnz (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W64 true (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if r t = 0#64 then pc + 4#64 else pc + off) r sp ps m v := by
  by_cases h : r t = 0#64 <;> simp [execInstWithSvc, State.readReg, ht, h]

end ChachaPolyPubfam.Open.PartE
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartE
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

theorem lsl3' (y x : BitVec 64) : evalBitfield .W64 .UBFM y x 61 60 = x <<< 3 := by
  simp [evalBitfield]
  intro h; exact absurd h (by decide)

theorem lsl4' (y x : BitVec 64) : evalBitfield .W64 .UBFM y x 60 59 = x <<< 4 := by
  simp [evalBitfield]
  intro h; exact absurd h (by decide)

/-! ## Flags -/
theorem cc_sub (x y : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat < y.toNat) := by
  simp only [ConditionHolds, c_eq]
  by_cases h : y.toNat ≤ x.toNat
  · simp [h]; try omega
  · simp [h]; try omega

theorem eq_sub (x y : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  simp only [ConditionHolds, res_eq]

theorem ne_sub (x y : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = decide (x ≠ y) := ne_cmp x y

theorem ls_sub (x y : BitVec 64) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  have := hi_cmp x y
  simp only [ConditionHolds] at this ⊢
  rw [this]
  by_cases h : y.toNat < x.toNat
  · simp [h]; try omega
  · simp [h]; try omega

theorem eq32_0 (x : BitVec 32) :
    ConditionHolds .EQ (AddWithCarry32 x 4294967295#32 true).2 = decide (x = 0#32) := by
  have e : (1#33 + ((4294967295#32 : BitVec 32).zeroExtend 33 + x.zeroExtend 33)).truncate 32 = x := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_add, BitVec.toNat_ofNat]
    have := x.isLt
    omega
  simp only [ConditionHolds, AddWithCarry32, if_true]
  rw [e]
  by_cases h : x = 0#32 <;> simp [h]

/-! ## Symbols -/
theorem look_openv : lookup "EVP_AEAD_CTX_openv_detached" bsslAeadText.symbols = some 0x1e60 := by
  unfold bsslAeadText; decide +kernel

theorem mem_openv : "EVP_AEAD_CTX_openv_detached" ∈ bsslAeadText.symbols.map Prod.fst := by
  unfold bsslAeadText; decide +kernel

end ChachaPolyPubfam.Open.PartE
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartE
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
/-! # Part E: the front checks of `EVP_AEAD_CTX_openv_detached`

The two `IsValid` loops (the iovec input lengths and the AAD lengths add up to less than `2^64`) and
the alias loop over the iovecs (adapted from Part A). They only read memory. -/
/-- The registers outside `S` are those of `r0`. -/
def KeepX (S : List (BitVec 5)) (r r0 : BitVec 5 → BitVec 64) : Prop := ∀ k, k ∉ S → r k = r0 k

theorem KeepX.refl (S : List (BitVec 5)) (r : BitVec 5 → BitVec 64) : KeepX S r r := fun _ _ => rfl

theorem KeepX.upd' {S : List (BitVec 5)} {r r0 : BitVec 5 → BitVec 64} {a : BitVec 5} (x : BitVec 64)
    (ha : a ∈ S) (h : KeepX S r r0) : KeepX S (upd r a x) r0 := by
  intro k hk
  have : k ≠ a := fun e => hk (e ▸ ha)
  simp only [upd, this, if_false]
  exact h k hk

theorem sum_take_le (l : List Nat) (i : Nat) : (l.take i).sum ≤ l.sum := by
  have := congrArg List.sum (List.take_append_drop i l)
  rw [List.sum_append] at this
  omega

theorem sum_take_succ' (l : List Nat) (i : Nat) (hi : i < l.length) :
    (l.take (i + 1)).sum = (l.take i).sum + l[i] := by
  rw [List.take_succ_eq_append_getElem hi, List.sum_append]
  simp

theorem neg1_sub (S L : Nat) :
    -1#64 - BitVec.ofNat 64 S - BitVec.ofNat 64 L = -1#64 - BitVec.ofNat 64 (S + L) := by
  rw [BitVec.ofNat_add]
  generalize BitVec.ofNat 64 S = a
  generalize BitVec.ofNat 64 L = b
  bv_omega

theorem neg1_toNat (S : Nat) (h : S < 2 ^ 64) : (-1#64 - BitVec.ofNat 64 S).toNat = 2 ^ 64 - 1 - S := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  have : (-1#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
  rw [this]
  omega

theorem ofNat_toNat_lt (x : Nat) (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem ofNat_mul_sub (j k : Nat) (h : k * (j + 1) < 2 ^ 64) (hk : k < 2 ^ 12) :
    BitVec.ofNat 64 (k * (j + 1)) - (BitVec.ofNat 12 k).zeroExtend 64 = BitVec.ofNat 64 (k * j) := by
  rw [z12 k hk]
  have e : k * (j + 1) = k * j + k := Nat.mul_succ k j
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, ofNat_toNat_lt _ h, ofNat_toNat_lt k (by omega), ofNat_toNat_lt _ (by omega)]
  omega

theorem ofNat_ne_k (j k : Nat) (h : k * (j + 1) < 2 ^ 64) (hk : k < 2 ^ 12) (hk0 : 0 < k) :
    (BitVec.ofNat 64 (k * (j + 1)) ≠ (BitVec.ofNat 12 k).zeroExtend 64) ↔ j ≠ 0 := by
  rw [z12 k hk]
  constructor
  · intro hne hj; apply hne; rw [hj]; simp
  · intro hj he
    have := congrArg BitVec.toNat he
    rw [ofNat_toNat_lt _ h, ofNat_toNat_lt _ (by omega)] at this
    rw [Nat.mul_succ] at this
    have : k * j = 0 := by omega
    rcases Nat.mul_eq_zero.mp this with h1 | h1 <;> omega

end ChachaPolyPubfam.Open.PartE
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartE
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
/-! ## `IsValid(iovecs)` (indices 9–17) -/
/-- Where the first `IsValid` loop goes: index 18 when the lengths add up to less than `2^64`,
else the `TOO_LARGE` error at index 37. -/
def V1Goal (pl : Placement) (s0 : State) (lens : List Nat) (r0 : BitVec 5 → BitVec 64)
    (sp : BitVec 64) (m : Memory) (v : BitVec 5 → BitVec 128) : State → Prop :=
  fun s => ∃ r' ps', s = St pl s0 (if lens.sum < 2 ^ 64 then 7848 else 7924) r' sp ps' m v ∧
    KeepX [8#5, 9#5, 10#5, 11#5] r' r0

theorem v1_loop (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) (iv : BitVec 64) (lens : List Nat)
    (hlt : ∀ i (hi : i < lens.length), lens[i] < 2 ^ 64)
    (hrd : ∀ i (hi : i < lens.length), m.canRead (iv + BitVec.ofNat 64 (24 * i + 16)) 8 = true ∧
      m.read64 (iv + BitVec.ofNat 64 (24 * i + 16)) = BitVec.ofNat 64 lens[i])
    (hn24 : 24 * lens.length < 2 ^ 64) (r0 : BitVec 5 → BitVec 64) {sp : BitVec 64}
    {v : BitVec 5 → BitVec 128} :
    ∀ (j i : Nat) (r : BitVec 5 → BitVec 64) (ps : PState), i + (j + 1) = lens.length →
      (lens.take i).sum < 2 ^ 64 →
      r 8#5 = iv + BitVec.ofNat 64 (24 * i + 16) → r 9#5 = -1#64 - BitVec.ofNat 64 (lens.take i).sum →
      r 10#5 = BitVec.ofNat 64 (24 * (j + 1)) → KeepX [8#5, 9#5, 10#5, 11#5] r r0 →
      Reach cpu (P pl ex) (St pl s0 7828 r sp ps m v) (V1Goal pl s0 lens r0 sp m v) := by
  intro j
  induction j with
  | zero => ?_
  | succ j ih => ?_
  all_goals
    intro i r ps hij hS h8 h9 h10 hk
    have hi : i < lens.length := by omega
    obtain ⟨c8, x8⟩ := hrd i hi
    refine go hP hrun hC sl_O 13 _ (by rfl)
      (ex_ldr64_post 11#5 8#5 (by decide) (by decide) (by decide) 24#64 (by rw [h8]; exact c8)) ?_
    rw [A4]
    refine go hP hrun hC sl_O 14 _ (by rfl) (ex_subs_shift0 9#5 9#5 11#5 (by decide) (by decide) (by decide)) ?_
    rw [A4]
    refine go hP hrun hC sl_O 15 _ (by rfl) (ex_bcond .CC _) ?_
    have hS1 := sum_take_succ' lens i hi
    have hL := hlt i hi
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
    rw [h8, x8, h9, cc_sub, neg1_toNat _ hS, ofNat_toNat_lt _ hL]
    by_cases hc : 2 ^ 64 - 1 - (lens.take i).sum < lens[i]
    · -- too large
      rw [if_pos (by simpa using hc), Abr pl (7836) 7924 _ (by decide)]
      have hsum : ¬ lens.sum < 2 ^ 64 := by
        have := sum_take_le lens (i + 1); omega
      refine Reach.done ⟨_, _, by rw [if_neg hsum], ?_⟩
      exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) hk))
    rw [if_neg (by simpa using hc), A4]
    refine go hP hrun hC sl_O 16 _ (by rfl) (ex_subs_imm 10#5 10#5 (by decide) (by decide) 0x018#12) ?_
    rw [A4]
    refine go hP hrun hC sl_O 17 _ (by rfl) (ex_bcond .NE _) ?_
    simp only [upd_apply, BitVec.reduceEq, if_false, h10]
    rw [ne_sub]
  · -- last iteration
    rw [if_neg (by simp), A4]
    have hsum : lens.sum < 2 ^ 64 := by
      have : (lens.take (i + 1)).sum = lens.sum := by rw [List.take_of_length_le (by omega)]
      omega
    refine Reach.done ⟨_, _, by rw [if_pos hsum], ?_⟩
    exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide)
      (KeepX.upd' _ (by decide) hk)))
  · rw [if_pos (by
      simp only [decide_eq_true_eq]
      exact (ofNat_ne_k (j + 1) 24 (by omega) (by decide) (by decide)).2 (by omega)),
      Abr pl 7844 7828 _ (by decide)]
    refine ih (i + 1) _ _ (by omega) (by omega) ?_ ?_ ?_ ?_
    · simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
      rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add]
      congr 2
    · simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
      rw [neg1_sub, hS1]
    · simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
      rw [ofNat_mul_sub (j + 1) 24 (by omega) (by decide)]
    · exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide)
        (KeepX.upd' _ (by decide) hk)))

theorem valid1 (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) (iv : BitVec 64) (lens : List Nat)
    (hlt : ∀ i (hi : i < lens.length), lens[i] < 2 ^ 64)
    (hrd : ∀ i (hi : i < lens.length), m.canRead (iv + BitVec.ofNat 64 (24 * i + 16)) 8 = true ∧
      m.read64 (iv + BitVec.ofNat 64 (24 * i + 16)) = BitVec.ofNat 64 lens[i])
    (hn24 : 24 * lens.length < 2 ^ 64) {r : BitVec 5 → BitVec 64} {ps : PState} {sp : BitVec 64}
    {v : BitVec 5 → BitVec 128}
    (h2 : r 2#5 = BitVec.ofNat 64 lens.length) (h20 : r 20#5 = iv)
    (h21 : r 21#5 = BitVec.ofNat 64 (24 * lens.length)) :
    Reach cpu (P pl ex) (St pl s0 7812 r sp ps m v) (V1Goal pl s0 lens r sp m v) := by
  refine go hP hrun hC sl_O 9 _ (by rfl) (ex_cbz 2#5 (by decide) 0x24#64) ?_
  by_cases h0 : lens.length = 0
  · rw [if_pos (by simp [h2, h0]), Abr pl 7812 7848 _ (by decide)]
    have : lens = [] := List.eq_nil_of_length_eq_zero h0
    subst this
    exact Reach.done ⟨r, ps, by simp, KeepX.refl _ _⟩
  rw [if_neg (by
    rw [h2]; intro he
    have := congrArg BitVec.toNat he
    rw [ofNat_toNat_lt _ (by omega)] at this
    exact h0 (by simpa using this)), A4]
  refine go hP hrun hC sl_O 10 _ (by rfl) (ex_add_imm 8#5 20#5 (by decide) (by decide) 0x010#12) ?_
  rw [A4]
  refine go hP hrun hC sl_O 11 _ (by rfl) (ex_movn 9#5 (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_O 12 _ (by rfl) (ex_mov 10#5 21#5 (by decide) (by decide)) ?_
  rw [A4]
  refine v1_loop hP hrun hC iv lens hlt hrd hn24 r (lens.length - 1) 0 _ _ (by omega) (by simp)
    ?_ ?_ ?_ ?_
  · simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h20]; rfl
  · simp only [upd_apply, BitVec.reduceEq, if_true, if_false]; simp
  · simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h21]
    congr 2; omega
  · exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide)
      (KeepX.refl _ _)))

/-! ## `IsValid(aadvecs)` (indices 18–27) -/
def V2Goal (pl : Placement) (s0 : State) (lens : List Nat) (r0 : BitVec 5 → BitVec 64)
    (sp : BitVec 64) (m : Memory) (v : BitVec 5 → BitVec 128) : State → Prop :=
  fun s => ∃ r' ps', s = St pl s0 (if lens.sum < 2 ^ 64 then 7888 else 7924) r' sp ps' m v ∧
    KeepX [9#5, 10#5, 11#5, 12#5] r' r0

theorem v2_loop (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) (av : BitVec 64) (lens : List Nat)
    (hlt : ∀ i (hi : i < lens.length), lens[i] < 2 ^ 64)
    (hrd : ∀ i (hi : i < lens.length), m.canRead (av + BitVec.ofNat 64 (16 * i + 8)) 8 = true ∧
      m.read64 (av + BitVec.ofNat 64 (16 * i + 8)) = BitVec.ofNat 64 lens[i])
    (hn16 : 16 * lens.length < 2 ^ 64) (r0 : BitVec 5 → BitVec 64) {sp : BitVec 64}
    {v : BitVec 5 → BitVec 128} :
    ∀ (j i : Nat) (r : BitVec 5 → BitVec 64) (ps : PState), i + (j + 1) = lens.length →
      (lens.take i).sum < 2 ^ 64 →
      r 10#5 = av + BitVec.ofNat 64 (16 * i + 8) → r 11#5 = -1#64 - BitVec.ofNat 64 (lens.take i).sum →
      r 9#5 = BitVec.ofNat 64 (16 * (j + 1)) → KeepX [9#5, 10#5, 11#5, 12#5] r r0 →
      Reach cpu (P pl ex) (St pl s0 7868 r sp ps m v) (V2Goal pl s0 lens r0 sp m v) := by
  intro j
  induction j with
  | zero => ?_
  | succ j ih => ?_
  all_goals
    intro i r ps hij hS h11 h12 h10 hk
    have hi : i < lens.length := by omega
    obtain ⟨c8, x8⟩ := hrd i hi
    refine go hP hrun hC sl_O 23 _ (by rfl)
      (ex_ldr64_post 12#5 10#5 (by decide) (by decide) (by decide) 16#64 (by rw [h11]; exact c8)) ?_
    rw [A4]
    refine go hP hrun hC sl_O 24 _ (by rfl) (ex_subs_shift0 11#5 11#5 12#5 (by decide) (by decide) (by decide)) ?_
    rw [A4]
    refine go hP hrun hC sl_O 25 _ (by rfl) (ex_bcond .CC _) ?_
    have hS1 := sum_take_succ' lens i hi
    have hL := hlt i hi
    simp only [upd_apply, BitVec.reduceEq, if_false]
    rw [if_pos trivial]
    rw [h11, x8, h12, cc_sub, neg1_toNat _ hS, ofNat_toNat_lt _ hL]
    by_cases hc : 2 ^ 64 - 1 - (lens.take i).sum < lens[i]
    · rw [if_pos (by simpa using hc), Abr pl 7876 7924 _ (by decide)]
      have hsum : ¬ lens.sum < 2 ^ 64 := by
        have := sum_take_le lens (i + 1); omega
      refine Reach.done ⟨_, _, by rw [if_neg hsum], ?_⟩
      exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) hk))
    rw [if_neg (by simpa using hc), A4]
    refine go hP hrun hC sl_O 26 _ (by rfl) (ex_subs_imm 9#5 9#5 (by decide) (by decide) 0x010#12) ?_
    rw [A4]
    refine go hP hrun hC sl_O 27 _ (by rfl) (ex_bcond .NE _) ?_
    simp only [upd_apply, BitVec.reduceEq, if_false]
    rw [h10, ne_sub]
  · rw [if_neg (by simp), A4]
    have hsum : lens.sum < 2 ^ 64 := by
      have : (lens.take (i + 1)).sum = lens.sum := by rw [List.take_of_length_le (by omega)]
      omega
    refine Reach.done ⟨_, _, by rw [if_pos hsum], ?_⟩
    exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide)
      (KeepX.upd' _ (by decide) hk)))
  · rw [if_pos (by
      simp only [decide_eq_true_eq]
      exact (ofNat_ne_k (j + 1) 16 (by omega) (by decide) (by decide)).2 (by omega)),
      Abr pl 7884 7868 _ (by decide)]
    refine ih (i + 1) _ _ (by omega) (by omega) ?_ ?_ ?_ ?_
    · simp only [upd_apply, BitVec.reduceEq, if_true, if_false, ↓reduceIte]
      rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
      congr 2
    · simp only [upd_apply, BitVec.reduceEq, if_true, if_false, ↓reduceIte]
      rw [neg1_sub, hS1]
    · simp only [upd_apply, BitVec.reduceEq, if_true, if_false, ↓reduceIte]
      rw [ofNat_mul_sub (j + 1) 16 (by omega) (by decide)]
    · exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide)
        (KeepX.upd' _ (by decide) hk)))

/-- From index 18: the AAD count `[x29 + 0x30]` (the caller's `[sp]`) loaded into `x8`, then the
second `IsValid` loop over the array at `x7`. -/
theorem valid2 (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) (av : BitVec 64) (lens : List Nat)
    (hlt : ∀ i (hi : i < lens.length), lens[i] < 2 ^ 64)
    (hrd : ∀ i (hi : i < lens.length), m.canRead (av + BitVec.ofNat 64 (16 * i + 8)) 8 = true ∧
      m.read64 (av + BitVec.ofNat 64 (16 * i + 8)) = BitVec.ofNat 64 lens[i])
    (hn16 : 16 * lens.length < 2 ^ 64) {r : BitVec 5 → BitVec 64} {ps : PState} {sp : BitVec 64}
    {v : BitVec 5 → BitVec 128} (h7 : r 7#5 = av)
    (c0 : m.canRead (r 29#5 + 0x30#64) 8 = true)
    (x0 : m.read64 (r 29#5 + 0x30#64) = BitVec.ofNat 64 lens.length) :
    Reach cpu (P pl ex) (St pl s0 7848 r sp ps m v)
      (V2Goal pl s0 lens (upd r 8#5 (BitVec.ofNat 64 lens.length)) sp m v) := by
  refine go hP hrun hC sl_O 18 _ (by rfl)
    (ex_ldr64_gpr 8#5 29#5 (by decide) (by decide) 0x30#64 c0) ?_
  rw [A4, x0]
  refine go hP hrun hC sl_O 19 _ (by rfl) (ex_cbz 8#5 (by decide) 0x24#64) ?_
  by_cases h0 : lens.length = 0
  · rw [if_pos (by simp [upd, h0]), Abr pl 7852 7888 _ (by decide)]
    have : lens = [] := List.eq_nil_of_length_eq_zero h0
    subst this
    exact Reach.done ⟨_, ps, by simp, KeepX.refl _ _⟩
  rw [if_neg (by
    simp only [upd_apply, BitVec.reduceEq, if_true]; intro he
    have := congrArg BitVec.toNat he
    rw [ofNat_toNat_lt _ (by omega)] at this
    exact h0 (by simpa using this)), A4]
  refine go hP hrun hC sl_O 20 _ (by rfl) (ex_bitfield .UBFM 9#5 8#5 (by decide) (by decide) 60 59) ?_
  rw [A4, lsl4']
  refine go hP hrun hC sl_O 21 _ (by rfl) (ex_add_imm 10#5 7#5 (by decide) (by decide) 0x008#12) ?_
  rw [A4]
  refine go hP hrun hC sl_O 22 _ (by rfl) (ex_movn 11#5 (by decide)) ?_
  rw [A4]
  refine v2_loop hP hrun hC av lens hlt hrd hn16 _ (lens.length - 1) 0 _ _ (by omega) (by simp)
    ?_ ?_ ?_ ?_
  · simp only [upd_apply, BitVec.reduceEq, if_true, if_false, ↓reduceIte, h7]; rfl
  · simp only [upd_apply, BitVec.reduceEq, if_true, if_false, ↓reduceIte]; simp
  · simp only [upd_apply, BitVec.reduceEq, if_true, if_false, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, ofNat_toNat_lt _ (by omega), ofNat_toNat_lt _ (by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  · exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide)
      (KeepX.refl _ _)))

/-! ## The tag length check (indices 28–29) -/
/-- `cmp x6, #321; b.lo` : on to the alias loop at index 62 when at most 320 tag bytes, else the
`UNSUPPORTED_TAG_SIZE` error at index 30. -/
theorem tagChk (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {r : BitVec 5 → BitVec 64} {ps : PState}
    {sp : BitVec 64} {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hlo : (r 6#5).toNat ≤ 320 → ∀ ps' : PState, Reach cpu (P pl ex) (St pl s0 8024 r sp ps' m v) Q)
    (hhi : 320 < (r 6#5).toNat → ∀ ps' : PState, Reach cpu (P pl ex) (St pl s0 7896 r sp ps' m v) Q) :
    Reach cpu (P pl ex) (St pl s0 7888 r sp ps m v) Q := by
  refine go hP hrun hC sl_O 28 _ (by rfl) (ex_cmp_imm 6#5 (by decide) 0x141#12) ?_
  rw [A4]
  refine go hP hrun hC sl_O 29 _ (by rfl) (ex_bcond .CC _) ?_
  rw [cc_sub, show ((0x141#12 : BitVec 12).zeroExtend 64 : BitVec 64).toNat = 321 from rfl]
  by_cases h : (r 6#5).toNat < 321
  · rw [if_pos (by simpa using h), Abr pl 7892 8024 _ (by decide)]
    exact hlo (by omega) _
  · rw [if_neg (by simpa using h), A4]
    exact hhi (by omega) _

/-! ## The alias loop (indices 62–78) -/
/-- The code's alias test on one iovec `(out, in, len)`. -/
def AliasB (e : BitVec 64 × BitVec 64 × BitVec 64) : Bool :=
  decide (e.2.1 ≠ e.1 ∧ ¬ (e.2.2 + e.2.1).toNat ≤ e.1.toNat ∧ ¬ (e.2.2 + e.1).toNat ≤ e.2.1.toNat)

def AGoal (pl : Placement) (s0 : State) (es : List (BitVec 64 × BitVec 64 × BitVec 64))
    (r0 : BitVec 5 → BitVec 64) (sp : BitVec 64) (m : Memory) (v : BitVec 5 → BitVec 128) :
    State → Prop :=
  fun s => ∃ r' ps', s = St pl s0 (if es.any AliasB then 8092 else 8120) r' sp ps' m v ∧
    KeepX [9#5, 10#5, 11#5, 12#5, 13#5, 14#5] r' r0

theorem addr_m16 (iv : BitVec 64) (a : Nat) :
    iv + BitVec.ofNat 64 (a + 16) + 0xfffffffffffffff0#64 = iv + BitVec.ofNat 64 a := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
    show BitVec.ofNat 64 16 + 0xfffffffffffffff0#64 = 0#64 from by decide, BitVec.add_zero]

theorem addr_p8 (iv : BitVec 64) (a : Nat) :
    iv + BitVec.ofNat 64 a + 8#64 = iv + BitVec.ofNat 64 (a + 8) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem any_false_of {es : List (BitVec 64 × BitVec 64 × BitVec 64)}
    (h : ∀ k (hk : k < es.length), AliasB es[k] = false) : es.any AliasB = false := by
  rw [List.any_eq_false]
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
  simp [h k hk]

theorem any_true_of {es : List (BitVec 64 × BitVec 64 × BitVec 64)} (k : Nat) (hk : k < es.length)
    (h : AliasB es[k] = true) : es.any AliasB = true := by
  rw [List.any_eq_true]
  exact ⟨es[k], List.getElem_mem hk, h⟩

abbrev AHyp (m : Memory) (iv : BitVec 64) (es : List (BitVec 64 × BitVec 64 × BitVec 64)) : Prop :=
  ∀ i (hi : i < es.length),
      m.canRead (iv + BitVec.ofNat 64 (24 * i)) 8 = true ∧
      m.canRead (iv + BitVec.ofNat 64 (24 * i + 8)) 8 = true ∧
      m.canRead (iv + BitVec.ofNat 64 (24 * i + 16)) 8 = true ∧
      m.read64 (iv + BitVec.ofNat 64 (24 * i)) = es[i].1 ∧
      m.read64 (iv + BitVec.ofNat 64 (24 * i + 8)) = es[i].2.1 ∧
      m.read64 (iv + BitVec.ofNat 64 (24 * i + 16)) = es[i].2.2

/-- What the loop owes after entry `i` passed: the run from the next entry. -/
abbrev ANext (pl : Placement) (s0 : State) (m : Memory) (iv : BitVec 64)
    (es : List (BitVec 64 × BitVec 64 × BitVec 64)) (r0 : BitVec 5 → BitVec 64) (sp : BitVec 64)
    (v : BitVec 5 → BitVec 128) (j i : Nat) : Prop :=
  ∀ j', j = j' + 1 → ∀ (r : BitVec 5 → BitVec 64) (ps : PState),
    (∀ k (hk : k < es.length), k < i + 1 → AliasB es[k] = false) →
    r 9#5 = iv + BitVec.ofNat 64 (24 * (i + 1) + 16) → r 10#5 = BitVec.ofNat 64 (1 * (j' + 1)) →
    KeepX [9#5, 10#5, 11#5, 12#5, 13#5, 14#5] r r0 →
    Reach cpu (P pl ex) (St pl s0 8052 r sp ps m v) (AGoal pl s0 es r0 sp m v)

theorem alias_skip (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) (iv : BitVec 64)
    (es : List (BitVec 64 × BitVec 64 × BitVec 64)) (hn : es.length < 2 ^ 64)
    (r0 : BitVec 5 → BitVec 64) {sp : BitVec 64} {v : BitVec 5 → BitVec 128}
    (j i : Nat) (r : BitVec 5 → BitVec 64) (ps : PState) (hij : i + (j + 1) = es.length)
    (hpre : ∀ k (hk : k < es.length), k < i → AliasB es[k] = false)
    (hA : ∀ (hi : i < es.length), AliasB es[i] = false)
    (h10 : r 9#5 = iv + BitVec.ofNat 64 (24 * i + 16)) (h11 : r 10#5 = BitVec.ofNat 64 (1 * (j + 1)))
    (hk : KeepX [9#5, 10#5, 11#5, 12#5, 13#5, 14#5] r r0)
    (next : ANext (ex := ex) (cpu := cpu) pl s0 m iv es r0 sp v j i) :
    Reach cpu (P pl ex) (St pl s0 8040 r sp ps m v) (AGoal pl s0 es r0 sp m v) := by
  have hpre' : ∀ k (hk : k < es.length), k < i + 1 → AliasB es[k] = false := by
    intro k hk hki
    by_cases e : k < i
    · exact hpre k hk e
    · have : k = i := by omega
      subst this; exact hA hk
  refine go hP hrun hC sl_O 66 _ (by rfl)
    (ex_subs_imm 10#5 10#5 (by decide) (by decide) 0x001#12) ?_
  rw [A4]
  refine go hP hrun hC sl_O 67 _ (by rfl) (ex_add_imm 9#5 9#5 (by decide) (by decide) 0x018#12) ?_
  rw [A4]
  refine go hP hrun hC sl_O 68 _ (by rfl) (ex_bcond .EQ _) ?_
  simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]
  rw [eq_sub, h11]
  cases j with
  | zero =>
    rw [if_pos (by decide), Abr pl 8048 8120 _ (by decide)]
    have : es.any AliasB = false := any_false_of (fun k hk => hpre' k hk (by omega))
    refine Reach.done ⟨_, _, by rw [this]; rfl, ?_⟩
    exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) hk)
  | succ j' =>
    rw [if_neg (by
      simp only [decide_eq_true_eq]
      exact (ofNat_ne_k (j' + 1) 1 (by omega) (by decide) (by decide)).2 (by omega)), A4]
    refine next j' rfl _ _ hpre' ?_ ?_ ?_
    · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]
      rw [h10, BitVec.add_assoc, show (BitVec.zeroExtend 64 24#12 : BitVec 64) = BitVec.ofNat 64 24
        from rfl, ← BitVec.ofNat_add]
      congr 2
    · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]
      rw [ofNat_mul_sub (j' + 1) 1 (by omega) (by decide)]
    · exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) hk)

theorem alias_step (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) (iv : BitVec 64)
    (es : List (BitVec 64 × BitVec 64 × BitVec 64)) (hrd : AHyp m iv es) (hn : es.length < 2 ^ 64)
    (r0 : BitVec 5 → BitVec 64) {sp : BitVec 64} {v : BitVec 5 → BitVec 128}
    (j i : Nat) (r : BitVec 5 → BitVec 64) (ps : PState) (hij : i + (j + 1) = es.length)
    (hpre : ∀ k (hk : k < es.length), k < i → AliasB es[k] = false)
    (h10 : r 9#5 = iv + BitVec.ofNat 64 (24 * i + 16)) (h11 : r 10#5 = BitVec.ofNat 64 (1 * (j + 1)))
    (hk : KeepX [9#5, 10#5, 11#5, 12#5, 13#5, 14#5] r r0)
    (next : ANext (ex := ex) (cpu := cpu) pl s0 m iv es r0 sp v j i) :
    Reach cpu (P pl ex) (St pl s0 8052 r sp ps m v) (AGoal pl s0 es r0 sp m v) := by
  have hi : i < es.length := by omega
  obtain ⟨c0, c1, c2, x0, x1, x2⟩ := hrd i hi
  have a0 : r 9#5 + 0xfffffffffffffff0#64 = iv + BitVec.ofNat 64 (24 * i) := by
    rw [h10]; exact addr_m16 iv _
  refine go hP hrun hC sl_O 69 _ (by rfl)
    (ex_ldp64_gpr 12#5 11#5 9#5 (by decide) (by decide) (by decide) 0xfffffffffffffff0#64
      (by rw [a0]; exact c0) (by rw [a0, addr_p8]; exact c1)) ?_
  rw [A4, a0, addr_p8, x0, x1]
  refine go hP hrun hC sl_O 70 _ (by rfl) (ex_cmp_reg 11#5 12#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_O 71 _ (by rfl) (ex_bcond .EQ _) ?_
  simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]
  rw [eq_sub]
  have sk := alias_skip (cpu := cpu) (sp := sp) (v := v) hP hrun hC iv es hn r0 j i
  by_cases e1 : es[i].2.1 = es[i].1
  · rw [if_pos (by simpa using e1), Abr pl 8060 8040 _ (by decide)]
    refine sk _ _ hij hpre (fun _ => by unfold AliasB; exact decide_eq_false (fun h => h.1 e1)) ?_ ?_ ?_ next
    · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]; exact h10
    · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]; exact h11
    · exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) hk)
  rw [if_neg (by simpa using e1), A4]
  refine go hP hrun hC sl_O 72 _ (by rfl)
    (ex_ldr64_gpr 13#5 9#5 (by decide) (by decide) 0#64 (by simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]; rw [BitVec.add_zero, h10]; exact c2)) ?_
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]
  rw [BitVec.add_zero, h10, x2]
  refine go hP hrun hC sl_O 73 _ (by rfl) (ex_add_shift0 14#5 13#5 11#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_O 74 _ (by rfl) (ex_cmp_reg 14#5 12#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_O 75 _ (by rfl) (ex_bcond .LS _) ?_
  simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]
  rw [ls_sub]
  by_cases e2 : (es[i].2.2 + es[i].2.1).toNat ≤ es[i].1.toNat
  · rw [if_pos (by simpa using e2), Abr pl 8076 8040 _ (by decide)]
    refine sk _ _ hij hpre (fun _ => by unfold AliasB; exact decide_eq_false (fun h => h.2.1 e2)) ?_ ?_ ?_ next
    · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]; exact h10
    · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]; exact h11
    · exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide)
        (KeepX.upd' _ (by decide) hk)))
  rw [if_neg (by simpa using e2), A4]
  refine go hP hrun hC sl_O 76 _ (by rfl) (ex_add_shift0 12#5 13#5 12#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_O 77 _ (by rfl) (ex_cmp_reg 12#5 11#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_O 78 _ (by rfl) (ex_bcond .LS _) ?_
  simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]
  rw [ls_sub]
  by_cases e3 : (es[i].2.2 + es[i].1).toNat ≤ es[i].2.1.toNat
  · rw [if_pos (by simpa using e3), Abr pl 8088 8040 _ (by decide)]
    refine sk _ _ hij hpre (fun _ => by unfold AliasB; exact decide_eq_false (fun h => h.2.2 e3)) ?_ ?_ ?_ next
    · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]; exact h10
    · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]; exact h11
    · exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide)
        (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) hk))))
  rw [if_neg (by simpa using e3), A4]
  have : es.any AliasB = true := any_true_of i hi (by unfold AliasB; exact decide_eq_true ⟨e1, e2, e3⟩)
  refine Reach.done ⟨_, _, by rw [this]; rfl, ?_⟩
  exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide)
    (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) hk))))

theorem alias_loop (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) (iv : BitVec 64)
    (es : List (BitVec 64 × BitVec 64 × BitVec 64)) (hrd : AHyp m iv es) (hn : es.length < 2 ^ 64)
    (r0 : BitVec 5 → BitVec 64) {sp : BitVec 64} {v : BitVec 5 → BitVec 128} :
    ∀ (j i : Nat) (r : BitVec 5 → BitVec 64) (ps : PState), i + (j + 1) = es.length →
      (∀ k (hk : k < es.length), k < i → AliasB es[k] = false) →
      r 9#5 = iv + BitVec.ofNat 64 (24 * i + 16) → r 10#5 = BitVec.ofNat 64 (1 * (j + 1)) →
      KeepX [9#5, 10#5, 11#5, 12#5, 13#5, 14#5] r r0 →
      Reach cpu (P pl ex) (St pl s0 8052 r sp ps m v) (AGoal pl s0 es r0 sp m v) := by
  intro j
  induction j with
  | zero =>
    intro i r ps hij hpre h10 h11 hk
    exact alias_step hP hrun hC iv es hrd hn r0 0 i r ps hij hpre h10 h11 hk
      (fun j' e => absurd e (by omega))
  | succ j ih =>
    intro i r ps hij hpre h10 h11 hk
    refine alias_step hP hrun hC iv es hrd hn r0 (j + 1) i r ps hij hpre h10 h11 hk ?_
    intro j' e r' ps' hpre' h10' h11' hk'
    have : j' = j := by omega
    subst this
    exact ih (i + 1) r' ps' (by omega) hpre' h10' h11' hk'

/-- From index 62: `cbz x19` on the iovec count, then the alias loop. -/
theorem aliasChk (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) (iv : BitVec 64)
    (es : List (BitVec 64 × BitVec 64 × BitVec 64)) (hrd : AHyp m iv es) (hn : es.length < 2 ^ 64)
    {r : BitVec 5 → BitVec 64} {ps : PState} {sp : BitVec 64} {v : BitVec 5 → BitVec 128}
    (h19 : r 19#5 = BitVec.ofNat 64 es.length) (h20 : r 20#5 = iv) :
    Reach cpu (P pl ex) (St pl s0 8024 r sp ps m v) (AGoal pl s0 es r sp m v) := by
  refine go hP hrun hC sl_O 62 _ (by rfl) (ex_cbz 19#5 (by decide) 0x60#64) ?_
  by_cases h0 : es.length = 0
  · rw [if_pos (by simp [h19, h0]), Abr pl 8024 8120 _ (by decide)]
    have : es = [] := List.eq_nil_of_length_eq_zero h0
    subst this
    exact Reach.done ⟨r, ps, by simp, KeepX.refl _ _⟩
  rw [if_neg (by
    rw [h19]; intro he
    have := congrArg BitVec.toNat he
    rw [ofNat_toNat_lt _ (by omega)] at this
    exact h0 (by simpa using this)), A4]
  refine go hP hrun hC sl_O 63 _ (by rfl) (ex_add_imm 9#5 20#5 (by decide) (by decide) 0x010#12) ?_
  rw [A4]
  refine go hP hrun hC sl_O 64 _ (by rfl) (ex_mov 10#5 19#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_O 65 _ (by rfl) (ex_b _) ?_
  rw [Abr pl 8036 8052 _ (by decide)]
  refine alias_loop hP hrun hC iv es hrd hn r (es.length - 1) 0 _ _ (by omega)
    (fun k _ hk => absurd hk (by omega)) ?_ ?_ ?_
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]; rfl
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h19]
    congr 1; omega
  · exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.refl _ _))

end ChachaPolyPubfam.Open.PartE
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartE
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
/-! # Part E: shared pieces of `EVP_AEAD_CTX_openv_detached`'s proof

Separation-logic and reading helpers and the calls `ERR_put_error` and `memset` (copied from Part A),
the prologue (indices 0–8) and the epilogue (57–61). -/
/-! ## Copied helpers -/
theorem sat_left {m : Memory} {P Q : SepProp} (h : m ⊨ P ∗ Q) : m ⊨ P := by
  obtain ⟨hh, hp, hm⟩ := h
  obtain ⟨h1, h2, hd, rfl, a, _⟩ := SepProp.holds_sepConj_iff.mp hp
  exact ⟨h1, a, Heap.Matches.of_union_left hm⟩

theorem sat_right {m : Memory} {P Q : SepProp} (h : m ⊨ P ∗ Q) : m ⊨ Q :=
  sat_left (Satisfies.of_eq h (sepConj_comm _ _))

theorem leN_length (n v : Nat) : (leN n v).length = n := by simp [leN]

theorem leN8_byte (v : BitVec 64) (j : Nat) (hj : j < 8) :
    (leN 8 v.toNat)[j]'(by rw [leN_length]; exact hj) = v.extractLsb' (8 * j) 8 := by
  simp only [leN, List.getElem_map, List.getElem_range]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, pow_mul]
  norm_num

theorem read64_leN {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) (v : BitVec 64)
    (hb : (bs.drop off).take 8 = leN 8 v.toNat) :
    m.read64 (a + BitVec.ofNat 64 off) = v := by
  apply ChachaPolyPort.eq_of_bytes
  intro j hj
  have hj' : j < 8 := by omega
  show (m.read64 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 = v.extractLsb' (8 * j) 8
  rw [read64_of h off hn j hj', ← leN8_byte v j hj']
  have h1 : ((bs.drop off).take 8)[j]? = some (bs[off + j]'(by omega)) := by
    rw [List.getElem?_take, if_pos hj', List.getElem?_drop, List.getElem?_eq_getElem]
  rw [hb, List.getElem?_eq_getElem (by rw [leN_length]; exact hj')] at h1
  exact (Option.some.inj h1).symm

theorem canRead_at {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off n : Nat) (hn : off + n ≤ bs.length) : m.canRead (a + BitVec.ofNat 64 off) n = true :=
  canRead_slice h off n hn

theorem align_sub (x : BitVec 64) (k : Nat) (hk : 16 ∣ k) (hk2 : k < 2 ^ 64)
    (h : x &&& 0b1111#64 = 0#64) : (x - BitVec.ofNat 64 k) &&& 0b1111#64 = 0#64 := by
  have e : ∀ y : BitVec 64, y &&& 0b1111#64 = 0#64 ↔ y.toNat % 16 = 0 := by
    intro y
    rw [← BitVec.toNat_inj, BitVec.toNat_and]
    have : (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 := by decide
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
    simp
  rw [e] at h ⊢
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk2]
  have := x.isLt
  omega

theorem mkS_of_ret {p : Program} {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {v : BitVec 5 → BitVec 128} {sf : State} (h : Ret p r sp v sf) {pc : BitVec 64}
    (hpc : r 30#5 = pc) : mkS sf pc sf.regs.regs sp sf.pstate sf.mem sf.vregs.regs = sf := by
  conv => rhs; rw [← mkS_self sf]
  rw [h.pc, h.sp, hpc]

end ChachaPolyPubfam.Open.PartE
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartE
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
/-! ## Calls -/
/-- A call of `ERR_put_error` (at `0x14bc`) with `w0 = 30`. -/
theorem call_put {env : LibEnv} (hE : EnvOk cpu env ex) (q : ErrQ) (e : BitVec 32)
    {sb : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hC : (P env.pl ex).CodeLoaded m)
    (h0 : (r 0#5).truncate 32 = 30#32)
    (he : (((r 0#5).truncate 32 <<< 24) ||| ((r 2#5).truncate 32 &&& 0xfff#32)) = e)
    (hm : m ⊨ libState repC env q ∗ memRegion (sp - 4256#64) 4256 ∗ Lent env.pl ∗ F)
    (hcont : ∀ sf : State, Ret (P env.pl ex) r sp v sf →
      (sf.mem ⊨ libPushed repC env q e ∗ memRegion (sp - 4256#64) 4256 ∗ Lent env.pl ∗ F) →
      Reach cpu (P env.pl ex) sf Q)
    (hoom : q = none → ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ F) → Q sf) :
    Reach cpu (P env.pl ex) (mkS sb (A env.pl 0x14bc) r sp ps m v) Q := by
  have hok := ChachaPolyBoringssl.internalOkAll_ERR_put_error_v2.2 cpu env ex hE
  have hfn : lib.fnAddr env.pl "ERR_put_error" = A env.pl 0x14bc := by
    exact fnAddr_of (by unfold bsslAeadText; decide +kernel)
  replace hok : V2.subroutine_ok V2.isa cpu (P env.pl ex) (A env.pl 0x14bc)
      (withData env.pl (putErrorSpec (fr "ERR_put_error") repC cpu env)) := by
    rw [← hfn]; exact hok
  have hr0 : (mkS sb (A env.pl 0x14bc) r sp ps m v).readReg32 .x0 = 30#32 := h0
  have hr2 : (mkS sb (A env.pl 0x14bc) r sp ps m v).readReg32 .x2 = (r 2#5).truncate 32 := rfl
  have hfr : fr "ERR_put_error" = 4256 := rfl
  refine call_entry_gen (withData env.pl (putErrorSpec (fr "ERR_put_error") repC cpu env)) q hok
    (SepProp.emp ∗ F) hrun hal hC
    (fun sf h => ChachaPolyPubfam.steps_cl h hC) ?_ ?_ ?_
  · refine Satisfies.of_eq (P := ⌜(mkS sb (A env.pl 0x14bc) r sp ps m v).readReg32 .x0 ≠ 2#32 ∨
        (mkS sb (A env.pl 0x14bc) r sp ps m v).readReg32 .x2 ≠ 0#32⌝ ∗
        (libState repC env q ∗ memRegion (sp - 4256#64) 4256 ∗ Lent env.pl ∗ F)) ?_ ?_
    · rw [sat_pure_sep]
      exact ⟨Or.inl (by rw [hr0]; decide), hm⟩
    · simp only [withData, putErrorSpec, Spec.allowOomWhen, hfr, frame, stackFrame, mkS_sp, Lent,
        sepConj_assoc, emp_sepConj]
  · intro sf hret hpost
    refine hcont sf hret (Satisfies.of_eq hpost ?_)
    have hp : packOf (mkS sb (A env.pl 0x14bc) r sp ps m v) = e := by
      unfold packOf; rw [hr0, hr2, ← he, h0]
    simp only [withData, putErrorSpec, Spec.allowOomWhen, hfr, hp, frame, stackFrame, mkS_sp, Lent,
      sepConj_assoc, emp_sepConj]
  · intro sf hout hst
    rcases hout with ⟨⟨_, _, hr⟩, _⟩ | ⟨hs, _⟩ | ⟨c, hs, _⟩ | ⟨hs, ho⟩
    · exact absurd hr hst
    · rename_i h
      exact (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ (SepProp.emp ∗ F) from h)).1.elim
    · rename_i h
      exact (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ (SepProp.emp ∗ F) from h)).1.elim
    · have ho' : sf.mem ⊨ ⌜q = none⌝ ∗ (SepProp.emp ∗ F) := ho
      rw [sat_pure_sep, emp_sepConj] at ho'
      exact hoom ho'.1 sf hs ho'.2

/-- A call of `memset(p, 0, n)` at the hook's address. -/
theorem call_memset {env : LibEnv} (hE : EnvOk cpu env ex) (p : BitVec 64) (n : Nat)
    {sb : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hC : (P env.pl ex).CodeLoaded m)
    (h0 : r 0#5 = p) (h1 : r 1#5 = 0#64) (h2 : (r 2#5).toNat = n)
    (hm : m ⊨ memRegion p n ∗ memRegion (sp - 4096#64) 4096 ∗ F)
    (hcont : ∀ sf : State, Ret (P env.pl ex) r sp v sf →
      (sf.mem ⊨ (p ↦ₛ zeros n) ∗ memRegion (sp - 4096#64) 4096 ∗ F) →
      Reach cpu (P env.pl ex) sf Q) :
    Reach cpu (P env.pl ex) (mkS sb (env.pl.ρ "memset") r sp ps m v) Q := by
  refine hook_entry (linkOk hE) extern_memset cryptoMemsetSpec (p, 0#8, n)
    (memset_hook (hooksOk hE)) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl F
    hrun hal hC ?_ ?_
  · simp only [cryptoMemsetSpec, cExtern, ProofLib.stackAt, externStack, mkS_sp]
    rw [sepConj_assoc, sat_pure_sep]
    refine ⟨⟨?_, ?_, ?_⟩, Satisfies.of_eq hm (by simp only [sepConj_assoc])⟩
    · show r 0#5 = p; exact h0
    · show ((r 1#5).truncate 32).truncate 8 = 0#8; rw [h1]; rfl
    · show (r 2#5).toNat = n; exact h2
  · intro sf hret hpost
    refine hcont sf hret ?_
    simp only [cryptoMemsetSpec, cExtern, ProofLib.stackAt, externStack, mkS_sp] at hpost
    have h' : sf.mem ⊨ ⌜sf.readReg64 .x0 = p⌝ ∗ ((p ↦ₛ List.replicate n 0#8) ∗
        memRegion (sp - 4096#64) 4096 ∗ F) := Satisfies.of_eq hpost (by simp only [sepConj_assoc])
    rw [sat_pure_sep] at h'
    exact h'.2

/-! ## Saved registers -/
/-! ## Saved registers -/
/-- The five saved registers in the frame at `S` (`S = sp - 64`), and the padding word. -/
def Saved (S : BitVec 64) (r : BitVec 5 → BitVec 64) : SepProp :=
  ((S + 16#64) ↦₆₄ r 29#5) ∗ ((S + 16#64 + 8#64) ↦₆₄ r 30#5) ∗
  ((S + 32#64) ↦₆₄ r 21#5) ∗ memRegion (S + 32#64 + 8#64) 8 ∗
  ((S + 48#64) ↦₆₄ r 20#5) ∗ ((S + 48#64 + 8#64) ↦₆₄ r 19#5)

/-- Write a pair of cells. -/
theorem stp_sat {m : Memory} {a u w x y : BitVec 64} {F : SepProp}
    (hs : m ⊨ (a ↦₆₄ u) ∗ ((a + 8#64) ↦₆₄ w) ∗ F) :
    m.canWrite a 8 = true ∧ m.canWrite (a + 8#64) 8 = true ∧
    ((m.write64 a x).write64 (a + 8#64) y ⊨ (a ↦₆₄ x) ∗ ((a + 8#64) ↦₆₄ y) ∗ F) := by
  have w1 := (sat64_read hs).2.2
  have hs' : m ⊨ ((a + 8#64) ↦₆₄ w) ∗ ((a ↦₆₄ u) ∗ F) := Satisfies.of_eq hs (by ac_rfl)
  have w2 := (sat64_read hs').2.2
  have m1 := sat64_write hs x
  have m1' : m.write64 a x ⊨ ((a + 8#64) ↦₆₄ w) ∗ ((a ↦₆₄ x) ∗ F) := Satisfies.of_eq m1 (by ac_rfl)
  have m2 := sat64_write m1' y
  exact ⟨w1, w2, Satisfies.of_eq m2 (by ac_rfl)⟩

/-- The registers after the prologue. -/
def ProRegs (r r' : BitVec 5 → BitVec 64) (S : BitVec 64) : Prop :=
  r' 19#5 = r 2#5 ∧ r' 20#5 = r 1#5 ∧ r' 21#5 = BitVec.ofNat 64 (24 * (r 2#5).toNat) ∧
  r' 29#5 = S + 16#64 ∧ KeepX [8#5, 19#5, 20#5, 21#5, 29#5] r' r

theorem split64 {m : Memory} {S : BitVec 64} {F : SepProp} (hm : m ⊨ memRegion S 64 ∗ F) :
    m ⊨ memRegion S 16 ∗ memRegion (S + 16#64) 16 ∗ memRegion (S + 32#64) 16 ∗
      memRegion (S + 48#64) 16 ∗ F := by
  have h1 := sat_split 16 48 (by omega) hm
  have h2 := sat_split (a := S + BitVec.ofNat 64 16) 16 32 (by omega)
    (Satisfies.of_eq h1 (by ac_rfl) : m ⊨ memRegion (S + BitVec.ofNat 64 16) (16 + 32) ∗
      (memRegion S 16 ∗ F))
  have h3 := sat_split (a := S + BitVec.ofNat 64 16 + BitVec.ofNat 64 16) 16 16 (by omega)
    (Satisfies.of_eq h2 (by ac_rfl) : m ⊨ memRegion (S + BitVec.ofNat 64 16 + BitVec.ofNat 64 16)
      (16 + 16) ∗ (memRegion (S + BitVec.ofNat 64 16) 16 ∗ memRegion S 16 ∗ F))
  have e2 : S + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 = S + 32#64 := by
    rw [BitVec.add_assoc]; rfl
  have e3 : S + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 = S + 48#64 := by
    rw [e2, BitVec.add_assoc]; rfl
  rw [e3, e2] at h3
  exact Satisfies.of_eq h3 (by ac_rfl)

theorem merge64 {m : Memory} {S : BitVec 64} {F : SepProp}
    (hm : m ⊨ memRegion S 16 ∗ memRegion (S + 16#64) 16 ∗ memRegion (S + 32#64) 16 ∗
      memRegion (S + 48#64) 16 ∗ F) : m ⊨ memRegion S 64 ∗ F := by
  have e2 : S + 16#64 + BitVec.ofNat 64 16 = S + 32#64 := by rw [BitVec.add_assoc]; rfl
  have e3 : S + 32#64 + BitVec.ofNat 64 16 = S + 48#64 := by rw [BitVec.add_assoc]; rfl
  have h2 := sat_merge (a := S + 32#64) (b := S + 48#64) (n := 16) (k := 16) e3.symm (by omega)
    (by omega) (Satisfies.of_eq hm (by ac_rfl) : m ⊨ memRegion (S + 32#64) 16 ∗
      memRegion (S + 48#64) 16 ∗ (memRegion S 16 ∗ memRegion (S + 16#64) 16 ∗ F))
  have h3 := sat_merge (a := S + 16#64) (b := S + 32#64) (n := 16) (k := 32) e2.symm (by omega)
    (by omega) (Satisfies.of_eq h2 (by ac_rfl) : m ⊨ memRegion (S + 16#64) 16 ∗
      memRegion (S + 32#64) (16 + 16) ∗ (memRegion S 16 ∗ F))
  exact sat_merge (a := S) (b := S + 16#64) (n := 16) (k := 48) rfl (by omega) (by omega)
    (Satisfies.of_eq h3 (by ac_rfl) : m ⊨ memRegion S 16 ∗ memRegion (S + 16#64) (16 + 32) ∗ F)

theorem cell_pad_region {m : Memory} {a v : BitVec 64} {F : SepProp}
    (hm : m ⊨ (a ↦₆₄ v) ∗ memRegion (a + 8#64) 8 ∗ F) : m ⊨ memRegion a 16 ∗ F := by
  have h1 := sat_cell_region hm
  exact sat_merge (n := 8) (k := 8) rfl (by omega) (by omega) h1

theorem saved_region {m : Memory} {S : BitVec 64} {r : BitVec 5 → BitVec 64} {F : SepProp}
    (hm : m ⊨ Saved S r ∗ memRegion S 16 ∗ F) : m ⊨ memRegion S 64 ∗ F := by
  unfold Saved at hm
  have a1 := sat_cells2_region (Satisfies.of_eq hm (by ac_rfl) : m ⊨ ((S + 16#64) ↦₆₄ r 29#5) ∗
    ((S + 16#64 + 8#64) ↦₆₄ r 30#5) ∗ (((S + 32#64) ↦₆₄ r 21#5) ∗ memRegion (S + 32#64 + 8#64) 8 ∗
    ((S + 48#64) ↦₆₄ r 20#5) ∗ ((S + 48#64 + 8#64) ↦₆₄ r 19#5) ∗ memRegion S 16 ∗ F))
  have a2 := cell_pad_region (Satisfies.of_eq a1 (by ac_rfl) : m ⊨ ((S + 32#64) ↦₆₄ r 21#5) ∗
    memRegion (S + 32#64 + 8#64) 8 ∗ (memRegion (S + 16#64) 16 ∗
    ((S + 48#64) ↦₆₄ r 20#5) ∗ ((S + 48#64 + 8#64) ↦₆₄ r 19#5) ∗ memRegion S 16 ∗ F))
  have a3 := sat_cells2_region (Satisfies.of_eq a2 (by ac_rfl) : m ⊨ ((S + 48#64) ↦₆₄ r 20#5) ∗
    ((S + 48#64 + 8#64) ↦₆₄ r 19#5) ∗ (memRegion (S + 32#64) 16 ∗ memRegion (S + 16#64) 16 ∗
    memRegion S 16 ∗ F))
  exact merge64 (Satisfies.of_eq a3 (by ac_rfl))

theorem ofNat24 (x : BitVec 64) : (x + x <<< 1) <<< 3 = BitVec.ofNat 64 (24 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- The prologue, indices 0–8. -/
theorem prologue (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {v : BitVec 5 → BitVec 128} {F : SepProp} {Q : State → Prop}
    (hal : sp &&& 0b1111#64 = 0#64) (hm : m ⊨ memRegion (sp - 64#64) 64 ∗ F)
    (hk : ∀ (m' : Memory) (r' : BitVec 5 → BitVec 64), (P pl ex).CodeLoaded m' →
      (m' ⊨ Saved (sp - 64#64) r ∗ memRegion (sp - 64#64) 16 ∗ F) → ProRegs r r' (sp - 64#64) →
      Reach cpu (P pl ex) (St pl s0 7812 r' (sp - 64#64) ps m' v) Q) :
    Reach cpu (P pl ex) (St pl s0 7776 r sp ps m v) Q := by
  have hal' : (sp - 64#64) &&& 0b1111#64 = 0#64 := align_sub sp 64 (by decide) (by decide) hal
  generalize hS : sp - 64#64 = S at hm hk hal'
  have m1 := split64 hm
  obtain ⟨a0, a1, m2⟩ := sat_cells2 (Satisfies.of_eq m1 (by ac_rfl) : m ⊨ memRegion (S + 32#64) 16 ∗
    (memRegion S 16 ∗ memRegion (S + 16#64) 16 ∗ memRegion (S + 48#64) 16 ∗ F))
  obtain ⟨b0, b1, m3⟩ := sat_cells2 (Satisfies.of_eq m2 (by ac_rfl) : m ⊨ memRegion (S + 48#64) 16 ∗
    (((S + 32#64) ↦₆₄ a0) ∗ ((S + 32#64 + 8#64) ↦₆₄ a1) ∗ memRegion S 16 ∗
      memRegion (S + 16#64) 16 ∗ F))
  obtain ⟨d0, d1, m5⟩ := sat_cells2 (Satisfies.of_eq m3 (by ac_rfl) : m ⊨ memRegion (S + 16#64) 16 ∗
    (((S + 48#64) ↦₆₄ b0) ∗ ((S + 48#64 + 8#64) ↦₆₄ b1) ∗ ((S + 32#64) ↦₆₄ a0) ∗
      ((S + 32#64 + 8#64) ↦₆₄ a1) ∗ memRegion S 16 ∗ F))
  -- 0: sub sp, sp, #64
  refine go hP hrun hC sl_O 0 _ (by rfl) (ex_sub_sp 0x040#12) ?_
  rw [A4, show (0x040#12 : BitVec 12).zeroExtend 64 = 64#64 from rfl, hS]
  -- 1: add x8, x2, x2, lsl #1
  refine go hP hrun hC sl_O 1 _ (by rfl)
    (ex_add_shift 8#5 2#5 2#5 (by decide) (by decide) (by decide) .LSL 1) ?_
  rw [A4]
  -- 2: str x21, [sp, #32]
  have w1 := (sat64_read (Satisfies.of_eq m5 (by ac_rfl) : m ⊨ ((S + 32#64) ↦₆₄ a0) ∗
    (((S + 16#64) ↦₆₄ d0) ∗ ((S + 16#64 + 8#64) ↦₆₄ d1) ∗ ((S + 48#64) ↦₆₄ b0) ∗
      ((S + 48#64 + 8#64) ↦₆₄ b1) ∗ ((S + 32#64 + 8#64) ↦₆₄ a1) ∗ memRegion S 16 ∗ F))).2.2
  have n1 := sat64_write (Satisfies.of_eq m5 (by ac_rfl) : m ⊨ ((S + 32#64) ↦₆₄ a0) ∗
    (((S + 16#64) ↦₆₄ d0) ∗ ((S + 16#64 + 8#64) ↦₆₄ d1) ∗ ((S + 48#64) ↦₆₄ b0) ∗
      ((S + 48#64 + 8#64) ↦₆₄ b1) ∗ ((S + 32#64 + 8#64) ↦₆₄ a1) ∗ memRegion S 16 ∗ F))
    (r 21#5)
  refine goC hP hrun hC sl_O 2 _ (by rfl)
    (ex_str64_sp 21#5 (by decide) 32#64 hal' w1) (fun hC2 => ?_)
  simp only [upd_apply, BitVec.reduceEq, if_false] at hC2 ⊢
  rw [A4]
  generalize m.write64 (S + 32#64) (r 21#5) = M2 at n1 hC2 ⊢
  -- 3: stp x20, x19, [sp, #48]
  obtain ⟨w1, w2, n2⟩ := stp_sat (x := r 20#5) (y := r 19#5)
    (Satisfies.of_eq n1 (by ac_rfl) : M2 ⊨ ((S + 48#64) ↦₆₄ b0) ∗ ((S + 48#64 + 8#64) ↦₆₄ b1) ∗
      (((S + 32#64) ↦₆₄ r 21#5) ∗ ((S + 32#64 + 8#64) ↦₆₄ a1) ∗
        ((S + 16#64) ↦₆₄ d0) ∗ ((S + 16#64 + 8#64) ↦₆₄ d1) ∗ memRegion S 16 ∗ F))
  refine goC hP hrun hC2 sl_O 3 _ (by rfl)
    (ex_stp64_sp 20#5 19#5 (by decide) (by decide) 48#64 hal' w1 w2) (fun hC3 => ?_)
  simp only [upd_apply, BitVec.reduceEq, if_false] at hC3 ⊢
  rw [A4]
  generalize (M2.write64 (S + 48#64) (r 20#5)).write64 (S + 48#64 + 8#64) (r 19#5) = M3 at n2 hC3 ⊢
  -- 4, 5: mov x19, x2; mov x20, x1
  refine go hP hrun hC3 sl_O 4 _ (by rfl) (ex_mov 19#5 2#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC3 sl_O 5 _ (by rfl) (ex_mov 20#5 1#5 (by decide) (by decide)) ?_
  rw [A4]
  -- 6: lsl x21, x8, #3
  refine go hP hrun hC3 sl_O 6 _ (by rfl) (ex_bitfield .UBFM 21#5 8#5 (by decide) (by decide) 61 60) ?_
  rw [A4, lsl3']
  -- 7: stp x29, x30, [sp, #16]
  obtain ⟨w1, w2, n4⟩ := stp_sat (x := r 29#5) (y := r 30#5)
    (Satisfies.of_eq n2 (by ac_rfl) : M3 ⊨ ((S + 16#64) ↦₆₄ d0) ∗ ((S + 16#64 + 8#64) ↦₆₄ d1) ∗
      (((S + 48#64) ↦₆₄ r 20#5) ∗ ((S + 48#64 + 8#64) ↦₆₄ r 19#5) ∗
        ((S + 32#64) ↦₆₄ r 21#5) ∗ ((S + 32#64 + 8#64) ↦₆₄ a1) ∗ memRegion S 16 ∗ F))
  refine goC hP hrun hC3 sl_O 7 _ (by rfl)
    (ex_stp64_sp 29#5 30#5 (by decide) (by decide) 16#64 hal' w1 w2) (fun hC5 => ?_)
  simp only [upd_apply, BitVec.reduceEq, if_false] at hC5 ⊢
  rw [A4]
  generalize (M3.write64 (S + 16#64) (r 29#5)).write64 (S + 16#64 + 8#64) (r 30#5) = M5 at n4 hC5 ⊢
  -- 8: add x29, sp, #16
  refine go hP hrun hC5 sl_O 8 _ (by rfl) (ex_add_gpr_sp 29#5 (by decide) 0x010#12) ?_
  rw [A4]
  have n5 := sat_cell_region (Satisfies.of_eq n4 (by ac_rfl) : M5 ⊨ ((S + 32#64 + 8#64) ↦₆₄ a1) ∗
    (((S + 16#64) ↦₆₄ r 29#5) ∗ ((S + 16#64 + 8#64) ↦₆₄ r 30#5) ∗
      ((S + 48#64) ↦₆₄ r 20#5) ∗ ((S + 48#64 + 8#64) ↦₆₄ r 19#5) ∗
      ((S + 32#64) ↦₆₄ r 21#5) ∗ memRegion S 16 ∗ F))
  refine hk M5 _ hC5 (by unfold Saved; exact Satisfies.of_eq n5 (by ac_rfl)) ?_
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, ↓reduceIte]
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, ↓reduceIte]
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, ↓reduceIte, shift64]
    exact ofNat24 _
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, ↓reduceIte]; rfl
  · refine KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide)
      (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.refl _ _)))))

theorem pop2 {m : Memory} {a v w : BitVec 64} {F : SepProp}
    (hm : m ⊨ (a ↦₆₄ v) ∗ ((a + 8#64) ↦₆₄ w) ∗ F) :
    m.read64 a = v ∧ m.canRead a 8 = true ∧ m.read64 (a + 8#64) = w ∧
      m.canRead (a + 8#64) 8 = true := by
  have h' : m ⊨ ((a + 8#64) ↦₆₄ w) ∗ ((a ↦₆₄ v) ∗ F) := Satisfies.of_eq hm (by ac_rfl)
  exact ⟨(sat64_read hm).1, (sat64_read hm).2.1, (sat64_read h').1, (sat64_read h').2.1⟩

/-- The epilogue, indices 57–61: the saved registers back, `sp` up, `ret`. -/
theorem epilogue (hP : bsslAeadLib.Placeable pl) {s1 : State} (hrun : s1.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {r r0 : BitVec 5 → BitVec 64} {S : BitVec 64}
    {ps : PState} {v : BitVec 5 → BitVec 128} {F : SepProp} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (hm : m ⊨ Saved S r0 ∗ F)
    (h22 : ∀ k : BitVec 5, 22 ≤ k.toNat → k.toNat < 29 → r k = r0 k)
    (hQ : ∀ r' : BitVec 5 → BitVec 64, r' 0#5 = r 0#5 →
      (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 31 → r' k = r0 k) →
      Q (mkS s1 (r0 30#5) r' (S + 64#64) ps m v)) :
    Reach cpu (P pl ex) (St pl s1 8004 r S ps m v) Q := by
  unfold Saved at hm
  obtain ⟨x20, c20, x19, c19⟩ := pop2 (Satisfies.of_eq hm (by ac_rfl) : m ⊨ ((S + 48#64) ↦₆₄ r0 20#5) ∗
    ((S + 48#64 + 8#64) ↦₆₄ r0 19#5) ∗ (((S + 16#64) ↦₆₄ r0 29#5) ∗ ((S + 16#64 + 8#64) ↦₆₄ r0 30#5) ∗
    ((S + 32#64) ↦₆₄ r0 21#5) ∗ memRegion (S + 32#64 + 8#64) 8 ∗ F))
  obtain ⟨x29, c29, x30, c30⟩ := pop2 (Satisfies.of_eq hm (by ac_rfl) : m ⊨ ((S + 16#64) ↦₆₄ r0 29#5) ∗
    ((S + 16#64 + 8#64) ↦₆₄ r0 30#5) ∗ (((S + 48#64) ↦₆₄ r0 20#5) ∗ ((S + 48#64 + 8#64) ↦₆₄ r0 19#5) ∗
    ((S + 32#64) ↦₆₄ r0 21#5) ∗ memRegion (S + 32#64 + 8#64) 8 ∗ F))
  have x21 := sat64_read (Satisfies.of_eq hm (by ac_rfl) : m ⊨ ((S + 32#64) ↦₆₄ r0 21#5) ∗
    (((S + 16#64) ↦₆₄ r0 29#5) ∗ ((S + 16#64 + 8#64) ↦₆₄ r0 30#5) ∗
    ((S + 48#64) ↦₆₄ r0 20#5) ∗ ((S + 48#64 + 8#64) ↦₆₄ r0 19#5) ∗
    memRegion (S + 32#64 + 8#64) 8 ∗ F))
  refine go hP hrun hC sl_O 57 _ (by rfl)
    (ex_ldp64_sp 20#5 19#5 (by decide) (by decide) 48#64 hal c20 c19) ?_
  rw [A4, x20, x19]
  refine go hP hrun hC sl_O 58 _ (by rfl) (ex_ldr64_sp 21#5 (by decide) 32#64 hal x21.2.1) ?_
  rw [A4, x21.1]
  refine go hP hrun hC sl_O 59 _ (by rfl)
    (ex_ldp64_sp 29#5 30#5 (by decide) (by decide) 16#64 hal c29 c30) ?_
  rw [A4, x29, x30]
  refine go hP hrun hC sl_O 60 _ (by rfl) (ex_add_sp 0x040#12) ?_
  rw [A4, show (0x040#12 : BitVec 12).zeroExtend 64 = 64#64 from rfl]
  refine go hP hrun hC sl_O 61 _ (by rfl) ex_ret ?_
  rw [upd_same]
  refine Reach.done (hQ _ (by simp [upd]) ?_)
  intro k h1 h2
  have hk : k = BitVec.ofNat 5 k.toNat := by simp
  generalize hj : k.toNat = j at hk h1 h2
  subst hk
  interval_cases j <;> first | (simp [upd]; done) | (simp [upd]; exact h22 _ (by decide) (by decide))

end ChachaPolyPubfam.Open.PartE
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartE
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
/-! # Part E: the zeroing path of `EVP_AEAD_CTX_openv_detached` (indices 44–56)

For each iovec with a nonzero length, `memset(out, 0, len)`; then `w0 := 0`. The outputs are given as the
list `zs` of (address, length) and owned as regions. -/
/-- The output regions before. -/
def ZPre (zs : List (BitVec 64 × Nat)) : SepProp := sepAll (zs.map fun z => memRegion z.1 z.2)

/-- The output regions zeroed. -/
def ZPost (zs : List (BitVec 64 × Nat)) : SepProp := sepAll (zs.map fun z => z.1 ↦ₛ zeros z.2)

theorem sepAll_cons2 (p : SepProp) (ps : List SepProp) : sepAll (p :: ps) = p ∗ sepAll ps := by
  cases ps with
  | nil => simp only [sepAll]; rw [sepConj_emp]
  | cons q qs => rfl

theorem sepAll_append (l1 l2 : List SepProp) : sepAll (l1 ++ l2) = sepAll l1 ∗ sepAll l2 := by
  induction l1 with
  | nil => simp only [List.nil_append, sepAll]; rw [emp_sepConj]
  | cons p ps ih => rw [List.cons_append, sepAll_cons2, sepAll_cons2, ih, sepConj_assoc]

theorem zpre_drop (zs : List (BitVec 64 × Nat)) (i : Nat) (hi : i < zs.length) :
    ZPre (zs.drop i) = memRegion zs[i].1 zs[i].2 ∗ ZPre (zs.drop (i + 1)) := by
  unfold ZPre
  rw [List.drop_eq_getElem_cons hi, List.map_cons, sepAll_cons2]

theorem zpost_take (zs : List (BitVec 64 × Nat)) (i : Nat) (hi : i < zs.length) :
    ZPost (zs.take (i + 1)) = ZPost (zs.take i) ∗ (zs[i].1 ↦ₛ zeros zs[i].2) := by
  unfold ZPost
  rw [List.take_succ_eq_append_getElem hi, List.map_append, sepAll_append]
  simp only [List.map_cons, List.map_nil, sepAll]

theorem region0 {m : Memory} {a : BitVec 64} {F : SepProp} (h : m ⊨ memRegion a 0 ∗ F) :
    m ⊨ (a ↦ₛ zeros 0) ∗ F := by
  obtain ⟨bs, hl, h⟩ := sat_region_bytes (by omega) h
  rw [List.length_eq_zero_iff.mp hl] at h
  exact h

/-- Vector registers `8`–`15` (low halves) as in `v0`. -/
def VK (v v0 : BitVec 5 → BitVec 128) : Prop :=
  ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v k).truncate 64 = (v0 k).truncate 64

theorem VK.refl (v : BitVec 5 → BitVec 128) : VK v v := fun _ _ _ => rfl

theorem VK.trans {v1 v2 v3 : BitVec 5 → BitVec 128} (h1 : VK v1 v2) (h2 : VK v2 v3) : VK v1 v3 :=
  fun k a b => (h1 k a b).trans (h2 k a b)

/-- Registers `19`–`29` other than `19`, `21` as in `r0`. -/
def KR (r r0 : BitVec 5 → BitVec 64) : Prop :=
  ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → k ≠ 19#5 → k ≠ 21#5 → r k = r0 k

theorem KR.refl (r : BitVec 5 → BitVec 64) : KR r r := fun _ _ _ _ _ => rfl

theorem KR.trans {r1 r2 r3 : BitVec 5 → BitVec 64} (h1 : KR r1 r2) (h2 : KR r2 r3) : KR r1 r3 :=
  fun k a b c d => (h1 k a b c d).trans (h2 k a b c d)

theorem KR.upd_low {r r0 : BitVec 5 → BitVec 64} {i : BitVec 5} (x : BitVec 64) (hi : i.toNat < 19)
    (h : KR r r0) : KR (upd r i x) r0 := by
  intro k a b c d
  have : k ≠ i := by rintro rfl; omega
  rw [upd_ne _ _ this]; exact h k a b c d

theorem KR.upd_19 {r r0 : BitVec 5 → BitVec 64} (x : BitVec 64) (h : KR r r0) : KR (upd r 19#5 x) r0 := by
  intro k a b c d
  rw [upd_ne _ _ c]; exact h k a b c d

theorem KR.upd_21 {r r0 : BitVec 5 → BitVec 64} (x : BitVec 64) (h : KR r r0) : KR (upd r 21#5 x) r0 := by
  intro k a b c d
  rw [upd_ne _ _ d]; exact h k a b c d

theorem KR.upd_30 {r r0 : BitVec 5 → BitVec 64} (x : BitVec 64) (h : KR r r0) : KR (upd r 30#5 x) r0 := by
  intro k a b c d
  have : k ≠ 30#5 := by rintro rfl; simp at b
  rw [upd_ne _ _ this]; exact h k a b c d

theorem KR.of_ret {p : Program} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {v : BitVec 5 → BitVec 128}
    {sf : State} (h : Ret p r sp v sf) : KR sf.regs.regs r :=
  fun k a b _ _ => h.kept k a b

theorem VK.of_ret {p : Program} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {v : BitVec 5 → BitVec 128}
    {sf : State} (h : Ret p r sp v sf) : VK sf.vregs.regs v :=
  fun k a b => h.vkept k a b

/-- Index 56: `w0 := 0`, on to the epilogue. -/
theorem zero_end {env : LibEnv} (hP : bsslAeadLib.Placeable env.pl) {s1 : State}
    (hrun : s1.status = .Running) {m : Memory} (hC : (P env.pl ex).CodeLoaded m)
    {r : BitVec 5 → BitVec 64} {S : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop}
    (hk : Reach cpu (P env.pl ex) (St env.pl s1 8004 (upd r 0#5 0#64) S ps m v) Q) :
    Reach cpu (P env.pl ex) (St env.pl s1 8000 r S ps m v) Q := by
  refine go hP hrun hC sl_O 56 _ (by rfl) (ex_mov_wzr 0#5 (by decide)) ?_
  rw [A4]
  exact hk

/-- What the iovec array gives at every memory satisfying the frame `F`. -/
def ZReads (F : SepProp) (iv : BitVec 64) (zs : List (BitVec 64 × Nat)) : Prop :=
  ∀ (M : Memory) (X : SepProp), (M ⊨ X ∗ F) → ∀ i (hi : i < zs.length),
    M.canRead (iv + BitVec.ofNat 64 (24 * i)) 8 = true ∧
    M.read64 (iv + BitVec.ofNat 64 (24 * i)) = zs[i].1 ∧
    M.canRead (iv + BitVec.ofNat 64 (24 * i + 16)) 8 = true ∧
    M.read64 (iv + BitVec.ofNat 64 (24 * i + 16)) = BitVec.ofNat 64 zs[i].2

/-- The rest owned beside the iovec outputs: `memset`'s stack. -/
abbrev ZT (S : BitVec 64) : SepProp :=
  memRegion (S - 4096#64) 4096

/-- The goal after the zeroing path, before the epilogue. -/
abbrev ZK (env : LibEnv) (S : BitVec 64) (zs : List (BitVec 64 × Nat))
    (F : SepProp) (r0 : BitVec 5 → BitVec 64) (v0 : BitVec 5 → BitVec 128) (Q : State → Prop) : Prop :=
  ∀ (s2 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
    (v' : BitVec 5 → BitVec 128), s2.status = .Running → (P env.pl ex).CodeLoaded m' →
    (m' ⊨ ZPost zs ∗ memRegion (S - 4096#64) 4096 ∗ F) →
    r' 0#5 = 0#64 → KR r' r0 → VK v' v0 → Reach cpu (P env.pl ex) (St env.pl s2 8004 r' S ps' m' v') Q

/-- The iteration owed from the next iovec. -/
abbrev ZNext (env : LibEnv) (S iv : BitVec 64) (zs : List (BitVec 64 × Nat))
    (F : SepProp) (r0 : BitVec 5 → BitVec 64) (v0 : BitVec 5 → BitVec 128) (Q : State → Prop)
    (j i : Nat) : Prop :=
  ∀ j', j = j' + 1 → ∀ (s1 : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128), s1.status = .Running → (P env.pl ex).CodeLoaded m →
    r 19#5 = iv + BitVec.ofNat 64 (24 * (i + 1) + 16) → r 21#5 = BitVec.ofNat 64 (24 * (j' + 1)) →
    KR r r0 → VK v v0 →
    (m ⊨ ZPost (zs.take (i + 1)) ∗ ZPre (zs.drop (i + 1)) ∗ ZT S ∗ F) →
    Reach cpu (P env.pl ex) (St env.pl s1 7976 r S ps m v) Q

theorem zero_next {env : LibEnv} (hE : EnvOk cpu env ex) {S iv : BitVec 64}
    {zs : List (BitVec 64 × Nat)} {F : SepProp} {r0 : BitVec 5 → BitVec 64}
    {v0 : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (hL : 24 * zs.length < 2 ^ 64)
    (hk : ZK (ex := ex) (cpu := cpu) env S zs F r0 v0 Q)
    (j i : Nat) {s1 : State} (hrun : s1.status = .Running) {m : Memory}
    (hC : (P env.pl ex).CodeLoaded m) {r : BitVec 5 → BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} (hij : i + (j + 1) = zs.length)
    (h19 : r 19#5 = iv + BitVec.ofNat 64 (24 * i + 16)) (h21 : r 21#5 = BitVec.ofNat 64 (24 * (j + 1)))
    (kr : KR r r0) (vk : VK v v0)
    (hm : m ⊨ ZPost (zs.take (i + 1)) ∗ ZPre (zs.drop (i + 1)) ∗ ZT S ∗ F)
    (next : ZNext (ex := ex) (cpu := cpu) env S iv zs F r0 v0 Q j i) :
    Reach cpu (P env.pl ex) (St env.pl s1 7964 r S ps m v) Q := by
  have hP := placeable hE
  refine go hP hrun hC sl_O 47 _ (by rfl) (ex_subs_imm 21#5 21#5 (by decide) (by decide) 0x018#12) ?_
  rw [A4]
  refine go hP hrun hC sl_O 48 _ (by rfl) (ex_add_imm 19#5 19#5 (by decide) (by decide) 0x018#12) ?_
  rw [A4]
  refine go hP hrun hC sl_O 49 _ (by rfl) (ex_bcond .EQ _) ?_
  rw [eq_sub, h21]
  cases j with
  | zero =>
    rw [if_pos (by decide), Abr env.pl 7972 8000 _ (by decide)]
    have e1 : zs.take (i + 1) = zs := List.take_of_length_le (by omega)
    have e2 : zs.drop (i + 1) = [] := List.drop_of_length_le (by omega)
    rw [e1, e2] at hm
    have hm' : m ⊨ ZPost zs ∗ memRegion (S - 4096#64) 4096 ∗ F := by
      unfold ZPre at hm
      simp only [List.map_nil, sepAll] at hm
      rw [emp_sepConj] at hm
      exact Satisfies.of_eq hm (by simp only [ZT])
    refine zero_end hP hrun hC ?_
    exact hk s1 _ _ _ _ hrun hC hm' (by simp [upd])
      (KR.upd_low _ (by decide) (KR.upd_19 _ (KR.upd_21 _ kr))) vk
  | succ j' =>
    rw [if_neg (by
      simp only [decide_eq_true_eq]
      exact (ofNat_ne_k (j' + 1) 24 (by omega) (by decide) (by decide)).2 (by omega)), A4]
    refine next j' rfl s1 _ _ _ v hrun hC ?_ ?_ (KR.upd_19 _ (KR.upd_21 _ kr)) vk hm
    · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]
      rw [h19, BitVec.add_assoc, show (BitVec.zeroExtend 64 0x018#12 : BitVec 64) = BitVec.ofNat 64 24
        from rfl, ← BitVec.ofNat_add]
      congr 2
    · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]
      rw [ofNat_mul_sub (j' + 1) 24 (by omega) (by decide)]

theorem zero_step {env : LibEnv} (hE : EnvOk cpu env ex) {S iv : BitVec 64}
    {zs : List (BitVec 64 × Nat)} {F : SepProp} {r0 : BitVec 5 → BitVec 64}
    {v0 : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (hL : 24 * zs.length < 2 ^ 64)
    (hlen : ∀ i (hi : i < zs.length), zs[i].2 < 2 ^ 64) (hrd : ZReads F iv zs)
    (hk : ZK (ex := ex) (cpu := cpu) env S zs F r0 v0 Q)
    (j i : Nat) {s1 : State} (hrun : s1.status = .Running) {m : Memory}
    (hC : (P env.pl ex).CodeLoaded m) {r : BitVec 5 → BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} (hij : i + (j + 1) = zs.length)
    (h19 : r 19#5 = iv + BitVec.ofNat 64 (24 * i + 16)) (h21 : r 21#5 = BitVec.ofNat 64 (24 * (j + 1)))
    (kr : KR r r0) (vk : VK v v0)
    (hm : m ⊨ ZPost (zs.take i) ∗ ZPre (zs.drop i) ∗ ZT S ∗ F)
    (next : ZNext (ex := ex) (cpu := cpu) env S iv zs F r0 v0 Q j i) :
    Reach cpu (P env.pl ex) (St env.pl s1 7976 r S ps m v) Q := by
  have hP := placeable hE
  have hi : i < zs.length := by omega
  rw [zpre_drop zs i hi] at hm
  obtain ⟨c0, x0, c2, x2⟩ := hrd m _ (Satisfies.of_eq hm (by ac_rfl)) i hi
  refine go hP hrun hC sl_O 50 _ (by rfl)
    (ex_ldr64_gpr 2#5 19#5 (by decide) (by decide) 0#64 (by rw [BitVec.add_zero, h19]; exact c2)) ?_
  rw [A4, BitVec.add_zero, h19, x2]
  refine go hP hrun hC sl_O 51 _ (by rfl) (ex_cbz 2#5 (by decide) 0xfffffffffffffff0#64) ?_
  have hl := hlen i hi
  by_cases h0 : zs[i].2 = 0
  · rw [if_pos (by simp [upd, h0]), Abr env.pl 7980 7964 _ (by decide)]
    have hm1 : m ⊨ memRegion zs[i].1 0 ∗ (ZPost (zs.take i) ∗ ZPre (zs.drop (i + 1)) ∗
        ZT S ∗ F) := by
      rw [← h0]; exact Satisfies.of_eq hm (by ac_rfl)
    have hm2 := region0 hm1
    rw [← h0] at hm2
    refine zero_next hE hal hL hk j i (iv := iv) hrun hC hij ?_ ?_
      (KR.upd_low _ (by decide) kr) vk ?_ next
    · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]; exact h19
    · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]; exact h21
    · rw [zpost_take zs i hi]; exact Satisfies.of_eq hm2 (by ac_rfl)
  rw [if_neg (by
    simp only [upd_apply, ↓reduceIte]; intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl] at this
    exact h0 (by simpa using this)), A4]
  have a0 : r 19#5 + 0xfffffffffffffff0#64 = iv + BitVec.ofNat 64 (24 * i) := by
    rw [h19]; exact addr_m16 iv _
  refine go hP hrun hC sl_O 52 _ (by rfl)
    (ex_ldur64 0#5 19#5 (by decide) (by decide) 0xfffffffffffffff0#64
      (by simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]; rw [a0]; exact c0)) ?_
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]
  rw [a0, x0]
  refine go hP hrun hC sl_O 53 _ (by rfl) (ex_mov_wzr 1#5 (by decide)) ?_
  rw [A4]
  refine go_hook hP hrun hC sl_O 54 7992 "memset" (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  refine call_memset hE zs[i].1 zs[i].2 (ZPost (zs.take i) ∗ ZPre (zs.drop (i + 1)) ∗
      F) hrun hal hC (by simp [upd])
    (by simp [upd]) (by simp [upd]; exact hl)
    (Satisfies.of_eq hm (by simp only [ZT]; ac_rfl)) (fun sf hret hpost => ?_)
  refine Reach.congr (mkS_of_ret hret (pc := A env.pl 7996) (by simp [upd])) ?_
  have hrun2 := hret.running
  have hC2 := hret.code
  refine go hP hrun2 hC2 sl_O 55 _ (by rfl) (ex_b _) ?_
  rw [Abr env.pl 7996 7964 _ (by decide)]
  refine zero_next hE hal hL hk j i (iv := iv) hrun2 hC2 hij ?_ ?_ ?_
    (VK.trans (VK.of_ret hret) vk) ?_ next
  · rw [hret.kept 19#5 (by decide) (by decide)]; simp [upd, h19]
  · rw [hret.kept 21#5 (by decide) (by decide)]; simp [upd, h21]
  · exact KR.trans (KR.of_ret hret) (KR.upd_30 _ (KR.upd_low _ (by decide) (KR.upd_low _ (by decide)
      (KR.upd_low _ (by decide) kr))))
  · rw [zpost_take zs i hi]; exact Satisfies.of_eq hpost (by simp only [ZT]; ac_rfl)

theorem zero_loop {env : LibEnv} (hE : EnvOk cpu env ex) {S iv : BitVec 64}
    {zs : List (BitVec 64 × Nat)} {F : SepProp} {r0 : BitVec 5 → BitVec 64}
    {v0 : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (hL : 24 * zs.length < 2 ^ 64)
    (hlen : ∀ i (hi : i < zs.length), zs[i].2 < 2 ^ 64) (hrd : ZReads F iv zs)
    (hk : ZK (ex := ex) (cpu := cpu) env S zs F r0 v0 Q) :
    ∀ (j i : Nat) (s1 : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
      (v : BitVec 5 → BitVec 128), s1.status = .Running → (P env.pl ex).CodeLoaded m →
      i + (j + 1) = zs.length →
      r 19#5 = iv + BitVec.ofNat 64 (24 * i + 16) → r 21#5 = BitVec.ofNat 64 (24 * (j + 1)) →
      KR r r0 → VK v v0 → (m ⊨ ZPost (zs.take i) ∗ ZPre (zs.drop i) ∗ ZT S ∗ F) →
      Reach cpu (P env.pl ex) (St env.pl s1 7976 r S ps m v) Q := by
  intro j
  induction j with
  | zero =>
    intro i s1 r ps m v hrun hC hij h19 h21 kr vk hm
    exact zero_step hE hal hL hlen hrd hk 0 i hrun hC hij h19 h21 kr vk hm
      (fun j' e => absurd e (by omega))
  | succ j ih =>
    intro i s1 r ps m v hrun hC hij h19 h21 kr vk hm
    refine zero_step hE hal hL hlen hrd hk (j + 1) i hrun hC hij h19 h21 kr vk hm ?_
    intro j' e s2 r2 ps2 m2 v2 hr2 hC2 h19' h21' kr2 vk2 hm2
    have : j' = j := by omega
    subst this
    exact ih (i + 1) s2 r2 ps2 m2 v2 hr2 hC2 (by omega) h19' h21' kr2 vk2 hm2

/-- The zeroing loop from index 45, the iovec list nonempty (also the method's failure path). -/
theorem zero_from45 {env : LibEnv} (hE : EnvOk cpu env ex) {S iv : BitVec 64}
    {zs : List (BitVec 64 × Nat)} {F : SepProp} {r0 : BitVec 5 → BitVec 64}
    {v0 : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (hL : 24 * zs.length < 2 ^ 64)
    (hlen : ∀ i (hi : i < zs.length), zs[i].2 < 2 ^ 64) (hrd : ZReads F iv zs)
    (hk : ZK (ex := ex) (cpu := cpu) env S zs F r0 v0 Q)
    {s1 : State} (hrun : s1.status = .Running) {m : Memory}
    (hC : (P env.pl ex).CodeLoaded m) {r : BitVec 5 → BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128}
    (hz : zs.length ≠ 0) (h20 : r 20#5 = iv)
    (h21 : r 21#5 = BitVec.ofNat 64 (24 * zs.length))
    (kr : KR r r0) (vk : VK v v0) (hm : m ⊨ ZPre zs ∗ ZT S ∗ F) :
    Reach cpu (P env.pl ex) (St env.pl s1 7956 r S ps m v) Q := by
  have hP := placeable hE
  refine go hP hrun hC sl_O 45 _ (by rfl) (ex_add_imm 19#5 20#5 (by decide) (by decide) 0x010#12) ?_
  rw [A4]
  refine go hP hrun hC sl_O 46 _ (by rfl) (ex_b _) ?_
  rw [Abr env.pl 7960 7976 _ (by decide)]
  refine zero_loop hE hal hL hlen hrd hk (zs.length - 1) 0 s1 _ ps m v hrun hC
    (by omega) ?_ ?_ (KR.upd_19 _ kr) vk ?_
  · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte, h20]; rfl
  · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte, h21]
    congr 2; omega
  · unfold ZPost
    simp only [List.take_zero, List.drop_zero, List.map_nil, sepAll]
    rw [emp_sepConj]; exact hm

/-- The zeroing path from index 63, `x19` the iovec count, `x20` the array, `x21` 24 times the count. -/
theorem zero_all {env : LibEnv} (hE : EnvOk cpu env ex) {S iv : BitVec 64}
    {zs : List (BitVec 64 × Nat)} {F : SepProp} {r0 : BitVec 5 → BitVec 64}
    {v0 : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (hL : 24 * zs.length < 2 ^ 64)
    (hlen : ∀ i (hi : i < zs.length), zs[i].2 < 2 ^ 64) (hrd : ZReads F iv zs)
    (hk : ZK (ex := ex) (cpu := cpu) env S zs F r0 v0 Q)
    {s1 : State} (hrun : s1.status = .Running) {m : Memory}
    (hC : (P env.pl ex).CodeLoaded m) {r : BitVec 5 → BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128}
    (h19 : r 19#5 = BitVec.ofNat 64 zs.length) (h20 : r 20#5 = iv)
    (h21 : r 21#5 = BitVec.ofNat 64 (24 * zs.length))
    (kr : KR r r0) (vk : VK v v0) (hm : m ⊨ ZPre zs ∗ ZT S ∗ F) :
    Reach cpu (P env.pl ex) (St env.pl s1 7952 r S ps m v) Q := by
  have hP := placeable hE
  refine go hP hrun hC sl_O 44 _ (by rfl) (ex_cbz 19#5 (by decide) 0x30#64) ?_
  by_cases h0 : zs.length = 0
  · rw [if_pos (by simp [h19, h0]), Abr env.pl 7952 8000 _ (by decide)]
    have : zs = [] := List.eq_nil_of_length_eq_zero h0
    subst this
    have hm' : m ⊨ ZPost [] ∗ memRegion (S - 4096#64) 4096 ∗ F := by
      unfold ZPre at hm; unfold ZPost
      simp only [List.map_nil, sepAll] at hm ⊢
      rw [emp_sepConj] at hm; rw [emp_sepConj]
      exact Satisfies.of_eq hm (by simp only [ZT])
    refine zero_end hP hrun hC ?_
    exact hk s1 _ _ _ _ hrun hC hm' (by simp [upd]) (KR.upd_low _ (by decide) kr) vk
  rw [if_neg (by
    rw [h19]; intro he
    have := congrArg BitVec.toNat he
    rw [ofNat_toNat_lt _ (by omega)] at this
    exact h0 (by simpa using this)), A4]
  exact zero_from45 hE hal hL hlen hrd hk hrun hC h0 h20 h21 kr vk hm

/-! # Part E: the error exits of `EVP_AEAD_CTX_openv_detached`'s checks

`UNSUPPORTED_TAG_SIZE` (index 30), `TOO_LARGE` (index 37) and `OUTPUT_ALIASES_INPUT` (index 79) set
up `ERR_put_error(30, 0, reason, file, line)` and call it at index 43; the zeroing path follows at
index 44. -/
/-- What follows `ERR_put_error`'s return. -/
abbrev PutK (env : LibEnv) (q : ErrQ) (e : BitVec 32) (S : BitVec 64) (G : SepProp)
    (r : BitVec 5 → BitVec 64) (v : BitVec 5 → BitVec 128) (Q : State → Prop) : Prop :=
  ∀ (s2 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
    (v' : BitVec 5 → BitVec 128), s2.status = .Running → (P env.pl ex).CodeLoaded m' →
    (m' ⊨ libPushed repC env q e ∗ memRegion (S - 4256#64) 4256 ∗ Lent env.pl ∗ G) →
    KR r' r → r' 19#5 = r 19#5 → r' 21#5 = r 21#5 → VK v' v →
    Reach cpu (P env.pl ex) (St env.pl s2 7952 r' S ps' m' v') Q

/-- The call at index 43. -/
theorem err_put {env : LibEnv} (hE : EnvOk cpu env ex) (q : ErrQ) (e : BitVec 32) {s1 : State}
    (hrun : s1.status = .Running) {m : Memory} (hC : (P env.pl ex).CodeLoaded m)
    {r : BitVec 5 → BitVec 64} {S : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {G : SepProp} {Q : State → Prop} (hal : S &&& 0b1111#64 = 0#64)
    (h0 : (r 0#5).truncate 32 = 30#32)
    (he : (((r 0#5).truncate 32 <<< 24) ||| ((r 2#5).truncate 32 &&& 0xfff#32)) = e)
    (hm : m ⊨ libState repC env q ∗ memRegion (S - 4256#64) 4256 ∗ Lent env.pl ∗ G)
    (hk : PutK (ex := ex) (cpu := cpu) env q e S G r v Q)
    (hoom : q = none → ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ G) → Q sf) :
    Reach cpu (P env.pl ex) (St env.pl s1 7948 r S ps m v) Q := by
  have hP := placeable hE
  refine go_call hP hrun hC sl_O 43 7948 0x14bc "ERR_put_error" (by decide +kernel)
    (by decide +kernel) (by unfold bsslAeadText; decide +kernel) ?_
  refine call_put hE q e G hrun hal hC (by simp [upd, h0]) (by simpa [upd] using he) hm ?_ hoom
  intro sf hret hpost
  refine Reach.congr (mkS_of_ret hret (pc := A env.pl 7952) (by simp [upd])) ?_
  refine hk sf _ _ _ _ hret.running hret.code hpost
    (KR.trans (KR.of_ret hret) (KR.upd_30 _ (KR.refl _))) ?_ ?_ (VK.of_ret hret)
  · rw [hret.kept 19#5 (by decide) (by decide)]; simp [upd]
  · rw [hret.kept 21#5 (by decide) (by decide)]; simp [upd]

/-- `CIPHER_R_OUTPUT_ALIASES_INPUT`, from index 79. -/
theorem err_alias {env : LibEnv} (hE : EnvOk cpu env ex) (q : ErrQ) {s1 : State}
    (hrun : s1.status = .Running) {m : Memory} (hC : (P env.pl ex).CodeLoaded m)
    {r : BitVec 5 → BitVec 64} {S : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {G : SepProp} {Q : State → Prop} (hal : S &&& 0b1111#64 = 0#64)
    (hm : m ⊨ libState repC env q ∗ memRegion (S - 4256#64) 4256 ∗ Lent env.pl ∗ G)
    (hk : PutK (ex := ex) (cpu := cpu) env q eOutputAliasesInput S G r v Q)
    (hoom : q = none → ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ G) → Q sf) :
    Reach cpu (P env.pl ex) (St env.pl s1 8092 r S ps m v) Q := by
  have hP := placeable hE
  refine go_adrp hP hrun hC sl_O 79 8092 3#5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) fun t => ?_
  refine go hP hrun hC sl_O 81 _ (by rfl) (ex_movz32 0#5 (by decide) 0x1e#16) ?_
  rw [A4]
  refine go hP hrun hC sl_O 82 _ (by rfl) (ex_mov_wzr 1#5 (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_O 83 _ (by rfl) (ex_movz32 2#5 (by decide) 0x73#16) ?_
  rw [A4]
  refine go hP hrun hC sl_O 84 _ (by rfl) (ex_movz32 4#5 (by decide) 0x233#16) ?_
  rw [A4]
  refine go hP hrun hC sl_O 85 _ (by rfl) (ex_b _) ?_
  rw [Abr env.pl 8116 7948 _ (by decide)]
  refine err_put hE q eOutputAliasesInput hrun hC hal (by simp [upd]) (by simp [upd]; decide) hm
    ?_ hoom
  intro s2 r' ps' m' v' hr2 hC2 hm2 kr e19 e21 vk
  refine hk s2 r' ps' m' v' hr2 hC2 hm2 ?_ ?_ ?_ vk
  · exact KR.trans kr (KR.upd_low _ (by decide) (KR.upd_low _ (by decide) (KR.upd_low _ (by decide)
      (KR.upd_low _ (by decide) (KR.upd_low _ (by decide) (KR.refl _))))))
  · rw [e19]; simp [upd]
  · rw [e21]; simp [upd]

/-- `CIPHER_R_UNSUPPORTED_TAG_SIZE`, from index 30. -/
theorem err_tag {env : LibEnv} (hE : EnvOk cpu env ex) (q : ErrQ) {s1 : State}
    (hrun : s1.status = .Running) {m : Memory} (hC : (P env.pl ex).CodeLoaded m)
    {r : BitVec 5 → BitVec 64} {S : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {G : SepProp} {Q : State → Prop} (hal : S &&& 0b1111#64 = 0#64)
    (hm : m ⊨ libState repC env q ∗ memRegion (S - 4256#64) 4256 ∗ Lent env.pl ∗ G)
    (hk : PutK (ex := ex) (cpu := cpu) env q eUnsupportedTagSize S G r v Q)
    (hoom : q = none → ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ G) → Q sf) :
    Reach cpu (P env.pl ex) (St env.pl s1 7896 r S ps m v) Q := by
  have hP := placeable hE
  refine go_adrp hP hrun hC sl_O 30 7896 3#5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) fun t => ?_
  refine go hP hrun hC sl_O 32 _ (by rfl) (ex_movz32 0#5 (by decide) 0x1e#16) ?_
  rw [A4]
  refine go hP hrun hC sl_O 33 _ (by rfl) (ex_mov_wzr 1#5 (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_O 34 _ (by rfl) (ex_movz32 2#5 (by decide) 0x7a#16) ?_
  rw [A4]
  refine go hP hrun hC sl_O 35 _ (by rfl) (ex_movz32 4#5 (by decide) 0x22a#16) ?_
  rw [A4]
  refine go hP hrun hC sl_O 36 _ (by rfl) (ex_b _) ?_
  rw [Abr env.pl 7920 7948 _ (by decide)]
  refine err_put hE q eUnsupportedTagSize hrun hC hal (by simp [upd]) (by simp [upd]; decide) hm
    ?_ hoom
  intro s2 r' ps' m' v' hr2 hC2 hm2 kr e19 e21 vk
  refine hk s2 r' ps' m' v' hr2 hC2 hm2 ?_ ?_ ?_ vk
  · exact KR.trans kr (KR.upd_low _ (by decide) (KR.upd_low _ (by decide) (KR.upd_low _ (by decide)
      (KR.upd_low _ (by decide) (KR.upd_low _ (by decide) (KR.refl _))))))
  · rw [e19]; simp [upd]
  · rw [e21]; simp [upd]

/-- `CIPHER_R_TOO_LARGE`, from index 37. -/
theorem err_large {env : LibEnv} (hE : EnvOk cpu env ex) (q : ErrQ) {s1 : State}
    (hrun : s1.status = .Running) {m : Memory} (hC : (P env.pl ex).CodeLoaded m)
    {r : BitVec 5 → BitVec 64} {S : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {G : SepProp} {Q : State → Prop} (hal : S &&& 0b1111#64 = 0#64)
    (hm : m ⊨ libState repC env q ∗ memRegion (S - 4256#64) 4256 ∗ Lent env.pl ∗ G)
    (hk : PutK (ex := ex) (cpu := cpu) env q eTooLarge S G r v Q)
    (hoom : q = none → ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ G) → Q sf) :
    Reach cpu (P env.pl ex) (St env.pl s1 7924 r S ps m v) Q := by
  have hP := placeable hE
  refine go_adrp hP hrun hC sl_O 37 7924 3#5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) fun t => ?_
  refine go hP hrun hC sl_O 39 _ (by rfl) (ex_movz32 0#5 (by decide) 0x1e#16) ?_
  rw [A4]
  refine go hP hrun hC sl_O 40 _ (by rfl) (ex_mov_wzr 1#5 (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_O 41 _ (by rfl) (ex_movz32 2#5 (by decide) 0x75#16) ?_
  rw [A4]
  refine go hP hrun hC sl_O 42 _ (by rfl) (ex_movz32 4#5 (by decide) 0x226#16) ?_
  rw [A4]
  refine err_put hE q eTooLarge hrun hC hal (by simp [upd]) (by simp [upd]; decide) hm ?_ hoom
  intro s2 r' ps' m' v' hr2 hC2 hm2 kr e19 e21 vk
  refine hk s2 r' ps' m' v' hr2 hC2 hm2 ?_ ?_ ?_ vk
  · exact KR.trans kr (KR.upd_low _ (by decide) (KR.upd_low _ (by decide) (KR.upd_low _ (by decide)
      (KR.upd_low _ (by decide) (KR.upd_low _ (by decide) (KR.refl _))))))
  · rw [e19]; simp [upd]
  · rw [e21]; simp [upd]

end ChachaPolyPubfam.Open.PartE
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartE
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
/-! # Part E: facts for `openvDetOverlapSpec`

Reading the iovec, the AAD chunk and the stack word; the code's alias test on the overlapping iovec;
cutting the owned buffer into the output region and the rest, and joining it back zeroed (adapted
from Part A). -/
theorem leN8_mod (x : Nat) : leN 8 x = leN 8 (x % 2 ^ 64) := by
  simp only [leN, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.map_append, List.cons_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega)

theorem leN8_ofNat (x : Nat) : leN 8 (BitVec.ofNat 64 x).toNat = leN 8 x := by
  rw [BitVec.toNat_ofNat, ← leN8_mod]

theorem take8_0 (a b : List (BitVec 8)) (ha : a.length = 8) : ((a ++ b).drop 0).take 8 = a := by
  rw [List.drop_zero, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

theorem take8_8 (a b c : List (BitVec 8)) (ha : a.length = 8) (hb : b.length = 8) :
    ((a ++ b ++ c).drop 8).take 8 = b := by
  rw [List.append_assoc, List.drop_left' ha, List.take_append_of_le_length (by omega),
    List.take_of_length_le (by omega)]

theorem take8_16 (a b c : List (BitVec 8)) (ha : a.length = 8) (hb : b.length = 8)
    (hc : c.length = 8) : ((a ++ b ++ c).drop 16).take 8 = c := by
  rw [List.drop_append_of_le_length (by simp; omega)]
  · simp [ha, hb, List.take_of_length_le, hc]

theorem take8_8' (a b : List (BitVec 8)) (ha : a.length = 8) (hb : b.length = 8) :
    ((a ++ b).drop 8).take 8 = b := by
  rw [List.drop_left' ha, List.take_of_length_le (by omega)]

theorem iovec_len (g : OvO) : g.iovec.length = 24 := by simp [OvO.iovec, leN_length]

theorem ivec_len (g : OvO) : g.ivec.length = 16 := by simp [OvO.ivec, leN_length]

/-- The three words of the iovec. -/
theorem ov_reads {M : Memory} {g : OvO} {iv : BitVec 64} (h : Readable M iv g.iovec) :
    M.canRead (iv + BitVec.ofNat 64 0) 8 = true ∧ M.read64 (iv + BitVec.ofNat 64 0) = g.out ∧
    M.canRead (iv + BitVec.ofNat 64 8) 8 = true ∧ M.read64 (iv + BitVec.ofNat 64 8) = g.inp ∧
    M.canRead (iv + BitVec.ofNat 64 16) 8 = true ∧
    M.read64 (iv + BitVec.ofNat 64 16) = BitVec.ofNat 64 g.n := by
  have hl := iovec_len g
  refine ⟨canRead_at h 0 8 (by omega), read64_leN h 0 (by omega) _ ?_,
    canRead_at h 8 8 (by omega), read64_leN h 8 (by omega) _ ?_,
    canRead_at h 16 8 (by omega), read64_leN h 16 (by omega) _ ?_⟩
  · unfold OvO.iovec
    rw [List.append_assoc]; exact take8_0 _ _ (leN_length _ _)
  · unfold OvO.iovec; exact take8_8 _ _ _ (leN_length _ _) (leN_length _ _)
  · unfold OvO.iovec
    rw [leN8_ofNat]; exact take8_16 _ _ _ (leN_length _ _) (leN_length _ _) (leN_length _ _)

/-- The length word of the AAD chunk. -/
theorem ov_aread {M : Memory} {g : OvO} {av : BitVec 64} (h : Readable M av g.ivec) :
    M.canRead (av + BitVec.ofNat 64 8) 8 = true ∧
    M.read64 (av + BitVec.ofNat 64 8) = BitVec.ofNat 64 (g.adLen % 2 ^ 64) := by
  have hl := ivec_len g
  refine ⟨canRead_at h 8 8 (by omega), read64_leN h 8 (by omega) _ ?_⟩
  unfold OvO.ivec
  rw [leN8_ofNat, ← leN8_mod]; exact take8_8' _ _ (leN_length _ _) (leN_length _ _)

/-- The stack word. -/
theorem ov_sread {M : Memory} {sp : BitVec 64} (h : Readable M sp ([1#64].flatMap
    fun v => leN 8 v.toNat)) :
    M.canRead (sp + BitVec.ofNat 64 0) 8 = true ∧ M.read64 (sp + BitVec.ofNat 64 0) = 1#64 := by
  have e : [1#64].flatMap (fun v => leN 8 v.toNat) = leN 8 (1#64).toNat ++ [] := by simp
  rw [e] at h
  have hl : (leN 8 (1#64).toNat ++ ([] : List (BitVec 8))).length = 8 := by simp [leN_length]
  exact ⟨canRead_at h 0 8 (by omega), read64_leN h 0 (by omega) _ (take8_0 _ _ (leN_length _ _))⟩

/-- The code's alias test holds for the overlapping iovec. -/
theorem ov_alias (out inp : BitVec 64) (n : Nat) (hne : inp ≠ out) (hm : RangesMeet inp out n)
    (h1 : inp.toNat + n < 2 ^ 64) (h2 : out.toNat + n < 2 ^ 64) :
    AliasB (out, inp, BitVec.ofNat 64 n) = true := by
  unfold AliasB RangesMeet at *
  have e1 : (BitVec.ofNat 64 n + inp).toNat = n + inp.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have e2 : (BitVec.ofNat 64 n + out).toNat = n + out.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  refine decide_eq_true ⟨hne, ?_, ?_⟩
  · show ¬ (BitVec.ofNat 64 n + inp).toNat ≤ out.toNat
    rw [e1]; omega
  · show ¬ (BitVec.ofNat 64 n + out).toNat ≤ inp.toNat
    rw [e2]; omega

theorem addr_ofNat (a b : BitVec 64) (k : Nat) (h : a.toNat + k = b.toNat) :
    a + BitVec.ofNat 64 k = b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := b.isLt
  rw [Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]; exact h

/-- The owned buffer cut at the output region (`n` bytes). -/
theorem buf_cut (base out : BitVec 64) (buf : List (BitVec 8)) (n : Nat)
    (h1 : base.toNat ≤ out.toNat) (h2 : out.toNat + n ≤ base.toNat + buf.length)
    (_hlt : base.toNat + buf.length < 2 ^ 64) :
    (base ↦ₛ buf) = (base ↦ₛ buf.take (out.toNat - base.toNat)) ∗
      ((out ↦ₛ (buf.drop (out.toNat - base.toNat)).take n) ∗
      ((out + BitVec.ofNat 64 n) ↦ₛ (buf.drop (out.toNat - base.toNat)).drop n)) := by
  rw [pointsToBytes_split base buf (out.toNat - base.toNat) (by omega),
    addr_ofNat base out _ (by omega),
    pointsToBytes_split out _ n (by simp; omega)]

/-- And joined back with zeros. -/
theorem buf_join (base out : BitVec 64) (buf : List (BitVec 8)) (n : Nat)
    (h1 : base.toNat ≤ out.toNat) (h2 : out.toNat + n ≤ base.toNat + buf.length)
    (_hlt : base.toNat + buf.length < 2 ^ 64) :
    (base ↦ₛ buf.take (out.toNat - base.toNat)) ∗ ((out ↦ₛ zeros n) ∗
      ((out + BitVec.ofNat 64 n) ↦ₛ (buf.drop (out.toNat - base.toNat)).drop n)) =
    (base ↦ₛ (buf.take (out.toNat - base.toNat) ++ zeros n ++ buf.drop (out.toNat - base.toNat + n))) := by
  have hj : (buf.take (out.toNat - base.toNat)).length = out.toNat - base.toNat := by simp; omega
  rw [List.append_assoc, pointsToBytes_append, hj, addr_ofNat base out _ (by omega),
    pointsToBytes_append]
  simp only [zeros, List.length_replicate, List.drop_drop]

/-! # Part E: `openvDetOverlapSpec`

`EVP_AEAD_CTX_openv_detached` on one iovec whose input and output overlap: the two `IsValid` checks
pass; more than 320 tag bytes give `ERR_put_error(CIPHER_R_UNSUPPORTED_TAG_SIZE)`, else the alias
check fails and gives `ERR_put_error(CIPHER_R_OUTPUT_ALIASES_INPUT)`; then the output region (inside
the owned buffer) is zeroed and 0 returned. Adapted from Part A's `sealvOverlap_ok'`. -/
/-- `UserSpace.within` of the owned buffer, from the entry's `within`. -/
theorem rng_buf {m : Memory} {φ : Prop} {E1 E2 E3 T L R : SepProp} {a : BitVec 64}
    {bs : List (BitVec 8)}
    (h : m ⊨ UserSpace.within ((⌜φ⌝ ∗ E1 ∗ E2 ∗ E3 ∗ (a ↦ₛ bs) ∗ T) ∗ L) ∗ R) (hn : 0 < bs.length) :
    UserSpace.Range a bs.length := by
  have h1 := B.within_split' h
  have h2 := B.within_split' h1
  have h3 := B.within_split' (Satisfies.of_eq h2 (by ac_rfl) : m ⊨
    UserSpace.within (E1 ∗ E2 ∗ E3 ∗ (a ↦ₛ bs) ∗ T) ∗
      (UserSpace.within ⌜φ⌝ ∗ UserSpace.within L ∗ R))
  have h4 := B.within_split' (Satisfies.of_eq h3 (by ac_rfl) : m ⊨
    UserSpace.within (E2 ∗ E3 ∗ (a ↦ₛ bs) ∗ T) ∗
      (UserSpace.within E1 ∗ UserSpace.within ⌜φ⌝ ∗ UserSpace.within L ∗ R))
  have h5 := B.within_split' (Satisfies.of_eq h4 (by ac_rfl) : m ⊨
    UserSpace.within (E3 ∗ (a ↦ₛ bs) ∗ T) ∗
      (UserSpace.within E2 ∗ UserSpace.within E1 ∗ UserSpace.within ⌜φ⌝ ∗ UserSpace.within L ∗ R))
  have h6 := B.within_split' (Satisfies.of_eq h5 (by ac_rfl) : m ⊨
    UserSpace.within ((a ↦ₛ bs) ∗ T) ∗ (UserSpace.within E3 ∗
      UserSpace.within E2 ∗ UserSpace.within E1 ∗ UserSpace.within ⌜φ⌝ ∗ UserSpace.within L ∗ R))
  exact B.rng_bytes h6 hn

theorem not_mem_mid (k : BitVec 5) (L : List (BitVec 5)) (h : ∀ x ∈ L, 8 ≤ x.toNat ∧ x.toNat < 16)
    (hk : k.toNat < 8 ∨ 16 ≤ k.toNat) : k ∉ L := by
  intro hm
  have := h k hm
  omega

theorem not_mem_of (k : BitVec 5) (L : List (BitVec 5)) (P : Nat → Prop)
    (h : ∀ x ∈ L, ¬ P x.toNat) (hk : P k.toNat) : k ∉ L := fun hm => h k hm hk

theorem openvDetOverlap_ok' : internalOk "EVP_AEAD_CTX_openv_detached" openvDetOverlapSpec := by
  refine internalOk_of 0x1e60 look_openv mem_openv (codeOk_of' fun cpu env ex g R s0 hE hw => ?_)
  obtain ⟨hEnv, hpc, hrun, hpre, hal, hCL⟩ := hE
  have hP := placeable hEnv
  refine Reach.congr (start hpc).symm ?_
  have hfr : fr "EVP_AEAD_CTX_openv_detached" = 5488 := rfl
  simp only [openvDetOverlapSpec, Spec.allowOomWhen, hfr, frame, stackFrame] at hpre hw
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨⟨hx2, hne, hmeet, hb1, hb2, hb3, hb4⟩, hm⟩ := hpre
  have hn0 : 0 < g.n := by unfold RangesMeet at hmeet; omega
  have hrng := rng_buf hw (by omega)
  unfold UserSpace.Range at hrng
  have hbase := g.base.isLt
  simp only [sepConj_assoc] at hm
  have hx1 : s0.readReg64 .x1 = s0.regs.regs 1#5 := rfl
  have hx7 : s0.readReg64 .x7 = s0.regs.regs 7#5 := rfl
  have hx2' : s0.readReg64 .x2 = s0.regs.regs 2#5 := rfl
  have hx6 : s0.readReg64 .x6 = s0.regs.regs 6#5 := rfl
  rw [hx1, hx7] at hm
  rw [hx2'] at hx2
  generalize hiv : s0.regs.regs 1#5 = iv at hm
  generalize hav : s0.regs.regs 7#5 = av at hm
  -- readers
  have hWr : ∀ (M : Memory) (X : SepProp), (M ⊨ wordsAt s0.sp [1#64] ∗ X) →
      Readable M s0.sp ([1#64].flatMap fun v => leN 8 v.toNat) := fun M X h => readable_of_rw h
  have hIr : ∀ (M : Memory) (X : SepProp), (M ⊨ bytesIn g.roI iv g.iovec ∗ X) →
      Readable M iv g.iovec := fun M X h => readable_of_bytesIn h
  have hVr : ∀ (M : Memory) (X : SepProp), (M ⊨ bytesIn g.roA av g.ivec ∗ X) →
      Readable M av g.ivec := fun M X h => readable_of_bytesIn h
  -- the buffer cut
  rw [buf_cut g.base g.out g.buf g.n hb2 hb4 (by omega)] at hm
  generalize hT0 : (g.base ↦ₛ g.buf.take (g.out.toNat - g.base.toNat)) = T0 at hm
  generalize hT3 : ((g.out + BitVec.ofNat 64 g.n) ↦ₛ
    (g.buf.drop (g.out.toNat - g.base.toNat)).drop g.n) = T3 at hm
  have hm1 := sat_bytes_region (a := g.out) g.n (by simp; omega)
    (Satisfies.of_eq hm (by ac_rfl) : s0.mem ⊨ (g.out ↦ₛ (g.buf.drop (g.out.toNat - g.base.toNat)).take g.n) ∗
      (wordsAt s0.sp [1#64] ∗ bytesIn g.roI iv g.iovec ∗ bytesIn g.roA av g.ivec ∗ T0 ∗ T3 ∗
        libState repC env g.q ∗ memRegion (s0.sp - 5488#64) 5488 ∗ Lent env.pl ∗ R))
  -- the frame: 1168 + 4256 + 64 bytes
  have hm4 := sat_split (a := s0.sp - 5488#64) 1168 4320 (by omega)
    (Satisfies.of_eq hm1 (by ac_rfl) : s0.mem ⊨ memRegion (s0.sp - 5488#64) (1168 + 4320) ∗
      (memRegion g.out g.n ∗ wordsAt s0.sp [1#64] ∗ bytesIn g.roI iv g.iovec ∗
        bytesIn g.roA av g.ivec ∗ T0 ∗ T3 ∗ libState repC env g.q ∗ Lent env.pl ∗ R))
  rw [show s0.sp - 5488#64 + BitVec.ofNat 64 1168 = s0.sp - 64#64 - 4256#64 by bv_omega] at hm4
  have hm5 := sat_split (a := s0.sp - 64#64 - 4256#64) 4256 64 (by omega)
    (Satisfies.of_eq hm4 (by ac_rfl) : s0.mem ⊨ memRegion (s0.sp - 64#64 - 4256#64) (4256 + 64) ∗
      (memRegion (s0.sp - 5488#64) 1168 ∗ memRegion g.out g.n ∗ wordsAt s0.sp [1#64] ∗
        bytesIn g.roI iv g.iovec ∗ bytesIn g.roA av g.ivec ∗ T0 ∗ T3 ∗ libState repC env g.q ∗
        Lent env.pl ∗ R))
  rw [show s0.sp - 64#64 - 4256#64 + BitVec.ofNat 64 4256 = s0.sp - 64#64 by bv_omega] at hm5
  generalize hW : wordsAt s0.sp [1#64] = W at hm5 hWr
  generalize hV : bytesIn g.roA av g.ivec = V at hm5 hVr
  generalize hI : bytesIn g.roI iv g.iovec = I at hm5 hIr
  generalize hF1 : memRegion (s0.sp - 5488#64) 1168 = F1 at hm5
  have halS : (s0.sp - 64#64) &&& 0b1111#64 = 0#64 := align_sub s0.sp 64 (by decide) (by decide) hal
  refine prologue hP hrun hCL hal (F := memRegion (s0.sp - 64#64 - 4256#64) 4256 ∗ F1 ∗
      memRegion g.out g.n ∗ W ∗ I ∗ V ∗ T0 ∗ T3 ∗ libState repC env g.q ∗ Lent env.pl ∗ R)
    (Satisfies.of_eq hm5 (by ac_rfl)) (fun m1 r1 hC1 hm6 pr => ?_)
  obtain ⟨p19, p20, p21, p29, pk⟩ := pr
  generalize hS : s0.sp - 64#64 = S at hm6 p29 halS ⊢
  have hS' : S + 64#64 = s0.sp := by rw [← hS]; bv_omega
  generalize hSV : Saved S s0.regs.regs = SV at hm6
  generalize hM16 : memRegion S 16 = M16 at hm6
  have hm7 : m1 ⊨ I ∗ (W ∗ V ∗ SV ∗ M16 ∗ memRegion (S - 4256#64) 4256 ∗ F1 ∗
      memRegion g.out g.n ∗ T0 ∗ T3 ∗ libState repC env g.q ∗ Lent env.pl ∗ R) :=
    Satisfies.of_eq hm6 (by ac_rfl)
  have h2 : s0.regs.regs 2#5 = 1#64 := by
    apply BitVec.eq_of_toNat_eq; rw [hx2]; rfl
  -- the iovec length check
  refine Reach.trans (valid1 hP hrun hC1 iv [g.n] (by intro i hi; simp at hi; subst hi; simp; omega)
    ?_ (by simp) (by rw [pk 2#5 (by decide), h2]; rfl) (by rw [p20, hiv]) (by rw [p21, h2]; rfl)) ?_
  · intro i hi
    simp at hi; subst hi
    have := ov_reads (hIr m1 _ hm7)
    exact ⟨this.2.2.2.2.1, this.2.2.2.2.2⟩
  rintro _ ⟨r2, ps2, rfl, k2⟩
  rw [if_pos (by simp; omega)]
  -- the AAD length check
  have hsr := ov_sread (hWr m1 _ (Satisfies.of_eq hm7 (by ac_rfl) : m1 ⊨ W ∗ (I ∗ V ∗ SV ∗ M16 ∗
      memRegion (S - 4256#64) 4256 ∗ F1 ∗ memRegion g.out g.n ∗ T0 ∗ T3 ∗
      libState repC env g.q ∗ Lent env.pl ∗ R)))
  have har := ov_aread (hVr m1 _ (Satisfies.of_eq hm7 (by ac_rfl) : m1 ⊨ V ∗ (I ∗ W ∗ SV ∗ M16 ∗
      memRegion (S - 4256#64) 4256 ∗ F1 ∗ memRegion g.out g.n ∗ T0 ∗ T3 ∗
      libState repC env g.q ∗ Lent env.pl ∗ R)))
  have a29 : r2 29#5 + 0x30#64 = s0.sp + BitVec.ofNat 64 0 := by
    rw [k2 29#5 (by decide), p29, ← hS]; bv_omega
  refine Reach.trans (valid2 hP hrun hC1 av [g.adLen % 2 ^ 64]
    (by intro i hi; simp at hi; subst hi; simp; omega)
    (by intro i hi; simp at hi; subst hi; exact har) (by simp)
    (by rw [k2 7#5 (by decide), pk 7#5 (by decide), hav])
    (by rw [a29]; exact hsr.1) (by rw [a29]; exact hsr.2)) ?_
  rintro _ ⟨r3, ps3, rfl, k3⟩
  rw [if_pos (by simp; omega)]
  have e3 : ∀ k : BitVec 5, (k.toNat < 8 ∨ 16 ≤ k.toNat) → r3 k = r1 k := by
    intro k hk
    rw [k3 k (not_mem_mid k _ (by decide) hk), upd_ne _ _ (by rintro rfl; simp at hk),
      k2 k (not_mem_mid k _ (by decide) hk)]
  have e6 : r3 6#5 = s0.regs.regs 6#5 := by
    rw [e3 6#5 (by decide), pk 6#5 (by decide)]
  -- the frame left beside `libState` and `ERR_put_error`'s stack
  have hG : m1 ⊨ libState repC env g.q ∗ memRegion (S - 4256#64) 4256 ∗ Lent env.pl ∗
      (SV ∗ M16 ∗ F1 ∗ memRegion g.out g.n ∗ W ∗ I ∗ V ∗ T0 ∗ T3 ∗ R) :=
    Satisfies.of_eq hm7 (by ac_rfl)
  have hoom : g.q = none → ∀ sf : State, sf.status = .OutOfMemory →
      (sf.mem ⊨ SV ∗ M16 ∗ F1 ∗ memRegion g.out g.n ∗ W ∗ I ∗ V ∗ T0 ∗ T3 ∗ R) →
      Outcome env.pl (openvDetOverlapSpec cpu env) g R s0 sf := by
    intro hq sf hs hG
    refine Or.inr (Or.inr (Or.inr ⟨hs, ?_⟩))
    show sf.mem ⊨ ⌜g.q = none⌝ ∗ R
    rw [sat_pure_sep]
    exact ⟨hq, sat_left (Satisfies.of_eq hG (by ac_rfl) : sf.mem ⊨ R ∗ (SV ∗ M16 ∗ F1 ∗
      memRegion g.out g.n ∗ W ∗ I ∗ V ∗ T0 ∗ T3))⟩
  -- after `ERR_put_error`: the zeroing path and the epilogue
  have cont : ∀ (e : BitVec 32), e = OvO.err s0 → ∀ rr : BitVec 5 → BitVec 64,
      (∀ k : BitVec 5, (k.toNat < 8 ∨ 16 ≤ k.toNat) → rr k = r1 k) →
      PutK (ex := ex) (cpu := cpu) env g.q e S
        (SV ∗ M16 ∗ F1 ∗ memRegion g.out g.n ∗ W ∗ I ∗ V ∗ T0 ∗ T3 ∗ R) rr s0.vregs.regs
        (Outcome env.pl (openvDetOverlapSpec cpu env) g R s0) := by
    intro e he rr hrr s2 r5 ps5 m2 v5 hr2 hC2 hm8 kr e19 e21 vk
    have hm9 := sat_split (a := S - 4256#64) 160 4096 (by omega)
      (Satisfies.of_eq hm8 (by ac_rfl) : m2 ⊨ memRegion (S - 4256#64) (160 + 4096) ∗
        (libPushed repC env g.q e ∗ Lent env.pl ∗ SV ∗ M16 ∗ F1 ∗ memRegion g.out g.n ∗ W ∗ I ∗
          V ∗ T0 ∗ T3 ∗ R))
    rw [show S - 4256#64 + BitVec.ofNat 64 160 = S - 4096#64 by bv_omega] at hm9
    refine zero_all hEnv (S := S) (iv := iv) (zs := [(g.out, g.n)])
      (F := libPushed repC env g.q e ∗ memRegion (S - 4256#64) 160 ∗ Lent env.pl ∗
        SV ∗ M16 ∗ F1 ∗ W ∗ I ∗ V ∗ T0 ∗ T3 ∗ R) (r0 := r5) (v0 := v5)
      halS (by simp) (by intro i hi; simp at hi; subst hi; simp; omega) ?_ ?_
      hr2 hC2 ?_ ?_ ?_ (KR.refl _) (VK.refl _) ?_
    · intro M X h i hi
      simp at hi; subst hi
      have := ov_reads (hIr M _ (Satisfies.of_eq h (by ac_rfl) : M ⊨ I ∗ (X ∗
        libPushed repC env g.q e ∗ memRegion (S - 4256#64) 160 ∗ Lent env.pl ∗
        SV ∗ M16 ∗ F1 ∗ W ∗ V ∗ T0 ∗ T3 ∗ R)))
      exact ⟨this.1, this.2.1, this.2.2.2.2.1, this.2.2.2.2.2⟩
    rotate_left 1
    · rw [e19, hrr 19#5 (by decide), p19, h2]; rfl
    · rw [kr 20#5 (by decide) (by decide) (by decide) (by decide), hrr 20#5 (by decide), p20, hiv]
    · rw [e21, hrr 21#5 (by decide), p21, h2]; rfl
    · unfold ZPre ZT
      simp only [List.map_cons, List.map_nil, sepAll]
      exact Satisfies.of_eq hm9 (by ac_rfl)
    intro s3 r6 ps6 m3 v6 hr3 hC3 hm10 e0 kr6 vk6
    subst hSV
    refine epilogue hP hr3 hC3 halS (r0 := s0.regs.regs)
      (F := ZPost [(g.out, g.n)] ∗ memRegion (S - 4096#64) 4096 ∗ libPushed repC env g.q e ∗
        memRegion (S - 4256#64) 160 ∗ Lent env.pl ∗ M16 ∗ F1 ∗ W ∗ I ∗ V ∗ T0 ∗ T3 ∗ R)
      (Satisfies.of_eq hm10 (by ac_rfl)) ?_ ?_
    · intro k a b
      have n19 : k ≠ 19#5 := by rintro rfl; simp at a
      have n21 : k ≠ 21#5 := by rintro rfl; simp at a
      rw [kr6 k (by omega) (by omega) n19 n21, kr k (by omega) (by omega) n19 n21, hrr k (by omega),
        pk k (not_mem_of k _ (fun t => 22 ≤ t ∧ t < 29) (by decide) ⟨a, b⟩)]
    intro r7 e7 k7
    refine outcome_of_done (done_of_mkS hr3 rfl hS' (fun k a b => k7 k a (by omega))
      (fun k a b => (vk6 k a b).trans (vk k a b)) ?_)
    have h0' : (mkS s3 (s0.regs.regs 30#5) r7 (S + 64#64) ps6 m3 v6).readReg32 .x0 = 0#32 := by
      show (r7 0#5).truncate 32 = 0#32
      rw [e7, e0]; rfl
    simp only [openvDetOverlapSpec, Spec.allowOomWhen, hfr, frame, stackFrame]
    rw [hx1, hx7, hiv, hav, ← he]
    subst hM16 hW hV hI hT0 hT3 hF1
    unfold ZPost at hm10
    simp only [List.map_cons, List.map_nil, sepAll] at hm10
    have hA := saved_region (Satisfies.of_eq hm10 (by ac_rfl) : m3 ⊨ Saved S s0.regs.regs ∗
      memRegion S 16 ∗ ((g.out ↦ₛ zeros g.n) ∗ memRegion (S - 4096#64) 4096 ∗
        libPushed repC env g.q e ∗ memRegion (S - 4256#64) 160 ∗ Lent env.pl ∗
        memRegion (s0.sp - 5488#64) 1168 ∗ wordsAt s0.sp [1#64] ∗ bytesIn g.roI iv g.iovec ∗
        bytesIn g.roA av g.ivec ∗ (g.base ↦ₛ g.buf.take (g.out.toNat - g.base.toNat)) ∗
        ((g.out + BitVec.ofNat 64 g.n) ↦ₛ (g.buf.drop (g.out.toNat - g.base.toNat)).drop g.n) ∗ R))
    have hB := sat_merge (a := S - 4256#64) (b := S - 4096#64) (n := 160) (k := 4096) (by bv_omega)
      (by omega) (by omega) (Satisfies.of_eq hA (by ac_rfl) : m3 ⊨ memRegion (S - 4256#64) 160 ∗
        memRegion (S - 4096#64) 4096 ∗ (memRegion S 64 ∗ (g.out ↦ₛ zeros g.n) ∗
        libPushed repC env g.q e ∗ Lent env.pl ∗ memRegion (s0.sp - 5488#64) 1168 ∗
        wordsAt s0.sp [1#64] ∗ bytesIn g.roI iv g.iovec ∗ bytesIn g.roA av g.ivec ∗
        (g.base ↦ₛ g.buf.take (g.out.toNat - g.base.toNat)) ∗
        ((g.out + BitVec.ofNat 64 g.n) ↦ₛ (g.buf.drop (g.out.toNat - g.base.toNat)).drop g.n) ∗ R))
    have hC := sat_merge (a := s0.sp - 5488#64) (b := S - 4256#64) (n := 1168) (k := 160 + 4096)
      (by rw [← hS]; bv_omega) (by omega) (by omega)
      (Satisfies.of_eq hB (by ac_rfl) : m3 ⊨ memRegion (s0.sp - 5488#64) 1168 ∗
        memRegion (S - 4256#64) (160 + 4096) ∗ (memRegion S 64 ∗ (g.out ↦ₛ zeros g.n) ∗
        libPushed repC env g.q e ∗ Lent env.pl ∗
        wordsAt s0.sp [1#64] ∗ bytesIn g.roI iv g.iovec ∗ bytesIn g.roA av g.ivec ∗
        (g.base ↦ₛ g.buf.take (g.out.toNat - g.base.toNat)) ∗
        ((g.out + BitVec.ofNat 64 g.n) ↦ₛ (g.buf.drop (g.out.toNat - g.base.toNat)).drop g.n) ∗ R))
    have hD := sat_merge (a := s0.sp - 5488#64) (b := S) (n := 1168 + (160 + 4096)) (k := 64)
      (by rw [← hS]; bv_omega) (by omega) (by omega)
      (Satisfies.of_eq hC (by ac_rfl) : m3 ⊨ memRegion (s0.sp - 5488#64) (1168 + (160 + 4096)) ∗
        memRegion S 64 ∗ ((g.out ↦ₛ zeros g.n) ∗
        libPushed repC env g.q e ∗ Lent env.pl ∗
        wordsAt s0.sp [1#64] ∗ bytesIn g.roI iv g.iovec ∗ bytesIn g.roA av g.ivec ∗
        (g.base ↦ₛ g.buf.take (g.out.toNat - g.base.toNat)) ∗
        ((g.out + BitVec.ofNat 64 g.n) ↦ₛ (g.buf.drop (g.out.toNat - g.base.toNat)).drop g.n) ∗ R))
    have hj : (g.out - g.base).toNat = g.out.toNat - g.base.toNat := by
      rw [BitVec.toNat_sub]; have := g.out.isLt; omega
    unfold OvO.zeroed
    simp only [hj]
    rw [← buf_join g.base g.out g.buf g.n hb2 hb4 (by omega)]
    rw [sepConj_assoc, sat_pure_sep]
    exact ⟨h0', Satisfies.of_eq hD (by ac_rfl)⟩
  -- the tag length check
  refine tagChk hP hrun hC1 (fun hlo ps' => ?_) (fun hhi ps' => ?_)
  · -- the alias check
    have hov := ov_reads (hIr m1 _ hm7)
    refine Reach.trans (aliasChk hP hrun hC1 iv [(g.out, g.inp, BitVec.ofNat 64 g.n)] ?_ (by simp)
      (by rw [e3 19#5 (by decide), p19, h2]; rfl) (by rw [e3 20#5 (by decide), p20, hiv])) ?_
    · intro i hi
      simp at hi; subst hi
      exact ⟨hov.1, hov.2.2.1, hov.2.2.2.2.1, hov.2.1, hov.2.2.2.1, hov.2.2.2.2.2⟩
    rintro _ ⟨r4, ps4, rfl, k4⟩
    rw [if_pos (by
      simp only [List.any_cons, List.any_nil, Bool.or_false]
      exact ov_alias g.out g.inp g.n hne hmeet (by omega) (by omega))]
    have e4 : ∀ k : BitVec 5, (k.toNat < 8 ∨ 16 ≤ k.toNat) → r4 k = r1 k := by
      intro k hk
      rw [k4 k (not_mem_mid k _ (by decide) hk), e3 k hk]
    refine err_alias hEnv g.q hrun hC1 halS hG
      (cont _ (by unfold OvO.err; rw [if_neg (by rw [hx6, ← e6]; omega)]) r4 e4) hoom
  · refine err_tag hEnv g.q hrun hC1 halS hG
      (cont _ (by unfold OvO.err; rw [if_pos (by rw [hx6, ← e6]; omega)]) r3 e3) hoom

/-! # Part E: the iovec outputs cut out for the zeroing loop (adapted from Part A)

`CutL X zs Y`: the clause `X` owns the regions `zs` (as `ZPre zs`) beside a rest `R`, and the rest
with the regions zeroed (`ZPost zs`) gives `Y`. For the iovecs before the call (`iovecsPre`,
overlapping ones included) and after a failed method call (`iovecsPost` of outputs of the right
lengths), with `Y` the iovecs with zeroed outputs. -/
def CutL (X : SepProp) (zs : List (BitVec 64 × Nat)) (Y : SepProp) : Prop :=
  ∃ R : SepProp, (X ⊢ ZPre zs ∗ R) ∧ (R ∗ ZPost zs ⊢ Y)

theorem ZPre_append (a b : List (BitVec 64 × Nat)) : ZPre (a ++ b) = ZPre a ∗ ZPre b := by
  unfold ZPre; rw [List.map_append, sepAll_append]

theorem ZPost_append (a b : List (BitVec 64 × Nat)) : ZPost (a ++ b) = ZPost a ∗ ZPost b := by
  unfold ZPost; rw [List.map_append, sepAll_append]

theorem ZPre_nil : ZPre [] = emp := rfl

theorem ZPost_nil : ZPost [] = emp := rfl

theorem ZPre_one (a : BitVec 64) (n : Nat) : ZPre [(a, n)] = memRegion a n := rfl

theorem ZPost_one (a : BitVec 64) (n : Nat) : ZPost [(a, n)] = (a ↦ₛ zeros n) := rfl

theorem CutL.nil (X : SepProp) : CutL X [] X :=
  ⟨X, Entails.of_eq (by rw [ZPre_nil, emp_sepConj]), Entails.of_eq (by rw [ZPost_nil, sepConj_emp])⟩

theorem CutL.sep {X1 X2 Y1 Y2 : SepProp} {zs1 zs2 : List (BitVec 64 × Nat)}
    (h1 : CutL X1 zs1 Y1) (h2 : CutL X2 zs2 Y2) : CutL (X1 ∗ X2) (zs1 ++ zs2) (Y1 ∗ Y2) := by
  obtain ⟨R1, a1, b1⟩ := h1
  obtain ⟨R2, a2, b2⟩ := h2
  refine ⟨R1 ∗ R2, ?_, ?_⟩
  · rw [ZPre_append]
    exact Entails.trans (sepConj_mono a1 a2) (Entails.of_eq (by ac_rfl))
  · rw [ZPost_append]
    exact Entails.trans (Entails.of_eq (by ac_rfl)) (sepConj_mono b1 b2)

theorem CutL.one {X Y R : SepProp} {a : BitVec 64} {n : Nat} (h1 : X ⊢ memRegion a n ∗ R)
    (h2 : R ∗ (a ↦ₛ zeros n) ⊢ Y) : CutL X [(a, n)] Y :=
  ⟨R, by rw [ZPre_one]; exact h1, by rw [ZPost_one]; exact h2⟩

theorem ent_pure_l {p : Prop} {X Y : SepProp} (h : p → X ⊢ Y) : (⌜p⌝ ∗ X) ⊢ Y := by
  intro hh hx
  obtain ⟨hp, hx⟩ := pure_sepConj_holds.mp hx
  exact h hp hh hx

theorem CutL.pure {p : Prop} {X Y : SepProp} {zs : List (BitVec 64 × Nat)}
    (h : p → CutL X zs Y) : CutL (⌜p⌝ ∗ X) zs Y := by
  by_cases hp : p
  · obtain ⟨R, a, b⟩ := h hp
    exact ⟨R, ent_pure_l fun _ => a, b⟩
  · exact ⟨⌜False⌝, ent_pure_l fun h => absurd h hp, ent_pure_l fun h => h.elim⟩

theorem cutL_map {β : Type} (f h : β → SepProp) (z : β → BitVec 64 × Nat) :
    ∀ l : List β, (∀ b ∈ l, CutL (f b) [z b] (h b)) →
      CutL (sepAll (l.map f)) (l.map z) (sepAll (l.map h))
  | [], _ => CutL.nil _
  | b :: l, hc => by
    simp only [List.map_cons, sepAll_cons2]
    exact CutL.sep (zs1 := [z b]) (hc b List.mem_cons_self)
      (cutL_map f h z l fun c hc' => hc c (List.mem_cons_of_mem _ hc'))

theorem zip_map_self {β γ δ : Type} (l : List β) (f : β → γ) (F : β × γ → δ) :
    (l.zip (l.map f)).map F = l.map fun b => F (b, f b) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [ih]

theorem mem_region_of_bytes (a : BitVec 64) (bs : List (BitVec 8)) :
    (a ↦ₛ bs) ⊢ memRegion a bs.length ∗ emp :=
  Entails.trans (bytes_entails_memRegion a bs) (Entails.of_eq (sepConj_emp _).symm)

/-- One iovec before the call. -/
theorem io_cut_pre (v : IoBuf) :
    CutL (⌜v.o.length = v.x.length ∧ v.chk = v.x.length⌝ ∗ v.pre) [(v.out, v.o.length)]
      (v.post (zeros v.o.length)) := by
  refine CutL.pure fun _ => ?_
  unfold IoBuf.pre
  refine CutL.pure fun hok => ?_
  unfold IoBuf.post IoBuf.Ok at *
  rcases hm : v.mode with _ | ro | _
  · simp only [hm]
    exact CutL.one (mem_region_of_bytes _ _) (Entails.of_eq (emp_sepConj _))
  · simp only [hm]
    refine CutL.one (R := bytesIn ro v.inp v.x) ?_ (Entails.refl _)
    exact Entails.trans (sepConj_mono (Entails.refl _) (bytes_entails_memRegion _ _))
      (Entails.of_eq (by ac_rfl))
  · simp only [hm] at hok ⊢
    obtain ⟨_, _, hb2, _, hb4, _, _, _⟩ := hok
    have hj : (v.out - v.base).toNat = v.out.toNat - v.base.toNat := by
      rw [BitVec.toNat_sub]; have := v.out.isLt; omega
    simp only [hj, zeros, List.length_replicate]
    generalize hJ : v.out.toNat - v.base.toNat = J
    have hJl : J + v.o.length ≤ v.buf.length := by omega
    refine CutL.one (R := (v.base ↦ₛ v.buf.take J) ∗
      ((v.out + BitVec.ofNat 64 v.o.length) ↦ₛ (v.buf.drop J).drop v.o.length)) ?_ ?_
    · rw [pointsToBytes_split v.base v.buf J (by omega), addr_ofNat v.base v.out J (by omega),
        pointsToBytes_split v.out (v.buf.drop J) v.o.length (by simp; omega)]
      refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono
        (bytes_entails_memRegion _ _) (Entails.refl _))) ?_
      rw [show ((v.buf.drop J).take v.o.length).length = v.o.length by simp; omega]
      exact Entails.of_eq (by ac_rfl)
    · rw [pointsToBytes_append, pointsToBytes_append]
      have l1 : (v.buf.take J).length = J := by simp; omega
      rw [List.length_append, l1, List.length_replicate, addr_ofNat v.base v.out J (by omega),
        show v.base + BitVec.ofNat 64 (J + v.o.length) = v.out + BitVec.ofNat 64 v.o.length by
          rw [BitVec.ofNat_add, ← BitVec.add_assoc, addr_ofNat v.base v.out J (by omega)],
        show v.buf.drop (J + v.o.length) = (v.buf.drop J).drop v.o.length by
          rw [List.drop_drop]]
      simp only [zeros]
      exact Entails.of_eq (by ac_rfl)

/-- One iovec after a failed method call, the output holding `y` of the output's length. -/
theorem io_cut_post (v : IoBuf) (hv : v.NoAlias) (y : List (BitVec 8)) (hy : y.length = v.o.length) :
    CutL (v.post y) [(v.out, v.o.length)] (v.post (zeros v.o.length)) := by
  unfold IoBuf.post
  rcases hm : v.mode with _ | ro | _
  · simp only [hm]
    rw [← hy]
    exact CutL.one (mem_region_of_bytes _ _) (Entails.of_eq (emp_sepConj _))
  · simp only [hm]
    rw [← hy]
    refine CutL.one (R := bytesIn ro v.inp v.x) ?_ (Entails.refl _)
    exact Entails.trans (sepConj_mono (Entails.refl _) (bytes_entails_memRegion _ _))
      (Entails.of_eq (by ac_rfl))
  · exact absurd hm hv

theorem cut_iovecsPre (vs : List IoBuf) :
    CutL (iovecsPre vs) (outRegions vs) (iovecsPost vs (zerosLike vs)) := by
  unfold iovecsPre iovecsPost zerosLike outRegions
  rw [zip_map_self]
  exact cutL_map _ _ _ vs (fun v _ => io_cut_pre v)

/-- After a failed method call: outputs `ys` of the outputs' lengths. -/
theorem cut_iovecsPost : ∀ (vs : List IoBuf) (ys : List (List (BitVec 8))),
    (∀ v ∈ vs, v.NoAlias) → ys.length = vs.length →
    (∀ i (h1 : i < ys.length) (h2 : i < vs.length), ys[i].length = vs[i].o.length) →
    CutL (iovecsPost vs ys) (outRegions vs) (iovecsPost vs (zerosLike vs))
  | [], [], _, _, _ => CutL.nil _
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | v :: vs, y :: ys, hv, hl, hy => by
    unfold iovecsPost zerosLike outRegions
    simp only [List.map_cons, List.zip_cons_cons, sepAll_cons2]
    refine CutL.sep (zs1 := [(v.out, v.o.length)])
      (io_cut_post v (hv v (by simp)) y (hy 0 (by simp) (by simp))) ?_
    have := cut_iovecsPost vs ys (fun w hw => hv w (by simp [hw])) (by simpa using hl)
      (fun i h1 h2 => hy (i + 1) (by simpa using h1) (by simpa using h2))
    unfold iovecsPost zerosLike outRegions at this
    exact this

/-! # Part E: what the precondition of `openvDetCoreSpec` gives (adapted from Part A)

* reading the iovec array, the AAD array and the stack word;
* `WImp X p`: every heap of `X` below `2^48` gives `p` — the lengths, the ranges, and the code's
  alias test on each iovec (`AliasB`), which fails exactly on the overlapping iovecs;
* `Det` (after the XChaCha20 wrapper proofs, widened to read-only bytes for the tag): bytes owned
  by a clause with a fixed value, read the same in two memories satisfying it (the transport of
  `ReadInside`). -/
/-! ## Reading fixed-size records -/
theorem flat_drop {β : Type} (f : β → List (BitVec 8)) (k : Nat) (hf : ∀ b, (f b).length = k) :
    ∀ (l : List β) (i : Nat), (l.flatMap f).drop (k * i) = (l.drop i).flatMap f
  | [], i => by simp
  | b :: l, 0 => by simp
  | b :: l, i + 1 => by
    rw [List.flatMap_cons, show k * (i + 1) = (f b).length + k * i by rw [hf, Nat.mul_succ]; omega,
      ← List.drop_drop, List.drop_left, flat_drop f k hf l i]
    rfl

theorem flat_len {β : Type} (f : β → List (BitVec 8)) (k : Nat) (hf : ∀ b, (f b).length = k) :
    ∀ l : List β, (l.flatMap f).length = k * l.length
  | [] => by simp
  | b :: l => by
    rw [List.flatMap_cons, List.length_append, hf, flat_len f k hf l, List.length_cons, Nat.mul_succ]; omega

/-- Word `off` of record `i`. -/
theorem rec_read {β : Type} {M : Memory} {a : BitVec 64} (f : β → List (BitVec 8)) (k : Nat)
    (hf : ∀ b, (f b).length = k) {l : List β} (h : Readable M a (l.flatMap f)) (i : Nat)
    (hi : i < l.length) (off : Nat) (hoff : off + 8 ≤ k) (v : BitVec 64)
    (hv : ((f l[i]).drop off).take 8 = leN 8 v.toNat) :
    M.canRead (a + BitVec.ofNat 64 (k * i + off)) 8 = true ∧
      M.read64 (a + BitVec.ofNat 64 (k * i + off)) = v := by
  have hl := flat_len f k hf l
  have hik : k * i + k ≤ k * l.length := by
    have := Nat.mul_le_mul_left k (show i + 1 ≤ l.length by omega); rw [Nat.mul_succ] at this; exact this
  refine ⟨canRead_at h _ 8 (by omega), read64_leN h _ (by omega) v ?_⟩
  rw [← List.drop_drop, flat_drop f k hf l i, List.drop_eq_getElem_cons hi, List.flatMap_cons,
    List.drop_append_of_le_length (by rw [hf]; omega),
    List.take_append_of_le_length (by simp [hf]; omega)]
  exact hv

theorem iovecBytes_len (v : IoBuf) : v.iovecBytes.length = 24 := by
  simp [IoBuf.iovecBytes, leN_length]

theorem ivecBytes_len (a : AadChunk) : a.ivecBytes.length = 16 := by
  simp [AadChunk.ivecBytes, leN_length]

theorem iov_read {M : Memory} {iv : BitVec 64} {vs : List IoBuf}
    (h : Readable M iv (vs.flatMap (·.iovecBytes))) (i : Nat) (hi : i < vs.length) :
    (M.canRead (iv + BitVec.ofNat 64 (24 * i)) 8 = true ∧
      M.read64 (iv + BitVec.ofNat 64 (24 * i)) = vs[i].out) ∧
    (M.canRead (iv + BitVec.ofNat 64 (24 * i + 8)) 8 = true ∧
      M.read64 (iv + BitVec.ofNat 64 (24 * i + 8)) = vs[i].inp) ∧
    (M.canRead (iv + BitVec.ofNat 64 (24 * i + 16)) 8 = true ∧
      M.read64 (iv + BitVec.ofNat 64 (24 * i + 16)) = BitVec.ofNat 64 vs[i].x.length) := by
  refine ⟨?_, rec_read _ 24 iovecBytes_len h i hi 8 (by omega) _ ?_,
    rec_read _ 24 iovecBytes_len h i hi 16 (by omega) _ ?_⟩
  · have := rec_read _ 24 iovecBytes_len h i hi 0 (by omega) vs[i].out ?_
    · simpa using this
    · unfold IoBuf.iovecBytes; rw [List.append_assoc]; exact take8_0 _ _ (leN_length _ _)
  · unfold IoBuf.iovecBytes; exact take8_8 _ _ _ (leN_length _ _) (leN_length _ _)
  · unfold IoBuf.iovecBytes
    rw [leN8_ofNat]
    have := take8_16 (leN 8 vs[i].out.toNat) (leN 8 vs[i].inp.toNat) (leN 8 vs[i].x.length)
      (leN_length _ _) (leN_length _ _) (leN_length _ _)
    simpa using this

theorem ivec_read {M : Memory} {av : BitVec 64} {as : List AadChunk}
    (h : Readable M av (as.flatMap (·.ivecBytes))) (i : Nat) (hi : i < as.length) :
    M.canRead (av + BitVec.ofNat 64 (16 * i + 8)) 8 = true ∧
      M.read64 (av + BitVec.ofNat 64 (16 * i + 8)) = BitVec.ofNat 64 as[i].bytes.length := by
  refine rec_read _ 16 ivecBytes_len h i hi 8 (by omega) _ ?_
  unfold AadChunk.ivecBytes
  rw [leN8_ofNat]; exact take8_8' _ _ (leN_length _ _) (leN_length _ _)

/-- The stack word. -/
theorem words1_read {M : Memory} {sp w : BitVec 64}
    (h : Readable M sp ([w].flatMap fun v => leN 8 v.toNat)) :
    M.canRead (sp + BitVec.ofNat 64 0) 8 = true ∧ M.read64 (sp + BitVec.ofNat 64 0) = w := by
  have e : [w].flatMap (fun v => leN 8 v.toNat) = leN 8 w.toNat ++ [] := by simp
  rw [e] at h
  have hl : (leN 8 w.toNat ++ ([] : List (BitVec 8))).length = 8 := by simp [leN_length]
  exact ⟨canRead_at h 0 8 (by omega), read64_leN h 0 (by omega) _ (take8_0 _ _ (leN_length _ _))⟩

/-! ## Determined bytes (from the XChaCha20 wrapper proofs) -/
/-- Every heap of `X` owns `y` (read-write or read-only) with the same byte. -/
def Det (X : SepProp) (y : BitVec 64) : Prop :=
  ∃ b : BitVec 8, ∀ h : Heap, X.holds h → h.phys y = some (.rw b) ∨ h.phys y = some (.ro b)

theorem add_sub_toNat (a y : BitVec 64) : a + BitVec.ofNat 64 (y - a).toNat = y := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega

theorem det_bytes {a y : BitVec 64} {bs : List (BitVec 8)} (hy : InRegion a bs.length y) :
    Det (a ↦ₛ bs) y := by
  refine ⟨bs[(y - a).toNat]'hy, fun h hh => Or.inl ?_⟩
  have := bytes_phys hh _ hy
  rwa [add_sub_toNat] at this

theorem det_bytesRO {a y : BitVec 64} {bs : List (BitVec 8)} (hy : InRegion a bs.length y) :
    Det (a ↦ᵣ bs) y := by
  refine ⟨bs[(y - a).toNat]'hy, fun h hh => Or.inr ?_⟩
  have := bytesRO_phys hh _ hy
  rwa [add_sub_toNat] at this

theorem det_bytesIn (ro : Bool) {a y : BitVec 64} {bs : List (BitVec 8)}
    (hy : InRegion a bs.length y) : Det (bytesIn ro a bs) y := by
  unfold bytesIn; cases ro
  · exact det_bytes hy
  · exact det_bytesRO hy

theorem det_sepL {P Q : SepProp} {y : BitVec 64} (h : Det P y) : Det (P ∗ Q) y := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b, fun x hx => ?_⟩
  obtain ⟨h₁, h₂, _, rfl, hp, _⟩ := SepProp.holds_sepConj_iff.mp hx
  rcases hb h₁ hp with e | e <;> simp only [Heap.union, e] <;> simp

theorem det_sepR {P Q : SepProp} {y : BitVec 64} (h : Det Q y) : Det (P ∗ Q) y := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b, fun x hx => ?_⟩
  obtain ⟨h₁, h₂, hd, rfl, _, hq⟩ := SepProp.holds_sepConj_iff.mp hx
  have e2 := hb h₂ hq
  rcases hd.1 y with h1 | h2 | ⟨c, h1, h2⟩
  · simp only [Heap.union, h1]; exact e2
  · rcases e2 with e | e <;> rw [e] at h2 <;> cases h2
  · rcases e2 with e | e
    · rw [e] at h2; cases h2
    · rw [e] at h2
      cases h2
      simp [Heap.union, h1]

theorem det_read {X F : SepProp} {m : Memory} {y : BitVec 64} {b : BitVec 8}
    (hb : ∀ h : Heap, X.holds h → h.phys y = some (.rw b) ∨ h.phys y = some (.ro b))
    (hm : m ⊨ X ∗ F) : m.read8 y = b := by
  obtain ⟨h, hh, hmt⟩ := hm
  obtain ⟨h₁, h₂, _, rfl, hx, _⟩ := SepProp.holds_sepConj_iff.mp hh
  rcases hb h₁ hx with e | e
  · have e' : (h₁.union h₂).phys y = some (.rw b) := by simp only [Heap.union, e]
    exact (hmt.1 y _ e').1
  · have e' : (h₁.union h₂).phys y = some (.ro b) := by simp only [Heap.union, e]
    exact (hmt.1 y _ e').1

theorem same_read {X F0 F1 : SepProp} {m0 m1 : Memory} {y : BitVec 64} (hd : Det X y)
    (h0 : m0 ⊨ X ∗ F0) (h1 : m1 ⊨ X ∗ F1) : m0.read8 y = m1.read8 y := by
  obtain ⟨b, hb⟩ := hd
  rw [det_read hb h0, det_read hb h1]

def SameOn (m0 m1 : Memory) (rs : List (BitVec 64 × Nat)) : Prop :=
  ∀ r ∈ rs, ∀ y, InRegion r.1 r.2 y → m0.read8 y = m1.read8 y

theorem readBytes_congr {m0 m1 : Memory} : ∀ (a : BitVec 64) (n : Nat),
    (∀ i < n, m0.read8 (a + BitVec.ofNat 64 i) = m1.read8 (a + BitVec.ofNat 64 i)) →
    m0.readBytes a n = m1.readBytes a n
  | _, 0, _ => rfl
  | a, n + 1, h => by
    simp only [Memory.readBytes]
    have h0 := h 0 (by omega)
    simp only [BitVec.add_zero] at h0
    have ih := readBytes_congr (m0 := m0) (m1 := m1) (a + 1#64) n fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show a + BitVec.ofNat 64 (i + 1) = a + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc]; congr 1; bv_omega] at this
    rw [h0, ih]

theorem readInside_tr {s0 s1 : State} {a : BitVec 64} {bs : List (BitVec 8)}
    {rs : List (BitVec 64 × Nat)} (hs : SameOn s0.mem s1.mem rs) (h : ReadInside s0 a bs rs) :
    ReadInside s1 a bs rs := by
  refine ⟨?_, h.2⟩
  have e : s1.mem.readBytes a bs.length = s0.mem.readBytes a bs.length :=
    (readBytes_congr a _ fun i hi => by
      obtain ⟨r, hr, hin⟩ := h.2 i hi
      exact hs r hr _ hin).symm
  rw [e]; exact h.1

theorem pure_mono {p q : Prop} (h : p → q) : (⌜p⌝ : SepProp) ⊢ ⌜q⌝ := by
  intro x hx
  exact ⟨hx.1, h hx.2⟩

theorem argPre_tr {s0 s1 : State} {rs : List (BitVec 64 × Nat)} (hs : SameOn s0.mem s1.mem rs)
    (at_ : ArgAt) (a : BitVec 64) (bs : List (BitVec 8)) :
    argPre at_ s0 rs a bs ⊢ argPre at_ s1 rs a bs := by
  cases at_ with
  | own ro => exact Entails.refl _
  | inside => exact pure_mono (readInside_tr hs)

theorem sepAll_map_mono {β : Type} (f g : β → SepProp) (h : ∀ x, f x ⊢ g x) :
    ∀ l : List β, sepAll (l.map f) ⊢ sepAll (l.map g)
  | [] => Entails.refl _
  | x :: l => by
    simp only [List.map_cons, sepAll_cons2]
    exact sepConj_mono (h x) (sepAll_map_mono f g h l)

theorem aadPre_tr {s0 s1 : State} {rs : List (BitVec 64 × Nat)} (hs : SameOn s0.mem s1.mem rs)
    (as : List AadChunk) : aadPre s0 rs as ⊢ aadPre s1 rs as := by
  unfold aadPre
  exact sepAll_map_mono (fun a => argPre a.at_ s0 rs a.addr a.bytes)
    (fun a => argPre a.at_ s1 rs a.addr a.bytes) (fun a => argPre_tr hs a.at_ a.addr a.bytes) as

theorem pure_emp (p : Prop) : (⌜p⌝ : SepProp) ⊢ emp := by
  intro h hh; exact hh.1

theorem argPre_post (at_ : ArgAt) (s0 : State) (rs : List (BitVec 64 × Nat)) (a : BitVec 64)
    (bs : List (BitVec 8)) : argPre at_ s0 rs a bs ⊢ argPost at_ a bs := by
  cases at_ with
  | own ro => exact Entails.refl _
  | inside => exact pure_emp _

theorem aadPre_post (s0 : State) (rs : List (BitVec 64 × Nat)) (as : List AadChunk) :
    aadPre s0 rs as ⊢ aadPost as := by
  unfold aadPre aadPost
  exact sepAll_map_mono (fun a => argPre a.at_ s0 rs a.addr a.bytes)
    (fun a => argPost a.at_ a.addr a.bytes) (fun a => argPre_post a.at_ s0 rs a.addr a.bytes) as

theorem det_ioPre {v : IoBuf} (hv : v.NoAlias) {y : BitVec 64} (hy : InRegion v.out v.o.length y) :
    Det v.pre y := by
  unfold IoBuf.pre
  refine det_sepR ?_
  cases h : v.mode with
  | inPlace => exact det_bytes hy
  | separate ro => exact det_sepR (det_bytes hy)
  | overlap => exact absurd h hv

theorem det_iovecsPre (vs : List IoBuf) (hv : ∀ v ∈ vs, v.NoAlias) {v : IoBuf} (hm : v ∈ vs)
    {y : BitVec 64} (hy : InRegion v.out v.o.length y) : Det (iovecsPre vs) y := by
  unfold iovecsPre
  induction vs with
  | nil => simp at hm
  | cons w vs ih =>
    simp only [List.map_cons, sepAll_cons2]
    rcases List.mem_cons.mp hm with rfl | hm
    · exact det_sepL (det_sepR (det_ioPre (hv v (by simp)) hy))
    · exact det_sepR (ih (fun u hu => hv u (by simp [hu])) hm)

theorem mem_outRegions {vs : List IoBuf} {r : BitVec 64 × Nat} (h : r ∈ outRegions vs) :
    ∃ v ∈ vs, r = (v.out, v.o.length) := by
  unfold outRegions at h
  obtain ⟨v, hv, e⟩ := List.mem_map.mp h
  exact ⟨v, hv, e.symm⟩

theorem inRegion_shift {a y : BitVec 64} {j k n : Nat} (hk : (y - a).toNat = k) (hj : j ≤ k)
    (hn : k < j + n) : InRegion (a + BitVec.ofNat 64 j) n y := by
  unfold InRegion
  have hk64 : k < 2 ^ 64 := by rw [← hk]; exact BitVec.isLt _
  have e : y - (a + BitVec.ofNat 64 j) = (y - a) - BitVec.ofNat 64 j := by bv_omega
  rw [e, BitVec.toNat_sub, hk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]
  omega

/-- The regions of the openv contracts: the run after a single iovec's output, else the outputs. -/
abbrev rsOf (g : VecG) (_tag : BitVec 64) (er : Extra) : List (BitVec 64 × Nat) := Extra.regions g er

/-- Every byte of the regions is determined by the iovecs, the tag and the extra bytes. -/
theorem det_run {g : VecG} {tag : BitVec 64} {er : Extra} (hna : ∀ v ∈ g.vs, v.NoAlias)
    (hok : Extra.Ok g tag er) :
    ∀ r ∈ rsOf g tag er, ∀ y, InRegion r.1 r.2 y →
      Det (iovecsPre g.vs ∗ bytesIn g.roT tag g.tagBuf ∗ Extra.own g er) y := by
  intro r hr y hy
  unfold rsOf Extra.regions at hr
  split at hr
  · rename_i v hv
    simp only [List.mem_singleton] at hr
    subst hr
    unfold InRegion at hy
    simp only at hy
    obtain ⟨k, hk⟩ : ∃ k, (y - v.out).toNat = k := ⟨_, rfl⟩
    rw [hk] at hy
    by_cases h1 : k < v.o.length
    · refine det_sepL (det_iovecsPre g.vs hna (v := v) (by rw [hv]; simp) ?_)
      unfold InRegion; omega
    by_cases h2 : k < v.o.length + Extra.tlen g er
    · unfold Extra.tlen at h2
      cases htb : er.1
      · rw [htb] at h2; simp at h2; omega
      · rw [htb] at h2; simp only [if_true] at h2
        obtain ⟨-, v', hv', hx5⟩ := hok htb
        rw [hv, List.cons.injEq] at hv'
        rw [← hv'.1] at hx5
        refine det_sepR (det_sepL ?_)
        rw [hx5]
        exact det_bytesIn g.roT (inRegion_shift hk (by omega) (by omega))
    · refine det_sepR (det_sepR ?_)
      unfold Extra.own Extra.at; rw [hv]
      exact det_bytes (inRegion_shift hk (by omega) (by omega))
  · obtain ⟨v, hv, e⟩ := mem_outRegions hr
    subst e
    exact det_sepL (det_iovecsPre g.vs hna hv hy)

/-! ## `WImp` -/
/-- Every heap of `X` below `2^48` gives `p`. -/
def WImp (X : SepProp) (p : Prop) : Prop := ∀ h : Heap, X.holds h → UserSpace.HeapOk h → p

theorem WImp.sat {X F : SepProp} {m : Memory} {p : Prop} (hw : WImp X p)
    (h : m ⊨ UserSpace.within X ∗ F) : p := by
  obtain ⟨h0, hh, _⟩ := h
  obtain ⟨h₁, h₂, _, rfl, ⟨hx, hok⟩, _⟩ := SepProp.holds_sepConj_iff.mp hh
  exact hw h₁ hx hok

theorem WImp.sepL {X Y : SepProp} {p : Prop} (hw : WImp X p) : WImp (X ∗ Y) p := by
  intro h hh hok
  obtain ⟨h₁, h₂, _, rfl, hx, _⟩ := SepProp.holds_sepConj_iff.mp hh
  exact hw h₁ hx (ChachaPolyPubfam.Arm.heapOk_union.mp hok).1

theorem WImp.sepR {X Y : SepProp} {p : Prop} (hw : WImp Y p) : WImp (X ∗ Y) p := by
  intro h hh hok
  obtain ⟨h₁, h₂, _, rfl, _, hy⟩ := SepProp.holds_sepConj_iff.mp hh
  exact hw h₂ hy (ChachaPolyPubfam.Arm.heapOk_union.mp hok).2

theorem WImp.and {X : SepProp} {p q : Prop} (h1 : WImp X p) (h2 : WImp X q) : WImp X (p ∧ q) :=
  fun h hh hok => ⟨h1 h hh hok, h2 h hh hok⟩

theorem WImp.mono {X : SepProp} {p q : Prop} (hw : WImp X p) (h : p → q) : WImp X q :=
  fun x hh hok => h (hw x hh hok)

theorem WImp.ent {X Y : SepProp} {p : Prop} (he : X ⊢ Y) (hw : WImp Y p) : WImp X p :=
  fun h hh hok => hw h (he h hh) hok

theorem WImp.triv (X : SepProp) {p : Prop} (hp : p) : WImp X p := fun _ _ _ => hp

theorem WImp.pure_l {p : Prop} {q : Prop} {X : SepProp} (h : p → WImp X q) : WImp (⌜p⌝ ∗ X) q := by
  intro x hh hok
  obtain ⟨hp, hx⟩ := pure_sepConj_holds.mp hh
  exact h hp x hx hok

theorem WImp.pure (p : Prop) : WImp (⌜p⌝ : SepProp) p := fun _ hh _ => hh.2

theorem WImp.sepAll {β : Type} (f : β → SepProp) (P : β → Prop) (hf : ∀ b, WImp (f b) (P b)) :
    ∀ l : List β, WImp (sepAll (l.map f)) (∀ b ∈ l, P b)
  | [] => WImp.triv _ (by simp)
  | b :: l => by
    simp only [List.map_cons, sepAll_cons2]
    refine WImp.mono (WImp.and (WImp.sepL (hf b)) (WImp.sepR (WImp.sepAll f P hf l))) ?_
    rintro ⟨h1, h2⟩ c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h1
    · exact h2 c hc

theorem WImp.bytes (a : BitVec 64) (bs : List (BitVec 8)) :
    WImp (a ↦ₛ bs) (0 < bs.length → UserSpace.Range a bs.length) :=
  fun h hh hok hn => UserSpace.range_of_owns hok hn (B.bytes_phys bs a h hh)

theorem bytesIn_some (ro : Bool) (a : BitVec 64) (bs : List (BitVec 8)) (h : Heap)
    (hh : (bytesIn ro a bs).holds h) : ∀ i < bs.length, (h.phys (a + BitVec.ofNat 64 i)).isSome = true := by
  unfold bytesIn at hh
  cases ro
  · exact B.bytes_phys bs a h hh
  · exact B.bytesRO_phys bs a h hh

theorem WImp.bytesIn (ro : Bool) (a : BitVec 64) (bs : List (BitVec 8)) :
    WImp (bytesIn ro a bs) (0 < bs.length → UserSpace.Range a bs.length) :=
  fun h hh hok hn => UserSpace.range_of_owns hok hn (bytesIn_some ro a bs h hh)

/-- Every heap of `X` owns `y` read-write, with the same byte. -/
def DetRW (X : SepProp) (y : BitVec 64) : Prop :=
  ∃ b : BitVec 8, ∀ h : Heap, X.holds h → h.phys y = some (.rw b)

theorem detRW_bytes {a y : BitVec 64} {bs : List (BitVec 8)} (hy : InRegion a bs.length y) :
    DetRW (a ↦ₛ bs) y := by
  refine ⟨bs[(y - a).toNat]'hy, fun h hh => ?_⟩
  have := bytes_phys hh _ hy
  rwa [add_sub_toNat] at this

/-- Owned read-write bytes are in no other clause. -/
theorem WImp.disj {X Y : SepProp} :
    WImp (X ∗ Y) (∀ y, DetRW X y → (∀ h, Y.holds h → (h.phys y).isSome = true) → False) := by
  intro h hh _ y ⟨b, hb⟩ hy
  obtain ⟨h₁, h₂, hd, rfl, hx, hy'⟩ := SepProp.holds_sepConj_iff.mp hh
  have e1 := hb h₁ hx
  have e2 := hy h₂ hy'
  rcases hd.1 y with h1 | h2 | ⟨c, h1, _⟩
  · rw [e1] at h1; cases h1
  · rw [h2] at e2; cases e2
  · rw [e1] at h1; cases h1

theorem WImp.disj' {X Y : SepProp} :
    WImp (X ∗ Y) (∀ y, (∀ h, X.holds h → (h.phys y).isSome = true) → DetRW Y y → False) := by
  refine WImp.ent (Entails.of_eq (sepConj_comm X Y)) (WImp.mono WImp.disj ?_)
  intro h y h1 h2
  exact h y h2 h1

/-! # Part E: the code's alias test on the iovecs of `openvDetCoreSpec` (adapted from Part A)

The test `AliasB (out, in, len)` of the loop at index 62 holds exactly for the overlapping iovecs:
in place `in = out`; separate, the two owned (or read-only and owned) ranges are disjoint below
`2^48`; overlapping, both lie in the owned buffer below `2^48` and meet. Also the lengths and
ranges the rest of the proof uses. -/
/-- The iovec record the code reads. -/
def ev (v : IoBuf) : BitVec 64 × BitVec 64 × BitVec 64 := (v.out, v.inp, BitVec.ofNat 64 v.x.length)

/-- What the rest of the proof uses of one iovec. -/
def VF (v : IoBuf) : Prop := v.o.length = v.x.length ∧ (0 < v.o.length → UserSpace.Range v.out v.o.length)

theorem toNat_ofNat_max (a b : BitVec 64) :
    (BitVec.ofNat 64 (max a.toNat b.toNat)).toNat = max a.toNat b.toNat := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := a.isLt; have := b.isLt; omega

/-- Disjoint ranges (or an empty one) pass the test. -/
theorem aliasB_false_of {out inp : BitVec 64} {n : Nat}
    (h : n = 0 ∨ ((inp.toNat + n ≤ out.toNat ∨ out.toNat + n ≤ inp.toNat) ∧
      inp.toNat + n < 2 ^ 64 ∧ out.toNat + n < 2 ^ 64)) :
    AliasB (out, inp, BitVec.ofNat 64 n) = false := by
  unfold AliasB
  apply decide_eq_false
  rintro ⟨_, h1, h2⟩
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1 h2
  have := inp.isLt; have := out.isLt
  rcases h with h | ⟨h | h, h3, h4⟩
  · subst h; simp at h1 h2; omega
  · rw [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
  · rw [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega

/-- Two ranges below `2^48` that meet share an address. -/
theorem meet_point {a b : BitVec 64} {n : Nat} (ha : a.toNat + n ≤ 2 ^ 48) (hb : b.toNat + n ≤ 2 ^ 48)
    (hm : ¬ (a.toNat + n ≤ b.toNat ∨ b.toNat + n ≤ a.toNat)) :
    ∃ y : BitVec 64, (y - a).toNat < n ∧ (y - b).toNat < n := by
  refine ⟨BitVec.ofNat 64 (max a.toNat b.toNat), ?_, ?_⟩ <;>
  · rw [BitVec.toNat_sub, toNat_ofNat_max]; omega

theorem io_facts (v : IoBuf) : WImp (⌜v.o.length = v.x.length ∧ v.chk = v.x.length⌝ ∗ v.pre)
    (VF v ∧ AliasB (ev v) = decide (v.mode = .overlap)) := by
  refine WImp.pure_l fun ⟨hl, hc⟩ => ?_
  unfold IoBuf.pre
  refine WImp.pure_l fun hok => ?_
  unfold IoBuf.Ok at hok
  unfold ev
  rcases hm : v.mode with _ | ro | _
  · simp only [hm] at hok ⊢
    refine WImp.mono (WImp.bytes v.out v.o) fun hr => ⟨⟨hl, hr⟩, ?_⟩
    unfold AliasB; simp [hok.1]
  · simp only [hm]
    refine WImp.mono (WImp.and (WImp.and (WImp.sepL (WImp.bytesIn ro v.inp v.x))
      (WImp.sepR (WImp.bytes v.out v.o))) WImp.disj') fun ⟨⟨r1, r2⟩, hd⟩ => ⟨⟨hl, r2⟩, ?_⟩
    simp only [reduceCtorEq, decide_false]
    refine aliasB_false_of ?_
    by_cases h0 : v.x.length = 0
    · exact Or.inl h0
    right
    have q1 := r1 (by omega)
    have q2 := r2 (by omega)
    unfold UserSpace.Range at q1 q2
    rw [hl] at q2
    refine ⟨?_, by omega, by omega⟩
    by_contra hmeet
    obtain ⟨y, hy1, hy2⟩ := meet_point q1 q2 hmeet
    refine hd y (fun h hh => ?_) (detRW_bytes (by unfold InRegion; omega))
    have := bytesIn_some ro v.inp v.x h hh _ hy1
    rwa [add_sub_toNat] at this
  · simp only [hm] at hok ⊢
    obtain ⟨hne, hb1, hb2, hb3, hb4, _, _, hmeet⟩ := hok
    unfold RangesMeet at hmeet
    rw [hc] at hmeet
    refine WImp.mono (WImp.bytes v.base v.buf) fun hr => ?_
    have q := hr (by omega)
    unfold UserSpace.Range at q
    refine ⟨⟨hl, fun _ => by unfold UserSpace.Range; omega⟩, ?_⟩
    simp only [decide_true]
    exact ov_alias v.out v.inp v.x.length hne (by unfold RangesMeet; omega) (by omega) (by omega)

theorem any_ev {l : List IoBuf} (h : ∀ v ∈ l, AliasB (ev v) = decide (v.mode = .overlap)) :
    (l.map ev).any AliasB = l.any (fun v => decide (v.mode = .overlap)) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    simp only [List.map_cons, List.any_cons]
    rw [h v (by simp), ih fun w hw => h w (by simp [hw])]

theorem iovecsPre_facts (vs : List IoBuf) :
    WImp (iovecsPre vs) ((∀ v ∈ vs, VF v) ∧
      (vs.map ev).any AliasB = vs.any (fun v => decide (v.mode = .overlap))) := by
  unfold iovecsPre
  refine WImp.mono (WImp.sepAll _ _ io_facts vs) fun h => ⟨fun v hv => (h v hv).1, ?_⟩
  exact any_ev fun v hv => (h v hv).2

/-! ## The AAD lengths -/
theorem readInside_len {s0 : State} {a : BitVec 64} {bs : List (BitVec 8)}
    {rs : List (BitVec 64 × Nat)} (h : ReadInside s0 a bs rs)
    (hrs : ∀ r ∈ rs, 0 < r.2 → UserSpace.Range r.1 r.2) : bs.length < 2 ^ 64 := by
  by_contra hc
  have hi : (BitVec.ofNat 64 (2 ^ 63) - a).toNat < bs.length :=
    Nat.lt_of_lt_of_le (BitVec.isLt _) (by omega)
  obtain ⟨r, hr, hin⟩ := h.2 _ hi
  rw [add_sub_toNat] at hin
  unfold InRegion at hin
  have q := hrs r hr (by omega)
  unfold UserSpace.Range at q
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at hin
  have := r.1.isLt
  rw [Nat.mod_eq_of_lt (show 2 ^ 63 < 2 ^ 64 by decide),
    show 2 ^ 64 - r.1.toNat + 2 ^ 63 = 2 ^ 64 + (2 ^ 63 - r.1.toNat) by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hin
  omega

theorem aad_len (s0 : State) (rs : List (BitVec 64 × Nat))
    (hrs : ∀ r ∈ rs, 0 < r.2 → UserSpace.Range r.1 r.2) (as : List AadChunk) :
    WImp (aadPre s0 rs as) (∀ a ∈ as, a.bytes.length < 2 ^ 64) := by
  unfold aadPre
  refine WImp.sepAll _ _ (fun a => ?_) as
  unfold argPre
  cases a.at_ with
  | own ro =>
    refine WImp.mono (WImp.bytesIn ro a.addr a.bytes) fun h => ?_
    by_cases h0 : a.bytes.length = 0
    · omega
    · have := h (by omega); unfold UserSpace.Range at this; omega
  | inside => exact WImp.mono (WImp.pure _) fun h => readInside_len h hrs

theorem inputs_length (vs : List IoBuf) : (inputs vs).length = (vs.map (·.x.length)).sum := by
  unfold inputs; rw [List.length_flatMap]

theorem aadOf_length (as : List AadChunk) : (aadOf as).length = (as.map (·.bytes.length)).sum := by
  unfold aadOf; rw [List.length_flatMap]

end ChachaPolyPubfam.Open.PartE
end


section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartE
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
/-! # Part E: the method call of `EVP_AEAD_CTX_openv_detached` for XChaCha20-Poly1305

`blr x9` lands on `aead_xchacha20_poly1305_openv_detached` itself, whose contract (the imported
`internalOkAll_aead_xchacha20_poly1305_openv_detached_readRun_v2`, through its `internalOk` form) takes the context bytes, the iovecs,
the AAD, the nonce, the tag, the extra regions and the two words `[av, na]` openv stored at its `sp`.
The bytes read inside written memory (`ReadInside`) are transported from openv's entry memory
(`Det`). Adapted from Part A. -/
/-- `UserSpace.within`. -/
abbrev W (X : SepProp) : SepProp := UserSpace.within X

theorem call_codeOk_gen {α : Type} {entry : Placement → BitVec 64}
    {spec : V2.Cpu → LibEnv → Spec α} (x : α)
    (hI : codeOk entry spec) {env : LibEnv}
    (hE : EnvOk cpu env ex)
    {sb : State} {tgt : BitVec 64} (htgt : tgt = entry env.pl)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hCL : (P env.pl ex).CodeLoaded m)
    (hpre : m ⊨ UserSpace.within ((spec cpu env).pre x (mkS sb tgt r sp ps m v) ∗ Lent env.pl) ∗ F)
    (hcont : ∀ sf : State, Ret (P env.pl ex) r sp v sf →
      (sf.mem ⊨ (spec cpu env).post x (mkS sb tgt r sp ps m v) sf ∗
        Lent env.pl ∗ F) → Reach cpu (P env.pl ex) sf Q)
    (hother : ∀ sf : State, SubroutineOutcome (UserSpace.Spec.within (withData env.pl (spec cpu env)))
      x F (mkS sb tgt r sp ps m v) sf → sf.status ≠ .Running → Q sf) :
    Reach cpu (P env.pl ex) (mkS sb tgt r sp ps m v) Q := by
  have hOk := hI cpu env ex hE
  rw [← htgt] at hOk
  refine call_entry_gen (UserSpace.Spec.within (withData env.pl (spec cpu env))) x hOk F
    hrun hal hCL (fun sf hs => steps_cl hs hCL)
    (by simpa only [UserSpace.Spec.within, withData, Lent] using hpre)
    (fun sf h1 h2 => ?_) hother
  exact hcont sf h1 (Satisfies.of_eq h2 (by simp only [UserSpace.Spec.within, withData, Lent, sepConj_assoc]))

theorem within_exists_intro {α : Type} (P : α → SepProp) (a : α) :
    W (P a) ⊢ W (∃∗ x, P x) :=
  fun x hx => ⟨SepProp.holds_sepExists_iff.mpr ⟨a, hx.1⟩, hx.2⟩

theorem wbnd {X : SepProp} (hb : B.Bnd X) : X ⊢ W X := fun h hh => ⟨hh, hb h hh⟩

theorem wcons {A B X : SepProp} (h : X ⊢ W B) : W A ∗ X ⊢ W (A ∗ B) :=
  Entails.trans (sepConj_mono (Entails.refl _) h) (Arm.within_merge A B)

theorem bnd_lent {pl : Placement} {F : SepProp} {m : Memory}
    (h : m ⊨ W (Lent pl) ∗ F) : B.Bnd (Lent pl) := by
  unfold Lent at h
  have h2 := B.within_split' h
  have hro : B.Bnd (roData pl) := by
    unfold roData at *
    exact B.Bnd_sepAll_map _ _ _ (B.rng_sepAll_map _ _ _ (Satisfies.of_eq h2 rfl))
  have h3 : m ⊨ W (weakGot pl) ∗ (W (roData pl) ∗ F) :=
    Satisfies.of_eq h2 (by ac_rfl)
  unfold weakGot at h3
  have h4 := B.within_split' h3
  have r1 := B.rng_bytesRO (Satisfies.of_eq h4 rfl) (by decide)
  have h5 : m ⊨ W (pl.ρ "OPENSSL_memory_free" ↦ᵣ zeros 8) ∗
      (W (pl.ρ "OPENSSL_memory_alloc" ↦ᵣ zeros 8) ∗ W (roData pl) ∗ F) :=
    Satisfies.of_eq h4 (by ac_rfl)
  have r2 := B.rng_bytesRO h5 (by decide)
  unfold Lent weakGot
  exact B.Bnd_sep hro (B.Bnd_sep (B.Bnd_bytesRO _ _ r1) (B.Bnd_bytesRO _ _ r2))

theorem wordsAt_len (vs : List (BitVec 64)) :
    (vs.flatMap fun v => leN 8 v.toNat).length = 8 * vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, leN_length]; omega

theorem words_read0' {M : Memory} {a v : BitVec 64} {vs : List (BitVec 64)}
    (h : Readable M a ((v :: vs).flatMap fun w => leN 8 w.toNat)) : M.read64 a = v := by
  rw [List.flatMap_cons] at h
  have := read64_leN h 0 (by simp [leN_length]) v (take8_0 _ _ (leN_length _ _))
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

/-- The resources the method call takes from openv's frame. -/
abbrev MPre (env : LibEnv) (x : CtxG) (g : VecG) (er : Extra) (s0 : State)
    (ctx iv av tag np : BitVec 64) : SepProp :=
  W (bytesIn x.ro ctx x.c) ∗ W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (iovecsPre g.vs) ∗
  W (aadPre s0 (rsOf g tag er) g.as) ∗ W (bytesIn g.roT tag g.tagBuf) ∗ W (Extra.own g er) ∗
  W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ W (libState repC env g.q)

/-- The outcome part of what the method gives back, for the return value `w0`. -/
abbrev MRes (env : LibEnv) (k : Kind) (x : CtxG) (g : VecG) (w0 : BitVec 32) : SepProp :=
  match openErr k x.tl g.nonce.length g.tagBuf.length (inputs g.vs).length with
  | some e => ⌜w0 = 0#32⌝ ∗ iovecsPost g.vs (g.vs.map (·.o)) ∗ libPushed repC env g.q e
  | none =>
    iovecsPost g.vs (cutLike g.vs (k.stream x.key g.nonce (inputs g.vs))) ∗
      if (k.tag x.key g.nonce (aadOf g.as) (inputs g.vs)).take x.tl = g.tagBuf then
        ⌜w0 = 1#32⌝ ∗ libState repC env g.q
      else ⌜w0 = 0#32⌝ ∗ libPushed repC env g.q eBadDecrypt

/-- What the method gives back. -/
abbrev MPost (env : LibEnv) (k : Kind) (x : CtxG) (g : VecG) (er : Extra)
    (ctx iv av tag np : BitVec 64) (sf : State) : SepProp :=
  bytesIn x.ro ctx x.c ∗ arraysPre g.roI g.roA iv av g.vs g.as ∗ aadPost g.as ∗
  argPost g.nonceAt np g.nonce ∗ bytesIn g.roT tag g.tagBuf ∗ (Extra.own g er) ∗
  MRes env k x g (sf.readReg32 .x0)

/-- The clauses whose bytes `ReadInside` may name. -/
abbrev DX (g : VecG) (er : Extra) (tag : BitVec 64) : SepProp :=
  iovecsPre g.vs ∗ bytesIn g.roT tag g.tagBuf ∗ (Extra.own g er)

/-- The bytes read inside written memory read the same at the call. -/
theorem sameOn_call {g : VecG} {er : Extra} {s0 : State} {tag : BitVec 64} {m : Memory}
    {F0 F1 : SepProp} (hnoal : ∀ v ∈ g.vs, v.NoAlias) (hok : Extra.Ok g tag er)
    (h0 : s0.mem ⊨ DX g er tag ∗ F0) (h1 : m ⊨ DX g er tag ∗ F1) :
    SameOn s0.mem m (rsOf g tag er) := by
  intro r hr y hy
  exact same_read (det_run hnoal hok r hr y hy) h0 h1

/-- The two clauses of openv's entry state that read inside written memory, at `s1`. -/
theorem tr2 {g : VecG} {er : Extra} {s0 s1 : State} {tag np : BitVec 64}
    (hs : SameOn s0.mem s1.mem (rsOf g tag er)) :
    W (aadPre s0 (rsOf g tag er) g.as) ∗ W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ⊢
    W (aadPre s1 (rsOf g tag er) g.as) ∗ W (argPre g.nonceAt s1 (rsOf g tag er) np g.nonce) :=
  sepConj_mono (Arm.within_mono (aadPre_tr hs _)) (Arm.within_mono (argPre_tr hs _ _ _))

theorem pre_pack {C Ar I T L Lib Wd Fr Le G A N A' N' Ex : SepProp} {m : Memory}
    (h : m ⊨ (W A ∗ W N) ∗ (W C ∗ W Ar ∗ W I ∗ W T ∗ W L ∗ W Lib ∗ Wd ∗ Fr ∗ Le ∗ G))
    (htr : W A ∗ W N ⊢ W A' ∗ W N')
    (bw : B.Bnd Wd) (bf : B.Bnd Fr) (bl : B.Bnd Le) (hE : W Wd ∗ W Ar ⊢ W Ex) :
    m ⊨ W ((C ∗ Ex ∗ I ∗ A' ∗ N' ∗ T ∗ L ∗ Lib ∗ Fr) ∗ Le) ∗ G := by
  have h2 := sat_sep_mono h htr
  have h3 : m ⊨ (Wd ∗ Fr ∗ Le) ∗ ((W A' ∗ W N') ∗ (W C ∗ W Ar ∗ W I ∗ W T ∗ W L ∗ W Lib ∗ G)) :=
    Satisfies.of_eq h2 (by ac_rfl)
  have h4 := sat_sep_mono h3 (sepConj_mono (wbnd bw) (sepConj_mono (wbnd bf) (wbnd bl)))
  have h5 : m ⊨ ((W C ∗ (W Wd ∗ W Ar) ∗ W I ∗ W A' ∗ W N' ∗ W T ∗ W L ∗ W Lib ∗ W Fr) ∗ W Le) ∗ G :=
    Satisfies.of_eq h4 (by ac_rfl)
  refine sat_sep_mono h5 (Entails.trans (sepConj_mono (wcons (Entails.trans (sepConj_mono hE
    (wcons (wcons (wcons (wcons (wcons (Arm.within_merge _ _))))))) (Arm.within_merge _ _)))
    (Entails.refl _)) (Arm.within_merge _ _))

/-- The call to `aead_xchacha20_poly1305_openv_detached`. -/
theorem meth_x {env : LibEnv} (hE : EnvOk cpu env ex) (x : CtxG) (g : VecG) (er : Extra)
    (s0 : State) {s1 : State} (hrun : s1.status = .Running) {m : Memory}
    (hC : (P env.pl ex).CodeLoaded m)
    {r : BitVec 5 → BitVec 64} {S : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {ctx iv av tag np : BitVec 64} {G : SepProp} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (hrng : (S - 5424#64).toNat + 5440 ≤ 2 ^ 48)
    (hbl : B.Bnd (Lent env.pl))
    (hctx : CtxOk env.pl .xchacha x.key x.tl x.c) (hnoal : ∀ v ∈ g.vs, v.NoAlias)
    (hsh : g.InsideShape) (hsz : g.Sized)
    (r0 : r 0#5 = ctx) (r1 : r 1#5 = iv) (r2 : (r 2#5).toNat = g.vs.length) (r3 : r 3#5 = np)
    (r4 : (r 4#5).toNat = g.nonce.length) (r5 : r 5#5 = tag) (r6 : (r 6#5).toNat = g.tagBuf.length)
    (hd0 : Extra.Ok g tag er ∧ ∃ F0 : SepProp, s0.mem ⊨ DX g er tag ∗ F0)
    (hm : m ⊨ MPre env x g er s0 ctx iv av tag np ∗ wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗
      memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G)
    (hk : ∀ sf : State, Ret (P env.pl ex) r S v sf →
      (sf.mem ⊨ MPost env .xchacha x g er ctx iv av tag np sf ∗
        wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G) →
      Reach cpu (P env.pl ex) sf Q)
    (hoom : g.q = none → xOpenvFails x.key x.tl g →
      ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ G) → Q sf) :
    Reach cpu (P env.pl ex) (mkS s1 (bsslAeadLib.fnAddr env.pl xOpenvSym) r S ps m v) Q := by
  have hX := ChachaPolyPubfam.rx_aead_xchacha20_poly1305
  have hfr : fr "aead_xchacha20_poly1305_openv_detached" = 5424 := rfl
  have q0 : (mkS s1 (lib.fnAddr env.pl xOpenvSym) r S ps m v).readReg64 .x0 = ctx := r0
  have q1 : (mkS s1 (lib.fnAddr env.pl xOpenvSym) r S ps m v).readReg64 .x1 = iv := r1
  have q2 : (mkS s1 (lib.fnAddr env.pl xOpenvSym) r S ps m v).readReg64 .x2 = r 2#5 := rfl
  have q3 : (mkS s1 (lib.fnAddr env.pl xOpenvSym) r S ps m v).readReg64 .x3 = np := r3
  have q4 : (mkS s1 (lib.fnAddr env.pl xOpenvSym) r S ps m v).readReg64 .x4 = r 4#5 := rfl
  have q5 : (mkS s1 (lib.fnAddr env.pl xOpenvSym) r S ps m v).readReg64 .x5 = tag := r5
  have q6 : (mkS s1 (lib.fnAddr env.pl xOpenvSym) r S ps m v).readReg64 .x6 = r 6#5 := rfl
  -- the transport
  obtain ⟨hok, F0, hd0⟩ := hd0
  have hsame : SameOn s0.mem m (rsOf g tag er) := by
    refine sameOn_call hnoal hok hd0 (F1 := W (bytesIn x.ro ctx x.c) ∗
      W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (aadPre s0 (rsOf g tag er) g.as) ∗
      W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ W (libState repC env g.q) ∗
      wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G) ?_
    have h1 := B.unwithin (Satisfies.of_eq hm (by simp only [MPre]; ac_rfl) : m ⊨ W (iovecsPre g.vs) ∗
      (W (bytesIn g.roT tag g.tagBuf) ∗ W (Extra.own g er) ∗ W (bytesIn x.ro ctx x.c) ∗
      W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (aadPre s0 (rsOf g tag er) g.as) ∗
      W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ W (libState repC env g.q) ∗
      wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G))
    have h2 := B.unwithin (Satisfies.of_eq h1 (by ac_rfl) : m ⊨ W (bytesIn g.roT tag g.tagBuf) ∗
      (iovecsPre g.vs ∗ W (Extra.own g er) ∗ W (bytesIn x.ro ctx x.c) ∗
      W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (aadPre s0 (rsOf g tag er) g.as) ∗
      W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ W (libState repC env g.q) ∗
      wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G))
    have h3 := B.unwithin (Satisfies.of_eq h2 (by ac_rfl) : m ⊨ W (Extra.own g er) ∗
      (bytesIn g.roT tag g.tagBuf ∗ iovecsPre g.vs ∗ W (bytesIn x.ro ctx x.c) ∗
      W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (aadPre s0 (rsOf g tag er) g.as) ∗
      W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ W (libState repC env g.q) ∗
      wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G))
    exact Satisfies.of_eq h3 (by simp only [DX]; ac_rfl)
  -- `av` read back
  have hav : m.read64 S = av := by
    have := words_read0' (readable_of_rw (Satisfies.of_eq hm (by simp only [MPre]; ac_rfl) :
      m ⊨ wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ (MPre env x g er s0 ctx iv av tag np ∗
        memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G)))
    exact this
  -- the bounds of the new pieces
  have bw : B.Bnd (wordsAt S [av, BitVec.ofNat 64 g.as.length]) := by
    unfold wordsAt
    refine B.Bnd_bytes _ _ ?_
    rw [wordsAt_len]; unfold UserSpace.Range; simp only [List.length_cons, List.length_nil]
    bv_omega
  have bf : B.Bnd (memRegion (S - 5424#64) 5424) := by
    refine B.Bnd_memRegion _ _ ?_
    unfold UserSpace.Range; omega
  refine call_codeOk_gen ((x.c, x.key, x.tl, x.ro, g), er) hX.2 hE rfl G hrun hal hC ?_ ?_ ?_
  · simp only [Spec.allowOomWhen, q0, q1, q2, q3, q4, q5, q6, frame, stackFrame, mkS_sp, hfr]
    rw [pure_sepConj_eq _ ⟨hctx, hnoal, hsh, hsz, r2, r4, r6, hok⟩]
    simp only [MPre] at hm
    have hp := pre_pack (C := bytesIn x.ro ctx x.c) (Ar := arraysPre g.roI g.roA iv av g.vs g.as)
      (I := iovecsPre g.vs) (T := bytesIn g.roT tag g.tagBuf) (L := (Extra.own g er))
      (Lib := libState repC env g.q) (Wd := wordsAt S [av, BitVec.ofNat 64 g.as.length])
      (Fr := memRegion (S - 5424#64) 5424) (Le := Lent env.pl) (G := G)
      (A := aadPre s0 (rsOf g tag er) g.as) (N := argPre g.nonceAt s0 (rsOf g tag er) np g.nonce)
      (Satisfies.of_eq hm (by ac_rfl)) (tr2 (s1 := mkS s1 (lib.fnAddr env.pl xOpenvSym) r S ps m v) hsame)
      bw bf hbl (Entails.trans (Arm.within_merge _ _) (within_exists_intro (fun a =>
        wordsAt S [a, BitVec.ofNat 64 g.as.length] ∗ arraysPre g.roI g.roA iv a g.vs g.as) av))
    exact Satisfies.of_eq hp (by simp only [rsOf, Extra.own]; rfl)
  · intro sf hR hpost
    simp only [Spec.allowOomWhen, q0, q1, q3, q5, frame, stackFrame, mkS_sp, mkS_mem,
      hav, hfr] at hpost
    refine hk sf hR (Satisfies.of_eq hpost (by simp only [MPost, MRes, Extra.own]; ac_rfl))
  · intro sf ho hs
    rcases ho with ⟨⟨_, _, h⟩, _⟩ | ⟨_, hp⟩ | ⟨_, _, hx⟩ | ⟨hoom', hm'⟩
    · exact absurd h hs
    · exact (sat_false hp).elim
    · exact (sat_false hx).elim
    · simp only [UserSpace.Spec.within, withData, Spec.allowOomWhen] at hm'
      obtain ⟨hq, h⟩ := sat_pure_sep.mp hm'
      exact hoom hq.1 hq.2 sf hoom' h

end ChachaPolyPubfam.Open.PartE
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartE
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
/-! # Part E: the method call of `EVP_AEAD_CTX_openv_detached` for ChaCha20-Poly1305

`blr x9` lands on the 12-instruction wrapper `aead_chacha20_poly1305_openv_detached` at `0xb8`: it
saves `x29, x30` at `sp - 16`, reads the tag length (byte 568 of the context), the two words
`[av, na]` openv stored at its `sp`, passes the key (`ctx + 8`) and the three words `[av, na, tl]` to
the glue `chacha20_poly1305_openv_detached` at `0x820` (the imported
`internalOkAll_chacha20_poly1305_openv_detached_readRun_v2`, through its `internalOk` form), restores `x29, x30` and returns. Its 48 bytes
and the glue's 5264-byte frame lie in the 5424 bytes below openv's `sp`. Adapted from Part A. -/
/-! ## Instructions with their values named -/
theorem ex_ldrb_v (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    {b x : BitVec 64} (hb : r n = b) (hr : m.canRead (b + off) 1 = true)
    (hx : (m.read8 (b + off)).zeroExtend 64 = x) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t x) sp ps m v := by
  subst hb; rw [ex_ldrb_off t n ht hn off hr, hx]

theorem ex_ldp_gpr_v (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5)
    (off : BitVec 64) {base x y : BitVec 64} (hbase : r n = base)
    (hr1 : m.canRead (base + off) 8 = true) (hr2 : m.canRead (base + off + 8#64) 8 = true)
    (hx : m.read64 (base + off) = x) (hy : m.read64 (base + off + 8#64) = y) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.Offset (.gpr n) off))
        (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) (upd (upd r a x) b y) sp ps m v := by
  subst hbase; rw [ex_ldp64_gpr a b n ha hb hn off hr1 hr2, hx, hy]

theorem ex_ldp_sp_v (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) {x y : BitVec 64}
    (hr1 : m.canRead (sp + off) 8 = true) (hr2 : m.canRead (sp + off + 8#64) 8 = true)
    (hx : m.read64 (sp + off) = x) (hy : m.read64 (sp + off + 8#64) = y) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a x) b y) sp ps m v := by
  rw [ex_ldp64_sp a b ha hb off hal hr1 hr2, hx, hy]

theorem ex_add_imm_v (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) {x : BitVec 64}
    (hx : r n + imm.zeroExtend 64 = x) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d x) sp ps m v := by
  rw [ex_add_imm d n hd hn imm, hx]

theorem ex_add_gpr_sp_v (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 12) {x : BitVec 64}
    (hx : sp + imm.zeroExtend 64 = x) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d x) sp ps m v := by
  rw [ex_add_gpr_sp d hd imm, hx]

theorem ex_stp_sp_v (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) {x y : BitVec 64} (hx : r a = x) (hy : r b = y)
    (hw1 : m.canWrite (sp + off) 8 = true) (hw2 : m.canWrite (sp + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 (.gpr a) (.gpr b) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps ((m.write64 (sp + off) x).write64 (sp + off + 8#64) y) v := by
  rw [ex_stp64_sp a b ha hb off hal hw1 hw2, hx, hy]

theorem ex_str_sp_v (a : BitVec 5) (ha : a ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) {x : BitVec 64} (hx : r a = x)
    (hw : m.canWrite (sp + off) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr a) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (sp + off) x) v := by
  rw [ex_str64_sp a ha off hal hw, hx]

end ChachaPolyPubfam.Open.PartE
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartE
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
/-! ## Words and the frame -/
theorem unpack64_leN (v : BitVec 64) : unpack64 v = leN 8 v.toNat := by
  simp only [unpack64, leN, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem wordsAt_cons' (a v : BitVec 64) (vs : List (BitVec 64)) :
    wordsAt a (v :: vs) = (a ↦₆₄ v) ∗ wordsAt (a + 8#64) vs := by
  unfold wordsAt
  rw [List.flatMap_cons, pointsToBytes_append, pointsTo64_eq_bytes, unpack64_leN]
  simp [leN]

theorem words3' (a x y z : BitVec 64) :
    (a ↦₆₄ x) ∗ ((a + 8#64) ↦₆₄ y) ∗ ((a + 8#64 + 8#64) ↦₆₄ z) ⊢ wordsAt a [x, y, z] := by
  rw [wordsAt_cons', wordsAt_cons', wordsAt_cons', show wordsAt (a + 8#64 + 8#64 + 8#64) [] = emp from rfl,
    sepConj_emp]
  exact Entails.refl _

theorem words_region' (a : BitVec 64) (vs : List (BitVec 64)) :
    wordsAt a vs ⊢ memRegion a (8 * vs.length) := by
  unfold wordsAt
  have := bytes_entails_memRegion a (vs.flatMap fun v => leN 8 v.toNat)
  rwa [wordsAt_len] at this

/-- The 5424 bytes below openv's `sp` (`T = sp - 48`): 112 unused, the glue's 5264, then six cells. -/
theorem fr_split {m : Memory} {T : BitVec 64} {F : SepProp} (hm : m ⊨ memRegion (T - 5376#64) 5424 ∗ F) :
    ∃ c0 c1 c2 c3 c4 c5 : BitVec 64, m ⊨ (T ↦₆₄ c0) ∗ ((T + 8#64) ↦₆₄ c1) ∗ ((T + 8#64 + 8#64) ↦₆₄ c2) ∗
      ((T + 32#64) ↦₆₄ c4) ∗ ((T + 32#64 + 8#64) ↦₆₄ c5) ∗
      (memRegion (T - 5376#64) 112 ∗ memRegion (T - 5264#64) 5264 ∗ ((T + 24#64) ↦₆₄ c3)) ∗ F := by
  have e1 : T - 5376#64 + BitVec.ofNat 64 112 = T - 5264#64 := by bv_omega
  have e2 : T - 5264#64 + BitVec.ofNat 64 5264 = T := by bv_omega
  have e3 : T + BitVec.ofNat 64 8 + BitVec.ofNat 64 16 = T + 24#64 := by bv_omega
  have e4 : T + 24#64 + BitVec.ofNat 64 8 = T + 32#64 := by bv_omega
  have h1 := sat_split 112 5312 (by omega) hm
  rw [e1] at h1
  have h2 := sat_split 5264 48 (by omega) (Satisfies.of_eq h1 (by ac_rfl) :
    m ⊨ memRegion (T - 5264#64) 5312 ∗ (memRegion (T - 5376#64) 112 ∗ F))
  rw [e2] at h2
  have h3 := sat_split 8 40 (by omega) (Satisfies.of_eq h2 (by ac_rfl) :
    m ⊨ memRegion T 48 ∗ (memRegion (T - 5264#64) 5264 ∗ memRegion (T - 5376#64) 112 ∗ F))
  obtain ⟨c0, h4⟩ := sat_cell h3
  have h5 := sat_split 16 24 (by omega) (Satisfies.of_eq h4 (by ac_rfl) :
    m ⊨ memRegion (T + BitVec.ofNat 64 8) 40 ∗ ((T ↦₆₄ c0) ∗ memRegion (T - 5264#64) 5264 ∗
      memRegion (T - 5376#64) 112 ∗ F))
  rw [e3] at h5
  obtain ⟨c1, c2, h6⟩ := sat_cells2 h5
  have h7 := sat_split 8 16 (by omega) (Satisfies.of_eq h6 (by ac_rfl) :
    m ⊨ memRegion (T + 24#64) 24 ∗ (((T + BitVec.ofNat 64 8) ↦₆₄ c1) ∗
      ((T + BitVec.ofNat 64 8 + 8#64) ↦₆₄ c2) ∗ (T ↦₆₄ c0) ∗ memRegion (T - 5264#64) 5264 ∗
      memRegion (T - 5376#64) 112 ∗ F))
  obtain ⟨c3, h8⟩ := sat_cell h7
  rw [e4] at h8
  obtain ⟨c4, c5, h9⟩ := sat_cells2 (Satisfies.of_eq h8 (by ac_rfl) :
    m ⊨ memRegion (T + 32#64) 16 ∗ (((T + 24#64) ↦₆₄ c3) ∗ ((T + BitVec.ofNat 64 8) ↦₆₄ c1) ∗
      ((T + BitVec.ofNat 64 8 + 8#64) ↦₆₄ c2) ∗ (T ↦₆₄ c0) ∗ memRegion (T - 5264#64) 5264 ∗
      memRegion (T - 5376#64) 112 ∗ F))
  exact ⟨c0, c1, c2, c3, c4, c5, Satisfies.of_eq h9 (by ac_rfl)⟩

theorem fr_merge {m : Memory} {T a b c c3 c4 c5 : BitVec 64} {F : SepProp}
    (hm : m ⊨ (memRegion (T - 5376#64) 112 ∗ memRegion (T - 5264#64) 5264 ∗ wordsAt T [a, b, c] ∗
      ((T + 24#64) ↦₆₄ c3) ∗ ((T + 32#64) ↦₆₄ c4) ∗ ((T + 32#64 + 8#64) ↦₆₄ c5)) ∗ F) :
    m ⊨ memRegion (T - 5376#64) 5424 ∗ F := by
  have h1 := sat_cells2_region (Satisfies.of_eq hm (by ac_rfl) :
    m ⊨ ((T + 32#64) ↦₆₄ c4) ∗ ((T + 32#64 + 8#64) ↦₆₄ c5) ∗ (wordsAt T [a, b, c] ∗
      ((T + 24#64) ↦₆₄ c3) ∗ memRegion (T - 5376#64) 112 ∗ memRegion (T - 5264#64) 5264 ∗ F))
  have h2 := sat_cell_region (Satisfies.of_eq h1 (by ac_rfl) :
    m ⊨ ((T + 24#64) ↦₆₄ c3) ∗ (memRegion (T + 32#64) 16 ∗ wordsAt T [a, b, c] ∗
      memRegion (T - 5376#64) 112 ∗ memRegion (T - 5264#64) 5264 ∗ F))
  have h3 := sat_merge (n := 8) (k := 16) (by bv_omega) (by omega) (by omega) h2
  have h4 := sat_sep_mono (Satisfies.of_eq h3 (by ac_rfl) :
    m ⊨ wordsAt T [a, b, c] ∗ (memRegion (T + 24#64) (8 + 16) ∗
      memRegion (T - 5376#64) 112 ∗ memRegion (T - 5264#64) 5264 ∗ F)) (words_region' T [a, b, c])
  have h5 := sat_merge (n := 24) (k := 24) (b := T + 24#64) (by bv_omega) (by omega) (by omega) h4
  have h6 := sat_merge (n := 5264) (k := 48) (a := T - 5264#64) (b := T) (by bv_omega) (by omega)
    (by omega) (Satisfies.of_eq h5 (by ac_rfl) : m ⊨ memRegion (T - 5264#64) 5264 ∗
      (memRegion T (24 + 24) ∗ memRegion (T - 5376#64) 112 ∗ F))
  exact sat_merge (n := 112) (k := 5312) (a := T - 5376#64) (b := T - 5264#64) (by bv_omega)
    (by omega) (by omega) (Satisfies.of_eq h6 (by ac_rfl) : m ⊨ memRegion (T - 5376#64) 112 ∗
      (memRegion (T - 5264#64) (5264 + 48) ∗ F))

/-! ## Registers -/

theorem kept_wrap {r rc rg : BitVec 5 → BitVec 64}
    (hc : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 29 → rc k = r k)
    (hg : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → rg k = rc k) :
    ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → upd (upd rg 29#5 (r 29#5)) 30#5 (r 30#5) k = r k := by
  intro k h1 h2
  by_cases h29 : k = 29#5
  · subst h29; simp [upd]
  · have h29' : k.toNat ≠ 29 := fun e => h29 (BitVec.eq_of_toNat_eq (by simp [e]))
    have h30 : k ≠ 30#5 := by intro e; subst e; simp at h2
    rw [upd_ne _ _ h30, upd_ne _ _ h29, hg k h1 h2, hc k h1 (by omega)]

theorem zext_ofNat8' (tl : Nat) (h : tl < 256) :
    ((BitVec.ofNat 8 tl).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 tl := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem bytesIn_append' (ro : Bool) (a : BitVec 64) (xs ys : List (BitVec 8)) :
    bytesIn ro a (xs ++ ys) = bytesIn ro a xs ∗ bytesIn ro (a + BitVec.ofNat 64 xs.length) ys := by
  unfold bytesIn; cases ro
  · exact pointsToBytes_append a xs ys
  · exact pointsToBytesRO_append a xs ys

theorem bytesIn_split' (ro : Bool) (a : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (hn : n ≤ bs.length) :
    bytesIn ro a bs = bytesIn ro a (bs.take n) ∗ bytesIn ro (a + BitVec.ofNat 64 n) (bs.drop n) := by
  have := bytesIn_append' ro a (bs.take n) (bs.drop n)
  rwa [List.take_append_drop, List.length_take_of_le hn] at this

theorem words_read0 {M : Memory} {a v : BitVec 64} {vs : List (BitVec 64)}
    (h : Readable M a ((v :: vs).flatMap fun w => leN 8 w.toNat)) : M.read64 a = v := by
  rw [List.flatMap_cons] at h
  have := read64_leN h 0 (by simp [leN_length]) v (take8_0 _ _ (leN_length _ _))
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

theorem reach_gen_regs {p : Program} {Q : State → Prop} {s : State} {pc : BitVec 64}
    {r' : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (h : ∀ RR : BitVec 5 → BitVec 64, RR = r' → Reach cpu p (mkS s pc RR sp ps m v) Q) :
    Reach cpu p (mkS s pc r' sp ps m v) Q := h _ rfl

theorem r32_x0_upd (s0 : State) (pc sp : BitVec 64) (r : BitVec 5 → BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) (a b : BitVec 64) :
    (mkS s0 pc (upd (upd r 29#5 a) 30#5 b) sp ps m v).readReg32 .x0 =
      (mkS s0 pc r sp ps m v).readReg32 .x0 := by
  show ((upd (upd r 29#5 a) 30#5 b) 0#5).truncate 32 = (r 0#5).truncate 32
  simp [upd]

/-- The two stack words. -/
theorem words2_read {M : Memory} {sp av w : BitVec 64}
    (h : Readable M sp ([av, w].flatMap fun v => leN 8 v.toNat)) :
    M.canRead (sp + BitVec.ofNat 64 0) 8 = true ∧ M.read64 (sp + BitVec.ofNat 64 0) = av ∧
    M.canRead (sp + BitVec.ofNat 64 8) 8 = true ∧ M.read64 (sp + BitVec.ofNat 64 8) = w := by
  have e : [av, w].flatMap (fun v => leN 8 v.toNat) = leN 8 av.toNat ++ leN 8 w.toNat := by
    simp
  rw [e] at h
  have hl : (leN 8 av.toNat ++ leN 8 w.toNat).length = 16 := by simp [leN_length]
  exact ⟨canRead_at h 0 8 (by omega), read64_leN h 0 (by omega) _ (take8_0 _ _ (leN_length _ _)),
    canRead_at h 8 8 (by omega),
    read64_leN h 8 (by omega) _ (take8_8' _ _ (leN_length _ _) (leN_length _ _))⟩

/-! ## Reads from openv's frame -/
theorem rd_ctx {env : LibEnv} {x : CtxG} {g : VecG} {er : Extra} {s0 : State}
    {ctx iv av tag np : BitVec 64} {M : Memory} {X Y : SepProp} {S : BitVec 64} {ws : List (BitVec 64)}
    (h : M ⊨ X ∗ (wordsAt S ws ∗ MPre env x g er s0 ctx iv av tag np ∗ Y)) : Readable M ctx x.c := by
  refine readable_of_bytesIn (B.unwithin (Satisfies.of_eq h (by simp only [MPre, W]; ac_rfl) :
    M ⊨ W (bytesIn x.ro ctx x.c) ∗ (X ∗ wordsAt S ws ∗ (W (arraysPre g.roI g.roA iv av g.vs g.as) ∗
      W (iovecsPre g.vs) ∗ W (aadPre s0 (rsOf g tag er) g.as) ∗
      W (bytesIn g.roT tag g.tagBuf) ∗ W (Extra.own g er) ∗
      W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗
      W (libState repC env g.q)) ∗ Y)))

theorem rd_words {M : Memory} {X Y : SepProp} {S a b : BitVec 64}
    (h : M ⊨ X ∗ (wordsAt S [a, b] ∗ Y)) :
    M.canRead S 8 = true ∧ M.read64 S = a ∧ M.canRead (S + 8#64) 8 = true ∧ M.read64 (S + 8#64) = b := by
  have := words2_read (readable_of_rw (Satisfies.of_eq h (by ac_rfl) : M ⊨ wordsAt S [a, b] ∗ (X ∗ Y)))
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  exact this

/-! ## The glue call -/
/-- What the glue takes: as `MPre`, with the key at `ka` for the context. -/
abbrev GPre (env : LibEnv) (x : CtxG) (g : VecG) (er : Extra) (s0 : State)
    (ka iv av tag np : BitVec 64) : SepProp :=
  W (bytesIn x.ro ka x.key) ∗ W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (iovecsPre g.vs) ∗
  W (aadPre s0 (rsOf g tag er) g.as) ∗ W (bytesIn g.roT tag g.tagBuf) ∗ W (Extra.own g er) ∗
  W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ W (libState repC env g.q)

/-- What the glue gives back. -/
abbrev GPost (env : LibEnv) (x : CtxG) (g : VecG) (er : Extra) (ka iv av tag np : BitVec 64)
    (sf : State) : SepProp :=
  bytesIn x.ro ka x.key ∗ arraysPre g.roI g.roA iv av g.vs g.as ∗ aadPost g.as ∗
  argPost g.nonceAt np g.nonce ∗ bytesIn g.roT tag g.tagBuf ∗ (Extra.own g er) ∗
  MRes env .chacha x g (sf.readReg32 .x0)

/-- The call to `chacha20_poly1305_openv_detached` (at `0x820`). -/
theorem glue_call {env : LibEnv} (hE : EnvOk cpu env ex) (x : CtxG) (g : VecG) (er : Extra)
    (s0 : State) {s1 : State} (hrun : s1.status = .Running) {M : Memory}
    (hC : (P env.pl ex).CodeLoaded M)
    {RR : BitVec 5 → BitVec 64} {T : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {ka iv av tag np : BitVec 64} {Fc : SepProp} {Q : State → Prop}
    (hal : T &&& 0b1111#64 = 0#64)
    (bw : B.Bnd (wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl]))
    (bf : B.Bnd (memRegion (T - 5264#64) 5264)) (hbl : B.Bnd (Lent env.pl))
    (hkl : x.key.length = 32) (htl1 : 1 ≤ x.tl) (htl16 : x.tl ≤ 16)
    (hnoal : ∀ v ∈ g.vs, v.NoAlias) (hsh : g.InsideShape) (hsz : g.Sized)
    (q0 : RR 0#5 = ka) (q1 : RR 1#5 = iv) (q2 : (RR 2#5).toNat = g.vs.length) (q3 : RR 3#5 = np)
    (q4 : (RR 4#5).toNat = g.nonce.length) (q5 : RR 5#5 = tag) (q6 : (RR 6#5).toNat = g.tagBuf.length)
    (hd0 : Extra.Ok g tag er ∧ ∃ F0 : SepProp, s0.mem ⊨ DX g er tag ∗ F0)
    (hm : M ⊨ GPre env x g er s0 ka iv av tag np ∗
      wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗
      memRegion (T - 5264#64) 5264 ∗ Lent env.pl ∗ Fc)
    (hk : ∀ sf : State, Ret (P env.pl ex) RR T v sf →
      (sf.mem ⊨ GPost env x g er ka iv av tag np sf ∗
        wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗
        memRegion (T - 5264#64) 5264 ∗ Lent env.pl ∗ Fc) → Reach cpu (P env.pl ex) sf Q)
    (hoom : g.q = none → gOpenvFails x.key x.tl g →
      ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ Fc) → Q sf) :
    Reach cpu (P env.pl ex) (mkS s1 (A env.pl 2080) RR T ps M v) Q := by
  have hG := ChachaPolyPubfam.rx_chacha20_poly1305
  have hfr : fr "chacha20_poly1305_openv_detached" = 5264 := rfl
  have hfn : lib.fnAddr env.pl glueOpenvSym = A env.pl 2080 :=
    fnAddr_of (by unfold glueOpenvSym bsslAeadText; decide +kernel)
  have p0 : (mkS s1 (A env.pl 2080) RR T ps M v).readReg64 .x0 = ka := q0
  have p1 : (mkS s1 (A env.pl 2080) RR T ps M v).readReg64 .x1 = iv := q1
  have p2 : (mkS s1 (A env.pl 2080) RR T ps M v).readReg64 .x2 = RR 2#5 := rfl
  have p3 : (mkS s1 (A env.pl 2080) RR T ps M v).readReg64 .x3 = np := q3
  have p4 : (mkS s1 (A env.pl 2080) RR T ps M v).readReg64 .x4 = RR 4#5 := rfl
  have p5 : (mkS s1 (A env.pl 2080) RR T ps M v).readReg64 .x5 = tag := q5
  have p6 : (mkS s1 (A env.pl 2080) RR T ps M v).readReg64 .x6 = RR 6#5 := rfl
  obtain ⟨hok, F0, hd0⟩ := hd0
  have hsame : SameOn s0.mem M (rsOf g tag er) := by
    refine sameOn_call hnoal hok hd0 (F1 := W (bytesIn x.ro ka x.key) ∗
      W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (aadPre s0 (rsOf g tag er) g.as) ∗
      W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ W (libState repC env g.q) ∗
      wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗
      memRegion (T - 5264#64) 5264 ∗ Lent env.pl ∗ Fc) ?_
    have h1 := B.unwithin (Satisfies.of_eq hm (by simp only [GPre]; ac_rfl) : M ⊨ W (iovecsPre g.vs) ∗
      (W (bytesIn g.roT tag g.tagBuf) ∗ W (Extra.own g er) ∗ W (bytesIn x.ro ka x.key) ∗
      W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (aadPre s0 (rsOf g tag er) g.as) ∗
      W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ W (libState repC env g.q) ∗
      wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗
      memRegion (T - 5264#64) 5264 ∗ Lent env.pl ∗ Fc))
    have h2 := B.unwithin (Satisfies.of_eq h1 (by ac_rfl) : M ⊨ W (bytesIn g.roT tag g.tagBuf) ∗
      (iovecsPre g.vs ∗ W (Extra.own g er) ∗ W (bytesIn x.ro ka x.key) ∗
      W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (aadPre s0 (rsOf g tag er) g.as) ∗
      W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ W (libState repC env g.q) ∗
      wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗
      memRegion (T - 5264#64) 5264 ∗ Lent env.pl ∗ Fc))
    have h3 := B.unwithin (Satisfies.of_eq h2 (by ac_rfl) : M ⊨ W (Extra.own g er) ∗
      (bytesIn g.roT tag g.tagBuf ∗ iovecsPre g.vs ∗ W (bytesIn x.ro ka x.key) ∗
      W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (aadPre s0 (rsOf g tag er) g.as) ∗
      W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ W (libState repC env g.q) ∗
      wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗
      memRegion (T - 5264#64) 5264 ∗ Lent env.pl ∗ Fc))
    exact Satisfies.of_eq h3 (by simp only [DX]; ac_rfl)
  have hav : M.read64 T = av := words_read0 (readable_of_rw (Satisfies.of_eq hm (by ac_rfl) :
    M ⊨ wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗
      (GPre env x g er s0 ka iv av tag np ∗ memRegion (T - 5264#64) 5264 ∗ Lent env.pl ∗ Fc)))
  refine call_codeOk_gen ((x.key, x.ro, x.tl, g), er) hG.2 hE hfn.symm Fc hrun hal hC ?_ ?_ ?_
  · simp only [Spec.allowOomWhen, p0, p1, p2, p3, p4, p5, p6, frame, stackFrame, mkS_sp, hfr]
    rw [pure_sepConj_eq _ ⟨hkl, htl1, htl16, hnoal, hsh, hsz, q2, q4, q6, hok⟩]
    simp only [GPre] at hm
    have hp := pre_pack (C := bytesIn x.ro ka x.key) (Ar := arraysPre g.roI g.roA iv av g.vs g.as)
      (I := iovecsPre g.vs) (T := bytesIn g.roT tag g.tagBuf) (L := (Extra.own g er))
      (Lib := libState repC env g.q)
      (Wd := wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl])
      (Fr := memRegion (T - 5264#64) 5264) (Le := Lent env.pl) (G := Fc)
      (A := aadPre s0 (rsOf g tag er) g.as) (N := argPre g.nonceAt s0 (rsOf g tag er) np g.nonce)
      (Satisfies.of_eq hm (by ac_rfl)) (tr2 (s1 := mkS s1 (A env.pl 2080) RR T ps M v) hsame)
      bw bf hbl (Entails.trans (Arm.within_merge _ _) (within_exists_intro (fun a =>
        wordsAt T [a, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗
          arraysPre g.roI g.roA iv a g.vs g.as) av))
    exact Satisfies.of_eq hp (by simp only [rsOf, Extra.own]; rfl)
  · intro sf hR hpost
    simp only [Spec.allowOomWhen, p0, p1, p3, p5, frame, stackFrame, mkS_sp, mkS_mem,
      hav, hfr] at hpost
    exact hk sf hR (Satisfies.of_eq hpost
      (by simp only [GPost, MRes, openErr, Kind.stream, Kind.tag, Extra.own]; ac_rfl))
  · intro sf ho hs
    rcases ho with ⟨⟨_, _, h⟩, _⟩ | ⟨_, hp⟩ | ⟨_, _, hx⟩ | ⟨hoom', hm'⟩
    · exact absurd h hs
    · exact (sat_false hp).elim
    · exact (sat_false hx).elim
    · simp only [UserSpace.Spec.within, withData, Spec.allowOomWhen] at hm'
      obtain ⟨hq, h⟩ := sat_pure_sep.mp hm'
      exact hoom hq.1 hq.2 sf hoom' h

/-- The call to `aead_chacha20_poly1305_openv_detached` (the wrapper at `0xb8`). -/
theorem meth_c {env : LibEnv} (hE : EnvOk cpu env ex) (x : CtxG) (g : VecG) (er : Extra)
    (s0 : State) {s1 : State} (hrun : s1.status = .Running) {m : Memory}
    (hC : (P env.pl ex).CodeLoaded m)
    {r : BitVec 5 → BitVec 64} {S : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {ctx iv av tag np : BitVec 64} {G : SepProp} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (hrng : (S - 5424#64).toNat + 5440 ≤ 2 ^ 48)
    (hbl : B.Bnd (Lent env.pl))
    (hctx : CtxOk env.pl .chacha x.key x.tl x.c) (hnoal : ∀ v ∈ g.vs, v.NoAlias)
    (hsh : g.InsideShape) (hsz : g.Sized)
    (r0 : r 0#5 = ctx) (r1 : r 1#5 = iv) (r2 : (r 2#5).toNat = g.vs.length) (r3 : r 3#5 = np)
    (r4 : (r 4#5).toNat = g.nonce.length) (r5 : r 5#5 = tag) (r6 : (r 6#5).toNat = g.tagBuf.length)
    (hd0 : Extra.Ok g tag er ∧ ∃ F0 : SepProp, s0.mem ⊨ DX g er tag ∗ F0)
    (hm : m ⊨ MPre env x g er s0 ctx iv av tag np ∗ wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗
      memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G)
    (hk : ∀ sf : State, Ret (P env.pl ex) r S v sf →
      (sf.mem ⊨ MPost env .chacha x g er ctx iv av tag np sf ∗
        wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G) →
      Reach cpu (P env.pl ex) sf Q)
    (hoom : g.q = none → gOpenvFails x.key x.tl g →
      ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ G) → Q sf) :
    Reach cpu (P env.pl ex) (St env.pl s1 0xb8 r S ps m v) Q := by
  have hP := placeable hE
  obtain ⟨hlen0, _, hkl, hkey, htlb, htl1, htl16⟩ := hctx
  have hlen : x.c.length = 576 := hlen0
  have htl : x.c[568]'(by omega) = BitVec.ofNat 8 x.tl := by
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at htlb
  have hsplit : bytesIn x.ro ctx x.c = bytesIn x.ro ctx (x.c.take 8) ∗
      (bytesIn x.ro (ctx + 8#64) x.key ∗ bytesIn x.ro (ctx + 8#64 + 32#64) ((x.c.drop 8).drop 32)) := by
    rw [bytesIn_split' x.ro ctx x.c 8 (by omega),
      bytesIn_split' x.ro (ctx + BitVec.ofNat 64 8) (x.c.drop 8) 32 (by simp; omega), hkey]
  have halT : (S - 48#64) &&& 0b1111#64 = 0#64 := align_sub S 48 (by decide) (by decide) hal
  have hS48 : S - 5424#64 = S - 48#64 - 5376#64 := by bv_omega
  have bw : B.Bnd (wordsAt (S - 48#64) [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl]) := by
    unfold wordsAt
    refine B.Bnd_bytes _ _ ?_
    rw [wordsAt_len]; unfold UserSpace.Range; simp only [List.length_cons, List.length_nil]
    bv_omega
  have bf : B.Bnd (memRegion (S - 48#64 - 5264#64) 5264) := by
    refine B.Bnd_memRegion _ _ ?_
    unfold UserSpace.Range; bv_omega
  have eA : S - 48#64 + 32#64 + 16#64 = S := by bv_omega
  have eR : S - 48#64 + 48#64 = S := by bv_omega
  rw [hS48] at hm hk
  generalize hT : S - 48#64 = T at hm hk halT bw bf eA eR
  obtain ⟨c0, c1, c2, c3, c4, c5, hm1⟩ := fr_split (Satisfies.of_eq hm (by ac_rfl) :
    m ⊨ memRegion (T - 5376#64) 5424 ∗ (wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗
      MPre env x g er s0 ctx iv av tag np ∗ Lent env.pl ∗ G))
  -- 0: sub sp, sp, #48
  refine go hP hrun hC sl_W 0 _ (by rfl) (ex_sub_sp 0x030#12) ?_
  rw [A4, show (0x030#12 : BitVec 12).zeroExtend 64 = 48#64 from rfl, hT]
  -- 1: stp x29, x30, [sp, #32]
  obtain ⟨w1, w2, n1⟩ := stp_sat (x := r 29#5) (y := r 30#5) (Satisfies.of_eq hm1 (by ac_rfl) :
    m ⊨ ((T + 32#64) ↦₆₄ c4) ∗ ((T + 32#64 + 8#64) ↦₆₄ c5) ∗
      (((T ↦₆₄ c0) ∗ ((T + 8#64) ↦₆₄ c1) ∗ ((T + 8#64 + 8#64) ↦₆₄ c2)) ∗
      (wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ MPre env x g er s0 ctx iv av tag np ∗
        (memRegion (T - 5376#64) 112 ∗ memRegion (T - 5264#64) 5264 ∗ ((T + 24#64) ↦₆₄ c3)) ∗
        Lent env.pl ∗ G)))
  refine goC hP hrun hC sl_W 1 _ (by rfl)
    (ex_stp64_sp 29#5 30#5 (by decide) (by decide) 32#64 halT w1 w2) (fun hC1 => ?_)
  rw [A4]
  generalize (m.write64 (T + 32#64) (r 29#5)).write64 (T + 32#64 + 8#64) (r 30#5) = M1 at n1 hC1 ⊢
  -- 2: add x29, sp, #32
  refine go hP hrun hC1 sl_W 2 _ (by rfl)
    (ex_add_gpr_sp_v 29#5 (by decide) 0x020#12 (x := T + 32#64) rfl) ?_
  rw [A4]
  -- 3: ldrb w10, [x0, #0x238]
  have n1' : M1 ⊨ (((T + 32#64) ↦₆₄ r 29#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r 30#5) ∗
      ((T ↦₆₄ c0) ∗ ((T + 8#64) ↦₆₄ c1) ∗ ((T + 8#64 + 8#64) ↦₆₄ c2))) ∗
      (wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ MPre env x g er s0 ctx iv av tag np ∗
        ((memRegion (T - 5376#64) 112 ∗ memRegion (T - 5264#64) 5264 ∗ ((T + 24#64) ↦₆₄ c3)) ∗
        Lent env.pl ∗ G)) := Satisfies.of_eq n1 (by ac_rfl)
  have hrc := rd_ctx n1'
  have hb568 := (hrc 568 (by omega)).1
  have hcr := canRead_slice hrc 568 1 (by omega)
  refine go hP hrun hC1 sl_W 3 _ (by rfl) (ex_ldrb_v 10#5 0#5 (by decide) (by decide) 0x238#64
    (b := ctx) (x := BitVec.ofNat 64 x.tl) (by simp [upd, r0]) hcr
    (by rw [hb568, htl, zext_ofNat8' _ (by omega)])) ?_
  rw [A4]
  -- 4: ldp x8, x9, [x29, #16]
  have hw := rd_words n1'
  refine go hP hrun hC1 sl_W 4 _ (by rfl) (ex_ldp_gpr_v 8#5 9#5 29#5 (by decide) (by decide)
    (by decide) 16#64 (base := T + 32#64) (x := av) (y := BitVec.ofNat 64 g.as.length) (by simp [upd])
    (by rw [eA]; exact hw.1) (by rw [eA]; exact hw.2.2.1) (by rw [eA]; exact hw.2.1)
    (by rw [eA]; exact hw.2.2.2)) ?_
  rw [A4]
  -- 5: add x0, x0, #8
  refine go hP hrun hC1 sl_W 5 _ (by rfl) (ex_add_imm_v 0#5 0#5 (by decide) (by decide) 0x008#12
    (x := ctx + 8#64) (by simp [upd, r0])) ?_
  rw [A4]
  -- 6: stp x9, x10, [sp, #8]
  obtain ⟨w3, w4, n2⟩ := stp_sat (x := BitVec.ofNat 64 g.as.length) (y := BitVec.ofNat 64 x.tl)
    (Satisfies.of_eq n1 (by ac_rfl) : M1 ⊨ ((T + 8#64) ↦₆₄ c1) ∗ ((T + 8#64 + 8#64) ↦₆₄ c2) ∗
      (((T + 32#64) ↦₆₄ r 29#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r 30#5) ∗ (T ↦₆₄ c0) ∗
      (wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ MPre env x g er s0 ctx iv av tag np ∗
        (memRegion (T - 5376#64) 112 ∗ memRegion (T - 5264#64) 5264 ∗ ((T + 24#64) ↦₆₄ c3)) ∗
        Lent env.pl ∗ G)))
  refine goC hP hrun hC1 sl_W 6 _ (by rfl) (ex_stp_sp_v 9#5 10#5 (by decide) (by decide) 8#64 halT
    (x := BitVec.ofNat 64 g.as.length) (y := BitVec.ofNat 64 x.tl) (by simp [upd]) (by simp [upd])
    w3 w4) (fun hC2 => ?_)
  rw [A4]
  generalize (M1.write64 (T + 8#64) (BitVec.ofNat 64 g.as.length)).write64 (T + 8#64 + 8#64)
    (BitVec.ofNat 64 x.tl) = M2 at n2 hC2 ⊢
  -- 7: str x8, [sp]
  have n2' : M2 ⊨ (T ↦₆₄ c0) ∗ ((((T + 8#64) ↦₆₄ BitVec.ofNat 64 g.as.length) ∗
      ((T + 8#64 + 8#64) ↦₆₄ BitVec.ofNat 64 x.tl)) ∗
      ((T + 32#64) ↦₆₄ r 29#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r 30#5) ∗
      (wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ MPre env x g er s0 ctx iv av tag np ∗
        (memRegion (T - 5376#64) 112 ∗ memRegion (T - 5264#64) 5264 ∗ ((T + 24#64) ↦₆₄ c3)) ∗
        Lent env.pl ∗ G)) := Satisfies.of_eq n2 (by ac_rfl)
  have hw5 := (sat64_read n2').2.2
  have n3 := sat64_write n2' av
  refine goC hP hrun hC2 sl_W 7 _ (by rfl) (ex_str_sp_v 8#5 (by decide) 0#64 halT (x := av)
    (by simp [upd]) (by rw [BitVec.add_zero]; exact hw5)) (fun hC3 => ?_)
  rw [A4, BitVec.add_zero]
  rw [BitVec.add_zero] at hC3
  generalize M2.write64 T av = M3 at n3 hC3 ⊢
  -- 8: bl chacha20_poly1305_openv_detached
  refine go_call hP hrun hC3 sl_W 8 216 2080 glueOpenvSym (by decide +kernel) (by decide +kernel)
    (by unfold glueOpenvSym bsslAeadText; decide +kernel) ?_
  refine reach_gen_regs (fun RR hRR => ?_)
  have hne : ∀ k i : BitVec 5, 19 ≤ k.toNat → k.toNat < 29 → (i.toNat < 19 ∨ 29 ≤ i.toNat) → k ≠ i :=
    fun k i h1 h2 hi e => by subst e; omega
  have hcR : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 29 → RR k = r k := by
    intro k h1 h2
    subst hRR
    simp [upd, hne k 30#5 h1 h2 (by decide), hne k 0#5 h1 h2 (by decide),
      hne k 9#5 h1 h2 (by decide), hne k 8#5 h1 h2 (by decide), hne k 10#5 h1 h2 (by decide),
      hne k 29#5 h1 h2 (by decide)]
  have q30 : RR 30#5 = A env.pl 220 := by subst hRR; simp [upd]
  have n4 : M3 ⊨ ((T ↦₆₄ av) ∗ ((T + 8#64) ↦₆₄ BitVec.ofNat 64 g.as.length) ∗
      ((T + 8#64 + 8#64) ↦₆₄ BitVec.ofNat 64 x.tl)) ∗ (W (bytesIn x.ro ctx x.c) ∗
      ((W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (iovecsPre g.vs) ∗
      W (aadPre s0 (rsOf g tag er) g.as) ∗ W (bytesIn g.roT tag g.tagBuf) ∗ W (Extra.own g er) ∗
      W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ W (libState repC env g.q)) ∗
      ((T + 32#64) ↦₆₄ r 29#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r 30#5) ∗
      wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗
      (memRegion (T - 5376#64) 112 ∗ memRegion (T - 5264#64) 5264 ∗ ((T + 24#64) ↦₆₄ c3)) ∗
      Lent env.pl ∗ G)) := Satisfies.of_eq n3 (by simp only [MPre, W]; ac_rfl)
  have n5 := Satisfies.mono (sepConj_mono (words3' T _ _ _) (sepConj_mono
    (Entails.trans (Arm.within_mono (Entails.of_eq hsplit)) (Entails.trans (Arm.within_split _ _)
      (sepConj_mono (Entails.refl _) (Arm.within_split _ _)))) (Entails.refl _))) n4
  refine glue_call hE x g er s0 hrun hC3 (ka := ctx + 8#64) (iv := iv) (av := av) (tag := tag)
    (np := np)
    (Fc := ((T + 32#64) ↦₆₄ r 29#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r 30#5) ∗
      (W (bytesIn x.ro ctx (x.c.take 8)) ∗ W (bytesIn x.ro (ctx + 8#64 + 32#64) ((x.c.drop 8).drop 32))) ∗
      wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗
      (memRegion (T - 5376#64) 112 ∗ ((T + 24#64) ↦₆₄ c3)) ∗ G)
    halT bw bf hbl hkl htl1 htl16 hnoal hsh hsz
    (by subst hRR; simp [upd]) (by subst hRR; simp [upd, r1]) (by subst hRR; simp [upd, r2])
    (by subst hRR; simp [upd, r3]) (by subst hRR; simp [upd, r4]) (by subst hRR; simp [upd, r5])
    (by subst hRR; simp [upd, r6]) hd0
    (Satisfies.of_eq n5 (by simp only [GPre, W]; ac_rfl)) ?_ ?_
  · intro sf hret hpost
    refine Reach.congr (mkS_of_ret hret (pc := A env.pl 220) q30) ?_
    obtain ⟨x29, c29, x30, c30⟩ := pop2 (Satisfies.of_eq hpost (by ac_rfl) :
      sf.mem ⊨ ((T + 32#64) ↦₆₄ r 29#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r 30#5) ∗
        (GPost env x g er (ctx + 8#64) iv av tag np sf ∗
        wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗
        memRegion (T - 5264#64) 5264 ∗ Lent env.pl ∗
        (W (bytesIn x.ro ctx (x.c.take 8)) ∗ W (bytesIn x.ro (ctx + 8#64 + 32#64) ((x.c.drop 8).drop 32))) ∗
        wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗
        (memRegion (T - 5376#64) 112 ∗ ((T + 24#64) ↦₆₄ c3)) ∗ G))
    refine go hP hret.running hret.code sl_W 9 _ (by rfl)
      (ex_ldp_sp_v 29#5 30#5 (by decide) (by decide) 32#64 halT c29 c30 x29 x30) ?_
    rw [A4]
    refine go hP hret.running hret.code sl_W 10 _ (by rfl) (ex_add_sp 0x030#12) ?_
    rw [A4, show (0x030#12 : BitVec 12).zeroExtend 64 = 48#64 from rfl, eR]
    refine go hP hret.running hret.code sl_W 11 _ (by rfl) ex_ret ?_
    refine hk _ ⟨hret.running, by simp, rfl, kept_wrap hcR hret.kept, hret.vkept, hret.code⟩ ?_
    have e0 : (mkS sf (upd (upd sf.regs.regs 29#5 (r 29#5)) 30#5 (r 30#5) 30#5)
        (upd (upd sf.regs.regs 29#5 (r 29#5)) 30#5 (r 30#5)) S sf.pstate sf.mem
        sf.vregs.regs).readReg32 .x0 = sf.readReg32 .x0 :=
      r32_x0_upd sf _ S sf.regs.regs sf.pstate sf.mem sf.vregs.regs _ _
    have hp2 : sf.mem ⊨ (memRegion (T - 5376#64) 112 ∗ memRegion (T - 5264#64) 5264 ∗
        wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗ ((T + 24#64) ↦₆₄ c3) ∗
        ((T + 32#64) ↦₆₄ r 29#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r 30#5)) ∗
        ((W (bytesIn x.ro ctx (x.c.take 8)) ∗ bytesIn x.ro (ctx + 8#64) x.key ∗
          W (bytesIn x.ro (ctx + 8#64 + 32#64) ((x.c.drop 8).drop 32))) ∗
        (arraysPre g.roI g.roA iv av g.vs g.as ∗ aadPost g.as ∗ argPost g.nonceAt np g.nonce ∗
          bytesIn g.roT tag g.tagBuf ∗ (Extra.own g er) ∗ MRes env .chacha x g (sf.readReg32 .x0)) ∗
        wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ Lent env.pl ∗ G) :=
      Satisfies.of_eq hpost (by simp only [GPost, W]; ac_rfl)
    have hp3 := fr_merge hp2
    have hp4 := Satisfies.mono (sepConj_mono (Entails.refl _) (sepConj_mono
      (Entails.trans (sepConj_mono (Arm.within_elim _) (sepConj_mono (Entails.refl _)
        (Arm.within_elim _))) (Entails.of_eq hsplit.symm)) (Entails.refl _))) hp3
    refine Satisfies.of_eq hp4 ?_
    simp only [MPost, W]
    rw [e0]
    ac_rfl
  · intro hq hs sf hst hF
    exact hoom hq hs sf hst (sat_right (sat_right (sat_right (sat_right (sat_right hF)))))

/-! # Part E: the method dispatch of `EVP_AEAD_CTX_openv_detached` (indices 86–92)

`ldr x9, [x0]` (the context's `aead` pointer, `k`'s method table), `ldr x9, [x9, #0x30]` (the
table's `openv_detached` slot, relocated to the method), `cbz x9` (never taken), `mov x1, x20`,
`mov x2, x19`, `stp x7, x8, [sp]` (the AAD array and its count for the method's stack arguments),
`blr x9`. The table facts are copied from Part A, with slot 48 named. -/
/-! ## The method tables (after Part A) -/
def tableData' : Kind → SymDataInfo
  | .chacha => bsslAeadData[0]'(by decide)
  | .xchacha => bsslAeadData[1]'(by decide)

/-- The bytes of `k`'s table under `pl`. -/
def tbytes' (k : Kind) (pl : Placement) : List (BitVec 8) := bsslAeadLib.patchedData pl (tableData' k)

theorem tableData_mem' (k : Kind) : tableData' k ∈ bsslAeadLib.data.filter (·.readOnly) := by
  cases k <;> simp [tableData', bsslAeadLib, bsslAeadData]

theorem tableData_addr' (k : Kind) (pl : Placement) : pl.ρ (tableData' k).sym = k.table pl := by
  cases k <;> rfl

theorem sat_sepAll_mem' {α : Type} (f : α → SepProp) : ∀ (L : List α) (x : α), x ∈ L →
    ∀ (m : Memory) (R : SepProp), m ⊨ sepAll (L.map f) ∗ R → m ⊨ f x
  | [], _, h, _, _, _ => by cases h
  | [a], x, h, m, R, hm => by
    have : x = a := by simpa using h
    subst this
    exact sat_left hm
  | a :: b :: L, x, h, m, R, hm => by
    have hm' : m ⊨ f a ∗ (sepAll ((b :: L).map f) ∗ R) :=
      Satisfies.of_eq hm (by simp only [List.map_cons, sepAll, sepConj_assoc])
    rcases List.mem_cons.mp h with rfl | h
    · exact sat_left hm'
    · exact sat_sepAll_mem' f (b :: L) x h m R (sat_right hm')

theorem table_readable' {m : Memory} {pl : Placement} {R : SepProp} (k : Kind)
    (h : m ⊨ Lent pl ∗ R) : Readable m (k.table pl) (tbytes' k pl) := by
  have h1 : m ⊨ roData pl ∗ (weakGot pl ∗ R) := Satisfies.of_eq h (by simp only [Lent, sepConj_assoc])
  unfold roData at h1
  have h2 := sat_sepAll_mem' (fun d => pl.ρ d.sym ↦ᵣ bsslAeadLib.patchedData pl d) _ _
    (tableData_mem' k) m _ h1
  rw [tableData_addr'] at h2
  exact readable_of_ro (F := SepProp.emp) (Satisfies.of_eq h2 (sepConj_emp _).symm)

theorem bytesLE8_leN (v : BitVec 64) : bytesLE 8 v = leN 8 v.toNat := by
  apply List.ext_getElem
  · simp [bytesLE, leN]
  · intro i h1 h2
    have hi : i < 8 := by simpa [bytesLE] using h1
    rw [leN8_byte v i hi]
    simp only [bytesLE, List.getElem_map, List.getElem_range]

theorem put8' (p x q new : List (BitVec 8)) (n k : Nat) (hp : p.length = n) (hx : x.length = 8)
    (hk : k = n + 8) : (p ++ (x ++ q)).take n ++ new ++ (p ++ (x ++ q)).drop k = p ++ (new ++ q) := by
  subst hk hp
  rw [List.take_left, ← List.drop_drop, List.drop_left, List.drop_left' hx, List.append_assoc]

/-- The four `abs64` relocations of a method table. -/
theorem patched4' (pl : Placement) (d : SymDataInfo) (s1 s2 s3 s4 : String) (h z1 z2 : List (BitVec 8))
    (x1 x2 x3 x4 tl : List (BitVec 8))
    (hr : d.relocs = [{ off := 8, kind := .abs64, sym := s1 }, { off := 24, kind := .abs64, sym := s2 },
      { off := 40, kind := .abs64, sym := s3 }, { off := 48, kind := .abs64, sym := s4 }])
    (hz : d.zeroTail = 0)
    (hb : d.bytes = h ++ (x1 ++ (z1 ++ (x2 ++ (z2 ++ (x3 ++ (x4 ++ tl)))))))
    (l0 : h.length = 8) (l1 : x1.length = 8) (l2 : z1.length = 8) (l3 : x2.length = 8)
    (l4 : z2.length = 8) (l5 : x3.length = 8) (l6 : x4.length = 8) :
    bsslAeadLib.patchedData pl d =
      h ++ (bytesLE 8 (bsslAeadLib.text.resolve pl s1) ++ (z1 ++
        (bytesLE 8 (bsslAeadLib.text.resolve pl s2) ++ (z2 ++
        (bytesLE 8 (bsslAeadLib.text.resolve pl s3) ++
        (bytesLE 8 (bsslAeadLib.text.resolve pl s4) ++ tl)))))) := by
  have lb : ∀ v : BitVec 64, (bytesLE 8 v).length = 8 := fun v => by simp [bytesLE]
  have a0 : ∀ v : BitVec 64, addSignedAddr v 0 = v := fun v => by
    simp [addSignedAddr]
  simp only [PlacedLib.patchedData, hr, hz, hb, List.foldl_cons, List.foldl_nil,
    PlacedLib.patchDataReloc, a0, List.replicate_zero, List.append_nil]
  generalize e1 : bytesLE 8 (bsslAeadLib.text.resolve pl s1) = n1
  generalize e2 : bytesLE 8 (bsslAeadLib.text.resolve pl s2) = n2
  generalize e3 : bytesLE 8 (bsslAeadLib.text.resolve pl s3) = n3
  generalize e4 : bytesLE 8 (bsslAeadLib.text.resolve pl s4) = n4
  have m1 : n1.length = 8 := by rw [← e1]; exact lb _
  have m2 : n2.length = 8 := by rw [← e2]; exact lb _
  have m3 : n3.length = 8 := by rw [← e3]; exact lb _
  rw [put8' h x1 _ n1 8 16 l0 l1 rfl]
  have q2 := put8' (h ++ (n1 ++ z1)) x2 (z2 ++ (x3 ++ (x4 ++ tl))) n2 24 32 (by simp [l0, m1, l2]) l3 rfl
  simp only [List.append_assoc] at q2 ⊢
  rw [q2]
  have q3 := put8' (h ++ (n1 ++ (z1 ++ (n2 ++ z2)))) x3 (x4 ++ tl) n3 40 48
    (by simp [l0, m1, l2, m2, l4]) l5 rfl
  simp only [List.append_assoc] at q3 ⊢
  rw [q3]
  have q4 := put8' (h ++ (n1 ++ (z1 ++ (n2 ++ (z2 ++ n3))))) x4 tl n4 48 56
    (by simp [l0, m1, l2, m2, l4, m3]) l6 rfl
  simp only [List.append_assoc] at q4 ⊢
  rw [q4]

/-- The `openv_detached` method of `k`. -/
def methSym : Kind → String
  | .chacha => "_ZL37aead_chacha20_poly1305_openv_detachedPK15evp_aead_ctx_stN4bssl4SpanIK15crypto_iovec_stLm18446744073709551615EEENS3_IKhLm18446744073709551615EEES8_NS3_IK14crypto_ivec_stLm18446744073709551615EEE [crypto_cipher_e_chacha20poly1305_cc]"
  | .xchacha => xOpenvSym

/-- Its text offset. -/
def methOff : Kind → Nat
  | .chacha => 0xb8
  | .xchacha => 0xed4

theorem look_meth (k : Kind) : lookup (methSym k) bsslAeadText.symbols = some (methOff k) := by
  cases k
  · unfold methSym methOff bsslAeadText; decide +kernel
  · unfold methSym methOff xOpenvSym bsslAeadText; decide +kernel

theorem resolve_meth (k : Kind) (pl : Placement) :
    bsslAeadLib.text.resolve pl (methSym k) = A pl (methOff k) := by
  rw [lib_text]; unfold CodeBlock.resolve; rw [look_meth]; rfl

theorem fnAddr_x (pl : Placement) : bsslAeadLib.fnAddr pl xOpenvSym = A pl 0xed4 :=
  fnAddr_of (by unfold xOpenvSym bsslAeadText; decide +kernel)

theorem slot48 (h a z1 b z2 c d tl : List (BitVec 8)) (lh : h.length = 8) (la : a.length = 8)
    (l1 : z1.length = 8) (lb : b.length = 8) (l2 : z2.length = 8) (lc : c.length = 8)
    (ld : d.length = 8) :
    ((h ++ (a ++ (z1 ++ (b ++ (z2 ++ (c ++ (d ++ tl))))))).drop 48).take 8 = d := by
  have e : h ++ (a ++ (z1 ++ (b ++ (z2 ++ (c ++ (d ++ tl)))))) =
      (h ++ a ++ z1 ++ b ++ z2 ++ c) ++ (d ++ tl) := by simp only [List.append_assoc]
  rw [e, List.drop_left' (by simp only [List.length_append, lh, la, l1, lb, l2, lc]),
    List.take_append_of_le_length (by rw [ld]), List.take_of_length_le (by rw [ld])]

theorem len72 (h a z1 b z2 c d tl : List (BitVec 8)) (lh : h.length = 8) (la : a.length = 8)
    (l1 : z1.length = 8) (lb : b.length = 8) (l2 : z2.length = 8) (lc : c.length = 8)
    (ld : d.length = 8) (lt : tl.length = 16) :
    (h ++ (a ++ (z1 ++ (b ++ (z2 ++ (c ++ (d ++ tl))))))).length = 72 := by
  simp only [List.length_append, lh, la, l1, lb, l2, lc, ld, lt]

theorem bytesLE_len (v : BitVec 64) : (bytesLE 8 v).length = 8 := by simp [bytesLE]

/-- Slot 48 of `k`'s table holds the method. -/
theorem tbytes_slot (k : Kind) (pl : Placement) :
    (tbytes' k pl).length = 72 ∧ ((tbytes' k pl).drop 48).take 8 = leN 8 (A pl (methOff k)).toNat := by
  unfold tbytes'
  cases k
  · rw [patched4' pl _ _ _ _ (methSym .chacha) [_, _, _, _, 0#8, 0#8, 0#8, 0#8] (zeros 8) (zeros 8)
      (zeros 8) (zeros 8) (zeros 8) (zeros 8) (zeros 16) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
    refine ⟨len72 _ _ _ _ _ _ _ _ rfl (bytesLE_len _) rfl (bytesLE_len _) rfl (bytesLE_len _)
      (bytesLE_len _) rfl, ?_⟩
    rw [slot48 _ _ _ _ _ _ _ _ rfl (bytesLE_len _) rfl (bytesLE_len _) rfl (bytesLE_len _)
      (bytesLE_len _), resolve_meth, bytesLE8_leN]
  · rw [patched4' pl _ _ _ _ (methSym .xchacha) [_, _, _, _, 0#8, 0#8, 0#8, 0#8] (zeros 8) (zeros 8)
      (zeros 8) (zeros 8) (zeros 8) (zeros 8) (zeros 16) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
    refine ⟨len72 _ _ _ _ _ _ _ _ rfl (bytesLE_len _) rfl (bytesLE_len _) rfl (bytesLE_len _)
      (bytesLE_len _) rfl, ?_⟩
    rw [slot48 _ _ _ _ _ _ _ _ rfl (bytesLE_len _) rfl (bytesLE_len _) rfl (bytesLE_len _)
      (bytesLE_len _), resolve_meth, bytesLE8_leN]

theorem A_ne_zero' {pl : Placement} (hP : bsslAeadLib.Placeable pl) (off : Nat) (h0 : 0 < off)
    (h : off < 28888) : A pl off ≠ 0#64 := by
  have := base_nowrap hP
  intro e
  have := congrArg BitVec.toNat e
  simp only [A, BitVec.toNat_add, BitVec.toNat_ofNat] at this
  omega

end ChachaPolyPubfam.Open.PartE
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartE
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
theorem ex_ldr_gpr_v (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    {b x : BitVec 64} (hb : r n = b) (hr : m.canRead (b + off) 8 = true) (hx : m.read64 (b + off) = x) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr a) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r a x) sp ps m v := by
  subst hb; rw [ex_ldr64_gpr a n ha hn off hr, hx]

end ChachaPolyPubfam.Open.PartE
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartE
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
theorem reach_gen_pc_regs {p : Program} {Q : State → Prop} {s : State} {pc' : BitVec 64}
    {r' : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (h : ∀ (pc : BitVec 64) (RR : BitVec 5 → BitVec 64), pc = pc' → RR = r' →
      Reach cpu p (mkS s pc RR sp ps m v) Q) :
    Reach cpu p (mkS s pc' r' sp ps m v) Q := h _ _ rfl rfl

theorem words2' (a x y : BitVec 64) : (a ↦₆₄ x) ∗ ((a + 8#64) ↦₆₄ y) ⊢ wordsAt a [x, y] := by
  rw [wordsAt_cons', wordsAt_cons', show wordsAt (a + 8#64 + 8#64) [] = emp from rfl, sepConj_emp]
  exact Entails.refl _

/-- The method fails (the contracts' out-of-memory condition). -/
def MFails (k : Kind) (key : List (BitVec 8)) (tl : Nat) (g : VecG) : Prop :=
  (openErr k tl g.nonce.length g.tagBuf.length (inputs g.vs).length).isSome ∨
    (k.tag key g.nonce (aadOf g.as) (inputs g.vs)).take tl ≠ g.tagBuf

theorem rd_ctx2 {env : LibEnv} {x : CtxG} {g : VecG} {er : Extra} {s0 : State}
    {ctx iv av tag np : BitVec 64}
    {M : Memory} {Y : SepProp} (h : M ⊨ MPre env x g er s0 ctx iv av tag np ∗ Y) :
    Readable M ctx x.c :=
  readable_of_bytesIn (B.unwithin (Satisfies.of_eq h (by simp only [MPre, W]; ac_rfl) :
    M ⊨ W (bytesIn x.ro ctx x.c) ∗ ((W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (iovecsPre g.vs) ∗
      W (aadPre s0 (rsOf g tag er) g.as) ∗ W (bytesIn g.roT tag g.tagBuf) ∗ W (Extra.own g er) ∗
      W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗
      W (libState repC env g.q)) ∗ Y)))

/-- Indices 86–92 and the method call. -/
theorem dispatch {env : LibEnv} (hE : EnvOk cpu env ex) (k : Kind) (x : CtxG) (g : VecG) (er : Extra)
    (s0 : State) {s1 : State} (hrun : s1.status = .Running) {m : Memory}
    (hC : (P env.pl ex).CodeLoaded m)
    {r : BitVec 5 → BitVec 64} {S : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {ctx iv av tag np : BitVec 64} {G : SepProp} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (hrng : (S - 5424#64).toNat + 5440 ≤ 2 ^ 48)
    (hbl : B.Bnd (Lent env.pl))
    (hctx : CtxOk env.pl k x.key x.tl x.c) (hnoal : ∀ v ∈ g.vs, v.NoAlias)
    (hsh : g.InsideShape) (hsz : g.Sized)
    (e0 : r 0#5 = ctx) (e20 : r 20#5 = iv) (e19 : (r 19#5).toNat = g.vs.length) (e3 : r 3#5 = np)
    (e4 : (r 4#5).toNat = g.nonce.length) (e5 : r 5#5 = tag) (e6 : (r 6#5).toNat = g.tagBuf.length)
    (e7 : r 7#5 = av) (e8 : r 8#5 = BitVec.ofNat 64 g.as.length)
    (hd0 : Extra.Ok g tag er ∧ ∃ F0 : SepProp, s0.mem ⊨ DX g er tag ∗ F0)
    (hm : m ⊨ MPre env x g er s0 ctx iv av tag np ∗ memRegion S 16 ∗
      memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G)
    (hk : ∀ RR : BitVec 5 → BitVec 64, (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → RR j = r j) →
      RR 30#5 = A env.pl 8148 → ∀ sf : State, Ret (P env.pl ex) RR S v sf →
      (sf.mem ⊨ MPost env k x g er ctx iv av tag np sf ∗
        wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G) →
      Reach cpu (P env.pl ex) sf Q)
    (hoom : g.q = none → MFails k x.key x.tl g →
      ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ G) → Q sf) :
    Reach cpu (P env.pl ex) (St env.pl s1 8120 r S ps m v) Q := by
  have hP := placeable hE
  have hctx' := hctx
  obtain ⟨hlen0, htab, -⟩ := hctx'
  have hlen : x.c.length = 576 := hlen0
  have hrc : Readable m ctx x.c := rd_ctx2 hm
  have hr0 := read64_leN hrc 0 (by omega) (k.table env.pl) (by rw [List.drop_zero]; exact htab)
  have hc0 := canRead_at hrc 0 8 (by omega)
  have hrt := table_readable' k (Satisfies.of_eq hm (by ac_rfl) : m ⊨ Lent env.pl ∗
    (MPre env x g er s0 ctx iv av tag np ∗ memRegion S 16 ∗ memRegion (S - 5424#64) 5424 ∗ G))
  obtain ⟨tl72, tslot⟩ := tbytes_slot k env.pl
  have hr1 := read64_leN hrt 48 (by omega) (A env.pl (methOff k)) tslot
  have hc1 := canRead_at hrt 48 8 (by omega)
  -- 86: ldr x9, [x0]
  refine go hP hrun hC sl_O 86 _ (by rfl) (ex_ldr_gpr_v 9#5 0#5 (by decide) (by decide) 0#64
    (b := ctx) e0 hc0 hr0) ?_
  rw [A4]
  -- 87: ldr x9, [x9, #0x30]
  refine go hP hrun hC sl_O 87 _ (by rfl) (ex_ldr_gpr_v 9#5 9#5 (by decide) (by decide) 0x30#64
    (b := k.table env.pl) (by simp [upd]) hc1 hr1) ?_
  rw [A4]
  -- 88: cbz x9
  refine go hP hrun hC sl_O 88 _ (by rfl) (ex_cbz 9#5 (by decide) _) ?_
  rw [if_neg (by
    simp only [upd_same]
    exact A_ne_zero' hP _ (by cases k <;> decide) (by cases k <;> decide)), A4]
  -- 89-90: the arguments
  refine go hP hrun hC sl_O 89 _ (by rfl) (ex_mov 1#5 20#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_O 90 _ (by rfl) (ex_mov 2#5 19#5 (by decide) (by decide)) ?_
  rw [A4]
  -- 91: stp x7, x8, [sp]
  obtain ⟨d0, d1, hm2⟩ := sat_cells2 (Satisfies.of_eq hm (by ac_rfl) : m ⊨ memRegion S 16 ∗
    (MPre env x g er s0 ctx iv av tag np ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G))
  obtain ⟨w1, w2, hm3⟩ := stp_sat (x := av) (y := BitVec.ofNat 64 g.as.length) hm2
  refine goC hP hrun hC sl_O 91 _ (by rfl) (ex_stp_sp_v 7#5 8#5 (by decide) (by decide) 0#64 hal
    (x := av) (y := BitVec.ofNat 64 g.as.length) (by simp [upd, e7]) (by simp [upd, e8])
    (by rw [BitVec.add_zero]; exact w1) (by rw [BitVec.add_zero]; exact w2)) (fun hC2 => ?_)
  rw [A4, BitVec.add_zero]
  rw [BitVec.add_zero] at hC2
  generalize (m.write64 S av).write64 (S + 8#64) (BitVec.ofNat 64 g.as.length) = M at hm3 hC2 ⊢
  -- 92: blr x9
  refine go hP hrun hC2 sl_O 92 _ (by rfl) (ex_blr _ _ _ _ _ _ _ _ 9#5 (by decide)) ?_
  refine reach_gen_pc_regs (fun pc RR hpc hRR => ?_)
  have hpc' : pc = A env.pl (methOff k) := by subst hpc; simp [upd]
  subst hpc'
  have hne : ∀ j i : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → (i.toNat < 19 ∨ 30 ≤ i.toNat) → j ≠ i :=
    fun j i h1 h2 hi e => by subst e; omega
  have hkeep : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → RR j = r j := by
    intro j h1 h2
    subst hRR
    simp [upd, hne j 30#5 h1 h2 (by decide), hne j 9#5 h1 h2 (by decide),
      hne j 1#5 h1 h2 (by decide), hne j 2#5 h1 h2 (by decide)]
  have h30 : RR 30#5 = A env.pl 8148 := by
    subst hRR; simp only [upd_same]; rw [A4]
  have f0 : RR 0#5 = ctx := by subst hRR; simp [upd, e0]
  have f1 : RR 1#5 = iv := by subst hRR; simp [upd, e20]
  have f2 : (RR 2#5).toNat = g.vs.length := by subst hRR; simp [upd, e19]
  have f3 : RR 3#5 = np := by subst hRR; simp [upd, e3]
  have f4 : (RR 4#5).toNat = g.nonce.length := by subst hRR; simp [upd, e4]
  have f5 : RR 5#5 = tag := by subst hRR; simp [upd, e5]
  have f6 : (RR 6#5).toNat = g.tagBuf.length := by subst hRR; simp [upd, e6]
  have hmM : M ⊨ MPre env x g er s0 ctx iv av tag np ∗ wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗
      memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G := by
    have := sat_sep_mono (Satisfies.of_eq hm3 (by ac_rfl) : M ⊨ ((S ↦₆₄ av) ∗
      ((S + 8#64) ↦₆₄ BitVec.ofNat 64 g.as.length)) ∗ (MPre env x g er s0 ctx iv av tag np ∗
      memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G)) (words2' S _ _)
    exact Satisfies.of_eq this (by ac_rfl)
  cases k
  · exact meth_c hE x g er s0 hrun hC2 hal hrng hbl hctx hnoal hsh hsz f0 f1 f2 f3 f4 f5 f6 hd0
      hmM (fun sf hR hpost => hk RR hkeep h30 sf hR hpost) (fun hq hf => hoom hq hf)
  · rw [show A env.pl (methOff .xchacha) = bsslAeadLib.fnAddr env.pl xOpenvSym from (fnAddr_x env.pl).symm]
    exact meth_x hE x g er s0 hrun hC2 hal hrng hbl hctx hnoal hsh hsz f0 f1 f2 f3 f4 f5 f6 hd0
      hmM (fun sf hR hpost => hk RR hkeep h30 sf hR hpost) (fun hq hf => hoom hq hf)

/-! # Part E: the tails of `EVP_AEAD_CTX_openv_detached`

`zk_done`: after the zeroing loop, the epilogue, the return with 0. `tail_ok` / `tail_fail`: from
index 93 (offset 8148) after the method returned, `cmp w0, #0`, `mov w8, w0`, `cset w0, ne`,
`cbnz w8` (to the epilogue, returning 1), `cbnz x19` (to the zeroing loop), `b` (to the epilogue,
returning 0). `post_err` / `post_ok` / `oom_out` / `done_err` / `done_ok`: the outcomes of
`openvDetCoreSpec`. Also the lengths of the pieces `cutLike` cuts the decryption into (the stream
length lemmas copied from `ChachaPolyGlueOpen/Body.lean`, `cutFrom` from
`ChachaPolyGlueOpenC/Math.lean`). -/
/-! ## Lengths of the decryption pieces -/
theorem qround_length' (st : List (BitVec 32)) (x y z w : Nat) :
    (qround st x y z w).length = st.length := by
  simp [qround]

theorem innerBlock_length' (st : List (BitVec 32)) : (innerBlock st).length = st.length := by
  simp [innerBlock, qround_length']

theorem foldl_innerBlock_length' (l : List Nat) (st : List (BitVec 32)) :
    (l.foldl (fun st _ => innerBlock st) st).length = st.length := by
  induction l generalizing st with
  | nil => rfl
  | cons _ l ih => simp [List.foldl_cons, ih, innerBlock_length']

theorem leWords_length' (bs : List (BitVec 8)) (n : Nat) : (leWords bs n).length = n := by
  simp [leWords]

theorem initState_length' (key : List (BitVec 8)) (c : BitVec 32) (nonce : List (BitVec 8)) :
    (initState key c nonce).length = 16 := by
  simp [initState, leWords_length', constants]

theorem serialize_length' (st : List (BitVec 32)) : (serialize st).length = 4 * st.length := by
  induction st with
  | nil => rfl
  | cons w st ih =>
    simp only [serialize, List.flatMap_cons, List.length_append, List.length_map,
      List.length_range] at *
    rw [ih]; simp only [List.length_cons]; omega

theorem chacha20Block_length' (key : List (BitVec 8)) (c : BitVec 32) (nonce : List (BitVec 8)) :
    (chacha20Block key c nonce).length = 64 := by
  simp [chacha20Block, serialize_length', foldl_innerBlock_length', initState_length']

theorem chacha20Encrypt_nil' (key : List (BitVec 8)) (c : BitVec 32) (nonce : List (BitVec 8)) :
    chacha20Encrypt key c nonce [] = [] := by
  simp [chacha20Encrypt]

theorem chacha20Encrypt_cons_block' (key : List (BitVec 8)) (c : BitVec 32)
    (nonce x : List (BitVec 8)) (hx : x ≠ []) :
    chacha20Encrypt key c nonce x =
      xorBytes (x.take 64) (chacha20Block key c nonce) ++
        chacha20Encrypt key (c + 1#32) nonce (x.drop 64) := by
  have hl : 0 < x.length := List.length_pos_iff.mpr hx
  unfold chacha20Encrypt
  have : (x.length + 63) / 64 = ((x.drop 64).length + 63) / 64 + 1 := by
    simp only [List.length_drop]; omega
  rw [this, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  simp only [Nat.mul_zero, List.drop_zero, BitVec.add_zero]
  congr 1
  refine congrArg (fun f => List.flatMap f _) (funext fun j => ?_)
  have h1 : 64 * Nat.succ j = 64 + 64 * j := by omega
  have h2 : c + BitVec.ofNat 32 (Nat.succ j) = c + 1#32 + BitVec.ofNat 32 j := by bv_omega
  rw [h1, h2, List.drop_drop]

theorem chacha20Encrypt_length' (key : List (BitVec 8)) (c : BitVec 32) (nonce x : List (BitVec 8)) :
    (chacha20Encrypt key c nonce x).length = x.length := by
  suffices h : ∀ k (x : List (BitVec 8)) c, x.length ≤ 64 * k →
      (chacha20Encrypt key c nonce x).length = x.length from h x.length x c (by omega)
  intro k
  induction k with
  | zero =>
    intro x c h
    have : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [chacha20Encrypt_nil']
  | succ k ih =>
    intro x c h
    by_cases hx : x = []
    · subst hx; simp [chacha20Encrypt_nil']
    · rw [chacha20Encrypt_cons_block' key c nonce x hx, List.length_append,
        show (xorBytes (x.take 64) (chacha20Block key c nonce)).length =
          min (x.take 64).length (chacha20Block key c nonce).length by simp [xorBytes],
        chacha20Block_length', ih _ _ (by simp only [List.length_drop]; omega)]
      simp only [List.length_take, List.length_drop]; omega

theorem stream_length (k : Kind) (key nonce x : List (BitVec 8)) :
    (k.stream key nonce x).length = x.length := by
  cases k <;> simp only [Kind.stream, chacha20Encrypt_length']

/-- `cutLike`, explicitly. -/
def cutFrom : List IoBuf → List (BitVec 8) → Nat → List (List (BitVec 8))
  | [], _, _ => []
  | v :: vs, xs, o => (xs.drop o).take v.x.length :: cutFrom vs xs (o + v.x.length)

theorem cutLike_foldl (xs : List (BitVec 8)) :
    ∀ (vs : List IoBuf) (acc : List (List (BitVec 8))) (o : Nat),
      (vs.foldl (fun (acc : List (List (BitVec 8)) × Nat) v =>
        (acc.1 ++ [(xs.drop acc.2).take v.x.length], acc.2 + v.x.length)) (acc, o)).1 =
        acc ++ cutFrom vs xs o
  | [], acc, o => by simp [cutFrom]
  | v :: vs, acc, o => by
    rw [List.foldl_cons, cutLike_foldl xs vs]
    simp [cutFrom]

theorem cutLike_eq (vs : List IoBuf) (xs : List (BitVec 8)) : cutLike vs xs = cutFrom vs xs 0 := by
  unfold cutLike
  rw [cutLike_foldl]; rfl

theorem cutFrom_len (xs : List (BitVec 8)) : ∀ (vs : List IoBuf) (o : Nat),
    o + (inputs vs).length ≤ xs.length →
    (cutFrom vs xs o).length = vs.length ∧
      ∀ i (h1 : i < (cutFrom vs xs o).length) (h2 : i < vs.length),
        (cutFrom vs xs o)[i].length = vs[i].x.length
  | [], _, _ => ⟨rfl, fun i h1 _ => by simp [cutFrom] at h1⟩
  | v :: vs, o, h => by
    have hin : (inputs (v :: vs)).length = v.x.length + (inputs vs).length := by
      simp [inputs]
    obtain ⟨ih1, ih2⟩ := cutFrom_len xs vs (o + v.x.length) (by omega)
    refine ⟨by simp [cutFrom, ih1], fun i h1 h2 => ?_⟩
    cases i with
    | zero => simp [cutFrom]; omega
    | succ i =>
      simp only [cutFrom, List.getElem_cons_succ]
      exact ih2 i (by simpa [cutFrom] using h1) (by simpa using h2)

/-- The pieces of the decryption have the outputs' lengths. -/
theorem cutLike_lens (k : Kind) (key nonce : List (BitVec 8)) (vs : List IoBuf)
    (hvf : ∀ w ∈ vs, VF w) :
    (cutLike vs (k.stream key nonce (inputs vs))).length = vs.length ∧
      ∀ i (h1 : i < (cutLike vs (k.stream key nonce (inputs vs))).length) (h2 : i < vs.length),
        (cutLike vs (k.stream key nonce (inputs vs)))[i].length = vs[i].o.length := by
  rw [cutLike_eq]
  obtain ⟨l1, l2⟩ := cutFrom_len (k.stream key nonce (inputs vs)) vs 0
    (by rw [stream_length]; omega)
  exact ⟨l1, fun i h1 h2 => by rw [l2 i h1 h2, (hvf vs[i] (List.getElem_mem h2)).1]⟩

/-! ## The ends -/
theorem outRegions_length (vs : List IoBuf) : (outRegions vs).length = vs.length := by
  simp [outRegions]

/-- After the zeroing loop: the epilogue, with the frame joined back. -/
theorem zk_done {env : LibEnv} (hE : EnvOk cpu env ex) {s0 : State} {S : BitVec 64}
    {zs : List (BitVec 64 × Nat)} {F : SepProp} {r0 : BitVec 5 → BitVec 64}
    {v0 : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hS : S + 64#64 = s0.sp) (hal : S &&& 0b1111#64 = 0#64)
    (g22 : ∀ k : BitVec 5, 22 ≤ k.toNat → k.toNat < 29 → r0 k = s0.regs.regs k)
    (hQ : ∀ (s3 : State) (r7 : BitVec 5 → BitVec 64) (ps' : PState) (m3 : Memory)
      (v' : BitVec 5 → BitVec 128), s3.status = .Running → r7 0#5 = 0#64 →
      (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r7 k = s0.regs.regs k) → VK v' v0 →
      (m3 ⊨ ZPost zs ∗ memRegion (S - 5424#64) 5488 ∗ F) →
      Q (mkS s3 (s0.regs.regs 30#5) r7 s0.sp ps' m3 v')) :
    ZK (ex := ex) (cpu := cpu) env S zs
      (Saved S s0.regs.regs ∗ memRegion S 16 ∗ memRegion (S - 5424#64) 1328 ∗ F) r0 v0 Q := by
  intro s3 r6 ps6 m3 v6 hr3 hC3 hm10 e0 kr6 vk6
  refine epilogue (placeable hE) hr3 hC3 hal (r0 := s0.regs.regs)
    (F := ZPost zs ∗ memRegion (S - 4096#64) 4096 ∗ memRegion S 16 ∗
      memRegion (S - 5424#64) 1328 ∗ F)
    (Satisfies.of_eq hm10 (by ac_rfl)) ?_ ?_
  · intro k a b
    have n19 : k ≠ 19#5 := by rintro rfl; simp at a
    have n21 : k ≠ 21#5 := by rintro rfl; simp at a
    rw [kr6 k (by omega) (by omega) n19 n21, g22 k a b]
  intro r7 e7 k7
  rw [hS]
  refine hQ s3 r7 ps6 m3 v6 hr3 (by rw [e7, e0]) (fun k a b => k7 k a (by omega)) vk6 ?_
  have hA := saved_region (Satisfies.of_eq hm10 (by ac_rfl) : m3 ⊨ Saved S s0.regs.regs ∗
    memRegion S 16 ∗ (ZPost zs ∗ memRegion (S - 4096#64) 4096 ∗ memRegion (S - 5424#64) 1328 ∗ F))
  have hB := sat_merge (a := S - 5424#64) (b := S - 4096#64) (n := 1328) (k := 4096) (by bv_omega)
    (by omega) (by omega) (Satisfies.of_eq hA (by ac_rfl) : m3 ⊨ memRegion (S - 5424#64) 1328 ∗
      memRegion (S - 4096#64) 4096 ∗ (memRegion S 64 ∗ ZPost zs ∗ F))
  have hD := sat_merge (a := S - 5424#64) (b := S) (n := 1328 + 4096) (k := 64) (by bv_omega)
    (by omega) (by omega) (Satisfies.of_eq hB (by ac_rfl) : m3 ⊨ memRegion (S - 5424#64) (1328 + 4096) ∗
      memRegion S 64 ∗ (ZPost zs ∗ F))
  rw [show 1328 + 4096 + 64 = 5488 from rfl] at hD
  exact Satisfies.of_eq hD (by ac_rfl)

/-- Indices 93–96 when the method returned nonzero, then the epilogue. -/
theorem tail_ok {env : LibEnv} (hP : bsslAeadLib.Placeable env.pl) {s1 : State}
    (hrun : s1.status = .Running) {m : Memory} (hC : (P env.pl ex).CodeLoaded m)
    {r r0 : BitVec 5 → BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128} {S : BitVec 64}
    {F : SepProp} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (h0 : (r 0#5).truncate 32 ≠ 0#32)
    (hm : m ⊨ Saved S r0 ∗ F)
    (h22 : ∀ k : BitVec 5, 22 ≤ k.toNat → k.toNat < 29 → r k = r0 k)
    (hQ : ∀ (ps' : PState) (r7 : BitVec 5 → BitVec 64), r7 0#5 = 1#64 →
      (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r7 k = r0 k) →
      Q (mkS s1 (r0 30#5) r7 (S + 64#64) ps' m v)) :
    Reach cpu (P env.pl ex) (St env.pl s1 8148 r S ps m v) Q := by
  refine go hP hrun hC sl_O 93 _ (by rfl) (ex_cmp32_0 0#5 (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_O 94 _ (by rfl) (ex_mov32 8#5 0#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_O 95 _ (by rfl) (ex_csinc_zr 0#5 (by decide) .EQ) ?_
  rw [A4, eq32_0]
  refine go hP hrun hC sl_O 96 _ (by rfl) (ex_cbnz32 8#5 (by decide) _) ?_
  rw [if_neg (by simpa [upd] using h0), Abr env.pl 8160 8004 _ (by decide)]
  refine epilogue hP hrun hC hal hm ?_ ?_
  · intro k a b
    rw [upd_ne _ _ (by rintro rfl; simp at a), upd_ne _ _ (by rintro rfl; simp at a)]
    exact h22 k a b
  · intro r7 e0 e
    exact hQ _ r7 (by rw [e0]; simp [upd, h0]) (fun k a b => e k a (by omega))

/-- Indices 93–98 when the method returned 0: the zeroing loop, or straight to the epilogue. -/
theorem tail_fail {env : LibEnv} (hE : EnvOk cpu env ex) {S iv : BitVec 64}
    {zs : List (BitVec 64 × Nat)} {F : SepProp} {r0 : BitVec 5 → BitVec 64}
    {v0 : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (hL : 24 * zs.length < 2 ^ 64)
    (hlen : ∀ i (hi : i < zs.length), zs[i].2 < 2 ^ 64) (hrd : ZReads F iv zs)
    (hk : ZK (ex := ex) (cpu := cpu) env S zs F r0 v0 Q)
    {s1 : State} (hrun : s1.status = .Running) {m : Memory}
    (hC : (P env.pl ex).CodeLoaded m) {r : BitVec 5 → BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} (h0 : (r 0#5).truncate 32 = 0#32)
    (h19 : r 19#5 = BitVec.ofNat 64 zs.length) (h20 : r 20#5 = iv)
    (h21 : r 21#5 = BitVec.ofNat 64 (24 * zs.length))
    (kr : KR r r0) (vk : VK v v0) (hm : m ⊨ ZPre zs ∗ ZT S ∗ F) :
    Reach cpu (P env.pl ex) (St env.pl s1 8148 r S ps m v) Q := by
  have hP := placeable hE
  refine go hP hrun hC sl_O 93 _ (by rfl) (ex_cmp32_0 0#5 (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_O 94 _ (by rfl) (ex_mov32 8#5 0#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_O 95 _ (by rfl) (ex_csinc_zr 0#5 (by decide) .EQ) ?_
  rw [A4, eq32_0]
  refine go hP hrun hC sl_O 96 _ (by rfl) (ex_cbnz32 8#5 (by decide) _) ?_
  rw [if_pos (by simpa [upd] using h0), A4]
  set R' := upd (upd r 8#5 (((r 0#5).truncate 32).zeroExtend 64)) 0#5
      (if decide ((r 0#5).truncate 32 = 0#32) = true then 0#64 else 1#64) with hR'
  have kr' : KR R' r0 := KR.upd_low _ (by decide) (KR.upd_low _ (by decide) kr)
  have e0 : R' 0#5 = 0#64 := by simp [hR', h0]
  have e19 : R' 19#5 = BitVec.ofNat 64 zs.length := by simp [hR', upd, h19]
  have e20 : R' 20#5 = iv := by simp [hR', upd, h20]
  have e21 : R' 21#5 = BitVec.ofNat 64 (24 * zs.length) := by simp [hR', upd, h21]
  clear_value R'
  have hzl : zs.length < 2 ^ 64 := by omega
  refine go hP hrun hC sl_O 97 _ (by rfl) (ex_cbnz 19#5 (by decide) _) ?_
  by_cases hz : zs.length = 0
  · rw [if_pos (by rw [e19, hz]), A4]
    refine go hP hrun hC sl_O 98 _ (by rfl) (ex_b _) ?_
    rw [Abr env.pl 8168 8004 _ (by decide)]
    have hnil : zs = [] := List.eq_nil_of_length_eq_zero hz
    subst hnil
    exact hk _ _ _ _ _ hrun hC hm e0 kr' vk
  · rw [if_neg (by
      rw [e19]; intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hzl] at this
      exact hz this), Abr env.pl 8164 7956 _ (by decide)]
    exact zero_from45 hE hal hL hlen hrd hk hrun hC hz e20 e21 kr' vk hm

/-! ## The outcomes -/
/-- What the post keeps of the pre. -/
abbrev KeepP (x : CtxG) (g : VecG) (er : Extra) (ctx iv av tag np sp : BitVec 64) : SepProp :=
  bytesIn x.ro ctx x.c ∗ wordsAt sp [BitVec.ofNat 64 g.as.length] ∗
  arraysPre g.roI g.roA iv av g.vs g.as ∗ aadPost g.as ∗ argPost g.nonceAt np g.nonce ∗
  bytesIn g.roT tag g.tagBuf ∗ (Extra.own g er)

theorem ctx_large {k : Kind} {x : CtxG} {g : VecG} (h : ¬ g.Sized) :
    ctxOpenvDetErr k x g = some eTooLarge := by
  simp [ctxOpenvDetErr, h]

theorem ctx_tag {k : Kind} {x : CtxG} {g : VecG} (hsz : g.Sized) (h : 320 < g.tagBuf.length) :
    ctxOpenvDetErr k x g = some eUnsupportedTagSize := by
  simp [ctxOpenvDetErr, hsz, h]

theorem ctx_alias {k : Kind} {x : CtxG} {g : VecG} (hsz : g.Sized) (htl : g.tagBuf.length ≤ 320)
    (ho : g.vs.any (fun w => decide (w.mode = .overlap)) = true) :
    ctxOpenvDetErr k x g = some eOutputAliasesInput := by
  have h1 : ¬ 320 < g.tagBuf.length := by omega
  unfold ctxOpenvDetErr
  rw [if_neg (not_not.mpr hsz), if_neg h1, if_pos ho]

theorem ctx_eq {k : Kind} {x : CtxG} {g : VecG} (hsz : g.Sized) (htl : g.tagBuf.length ≤ 320)
    (hno : g.vs.any (fun w => decide (w.mode = .overlap)) = false) :
    ctxOpenvDetErr k x g =
      match openErr k x.tl g.nonce.length g.tagBuf.length (inputs g.vs).length with
      | some e => some e
      | none => if (k.tag x.key g.nonce (aadOf g.as) (inputs g.vs)).take x.tl = g.tagBuf then none
          else some eBadDecrypt := by
  have h1 : ¬ 320 < g.tagBuf.length := by omega
  unfold ctxOpenvDetErr
  rw [if_neg (not_not.mpr hsz), if_neg h1, if_neg (by rw [hno]; decide)]
  rfl

theorem ctx_some_of_fails {k : Kind} {x : CtxG} {g : VecG} (hsz : g.Sized)
    (htl : g.tagBuf.length ≤ 320) (hno : g.vs.any (fun w => decide (w.mode = .overlap)) = false)
    (hf : MFails k x.key x.tl g) : (ctxOpenvDetErr k x g).isSome = true := by
  rw [ctx_eq hsz htl hno]
  rcases hoe : openErr k x.tl g.nonce.length g.tagBuf.length (inputs g.vs).length with _ | e
  · rcases hf with hf | hf
    · rw [hoe] at hf; exact absurd hf (by decide)
    · simp only [if_neg hf]; rfl
  · rfl

/-- The outcome `OutOfMemory`. -/
theorem oom_out {k : Kind} {env : LibEnv} {x : CtxG} {g : VecG} {er : Extra} {s0 sf : State}
    {R : SepProp} (hq : g.q = none) (he : (ctxOpenvDetErr k x g).isSome = true)
    (hs : sf.status = .OutOfMemory) (h : sf.mem ⊨ R) :
    Outcome env.pl (openvDetCoreSpec k cpu env) ((x, g), er) R s0 sf := by
  refine Or.inr (Or.inr (Or.inr ⟨hs, ?_⟩))
  simp only [withData, openvDetCoreSpec, Spec.allowOomWhen]
  rw [sat_pure_sep]
  exact ⟨⟨hq, he⟩, h⟩

/-- The post of a failure. -/
theorem post_err {k : Kind} {env : LibEnv} {x : CtxG} {g : VecG} {er : Extra} {s0 sf : State}
    {R : SepProp} {m : Memory} {ctx iv av tag np : BitVec 64} {e : BitVec 32}
    (he : ctxOpenvDetErr k x g = some e) (h0 : sf.readReg32 .x0 = 0#32)
    (e0 : s0.readReg64 .x0 = ctx) (e1 : s0.readReg64 .x1 = iv) (e3 : s0.readReg64 .x3 = np)
    (e5 : s0.readReg64 .x5 = tag) (e7 : s0.readReg64 .x7 = av)
    (h : m ⊨ KeepP x g er ctx iv av tag np s0.sp ∗ memRegion (s0.sp - 5488#64) 5488 ∗
      iovecsPost g.vs (zerosLike g.vs) ∗ libPushed repC env g.q e ∗ Lent env.pl ∗ R) :
    m ⊨ (openvDetCoreSpec k cpu env).post ((x, g), er) s0 sf ∗ Lent env.pl ∗ R := by
  have hfr : fr "EVP_AEAD_CTX_openv_detached" = 5488 := rfl
  simp only [openvDetCoreSpec, Spec.allowOomWhen, hfr, frame, stackFrame, he, e0, e1, e3, e5, e7]
  rw [pure_sepConj_eq _ h0]
  exact Satisfies.of_eq h (by simp only [KeepP]; ac_rfl)

/-- The post of a success. -/
theorem post_ok {k : Kind} {env : LibEnv} {x : CtxG} {g : VecG} {er : Extra} {s0 sf : State}
    {R : SepProp} {m : Memory} {ctx iv av tag np : BitVec 64}
    (he : ctxOpenvDetErr k x g = none) (h1 : sf.readReg32 .x0 = 1#32)
    (e0 : s0.readReg64 .x0 = ctx) (e1 : s0.readReg64 .x1 = iv) (e3 : s0.readReg64 .x3 = np)
    (e5 : s0.readReg64 .x5 = tag) (e7 : s0.readReg64 .x7 = av)
    (h : m ⊨ KeepP x g er ctx iv av tag np s0.sp ∗ memRegion (s0.sp - 5488#64) 5488 ∗
      iovecsPost g.vs (cutLike g.vs (k.stream x.key g.nonce (inputs g.vs))) ∗
      libState repC env g.q ∗ Lent env.pl ∗ R) :
    m ⊨ (openvDetCoreSpec k cpu env).post ((x, g), er) s0 sf ∗ Lent env.pl ∗ R := by
  have hfr : fr "EVP_AEAD_CTX_openv_detached" = 5488 := rfl
  simp only [openvDetCoreSpec, Spec.allowOomWhen, hfr, frame, stackFrame, he, e0, e1, e3, e5, e7]
  rw [pure_sepConj_eq _ h1]
  exact Satisfies.of_eq h (by simp only [KeepP]; ac_rfl)

/-- The end of a failure. -/
theorem done_err {k : Kind} {env : LibEnv} {x : CtxG} {g : VecG} {er : Extra} {s0 : State}
    {R F : SepProp} {S ctx iv av tag np : BitVec 64} {e : BitVec 32} {v0 : BitVec 5 → BitVec 128}
    (hce : ctxOpenvDetErr k x g = some e) (hS : S + 64#64 = s0.sp)
    (e0 : s0.readReg64 .x0 = ctx) (e1 : s0.readReg64 .x1 = iv) (e3 : s0.readReg64 .x3 = np)
    (e5 : s0.readReg64 .x5 = tag) (e7 : s0.readReg64 .x7 = av)
    (hv0 : VK v0 s0.vregs.regs)
    (hF : ZPost (outRegions g.vs) ∗ F ⊢ KeepP x g er ctx iv av tag np s0.sp ∗
      iovecsPost g.vs (zerosLike g.vs) ∗ libPushed repC env g.q e ∗ Lent env.pl ∗ R)
    (s3 : State) (r7 : BitVec 5 → BitVec 64) (ps' : PState) (m3 : Memory)
    (v' : BitVec 5 → BitVec 128) (hr : s3.status = .Running) (e7' : r7 0#5 = 0#64)
    (k7 : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r7 k = s0.regs.regs k) (vk : VK v' v0)
    (hm : m3 ⊨ ZPost (outRegions g.vs) ∗ memRegion (S - 5424#64) 5488 ∗ F) :
    Outcome env.pl (openvDetCoreSpec k cpu env) ((x, g), er) R s0
      (mkS s3 (s0.regs.regs 30#5) r7 s0.sp ps' m3 v') := by
  refine outcome_of_done (done_of_mkS hr rfl rfl k7 (fun k a b => (vk k a b).trans (hv0 k a b)) ?_)
  have hS' : S - 5424#64 = s0.sp - 5488#64 := by rw [← hS]; bv_omega
  rw [hS'] at hm
  have h2 := sat_sep_mono (Satisfies.of_eq hm (by ac_rfl) : m3 ⊨ (ZPost (outRegions g.vs) ∗ F) ∗
    memRegion (s0.sp - 5488#64) 5488) hF
  refine post_err hce ?_ e0 e1 e3 e5 e7 (Satisfies.of_eq h2 (by ac_rfl))
  show (r7 0#5).truncate 32 = 0#32
  rw [e7']; rfl

/-- The end of a success. -/
theorem done_ok {k : Kind} {env : LibEnv} {x : CtxG} {g : VecG} {er : Extra} {s0 s1 : State}
    {R F : SepProp} {S ctx iv av tag np : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128}
    (hce : ctxOpenvDetErr k x g = none) (hS : S + 64#64 = s0.sp)
    (e0 : s0.readReg64 .x0 = ctx) (e1 : s0.readReg64 .x1 = iv) (e3 : s0.readReg64 .x3 = np)
    (e5 : s0.readReg64 .x5 = tag) (e7 : s0.readReg64 .x7 = av)
    (hv0 : VK v s0.vregs.regs) (hr : s1.status = .Running)
    (hm : m ⊨ Saved S s0.regs.regs ∗ memRegion S 16 ∗ memRegion (S - 5424#64) 5424 ∗ F)
    (hF : F ⊢ KeepP x g er ctx iv av tag np s0.sp ∗
      iovecsPost g.vs (cutLike g.vs (k.stream x.key g.nonce (inputs g.vs))) ∗
      libState repC env g.q ∗ Lent env.pl ∗ R)
    (r7 : BitVec 5 → BitVec 64) (e7' : r7 0#5 = 1#64)
    (k7 : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r7 k = s0.regs.regs k) :
    Outcome env.pl (openvDetCoreSpec k cpu env) ((x, g), er) R s0
      (mkS s1 (s0.regs.regs 30#5) r7 (S + 64#64) ps m v) := by
  rw [hS]
  refine outcome_of_done (done_of_mkS hr rfl rfl k7 hv0 ?_)
  have hA := saved_region hm
  have hB := sat_merge (a := S - 5424#64) (b := S) (n := 5424) (k := 64) (by bv_omega)
    (by omega) (by omega) (Satisfies.of_eq hA (by ac_rfl) : m ⊨ memRegion (S - 5424#64) 5424 ∗
      memRegion S 64 ∗ F)
  have hS' : S - 5424#64 = s0.sp - 5488#64 := by rw [← hS]; bv_omega
  rw [hS', show 5424 + 64 = 5488 from rfl] at hB
  have h2 := sat_sep_mono (Satisfies.of_eq hB (by ac_rfl) : m ⊨ F ∗ memRegion (s0.sp - 5488#64) 5488) hF
  refine post_ok hce ?_ e0 e1 e3 e5 e7 (Satisfies.of_eq h2 (by ac_rfl))
  show (r7 0#5).truncate 32 = 1#32
  rw [e7']; rfl

/-! # Part E: the failure and success paths of `EVP_AEAD_CTX_openv_detached`

`put_path`: after `ERR_put_error` (a failed `IsValid`, the tag length or the alias check), zero the
outputs and return 0. `meth_ret`: after the method returned, zero and return 0 on a failure, else
return 1. After Part A's `PartA_Paths`. -/
theorem ar_read {M : Memory} {X : SepProp} {roI roA : Bool} {iv av : BitVec 64} {vs : List IoBuf}
    {as : List AadChunk} (h : M ⊨ arraysPre roI roA iv av vs as ∗ X) :
    Readable M iv (vs.flatMap (·.iovecBytes)) ∧ Readable M av (as.flatMap (·.ivecBytes)) := by
  unfold arraysPre at h
  refine ⟨readable_of_bytesIn (Satisfies.of_eq h (by ac_rfl) : M ⊨ bytesIn roI iv
    (vs.flatMap (·.iovecBytes)) ∗ (bytesIn roA av (as.flatMap (·.ivecBytes)) ∗ X)), ?_⟩
  exact readable_of_bytesIn (Satisfies.of_eq h (by ac_rfl) : M ⊨ bytesIn roA av
    (as.flatMap (·.ivecBytes)) ∗ (bytesIn roI iv (vs.flatMap (·.iovecBytes)) ∗ X))

theorem zreads_of {F : SepProp} {iv : BitVec 64} {vs : List IoBuf} (hvf : ∀ w ∈ vs, VF w)
    (hr : ∀ (M : Memory) (X : SepProp), (M ⊨ X ∗ F) → Readable M iv (vs.flatMap (·.iovecBytes))) :
    ZReads F iv (outRegions vs) := by
  intro M X h i hi
  have hi' : i < vs.length := by simpa [outRegions] using hi
  obtain ⟨⟨c0, x0⟩, -, ⟨c2, x2⟩⟩ := iov_read (hr M X h) i hi'
  have hv := hvf vs[i] (List.getElem_mem hi')
  simp only [outRegions, List.getElem_map]
  refine ⟨c0, x0, c2, ?_⟩
  rw [x2, hv.1]

theorem zlen_of {vs : List IoBuf} (hvf : ∀ w ∈ vs, VF w) :
    ∀ i (hi : i < (outRegions vs).length), (outRegions vs)[i].2 < 2 ^ 64 := by
  intro i hi
  have hi' : i < vs.length := by simpa [outRegions] using hi
  have hv := hvf vs[i] (List.getElem_mem hi')
  simp only [outRegions, List.getElem_map]
  by_cases h0 : 0 < vs[i].o.length
  · have := hv.2 h0; unfold UserSpace.Range at this; omega
  · omega

/-- The memory after `ERR_put_error`, cut for the zeroing path. -/
theorem put_mem {m : Memory} {S : BitVec 64} {zs : List (BitVec 64 × Nat)}
    {Lp Le Sv Cx Wd Ar Io Ad Tg Ex Nc R Rc : SepProp}
    (hc : Io ⊢ ZPre zs ∗ Rc)
    (h : m ⊨ Lp ∗ memRegion (S - 4256#64) 4256 ∗ Le ∗ (Sv ∗ memRegion S 16 ∗
      memRegion (S - 5424#64) 1168 ∗ Cx ∗ Wd ∗ Ar ∗ W Io ∗ Ad ∗ Tg ∗ Ex ∗ Nc ∗ R)) :
    m ⊨ ZPre zs ∗ ZT S ∗ (Sv ∗ memRegion S 16 ∗ memRegion (S - 5424#64) 1328 ∗
      (Rc ∗ Lp ∗ Le ∗ Cx ∗ Wd ∗ Ar ∗ Ad ∗ Tg ∗ Ex ∗ Nc ∗ R)) := by
  have h1 := B.unwithin (Satisfies.of_eq h (by ac_rfl) : m ⊨ W Io ∗ (Lp ∗
    memRegion (S - 4256#64) 4256 ∗ Le ∗ Sv ∗ memRegion S 16 ∗ memRegion (S - 5424#64) 1168 ∗ Cx ∗
    Wd ∗ Ar ∗ Ad ∗ Tg ∗ Ex ∗ Nc ∗ R))
  have h2 := sat_sep_mono h1 hc
  have h7 := sat_split (a := S - 4256#64) 160 4096 (by omega)
    (Satisfies.of_eq h2 (by ac_rfl) : m ⊨ memRegion (S - 4256#64) (160 + 4096) ∗ (ZPre zs ∗ Rc ∗
      Lp ∗ Le ∗ Sv ∗ memRegion S 16 ∗ memRegion (S - 5424#64) 1168 ∗ Cx ∗ Wd ∗ Ar ∗ Ad ∗ Tg ∗ Ex ∗
      Nc ∗ R))
  rw [show S - 4256#64 + BitVec.ofNat 64 160 = S - 4096#64 by bv_omega] at h7
  have h8 := sat_merge (a := S - 5424#64) (b := S - 4256#64) (n := 1168) (k := 160) (by bv_omega)
    (by omega) (by omega) (Satisfies.of_eq h7 (by ac_rfl) : m ⊨ memRegion (S - 5424#64) 1168 ∗
      memRegion (S - 4256#64) 160 ∗ (memRegion (S - 4096#64) 4096 ∗ ZPre zs ∗ Rc ∗ Lp ∗ Le ∗ Sv ∗
      memRegion S 16 ∗ Cx ∗ Wd ∗ Ar ∗ Ad ∗ Tg ∗ Ex ∗ Nc ∗ R))
  rw [show 1168 + 160 = 1328 from rfl] at h8
  unfold ZT
  exact Satisfies.of_eq h8 (by ac_rfl)

theorem put_ent {zs : List (BitVec 64 × Nat)} {Rc Lp Le Cx Wd Ar Ad Tg Ex Nc R Io' Ad' Nc' : SepProp}
    (hc : Rc ∗ ZPost zs ⊢ Io') (ha : Ad ⊢ Ad') (hn : Nc ⊢ Nc') :
    ZPost zs ∗ (Rc ∗ Lp ∗ Le ∗ W Cx ∗ W Wd ∗ W Ar ∗ W Ad ∗ W Tg ∗ W Ex ∗ W Nc ∗ R) ⊢
      (Cx ∗ Wd ∗ Ar ∗ Ad' ∗ Nc' ∗ Tg ∗ Ex) ∗ Io' ∗ Lp ∗ Le ∗ R := by
  refine Entails.trans (Entails.of_eq (by ac_rfl : ZPost zs ∗ (Rc ∗ Lp ∗ Le ∗ W Cx ∗ W Wd ∗ W Ar ∗
    W Ad ∗ W Tg ∗ W Ex ∗ W Nc ∗ R) =
      (Rc ∗ ZPost zs) ∗ W Cx ∗ W Wd ∗ W Ar ∗ W Ad ∗ W Nc ∗ W Tg ∗ W Ex ∗ Lp ∗ Le ∗ R)) ?_
  refine Entails.trans (sepConj_mono hc (sepConj_mono (Arm.within_elim Cx) (sepConj_mono
    (Arm.within_elim Wd) (sepConj_mono (Arm.within_elim Ar) (sepConj_mono
    (Entails.trans (Arm.within_elim Ad) ha) (sepConj_mono (Entails.trans (Arm.within_elim Nc) hn)
    (sepConj_mono (Arm.within_elim Tg) (sepConj_mono (Arm.within_elim Ex)
    (Entails.refl (Lp ∗ Le ∗ R)))))))))) (Entails.of_eq (by ac_rfl))

/-- After `ERR_put_error`. -/
theorem put_path {env : LibEnv} (hE : EnvOk cpu env ex) {k : Kind} {x : CtxG} {g : VecG}
    {er : Extra} {s0 : State} {R : SepProp} {S ctx iv av tag np : BitVec 64} {e : BitVec 32}
    {r : BitVec 5 → BitVec 64} {v : BitVec 5 → BitVec 128}
    (hce : ctxOpenvDetErr k x g = some e) (hS : S + 64#64 = s0.sp) (hal : S &&& 0b1111#64 = 0#64)
    (e0 : s0.readReg64 .x0 = ctx) (e1 : s0.readReg64 .x1 = iv) (e3 : s0.readReg64 .x3 = np)
    (e5 : s0.readReg64 .x5 = tag) (e7 : s0.readReg64 .x7 = av)
    (hv0 : VK v s0.vregs.regs) (hvf : ∀ w ∈ g.vs, VF w) (hn24 : 24 * g.vs.length < 2 ^ 64)
    (r19 : r 19#5 = BitVec.ofNat 64 g.vs.length) (r20 : r 20#5 = iv)
    (r21 : r 21#5 = BitVec.ofNat 64 (24 * g.vs.length))
    (r22 : ∀ k : BitVec 5, 22 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k) :
    PutK (ex := ex) (cpu := cpu) env g.q e S (Saved S s0.regs.regs ∗ memRegion S 16 ∗
      memRegion (S - 5424#64) 1168 ∗ W (bytesIn x.ro ctx x.c) ∗
      W (wordsAt s0.sp [BitVec.ofNat 64 g.as.length]) ∗
      W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (iovecsPre g.vs) ∗
      W (aadPre s0 (rsOf g tag er) g.as) ∗ W (bytesIn g.roT tag g.tagBuf) ∗ W (Extra.own g er) ∗
      W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ R) r v
      (Outcome env.pl (openvDetCoreSpec k cpu env) ((x, g), er) R s0) := by
  intro s2 r' ps' m' v' hr2 hC2 hm kr e19 e21 vk
  obtain ⟨Rc, hc1, hc2⟩ := cut_iovecsPre g.vs
  have hm2 := put_mem hc1 hm
  have hzl := outRegions_length g.vs
  refine zero_all hE hal (by rw [hzl]; omega) (zlen_of hvf) ?_
    (zk_done hE hS hal r22 ?_) hr2 hC2 (by rw [e19, r19, hzl])
    (by rw [kr 20#5 (by decide) (by decide) (by decide) (by decide), r20])
    (by rw [e21, r21, hzl]) kr vk hm2
  · refine zreads_of hvf fun M X h => (ar_read (B.unwithin (Satisfies.of_eq h (by simp only [W]; ac_rfl) :
      M ⊨ W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ (X ∗ Rc ∗ libPushed repC env g.q e ∗
        Saved S s0.regs.regs ∗ memRegion S 16 ∗ memRegion (S - 5424#64) 1328 ∗
        Lent env.pl ∗ W (bytesIn x.ro ctx x.c) ∗ W (wordsAt s0.sp [BitVec.ofNat 64 g.as.length]) ∗
        W (aadPre s0 (rsOf g tag er) g.as) ∗ W (bytesIn g.roT tag g.tagBuf) ∗ W (Extra.own g er) ∗
        W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ R)))).1
  intro s3 r7 ps7 m3 v7 hr3 e7' k7 vk7 hm3
  exact done_err hce hS e0 e1 e3 e5 e7 hv0
    (Entails.trans (put_ent hc2 (aadPre_post _ _ _) (argPre_post _ _ _ _ _))
      (Entails.of_eq (by simp only [KeepP])))
    s3 r7 ps7 m3 v7 hr3 e7' k7 vk7 hm3

/-- The memory after a failed method call, cut for the zeroing path. -/
theorem meth_mem {m : Memory} {S : BitVec 64} {zs : List (BitVec 64 × Nat)}
    {Cx Ar Ap Np Tg Ex Io Lp Le Sv Wd R Rc : SepProp} {ws : List (BitVec 64)}
    (hc : Io ⊢ ZPre zs ∗ Rc) (hws : ws.length = 2)
    (h : m ⊨ (Cx ∗ Ar ∗ Ap ∗ Np ∗ Tg ∗ Ex ∗ (Io ∗ Lp)) ∗ wordsAt S ws ∗
      memRegion (S - 5424#64) 5424 ∗ Le ∗ (Sv ∗ Wd ∗ R)) :
    m ⊨ ZPre zs ∗ ZT S ∗ (Sv ∗ memRegion S 16 ∗ memRegion (S - 5424#64) 1328 ∗
      (Rc ∗ Lp ∗ Le ∗ Cx ∗ Ar ∗ Ap ∗ Np ∗ Tg ∗ Ex ∗ Wd ∗ R)) := by
  have h1 := sat_sep_mono (Satisfies.of_eq h (by ac_rfl) : m ⊨ Io ∗ (Cx ∗ Ar ∗ Ap ∗ Np ∗ Tg ∗ Ex ∗
    Lp ∗ wordsAt S ws ∗ memRegion (S - 5424#64) 5424 ∗ Le ∗ Sv ∗ Wd ∗ R)) hc
  have h4 := sat_sep_mono (Satisfies.of_eq h1 (by ac_rfl) : m ⊨ wordsAt S ws ∗ (ZPre zs ∗ Rc ∗
    Cx ∗ Ar ∗ Ap ∗ Np ∗ Tg ∗ Ex ∗ Lp ∗ memRegion (S - 5424#64) 5424 ∗ Le ∗ Sv ∗ Wd ∗ R))
    (words_region' S ws)
  rw [hws] at h4
  have h5 := sat_split (a := S - 5424#64) 1328 4096 (by omega)
    (Satisfies.of_eq h4 (by ac_rfl) : m ⊨ memRegion (S - 5424#64) (1328 + 4096) ∗
      (memRegion S (8 * 2) ∗ ZPre zs ∗ Rc ∗ Cx ∗ Ar ∗ Ap ∗ Np ∗ Tg ∗ Ex ∗ Lp ∗ Le ∗ Sv ∗ Wd ∗ R))
  rw [show S - 5424#64 + BitVec.ofNat 64 1328 = S - 4096#64 by bv_omega] at h5
  unfold ZT
  exact Satisfies.of_eq h5 (by ac_rfl)

theorem meth_ent {zs : List (BitVec 64 × Nat)} {Rc Lp Le Cx Ar Ap Np Tg Ex Wd R Io' : SepProp}
    (hc : Rc ∗ ZPost zs ⊢ Io') :
    ZPost zs ∗ (Rc ∗ Lp ∗ Le ∗ Cx ∗ Ar ∗ Ap ∗ Np ∗ Tg ∗ Ex ∗ W Wd ∗ R) ⊢
      (Cx ∗ Wd ∗ Ar ∗ Ap ∗ Np ∗ Tg ∗ Ex) ∗ Io' ∗ Lp ∗ Le ∗ R := by
  refine Entails.trans (Entails.of_eq (by ac_rfl : ZPost zs ∗ (Rc ∗ Lp ∗ Le ∗ Cx ∗ Ar ∗ Ap ∗ Np ∗
    Tg ∗ Ex ∗ W Wd ∗ R) = (Rc ∗ ZPost zs) ∗ (W Wd ∗ Cx ∗ Ar ∗ Ap ∗ Np ∗ Tg ∗ Ex ∗ Lp ∗ Le ∗ R))) ?_
  exact Entails.trans (sepConj_mono hc (sepConj_mono (Arm.within_elim Wd) (Entails.refl _)))
    (Entails.of_eq (by ac_rfl))

/-- The memory after a successful method call. -/
theorem meth_mem_ok {m : Memory} {S : BitVec 64} {Cx Ar Ap Np Tg Ex IoP Lib Le Sv Wd R : SepProp}
    {ws : List (BitVec 64)} (hws : ws.length = 2)
    (h : m ⊨ (Cx ∗ Ar ∗ Ap ∗ Np ∗ Tg ∗ Ex ∗ (IoP ∗ Lib)) ∗ wordsAt S ws ∗
      memRegion (S - 5424#64) 5424 ∗ Le ∗ (Sv ∗ W Wd ∗ R)) :
    m ⊨ Sv ∗ (memRegion S 16 ∗ memRegion (S - 5424#64) 5424 ∗
      (Cx ∗ Ar ∗ Ap ∗ Np ∗ Tg ∗ Ex ∗ IoP ∗ Lib ∗ Le ∗ W Wd ∗ R)) := by
  have h4 := sat_sep_mono (Satisfies.of_eq h (by ac_rfl) : m ⊨ wordsAt S ws ∗ (Cx ∗ Ar ∗ Ap ∗ Np ∗
    Tg ∗ Ex ∗ IoP ∗ Lib ∗ memRegion (S - 5424#64) 5424 ∗ Le ∗ Sv ∗ W Wd ∗ R)) (words_region' S ws)
  rw [hws] at h4
  exact Satisfies.of_eq h4 (by ac_rfl)

theorem pull_ok {m : Memory} {p : Prop} {A1 A2 A3 A4 A5 A6 A7 A8 Z : SepProp}
    (h : m ⊨ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ (A7 ∗ (⌜p⌝ ∗ A8))) ∗ Z) :
    p ∧ m ⊨ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ (A7 ∗ A8)) ∗ Z := by
  have h' : m ⊨ ⌜p⌝ ∗ ((A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ (A7 ∗ A8)) ∗ Z) := Satisfies.of_eq h (by ac_rfl)
  exact sat_pure_sep.mp h'

theorem pull_err {m : Memory} {p : Prop} {A1 A2 A3 A4 A5 A6 A7 A8 Z : SepProp}
    (h : m ⊨ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ (⌜p⌝ ∗ A7 ∗ A8)) ∗ Z) :
    p ∧ m ⊨ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ (A7 ∗ A8)) ∗ Z := by
  have h' : m ⊨ ⌜p⌝ ∗ ((A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ (A7 ∗ A8)) ∗ Z) := Satisfies.of_eq h (by ac_rfl)
  exact sat_pure_sep.mp h'

/-- A failed method call: zero the outputs, return 0. -/
theorem meth_fail {env : LibEnv} (hE : EnvOk cpu env ex) {k : Kind} {x : CtxG} {g : VecG}
    {er : Extra} {s0 : State} {R : SepProp} {S ctx iv av tag np : BitVec 64} {e : BitVec 32}
    {ys : List (List (BitVec 8))} {sf : State}
    (hce : ctxOpenvDetErr k x g = some e) (hcut : CutL (iovecsPost g.vs ys) (outRegions g.vs)
      (iovecsPost g.vs (zerosLike g.vs)))
    (hS : S + 64#64 = s0.sp) (hal : S &&& 0b1111#64 = 0#64)
    (e0 : s0.readReg64 .x0 = ctx) (e1 : s0.readReg64 .x1 = iv) (e3 : s0.readReg64 .x3 = np)
    (e5 : s0.readReg64 .x5 = tag) (e7 : s0.readReg64 .x7 = av)
    (hv0 : VK sf.vregs.regs s0.vregs.regs) (hvf : ∀ w ∈ g.vs, VF w) (hn24 : 24 * g.vs.length < 2 ^ 64)
    (hrun : sf.status = .Running) (hC : (P env.pl ex).CodeLoaded sf.mem)
    (h0 : (sf.regs.regs 0#5).truncate 32 = 0#32)
    (r19 : sf.regs.regs 19#5 = BitVec.ofNat 64 g.vs.length) (r20 : sf.regs.regs 20#5 = iv)
    (r21 : sf.regs.regs 21#5 = BitVec.ofNat 64 (24 * g.vs.length))
    (r22 : ∀ k : BitVec 5, 22 ≤ k.toNat → k.toNat < 29 → sf.regs.regs k = s0.regs.regs k)
    (hm : sf.mem ⊨ (bytesIn x.ro ctx x.c ∗ arraysPre g.roI g.roA iv av g.vs g.as ∗ aadPost g.as ∗
      argPost g.nonceAt np g.nonce ∗ bytesIn g.roT tag g.tagBuf ∗ (Extra.own g er) ∗
      (iovecsPost g.vs ys ∗ libPushed repC env g.q e)) ∗
      wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗
      (Saved S s0.regs.regs ∗ W (wordsAt s0.sp [BitVec.ofNat 64 g.as.length]) ∗ R)) :
    Reach cpu (P env.pl ex) (St env.pl sf 8148 sf.regs.regs S sf.pstate sf.mem sf.vregs.regs)
      (Outcome env.pl (openvDetCoreSpec k cpu env) ((x, g), er) R s0) := by
  obtain ⟨Rc, hc1, hc2⟩ := hcut
  have hm2 := meth_mem hc1 rfl hm
  have hzl := outRegions_length g.vs
  refine tail_fail hE hal (by rw [hzl]; omega) (zlen_of hvf) ?_ (zk_done hE hS hal r22 ?_) hrun hC
    h0 (by rw [r19, hzl]) r20 (by rw [r21, hzl]) (KR.refl _) (VK.refl _) hm2
  · exact zreads_of hvf fun M X h => (ar_read (Satisfies.of_eq h (by ac_rfl) :
      M ⊨ arraysPre g.roI g.roA iv av g.vs g.as ∗ (X ∗ Rc ∗ libPushed repC env g.q e ∗
        Saved S s0.regs.regs ∗ memRegion S 16 ∗ memRegion (S - 5424#64) 1328 ∗
        Lent env.pl ∗ bytesIn x.ro ctx x.c ∗ aadPost g.as ∗ argPost g.nonceAt np g.nonce ∗
        bytesIn g.roT tag g.tagBuf ∗ (Extra.own g er) ∗
        W (wordsAt s0.sp [BitVec.ofNat 64 g.as.length]) ∗ R))).1
  · intro s3 r7 ps7 m3 v7 hr3 e7' k7 vk7 hm3
    exact done_err hce hS e0 e1 e3 e5 e7 hv0
      (Entails.trans (meth_ent hc2) (Entails.of_eq (by simp only [KeepP])))
      s3 r7 ps7 m3 v7 hr3 e7' k7 vk7 hm3

/-- After the method returned (index 93 on). -/
theorem meth_ret {env : LibEnv} (hE : EnvOk cpu env ex) {k : Kind} {x : CtxG} {g : VecG}
    {er : Extra} {s0 : State} {R : SepProp} {S ctx iv av tag np : BitVec 64}
    {r : BitVec 5 → BitVec 64} {v : BitVec 5 → BitVec 128}
    (hsz : g.Sized) (htl : g.tagBuf.length ≤ 320)
    (hno : g.vs.any (fun w => decide (w.mode = .overlap)) = false)
    (hnoal : ∀ w ∈ g.vs, w.NoAlias)
    (hS : S + 64#64 = s0.sp) (hal : S &&& 0b1111#64 = 0#64)
    (e0 : s0.readReg64 .x0 = ctx) (e1 : s0.readReg64 .x1 = iv) (e3 : s0.readReg64 .x3 = np)
    (e5 : s0.readReg64 .x5 = tag) (e7 : s0.readReg64 .x7 = av)
    (hv0 : VK v s0.vregs.regs) (hvf : ∀ w ∈ g.vs, VF w) (hn24 : 24 * g.vs.length < 2 ^ 64)
    (r19 : r 19#5 = BitVec.ofNat 64 g.vs.length) (r20 : r 20#5 = iv)
    (r21 : r 21#5 = BitVec.ofNat 64 (24 * g.vs.length))
    (r22 : ∀ k : BitVec 5, 22 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (RR : BitVec 5 → BitVec 64) (hkeep : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → RR j = r j)
    (h30 : RR 30#5 = A env.pl 8148) (sf : State) (hret : Ret (P env.pl ex) RR S v sf)
    (hpost : sf.mem ⊨ MPost env k x g er ctx iv av tag np sf ∗
      wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗
      (Saved S s0.regs.regs ∗ W (wordsAt s0.sp [BitVec.ofNat 64 g.as.length]) ∗ R)) :
    Reach cpu (P env.pl ex) sf (Outcome env.pl (openvDetCoreSpec k cpu env) ((x, g), er) R s0) := by
  have hP := placeable hE
  refine Reach.congr (mkS_of_ret hret h30) ?_
  have kk : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → sf.regs.regs j = r j :=
    fun j a b => (hret.kept j a b).trans (hkeep j a b)
  have hvk : VK sf.vregs.regs s0.vregs.regs := VK.trans (VK.of_ret hret) hv0
  have q19 : sf.regs.regs 19#5 = BitVec.ofNat 64 g.vs.length := by
    rw [kk _ (by decide) (by decide), r19]
  have q20 : sf.regs.regs 20#5 = iv := by rw [kk _ (by decide) (by decide), r20]
  have q21 : sf.regs.regs 21#5 = BitVec.ofNat 64 (24 * g.vs.length) := by
    rw [kk _ (by decide) (by decide), r21]
  have q22 : ∀ j : BitVec 5, 22 ≤ j.toNat → j.toNat < 29 → sf.regs.regs j = s0.regs.regs j :=
    fun j a b => (kk j (by omega) (by omega)).trans (r22 j a b)
  have hce := ctx_eq (k := k) (x := x) hsz htl hno
  rcases hoe : openErr k x.tl g.nonce.length g.tagBuf.length (inputs g.vs).length with _ | e
  · rw [hoe] at hce
    simp only [MPost, MRes, hoe] at hpost
    by_cases ht : (k.tag x.key g.nonce (aadOf g.as) (inputs g.vs)).take x.tl = g.tagBuf
    · rw [if_pos ht] at hce hpost
      obtain ⟨h1, hp2⟩ := pull_ok hpost
      have hmok := meth_mem_ok rfl hp2
      refine tail_ok hP hret.running hret.code hal ?_ hmok q22 ?_
      · intro h
        have h' : sf.readReg32 .x0 = 0#32 := h
        rw [h1] at h'
        exact absurd h' (by decide)
      · intro ps' r7 e7' k7
        exact done_ok hce hS e0 e1 e3 e5 e7 hvk hret.running hmok
          (Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
            (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono
            (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
            (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono
            (Arm.within_elim _) (Entails.refl _))))))))))) (Entails.of_eq (by simp only [KeepP]; ac_rfl)))
          r7 e7' k7
    · rw [if_neg ht] at hce hpost
      obtain ⟨h0, hp2⟩ := pull_ok hpost
      obtain ⟨l1, l2⟩ := cutLike_lens k x.key g.nonce g.vs hvf
      exact meth_fail hE hce (cut_iovecsPost g.vs _ hnoal l1 l2) hS hal e0 e1 e3 e5 e7 hvk hvf hn24
        hret.running hret.code h0 q19 q20 q21 q22 hp2
  · rw [hoe] at hce
    simp only [MPost, MRes, hoe] at hpost
    obtain ⟨h0, hp2⟩ := pull_err hpost
    exact meth_fail hE hce (cut_iovecsPost g.vs _ hnoal (by simp) (by simp)) hS hal e0 e1 e3 e5 e7
      hvk hvf hn24 hret.running hret.code h0 q19 q20 q21 q22 hp2

/-! # Part E: `openvDetCoreSpec`

The prologue, the two `IsValid` loops (`CIPHER_R_TOO_LARGE` on overflow), the tag length check
(`CIPHER_R_UNSUPPORTED_TAG_SIZE` beyond 320 bytes), the alias loop (`CIPHER_R_OUTPUT_ALIASES_INPUT`),
the method dispatch, then the paths of `PartE_Paths`. After Part A's `PartA_Core`. -/
theorem nm_mid (k : BitVec 5) (L : List (BitVec 5)) (h : ∀ x ∈ L, 8 ≤ x.toNat ∧ x.toNat < 16)
    (hk : k.toNat < 8 ∨ 16 ≤ k.toNat) : k ∉ L := by
  intro hm
  have := h k hm
  omega

theorem nm_of (k : BitVec 5) (L : List (BitVec 5)) (P : Nat → Prop)
    (h : ∀ x ∈ L, ¬ P x.toNat) (hk : P k.toNat) : k ∉ L := fun hm => h k hm hk

theorem core_reads {m : Memory} {Sv M16 Fr Cx Io Ad Tg Ex Nc Lib Le R : SepProp} {roI roA : Bool}
    {iv av sp : BitVec 64} {ws : List (BitVec 64)} {vs : List IoBuf} {as : List AadChunk}
    (h : m ⊨ Sv ∗ M16 ∗ Fr ∗ W Cx ∗ W (wordsAt sp ws) ∗ W (arraysPre roI roA iv av vs as) ∗ W Io ∗
      W Ad ∗ W Tg ∗ W Ex ∗ W Nc ∗ W Lib ∗ Le ∗ R) :
    Readable m sp (ws.flatMap fun v => leN 8 v.toNat) ∧ Readable m iv (vs.flatMap (·.iovecBytes)) ∧
      Readable m av (as.flatMap (·.ivecBytes)) := by
  have h1 := B.unwithin (Satisfies.of_eq h (by ac_rfl) : m ⊨ W (wordsAt sp ws) ∗ (Sv ∗ M16 ∗ Fr ∗
    W Cx ∗ W (arraysPre roI roA iv av vs as) ∗ W Io ∗ W Ad ∗ W Tg ∗ W Ex ∗ W Nc ∗ W Lib ∗ Le ∗ R))
  have h2 := B.unwithin (Satisfies.of_eq h (by ac_rfl) : m ⊨ W (arraysPre roI roA iv av vs as) ∗
    (Sv ∗ M16 ∗ Fr ∗ W Cx ∗ W (wordsAt sp ws) ∗ W Io ∗ W Ad ∗ W Tg ∗ W Ex ∗ W Nc ∗ W Lib ∗ Le ∗ R))
  exact ⟨readable_of_rw h1, ar_read h2⟩

theorem core_err_mem {m : Memory} {S : BitVec 64} {Sv Cx Wd Ar Io Ad Tg Ex Nc Lib Le R : SepProp}
    (h : m ⊨ Sv ∗ memRegion S 16 ∗ memRegion (S - 5424#64) 5424 ∗ W Cx ∗ W Wd ∗ W Ar ∗ W Io ∗
      W Ad ∗ W Tg ∗ W Ex ∗ W Nc ∗ W Lib ∗ Le ∗ R) :
    m ⊨ Lib ∗ memRegion (S - 4256#64) 4256 ∗ Le ∗ (Sv ∗ memRegion S 16 ∗
      memRegion (S - 5424#64) 1168 ∗ W Cx ∗ W Wd ∗ W Ar ∗ W Io ∗ W Ad ∗ W Tg ∗ W Ex ∗ W Nc ∗ R) := by
  have h1 := B.unwithin (Satisfies.of_eq h (by ac_rfl) : m ⊨ W Lib ∗ (Sv ∗ memRegion S 16 ∗
    memRegion (S - 5424#64) 5424 ∗ W Cx ∗ W Wd ∗ W Ar ∗ W Io ∗ W Ad ∗ W Tg ∗ W Ex ∗ W Nc ∗ Le ∗ R))
  have h2 := sat_split (a := S - 5424#64) 1168 4256 (by omega)
    (Satisfies.of_eq h1 (by ac_rfl) : m ⊨ memRegion (S - 5424#64) (1168 + 4256) ∗ (Lib ∗ Sv ∗
      memRegion S 16 ∗ W Cx ∗ W Wd ∗ W Ar ∗ W Io ∗ W Ad ∗ W Tg ∗ W Ex ∗ W Nc ∗ Le ∗ R))
  rw [show S - 5424#64 + BitVec.ofNat 64 1168 = S - 4256#64 by bv_omega] at h2
  exact Satisfies.of_eq h2 (by ac_rfl)

theorem core_meth_mem {m : Memory} {S : BitVec 64} {Sv Cx Wd Ar Io Ad Tg Ex Nc Lib Le R : SepProp}
    (h : m ⊨ Sv ∗ memRegion S 16 ∗ memRegion (S - 5424#64) 5424 ∗ W Cx ∗ W Wd ∗ W Ar ∗ W Io ∗
      W Ad ∗ W Tg ∗ W Ex ∗ W Nc ∗ W Lib ∗ Le ∗ R) :
    m ⊨ (W Cx ∗ W Ar ∗ W Io ∗ W Ad ∗ W Tg ∗ W Ex ∗ W Nc ∗ W Lib) ∗ memRegion S 16 ∗
      memRegion (S - 5424#64) 5424 ∗ Le ∗ (Sv ∗ W Wd ∗ R) :=
  Satisfies.of_eq h (by ac_rfl)

theorem sat_R11 {m : Memory} {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 R : SepProp}
    (h : m ⊨ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ R) : m ⊨ R :=
  sat_right (sat_right (sat_right (sat_right (sat_right (sat_right (sat_right (sat_right
    (sat_right (sat_right (sat_right h))))))))))

/-- From offset 7812 (index 9), after the prologue. -/
theorem core_run {env : LibEnv} (hE : EnvOk cpu env ex) (k : Kind) (x : CtxG) (g : VecG)
    (er : Extra) (s0 : State) (R : SepProp) {S ctx iv av tag np : BitVec 64} {s1 : State}
    (hrun : s1.status = .Running) {m : Memory} (hC : (P env.pl ex).CodeLoaded m)
    {r : BitVec 5 → BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    (hS : S + 64#64 = s0.sp) (hal : S &&& 0b1111#64 = 0#64)
    (hrng : (S - 5424#64).toNat + 5440 ≤ 2 ^ 48) (hbl : B.Bnd (Lent env.pl))
    (e0 : s0.readReg64 .x0 = ctx) (e1 : s0.readReg64 .x1 = iv) (e3 : s0.readReg64 .x3 = np)
    (e5 : s0.readReg64 .x5 = tag) (e7 : s0.readReg64 .x7 = av)
    (hv0 : VK v s0.vregs.regs)
    (hctx : CtxOk env.pl k x.key x.tl x.c) (hsh : g.InsideShape)
    (hvf : ∀ w ∈ g.vs, VF w)
    (hal2 : (g.vs.map ev).any AliasB = g.vs.any (fun w => decide (w.mode = .overlap)))
    (haad : ∀ a ∈ g.as, a.bytes.length < 2 ^ 64)
    (hn24 : 24 * g.vs.length < 2 ^ 64) (hn16 : 16 * g.as.length < 2 ^ 64)
    (hd0 : Extra.Ok g tag er ∧ ∃ F0 : SepProp, s0.mem ⊨ DX g er tag ∗ F0)
    (p0 : r 0#5 = ctx) (p2 : r 2#5 = BitVec.ofNat 64 g.vs.length) (p3 : r 3#5 = np)
    (p4 : (r 4#5).toNat = g.nonce.length) (p5 : r 5#5 = tag)
    (p6 : (r 6#5).toNat = g.tagBuf.length) (p7 : r 7#5 = av)
    (p19 : r 19#5 = BitVec.ofNat 64 g.vs.length) (p20 : r 20#5 = iv)
    (p21 : r 21#5 = BitVec.ofNat 64 (24 * g.vs.length)) (p29 : r 29#5 = S + 16#64)
    (p22 : ∀ k : BitVec 5, 22 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hm : m ⊨ Saved S s0.regs.regs ∗ memRegion S 16 ∗ memRegion (S - 5424#64) 5424 ∗
      W (bytesIn x.ro ctx x.c) ∗ W (wordsAt s0.sp [BitVec.ofNat 64 g.as.length]) ∗
      W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (iovecsPre g.vs) ∗
      W (aadPre s0 (rsOf g tag er) g.as) ∗ W (bytesIn g.roT tag g.tagBuf) ∗ W (Extra.own g er) ∗
      W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗
      W (libState repC env g.q) ∗ Lent env.pl ∗ R) :
    Reach cpu (P env.pl ex) (St env.pl s1 7812 r S ps m v)
      (Outcome env.pl (openvDetCoreSpec k cpu env) ((x, g), er) R s0) := by
  have hP := placeable hE
  obtain ⟨hWr, hIr, hAr⟩ := core_reads hm
  have hw1 := words1_read hWr
  rw [BitVec.add_zero] at hw1
  have hmE := core_err_mem hm
  -- the failures before the method
  have hput : ∀ (r' : BitVec 5 → BitVec 64) (e : BitVec 32), ctxOpenvDetErr k x g = some e →
      (∀ j : BitVec 5, (j.toNat < 8 ∨ 16 ≤ j.toNat) → r' j = r j) →
      PutK (ex := ex) (cpu := cpu) env g.q e S _ r' v
        (Outcome env.pl (openvDetCoreSpec k cpu env) ((x, g), er) R s0) :=
    fun r' e hce E => put_path hE hce hS hal e0 e1 e3 e5 e7 hv0 hvf hn24
      (by rw [E 19#5 (by decide), p19]) (by rw [E 20#5 (by decide), p20])
      (by rw [E 21#5 (by decide), p21])
      (fun j a b => (E j (Or.inr (by omega))).trans (p22 j a b))
  have hoomE : ∀ e : BitVec 32, ctxOpenvDetErr k x g = some e → g.q = none → ∀ sf : State,
      sf.status = .OutOfMemory → (sf.mem ⊨ Saved S s0.regs.regs ∗ memRegion S 16 ∗
        memRegion (S - 5424#64) 1168 ∗ W (bytesIn x.ro ctx x.c) ∗
        W (wordsAt s0.sp [BitVec.ofNat 64 g.as.length]) ∗
        W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (iovecsPre g.vs) ∗
        W (aadPre s0 (rsOf g tag er) g.as) ∗ W (bytesIn g.roT tag g.tagBuf) ∗ W (Extra.own g er) ∗
        W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ R) →
      Outcome env.pl (openvDetCoreSpec k cpu env) ((x, g), er) R s0 sf :=
    fun e hce hq sf hs hG => oom_out hq (by rw [hce]; rfl) hs (sat_R11 hG)
  -- `IsValid(iovecs)`
  have hlen1 : (g.vs.map (·.x.length)).length = g.vs.length := List.length_map _
  refine Reach.trans (valid1 hP hrun hC iv (g.vs.map (·.x.length)) ?_ ?_ (by rw [hlen1]; omega)
    (by rw [p2, hlen1]) p20 (by rw [p21, hlen1])) ?_
  · intro i hi
    rw [hlen1] at hi
    simp only [List.getElem_map]
    have hv := hvf g.vs[i] (List.getElem_mem hi)
    have hv1 := hv.1
    by_cases h0 : 0 < g.vs[i].o.length
    · have := hv.2 h0; unfold UserSpace.Range at this; omega
    · omega
  · intro i hi
    rw [hlen1] at hi
    simp only [List.getElem_map]
    exact (iov_read hIr i hi).2.2
  rintro _ ⟨r2, ps2, rfl, k2⟩
  have E2 : ∀ j : BitVec 5, (j.toNat < 8 ∨ 16 ≤ j.toNat) → r2 j = r j :=
    fun j hj => k2 j (nm_mid j _ (by decide) hj)
  by_cases hs1 : (g.vs.map (·.x.length)).sum < 2 ^ 64
  swap
  · rw [if_neg hs1]
    have hce : ctxOpenvDetErr k x g = some eTooLarge :=
      ctx_large (fun h => hs1 (by rw [← inputs_length]; exact h.1))
    exact err_large hE g.q hrun hC hal hmE (hput r2 _ hce E2) (hoomE _ hce)
  rw [if_pos hs1]
  -- `IsValid(aadvecs)`
  have a29 : r2 29#5 + 0x30#64 = s0.sp := by
    rw [E2 29#5 (by decide), p29, ← hS]; bv_omega
  have hlen2 : (g.as.map (·.bytes.length)).length = g.as.length := List.length_map _
  refine Reach.trans (valid2 hP hrun hC av (g.as.map (·.bytes.length)) ?_ ?_ (by rw [hlen2]; omega)
    (by rw [E2 7#5 (by decide), p7]) (by rw [a29]; exact hw1.1)
    (by rw [a29, hlen2]; exact hw1.2)) ?_
  · intro i hi
    rw [hlen2] at hi
    simp only [List.getElem_map]
    exact haad _ (List.getElem_mem hi)
  · intro i hi
    rw [hlen2] at hi
    simp only [List.getElem_map]
    exact ivec_read hAr i hi
  rintro _ ⟨r3, ps3, rfl, k3⟩
  have E3 : ∀ j : BitVec 5, (j.toNat < 8 ∨ 16 ≤ j.toNat) → r3 j = r j := by
    intro j hj
    rw [k3 j (nm_mid j _ (by decide) hj), upd_ne _ _ (by rintro rfl; simp at hj), E2 j hj]
  have r38 : r3 8#5 = BitVec.ofNat 64 g.as.length := by
    rw [k3 8#5 (by decide)]; simp [upd]
  by_cases hs2 : (g.as.map (·.bytes.length)).sum < 2 ^ 64
  swap
  · rw [if_neg hs2]
    have hce : ctxOpenvDetErr k x g = some eTooLarge :=
      ctx_large (fun h => hs2 (by rw [← aadOf_length]; exact h.2))
    exact err_large hE g.q hrun hC hal hmE (hput r3 _ hce E3) (hoomE _ hce)
  rw [if_pos hs2]
  have hsz : g.Sized := ⟨by rw [inputs_length]; exact hs1, by rw [aadOf_length]; exact hs2⟩
  -- the tag length
  have q6 : (r3 6#5).toNat = g.tagBuf.length := by rw [E3 6#5 (by decide), p6]
  refine tagChk hP hrun hC ?_ ?_
  swap
  · intro hhi ps'
    have hce := ctx_tag (k := k) (x := x) hsz (by rw [← q6]; exact hhi)
    exact err_tag hE g.q hrun hC hal hmE (hput r3 _ hce E3) (hoomE _ hce)
  intro hlo ps'
  have htl : g.tagBuf.length ≤ 320 := by rw [← q6]; exact hlo
  -- the alias loop
  have hlen3 : (g.vs.map ev).length = g.vs.length := List.length_map _
  refine Reach.trans (aliasChk hP hrun hC iv (g.vs.map ev) ?_ (by rw [hlen3]; omega)
    (by rw [E3 19#5 (by decide), p19, hlen3]) (by rw [E3 20#5 (by decide), p20])) ?_
  · intro i hi
    rw [hlen3] at hi
    obtain ⟨⟨c0, x0⟩, ⟨c1, x1⟩, ⟨c2, x2⟩⟩ := iov_read hIr i hi
    simp only [List.getElem_map, ev]
    exact ⟨c0, c1, c2, x0, x1, x2⟩
  rintro _ ⟨r4, ps4, rfl, k4⟩
  have E4 : ∀ j : BitVec 5, (j.toNat < 8 ∨ 16 ≤ j.toNat) → r4 j = r j :=
    fun j hj => (k4 j (nm_mid j _ (by decide) hj)).trans (E3 j hj)
  rw [hal2]
  by_cases ho : g.vs.any (fun w => decide (w.mode = .overlap)) = true
  · rw [if_pos ho]
    have hce := ctx_alias (k := k) (x := x) hsz htl ho
    exact err_alias hE g.q hrun hC hal hmE (hput r4 _ hce E4) (hoomE _ hce)
  rw [if_neg ho]
  have hno : g.vs.any (fun w => decide (w.mode = .overlap)) = false := by simpa using ho
  have hnoal : ∀ w ∈ g.vs, w.NoAlias := by
    intro w hw h
    have := List.any_eq_false.mp hno w hw
    simp [h] at this
  -- the method
  refine dispatch hE k x g er s0 hrun hC hal hrng hbl hctx hnoal hsh hsz
    (by rw [E4 0#5 (by decide), p0]) (by rw [E4 20#5 (by decide), p20])
    (by rw [E4 19#5 (by decide), p19, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    (by rw [E4 3#5 (by decide), p3]) (by rw [E4 4#5 (by decide), p4])
    (by rw [E4 5#5 (by decide), p5]) (by rw [E4 6#5 (by decide), p6])
    (by rw [E4 7#5 (by decide), p7]) (by rw [k4 8#5 (by decide), r38]) hd0 (core_meth_mem hm) ?_ ?_
  · intro RR hkeep h30 sf hret hpost
    exact meth_ret hE hsz htl hno hnoal hS hal e0 e1 e3 e5 e7 hv0 hvf hn24
      (by rw [E4 19#5 (by decide), p19]) (by rw [E4 20#5 (by decide), p20])
      (by rw [E4 21#5 (by decide), p21])
      (fun j a b => (E4 j (Or.inr (by omega))).trans (p22 j a b)) RR hkeep h30 sf hret hpost
  · intro hq hf sf hs hG
    exact oom_out hq (ctx_some_of_fails hsz htl hno hf) hs (sat_right (sat_right hG))

theorem sat_swap {m : Memory} {A B C : SepProp} (h : m ⊨ A ∗ B ∗ C) : m ⊨ B ∗ A ∗ C :=
  Satisfies.of_eq h (by ac_rfl)

theorem wsplit_back {P Q F : SepProp} {m : Memory} (h : m ⊨ W (P ∗ Q) ∗ F) :
    m ⊨ W Q ∗ (W P ∗ F) := Satisfies.of_eq (B.within_split' h) (by ac_rfl)

/-- The pieces of the precondition, each with its `within`. -/
theorem unpackE {p : Prop} {Cx Wd Ar Io Ad Nc Tg Ex Lib Fr Le R : SepProp} {m : Memory}
    (h : m ⊨ W ((⌜p⌝ ∗ Cx ∗ Wd ∗ Ar ∗ Io ∗ Ad ∗ Nc ∗ Tg ∗ Ex ∗ Lib ∗ Fr) ∗ Le) ∗ R) :
    p ∧ m ⊨ W Cx ∗ W Wd ∗ W Ar ∗ W Io ∗ W Ad ∗ W Nc ∗ W Tg ∗ W Ex ∗ W Lib ∗ W Fr ∗ W Le ∗ R := by
  have h1 := B.within_split' h
  have h2 := B.within_split' h1
  obtain ⟨hp, h3⟩ := B.within_pure h2
  refine ⟨hp, ?_⟩
  have h4 := wsplit_back h3
  have h5 := wsplit_back h4
  have h6 := wsplit_back h5
  have h7 := wsplit_back h6
  have h8 := wsplit_back h7
  have h9 := wsplit_back h8
  have h10 := wsplit_back h9
  have h11 := wsplit_back h10
  have h12 := wsplit_back h11
  exact Satisfies.of_eq h12 (by ac_rfl)

theorem picksE {m : Memory} {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 R : SepProp}
    (h : m ⊨ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ R) :
    (∃ F, m ⊨ A2 ∗ F) ∧ (∃ F, m ⊨ A3 ∗ F) ∧ (∃ F, m ⊨ A4 ∗ F) ∧ (∃ F, m ⊨ A5 ∗ F) ∧
      (∃ F, m ⊨ A7 ∗ F) ∧ (∃ F, m ⊨ A8 ∗ F) ∧ (∃ F, m ⊨ A10 ∗ F) ∧ (∃ F, m ⊨ A11 ∗ F) ∧
      (∃ F, m ⊨ (A4 ∗ A7 ∗ A8) ∗ F) :=
  ⟨⟨_, Satisfies.of_eq h (by ac_rfl : _ = A2 ∗ (A1 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ R))⟩,
   ⟨_, Satisfies.of_eq h (by ac_rfl : _ = A3 ∗ (A1 ∗ A2 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ R))⟩,
   ⟨_, Satisfies.of_eq h (by ac_rfl : _ = A4 ∗ (A1 ∗ A2 ∗ A3 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ R))⟩,
   ⟨_, Satisfies.of_eq h (by ac_rfl : _ = A5 ∗ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ R))⟩,
   ⟨_, Satisfies.of_eq h (by ac_rfl : _ = A7 ∗ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ R))⟩,
   ⟨_, Satisfies.of_eq h (by ac_rfl : _ = A8 ∗ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A9 ∗ A10 ∗ A11 ∗ R))⟩,
   ⟨_, Satisfies.of_eq h (by ac_rfl : _ = A10 ∗ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A11 ∗ R))⟩,
   ⟨_, Satisfies.of_eq h (by ac_rfl : _ = A11 ∗ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ R))⟩,
   ⟨_, Satisfies.of_eq h (by ac_rfl : _ = (A4 ∗ A7 ∗ A8) ∗ (A1 ∗ A2 ∗ A3 ∗ A5 ∗ A6 ∗ A9 ∗ A10 ∗ A11 ∗ R))⟩⟩

theorem front_mem {m : Memory} {A1 A2 A3 A4 A5 A6 A7 A8 A9 Fr Le R : SepProp}
    (h : m ⊨ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ W Fr ∗ W Le ∗ R) :
    m ⊨ Fr ∗ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ Le ∗ R := by
  have h1 := B.unwithin (Satisfies.of_eq h (by ac_rfl) : m ⊨ W Fr ∗ (W Le ∗ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗
    A6 ∗ A7 ∗ A8 ∗ A9 ∗ R))
  have h2 := B.unwithin (Satisfies.of_eq h1 (by ac_rfl) : m ⊨ W Le ∗ (Fr ∗ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗
    A6 ∗ A7 ∗ A8 ∗ A9 ∗ R))
  exact Satisfies.of_eq h2 (by ac_rfl)

theorem rng_cat {a : BitVec 64} {A B : Nat} (hA : 0 < A → UserSpace.Range a A)
    (hB : 0 < B → UserSpace.Range (a + BitVec.ofNat 64 A) B) : 0 < A + B → UserSpace.Range a (A + B) := by
  intro hp
  rcases Nat.eq_zero_or_pos A with h0 | h0
  · subst h0; have := hB (by omega); simpa using this
  rcases Nat.eq_zero_or_pos B with h1 | h1
  · subst h1; simpa using hA h0
  have h2 := hA h0; have h3 := hB h1
  unfold UserSpace.Range at *
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := A) (by omega),
    Nat.mod_eq_of_lt (by omega)] at h3
  omega

/-- The extra bytes lie below `2^48`. -/
theorem own_rng {g : VecG} {er : Extra} {m : Memory} {F : SepProp} (h : m ⊨ W (Extra.own g er) ∗ F) :
    0 < er.2.length → UserSpace.Range (Extra.at g er) er.2.length := fun h0 => by
  unfold Extra.own at h
  exact B.rng_bytes h h0

theorem openvDetCore_ok' (k : Kind) :
    internalOk "EVP_AEAD_CTX_openv_detached" (openvDetCoreSpec k) := by
  refine internalOk_of 0x1e60 look_openv mem_openv (codeOk_of' fun cpu env ex xg R s0 hE hw => ?_)
  obtain ⟨⟨x, g⟩, er⟩ := xg
  obtain ⟨hEnv, hpc, hrun, -, hal, hCL⟩ := hE
  have hP := placeable hEnv
  refine Reach.congr (start hpc).symm ?_
  have hfr : fr "EVP_AEAD_CTX_openv_detached" = 5488 := rfl
  simp only [openvDetCoreSpec, Spec.allowOomWhen, hfr, frame, stackFrame] at hw
  obtain ⟨⟨hctx, hx2, hx4, hx6, hsh, hok⟩, hm0⟩ := unpackE hw
  generalize e0 : s0.readReg64 .x0 = ctx at hm0
  generalize e1 : s0.readReg64 .x1 = iv at hm0
  generalize e3 : s0.readReg64 .x3 = np at hm0
  generalize e5 : s0.readReg64 .x5 = tag at hm0
  generalize e7 : s0.readReg64 .x7 = av at hm0
  rw [e5] at hok
  have hrsE : Extra.regions g er = rsOf g tag er := rfl
  rw [hrsE] at hm0
  obtain ⟨⟨F1, hWd⟩, ⟨F2, hAr⟩, ⟨F3, hIo⟩, ⟨F4, hAd⟩, ⟨F5, hTg⟩, ⟨F6, hEx⟩, ⟨F7, hFr⟩, ⟨F8, hLe⟩,
    ⟨F9, hITE⟩⟩ := picksE hm0
  obtain ⟨hvf, hal2⟩ := WImp.sat (iovecsPre_facts g.vs) hIo
  have htr : 0 < g.tagBuf.length → UserSpace.Range tag g.tagBuf.length := fun h => B.rng_bytesIn hTg h
  have hrs : ∀ q ∈ rsOf g tag er, 0 < q.2 → UserSpace.Range q.1 q.2 := by
    intro q hq h0
    unfold rsOf Extra.regions at hq
    split at hq
    · rename_i v hv
      simp only [List.mem_singleton] at hq
      subst hq
      have hv1 := hvf v (by rw [hv]; simp)
      refine rng_cat (rng_cat hv1.2 ?_) ?_ h0
      · unfold Extra.tlen
        cases htb : er.1
        · simp only [Bool.false_eq_true, if_false]; intro ht; omega
        · obtain ⟨-, v', hv', hx5⟩ := hok htb
          rw [hv, List.cons.injEq] at hv'
          rw [← hv'.1] at hx5
          simp only [if_true]; intro ht; rw [← hx5]; exact htr ht
      · intro he
        have := own_rng hEx he
        simp only [Extra.at, hv] at this
        exact this
    · obtain ⟨w, hw', rfl⟩ := mem_outRegions hq
      exact (hvf w hw').2 h0
  have haad := WImp.sat (aad_len s0 (rsOf g tag er) hrs g.as) hAd
  unfold arraysPre at hAr
  have hAr2 := B.within_split' hAr
  have hn24 : 24 * g.vs.length < 2 ^ 64 := by
    rcases Nat.eq_zero_or_pos g.vs.length with h0 | h0
    · rw [h0]; decide
    · have := B.rng_bytesIn hAr2 (by rw [flat_len _ 24 iovecBytes_len]; omega)
      unfold UserSpace.Range at this
      rw [flat_len _ 24 iovecBytes_len] at this
      omega
  have hn16 : 16 * g.as.length < 2 ^ 64 := by
    rcases Nat.eq_zero_or_pos g.as.length with h0 | h0
    · rw [h0]; decide
    · have := B.rng_bytesIn (sat_swap hAr2) (by rw [flat_len _ 16 ivecBytes_len]; omega)
      unfold UserSpace.Range at this
      rw [flat_len _ 16 ivecBytes_len] at this
      omega
  have hrngF := B.rng_memRegion hFr (by decide)
  unfold UserSpace.Range at hrngF
  have hbl := bnd_lent hLe
  have hd0 : Extra.Ok g tag er ∧ ∃ F0 : SepProp, s0.mem ⊨ DX g er tag ∗ F0 :=
    ⟨hok, _, B.unwithin (sat_sep_mono hITE (Entails.trans (sepConj_mono (Entails.refl _)
      (Arm.within_merge _ _)) (Arm.within_merge _ _)))⟩
  have hx2r : s0.readReg64 .x2 = s0.regs.regs 2#5 := rfl
  rw [hx2r] at hx2
  have hx2' : s0.regs.regs 2#5 = BitVec.ofNat 64 g.vs.length := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hx2
  -- the frame
  have hm1 := front_mem hm0
  have hm2 := sat_split (a := s0.sp - 5488#64) 5424 64 (by omega)
    (hm1 : s0.mem ⊨ memRegion (s0.sp - 5488#64) (5424 + 64) ∗ _)
  rw [show s0.sp - 5488#64 + BitVec.ofNat 64 5424 = s0.sp - 64#64 by bv_omega] at hm2
  refine prologue hP hrun hCL hal (sat_swap hm2) (fun m1 r1 hC1 hm6 pr => ?_)
  obtain ⟨p19, p20, p21, p29, pk⟩ := pr
  have halS := align_sub s0.sp 64 (by decide) (by decide) hal
  have hS : s0.sp - 64#64 + 64#64 = s0.sp := by bv_omega
  have hF' : s0.sp - 5488#64 = s0.sp - 64#64 - 5424#64 := by bv_omega
  have hrng : (s0.sp - 64#64 - 5424#64).toNat + 5440 ≤ 2 ^ 48 := by rw [← hF']; omega
  rw [hF'] at hm6
  generalize hSg : s0.sp - 64#64 = S at hm6 hS halS p29 hrng ⊢
  exact core_run hEnv k x g er s0 R hrun hC1 hS halS hrng hbl e0 e1 e3 e5 e7 (VK.refl _) hctx hsh
    hvf hal2 haad hn24 hn16 hd0 (by rw [pk 0#5 (by decide), ← e0]; rfl)
    (by rw [pk 2#5 (by decide), hx2']) (by rw [pk 3#5 (by decide), ← e3]; rfl)
    (by rw [pk 4#5 (by decide)]; exact hx4) (by rw [pk 5#5 (by decide), ← e5]; rfl)
    (by rw [pk 6#5 (by decide)]; exact hx6) (by rw [pk 7#5 (by decide), ← e7]; rfl)
    (by rw [p19, hx2']) (by rw [p20, ← e1]; rfl) (by rw [p21, hx2]) p29
    (fun j a b => pk j (nm_of j _ (fun t => 22 ≤ t ∧ t < 29) (by decide) ⟨a, b⟩))
    (Satisfies.of_eq hm6 (by ac_rfl))

end ChachaPolyPubfam.Open.PartE
end


section
set_option autoImplicit false
namespace ChachaPolyPubfam.Open.PartE
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
/-! # Part E: the two internal contracts of `EVP_AEAD_CTX_openv_detached`

`openvDetCore_ok` (from `PartE_Core`) and `openvDetOverlap_ok` (from `PartE_Ov`), restated verbatim
from `OpenBP`. -/
/-- Part E. -/
theorem openvDetCore_ok (k : Kind) : internalOk "EVP_AEAD_CTX_openv_detached" (openvDetCoreSpec k) :=
  openvDetCore_ok' k

end ChachaPolyPubfam.Open.PartE
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
/-! ## Stubs -/
alias openvDetCore_ok := ChachaPolyPubfam.Open.PartE.openvDetCore_ok

end ChachaPolyPubfam.Open
end

section
set_option autoImplicit false
namespace ChachaPolyPubfam.Open.PartE
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
/-- Part E. -/
theorem openvDetOverlap_ok : internalOk "EVP_AEAD_CTX_openv_detached" openvDetOverlapSpec :=
  openvDetOverlap_ok'

end ChachaPolyPubfam.Open.PartE
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
alias openvDetOverlap_ok := ChachaPolyPubfam.Open.PartE.openvDetOverlap_ok

end ChachaPolyPubfam.Open
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
/-! # Part F (1): `EVP_AEAD_CTX_openv_detached` meets its public contract

The public contract `ctxOpenvDetachedSpec` is a consequence of the internal contract
`openvDetCoreSpec` with no extra regions (`ex = []`): with no regions to lie inside (`rs = []` in the
public precondition) an argument `inside` is empty, so it may as well be `own false` (`normG`). The
consequence rule `codeOk_weaken` and the normalisation are those of the seal family's Part B. -/
/-! ## Consequence rule for `codeOk` -/
/-- A `codeOk` judgment gives one for a weaker contract: the new precondition implies (on the same
heap) the old one for the ghost `f y`, and a fact `G` usable for the outcomes; each outcome of the
old contract implies that of the new one. -/
theorem codeOk_weaken {α β : Type} {entry : Placement → BitVec 64}
    {S1 : V2.Cpu → LibEnv → Spec α} {S2 : V2.Cpu → LibEnv → Spec β}
    (f : β → α) (G : β → State → Prop) (h : codeOk entry S1)
    (hpre : ∀ cpu env y s0 (hh : Heap), ((S2 cpu env).pre y s0).holds hh →
      ((S1 cpu env).pre (f y) s0).holds hh ∧ G y s0)
    (hpost : ∀ cpu env y s0 sf, G y s0 → (S1 cpu env).post (f y) s0 sf ⊢ (S2 cpu env).post y s0 sf)
    (hpan : ∀ cpu env y s0 sf, G y s0 →
      (S1 cpu env).onPanic (f y) s0 sf ⊢ (S2 cpu env).onPanic y s0 sf)
    (hexit : ∀ cpu env y c s0 sf, G y s0 →
      (S1 cpu env).onExit (f y) c s0 sf ⊢ (S2 cpu env).onExit y c s0 sf)
    (hoom : ∀ cpu env y s0 sf, G y s0 →
      (S1 cpu env).onOom (f y) s0 sf ⊢ (S2 cpu env).onOom y s0 sf) :
    codeOk entry S2 := by
  intro cpu env ex hE y R s0 hpc hrun hp hal
  have key : ∀ hh, ((UserSpace.Spec.within (withData env.pl (S2 cpu env))).pre y s0).holds hh →
      ((UserSpace.Spec.within (withData env.pl (S1 cpu env))).pre (f y) s0).holds hh ∧ G y s0 := by
    rintro hh ⟨⟨ha, hb, hd, hu, hpa, hpb⟩, hok⟩
    obtain ⟨h1, h2⟩ := hpre cpu env y s0 ha hpa
    exact ⟨⟨⟨ha, hb, hd, hu, h1, hpb⟩, hok⟩, h2⟩
  obtain ⟨hh, ⟨h1, h2, hd, hu, hp1, hp2⟩, hm⟩ := hp
  have hG := (key h1 hp1).2
  have hp' : s0.mem ⊨ (UserSpace.Spec.within (withData env.pl (S1 cpu env))).pre (f y) s0 ∗ R :=
    ⟨hh, ⟨h1, h2, hd, hu, (key h1 hp1).1, hp2⟩, hm⟩
  intro hCL
  obtain ⟨sf, hst, hout⟩ := h cpu env ex hE (f y) R s0 hpc hrun hp' hal hCL
  refine ⟨sf, hst, ?_⟩
  rcases hout with ⟨o1, o2, o3⟩ | ⟨o1, o3⟩ | ⟨c, o1, o3⟩ | ⟨o1, o3⟩
  · exact Or.inl ⟨o1, o2, Satisfies.mono (sepConj_mono
      (sepConj_mono (hpost cpu env y s0 sf hG) (Entails.refl _)) (Entails.refl _)) o3⟩
  · exact Or.inr (Or.inl ⟨o1, Satisfies.mono (sepConj_mono (hpan cpu env y s0 sf hG) (Entails.refl _)) o3⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c, o1,
      Satisfies.mono (sepConj_mono (hexit cpu env y c s0 sf hG) (Entails.refl _)) o3⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨o1,
      Satisfies.mono (sepConj_mono (hoom cpu env y s0 sf hG) (Entails.refl _)) o3⟩))

/-! ## Normalising the arguments -/
/-- `inside` becomes `own false`. -/
def normAt : ArgAt → ArgAt
  | .inside => .own false
  | a => a

/-- The chunk with `normAt`. -/
def normChunk (c : AadChunk) : AadChunk := { c with at_ := normAt c.at_ }

/-- The ghost with every argument `normAt`. -/
def normG (g : VecG) : VecG :=
  { g with as := g.as.map normChunk, nonceAt := normAt g.nonceAt }

/-- What a precondition with `rs = []` says of the arguments `inside`: they are empty. -/
def EmptyInside (g : VecG) : Prop :=
  (g.nonceAt = .inside → g.nonce = []) ∧ ∀ a ∈ g.as, a.at_ = .inside → a.bytes = []

theorem normAt_ne (a : ArgAt) : normAt a ≠ .inside := by
  cases a <;> simp [normAt]

theorem readInside_nil {s0 : State} {a : BitVec 64} {bs : List (BitVec 8)}
    (h : ReadInside s0 a bs []) : bs = [] := by
  rcases bs with _ | ⟨b, bs⟩
  · rfl
  · obtain ⟨r, hr, _⟩ := h.2 0 (by simp)
    simp at hr

theorem argPre_norm (at_ : ArgAt) (s0 : State) (rs : List (BitVec 64 × Nat)) (a : BitVec 64)
    (bs : List (BitVec 8)) (hh : Heap) (h : (argPre at_ s0 [] a bs).holds hh) :
    (argPre (normAt at_) s0 rs a bs).holds hh ∧ (at_ = .inside → bs = []) := by
  cases at_ with
  | own ro => exact ⟨h, fun e => by cases e⟩
  | inside =>
    obtain ⟨he, hr⟩ := h
    have := readInside_nil hr
    subst this
    exact ⟨he, fun _ => rfl⟩

theorem argPost_norm (at_ : ArgAt) (a : BitVec 64) (bs : List (BitVec 8))
    (h : at_ = .inside → bs = []) : argPost (normAt at_) a bs ⊢ argPost at_ a bs := by
  cases at_ with
  | own ro => exact Entails.refl _
  | inside =>
    rw [h rfl]
    exact Entails.refl _

theorem sepAll_cons' (p : SepProp) (ps : List SepProp) : sepAll (p :: ps) = p ∗ sepAll ps := by
  cases ps with
  | nil => simp only [sepAll]; rw [sepConj_emp]
  | cons q qs => rfl

theorem aadPre_norm (s0 : State) (rs : List (BitVec 64 × Nat)) :
    ∀ (as : List AadChunk) (hh : Heap), (aadPre s0 [] as).holds hh →
      (aadPre s0 rs (as.map normChunk)).holds hh ∧ ∀ a ∈ as, a.at_ = .inside → a.bytes = []
  | [], hh, h => ⟨h, by simp⟩
  | c :: cs, hh, h => by
    simp only [aadPre, List.map_cons, sepAll_cons'] at h ⊢
    obtain ⟨h1, h2, hd, hu, hp1, hp2⟩ := h
    obtain ⟨q1, e1⟩ := argPre_norm c.at_ s0 rs c.addr c.bytes h1 hp1
    obtain ⟨q2, e2⟩ := aadPre_norm s0 rs cs h2 hp2
    refine ⟨⟨h1, h2, hd, hu, q1, q2⟩, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact e1
    · exact e2 a ha

theorem aadPost_norm : ∀ (as : List AadChunk), (∀ a ∈ as, a.at_ = .inside → a.bytes = []) →
    aadPost (as.map normChunk) ⊢ aadPost as
  | [], _ => Entails.refl _
  | c :: cs, h => by
    simp only [aadPost, List.map_cons, sepAll_cons']
    exact sepConj_mono (argPost_norm c.at_ c.addr c.bytes (h c (by simp)))
      (aadPost_norm cs fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem aadOf_norm (as : List AadChunk) : aadOf (as.map normChunk) = aadOf as := by
  simp [aadOf, normChunk, List.flatMap_map]

theorem ivec_norm (as : List AadChunk) :
    (as.map normChunk).flatMap (·.ivecBytes) = as.flatMap (·.ivecBytes) := by
  simp [normChunk, AadChunk.ivecBytes, List.flatMap_map]

theorem err_norm (k : Kind) (x : CtxG) (g : VecG) :
    ctxOpenvDetErr k x (normG g) = ctxOpenvDetErr k x g := by
  simp only [ctxOpenvDetErr, VecG.Sized, normG, aadOf_norm]

theorem shape_norm (g : VecG) : (normG g).InsideShape := by
  intro h
  exfalso
  rcases h with h | ⟨a, ha, h⟩
  · exact normAt_ne _ h
  · simp only [normG, List.mem_map] at ha
    obtain ⟨c, _, rfl⟩ := ha
    exact normAt_ne _ h

theorem exports_openvDet : "EVP_AEAD_CTX_openv_detached" ∈ lib.exports := by decide

theorem arrays_norm (g : VecG) (iv av : BitVec 64) :
    arraysPre (normG g).roI (normG g).roA iv av (normG g).vs (normG g).as =
      arraysPre g.roI g.roA iv av g.vs g.as := by
  simp only [normG, arraysPre, ivec_norm]

theorem len_norm (g : VecG) : (normG g).as.length = g.as.length := by simp [normG]

theorem pre_norm (k : Kind) (cpu : V2.Cpu) (env : LibEnv) (x : CtxG) (g : VecG) (s0 : State)
    (hh : Heap)
    (h : ((ctxOpenvDetachedSpec (fr "EVP_AEAD_CTX_openv_detached") repC k cpu env).pre (x, g) s0).holds hh) :
    ((openvDetCoreSpec k cpu env).pre ((x, normG g), (false, [])) s0).holds hh ∧ EmptyInside g := by
  have hG : EmptyInside g := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ha, _, _, _, hA,
      hn, _, _, _, hN, _⟩ := h
    exact ⟨fun e => (argPre_norm _ s0 [] _ _ hn hN).2 e, (aadPre_norm s0 [] g.as ha hA).2⟩
  refine ⟨?_, hG⟩
  simp only [openvDetCoreSpec, Spec.allowOomWhen]
  simp only [ctxOpenvDetachedSpec, Spec.allowOomWhen] at h
  rw [arrays_norm, len_norm]
  have hpure : ∀ hh : Heap, (⌜CtxOk env.pl k x.key x.tl x.c ∧ (s0.readReg64 .x2).toNat = g.vs.length ∧
        (s0.readReg64 .x4).toNat = g.nonce.length ∧ (s0.readReg64 .x6).toNat = g.tagBuf.length⌝ :
        SepProp).holds hh →
      (⌜CtxOk env.pl k x.key x.tl x.c ∧ (s0.readReg64 .x2).toNat = (normG g).vs.length ∧
        (s0.readReg64 .x4).toNat = (normG g).nonce.length ∧
        (s0.readReg64 .x6).toNat = (normG g).tagBuf.length ∧ (normG g).InsideShape ∧
        Extra.Ok (normG g) (s0.readReg64 .x5) ((false, []) : Extra)⌝ : SepProp).holds hh := by
    rintro hh ⟨he, a1, a2, a3, a4⟩
    exact ⟨he, a1, a2, a3, a4, shape_norm g, fun h => absurd h (by decide)⟩
  have hex : Extra.own (normG g) ((false, []) : Extra) = SepProp.emp := rfl
  rw [hex, emp_sepConj]
  exact sepConj_mono hpure (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (fun hh hp => (aadPre_norm s0 _ g.as hh hp).1)
    (sepConj_mono (fun hh hp => (argPre_norm _ s0 _ _ _ hh hp).1) (Entails.refl _))))))) hh h

theorem post_norm (k : Kind) (cpu : V2.Cpu) (env : LibEnv) (x : CtxG) (g : VecG) (s0 sf : State)
    (hG : EmptyInside g) :
    (openvDetCoreSpec k cpu env).post ((x, normG g), (false, [])) s0 sf ⊢
      (ctxOpenvDetachedSpec (fr "EVP_AEAD_CTX_openv_detached") repC k cpu env).post (x, g) s0 sf := by
  simp only [openvDetCoreSpec, ctxOpenvDetachedSpec, Spec.allowOomWhen, err_norm]
  rw [arrays_norm, len_norm]
  have hex : Extra.own (normG g) ((false, []) : Extra) = SepProp.emp := rfl
  rw [hex, emp_sepConj]
  have e1 : (normG g).vs = g.vs := rfl
  have e2 : (normG g).nonce = g.nonce := rfl
  have e3 : (normG g).q = g.q := rfl
  have e4 : (normG g).tagBuf = g.tagBuf := rfl
  have e5 : (normG g).roT = g.roT := rfl
  rw [e1, e2, e3, e4, e5]
  exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (aadPost_norm g.as hG.2) (sepConj_mono (argPost_norm g.nonceAt _ g.nonce hG.1)
      (Entails.refl _)))))

/-- Part F. -/
theorem openvDet_pub (k : Kind) :
    publicOk "EVP_AEAD_CTX_openv_detached"
      (ctxOpenvDetachedSpec (fr "EVP_AEAD_CTX_openv_detached") repC k) := by
  refine ⟨exports_openvDet, (openvDetCore_ok k).1, ?_⟩
  refine codeOk_weaken (fun y => ((y.1, normG y.2), ((false, []) : Extra))) (fun y _ => EmptyInside y.2)
    (openvDetCore_ok k).2
    (fun cpu env y s0 hh h => pre_norm k cpu env y.1 y.2 s0 hh h)
    (fun cpu env y s0 sf hG => post_norm k cpu env y.1 y.2 s0 sf hG)
    (fun _ _ _ _ _ _ => Entails.refl _) (fun _ _ _ _ _ _ _ => Entails.refl _) ?_
  intro cpu env y s0 sf _
  simp only [openvDetCoreSpec, ctxOpenvDetachedSpec, Spec.allowOomWhen, err_norm]
  exact Entails.refl _

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
alias openvDet_pub := ChachaPolyPubfam.Open.PartF.openvDet_pub

end ChachaPolyPubfam.Open
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
/-! # Part F: tools (adapted from the seal family's `PartCLib`, `PartCIo`, `PartCMath`)

The per-instruction steps `go`, `goC`, the relocated calls `go_call`, `go_hook`, `go_adrp`, the
general call rule `call_codeOk_gen`, the calls of `ERR_put_error` and of the `memset` hook; the input
and output buffers (`ioSp`, `io_split`, `post_split`, `readBytes_transfer`); ChaCha20 lengths,
little-endian words, flags. -/
/-! ## Code -/
/-- The address of block offset `off`. -/
def A (pl : Placement) (off : Nat) : BitVec 64 := pl.base + BitVec.ofNat 64 off

theorem A4 (pl : Placement) (off : Nat) : A pl off + 4#64 = A pl (off + 4) := by
  unfold A; exact pc4 _ _

/-- A branch inside the block. -/
theorem Abr (pl : Placement) (off off' : Nat) (d : BitVec 64)
    (h : BitVec.ofNat 64 off + d = BitVec.ofNat 64 off') : A pl off + d = A pl off' := by
  unfold A; rw [BitVec.add_assoc, h]

/-- The state at block offset `off`. -/
abbrev St (pl : Placement) (s0 : State) (off : Nat) (r : BitVec 5 → BitVec 64) (sp : BitVec 64)
    (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) : State :=
  mkS s0 (A pl off) r sp ps m v

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
/-- One unrelocated instruction of the function whose code is the slice `W` at `F`. -/
theorem go (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    (i : Nat) {off : Nat} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (ins : Instr)
    (hd : W[i]?.bind decode = some ins) {s' : State}
    (he : execInstWithSvc (evalSvc (P pl ex).svc) ins (St pl s0 off r sp ps m v) = s')
    (h : Reach cpu (P pl ex) s' Q)
    (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 28888 := by omega)
    (hr : bsslAeadText.relocAt? off = none := by decide +kernel)
    (hg : Gate cpu ins := by
      first
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (St pl s0 off r sp ps m v) Q := by
  cases hw : W[i]? with
  | none => rw [hw] at hd; cases hd
  | some w =>
    rw [hw] at hd
    exact Reach.step hrun (fetch_slice hP hC S i off hw hoff hr hd) he h hg

/-- A step that writes memory, keeping the code loaded. -/
theorem goC (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    (i : Nat) {off : Nat} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (ins : Instr)
    (hd : W[i]?.bind decode = some ins) {pc' : BitVec 64} {r' : BitVec 5 → BitVec 64}
    {sp' : BitVec 64} {ps' : PState} {m' : Memory} {v' : BitVec 5 → BitVec 128}
    (he : execInstWithSvc (evalSvc (P pl ex).svc) ins (St pl s0 off r sp ps m v) =
      mkS s0 pc' r' sp' ps' m' v')
    (h : (P pl ex).CodeLoaded m' → Reach cpu (P pl ex) (mkS s0 pc' r' sp' ps' m' v') Q)
    (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 28888 := by omega)
    (hr : bsslAeadText.relocAt? off = none := by decide +kernel)
    (hg : Gate cpu ins := by
      first
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (St pl s0 off r sp ps m v) Q := by
  cases hw : W[i]? with
  | none => rw [hw] at hd; cases hd
  | some w =>
    rw [hw] at hd
    have hf := fetch_slice hP hC S i off hw hoff hr hd
    refine Reach.mkC hrun hC hf (fun hc => ?_) hg
    unfold St at he
    rw [he] at hc ⊢
    exact h hc

/-- `bl`/`b` to a relocated target in the block or an external function. -/
theorem go_bl (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    (i : Nat) {off : Nat} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} {re : RelocEntry} {tgt : BitVec 64}
    (hre : bsslAeadText.relocAt? off = some re) (hk : re.kind = .call26)
    (hb : bsslAeadText.b2bNext? re = none) (hnw : bsslAeadText.weakRefs.contains re.sym = false)
    (htg : bsslAeadText.target pl re = tgt)
    (h : Reach cpu (P pl ex) (mkS s0 tgt (upd r 30#5 (A pl (off + 4))) sp ps m v) Q)
    (hw : W[i]? = some 0x94000000#32 := by rfl)
    (hoff : off = F + 4 * i := by omega) (hi : i < W.length := by decide) :
    Reach cpu (P pl ex) (St pl s0 off r sp ps m v) Q := by
  have hwa : bsslAeadText.wordAt off = 0x94000000#32 := by
    rw [hoff, wordAt_of_slice S i hi]
    exact (List.getElem?_eq_some_iff.mp hw).2
  have hf := fetch_bl (ex := ex) hP hC hre hk hb hnw hwa
  rw [htg] at hf
  refine Reach.step hrun hf (ex_bl _) ?_
    (Gate.of_has (cpuHas_nil cpu) (by intro b hb; simp [Arm64.V2.baseReqs] at hb) (fun rt h => by cases h))
  have e : pl.base + BitVec.ofNat 64 off + (tgt - (pl.base + BitVec.ofNat 64 off)) = tgt := by
    bv_omega
  have e2 : pl.base + BitVec.ofNat 64 off + 4#64 = A pl (off + 4) := A4 pl off
  show Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off + (tgt - (pl.base + BitVec.ofNat 64 off)))
    (upd r 30#5 (pl.base + BitVec.ofNat 64 off + 4#64)) sp ps m v) Q
  rw [e, e2]; exact h

theorem reloc_some {off : Nat} (h : (bsslAeadText.relocAt? off).isSome = true) :
    ∃ r, bsslAeadText.relocAt? off = some r := Option.isSome_iff_exists.mp h

/-- An `adrp xN; add xN, :lo12:` pair whose value is not used. -/
theorem go_adrp (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    (i : Nat) (off : Nat) (n : BitVec 5) {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} {w1 w2 : BitVec 32}
    (h1 : (bsslAeadText.relocAt? off).isSome = true)
    (h2 : (bsslAeadText.relocAt? (off + 4)).isSome = true)
    (hg : bsslAeadText.relaxableAt off = true)
    (h : ∀ t : BitVec 64, Reach cpu (P pl ex) (St pl s0 (off + 8) (upd r n t) sp ps m v) Q)
    (hw1 : W[i]? = some w1 := by rfl) (hw2 : W[i + 1]? = some w2 := by rfl)
    (hrd : w1.extractLsb' 0 5 = n := by decide)
    (hoff : off = F + 4 * i := by omega) :
    Reach cpu (P pl ex) (St pl s0 off r sp ps m v) Q := by
  obtain ⟨r1, e1⟩ := reloc_some h1
  obtain ⟨r2, e2⟩ := reloc_some h2
  obtain ⟨hi1, hv1⟩ := List.getElem?_eq_some_iff.mp hw1
  obtain ⟨hi2, hv2⟩ := List.getElem?_eq_some_iff.mp hw2
  have a1 : bsslAeadText.wordAt off = w1 := by rw [hoff, wordAt_of_slice S i hi1, hv1]
  have a2 : bsslAeadText.wordAt (off + 4) = w2 := by
    rw [show off + 4 = F + 4 * (i + 1) by omega, wordAt_of_slice S (i + 1) hi2, hv2]
  exact adrp_add hP e1 e2 hg a1 a2 hrd hrun hC (h _)

/-- What the relocation at `off` is: its kind, symbol, addend and that it is not retargeted. -/
def relInfo (off : Nat) (k : RelocKind) : Option (Bool × String × Int × Bool) :=
  (bsslAeadText.relocAt? off).map fun r =>
    (decide (r.kind = k), r.sym, r.addend, (bsslAeadText.b2bNext? r).isNone)

theorem relInfo_elim {off : Nat} {k : RelocKind} {sym : String}
    (h : relInfo off k = some (true, sym, 0, true)) :
    ∃ r, bsslAeadText.relocAt? off = some r ∧ r.kind = k ∧ r.sym = sym ∧ r.addend = 0 ∧
      bsslAeadText.b2bNext? r = none := by
  unfold relInfo at h
  cases e : bsslAeadText.relocAt? off with
  | none => rw [e] at h; cases h
  | some r =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq,
      Option.isNone_iff_eq_none] at h
    exact ⟨r, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- `bl` to a function of the block at offset `o`. -/
theorem go_call (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    (i : Nat) (off o : Nat) (sym : String) {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hr : relInfo off .call26 = some (true, sym, 0, true))
    (hnw : bsslAeadText.weakRefs.contains sym = false)
    (hx : lookup sym bsslAeadText.symbols = some o)
    (h : Reach cpu (P pl ex) (mkS s0 (A pl o) (upd r 30#5 (A pl (off + 4))) sp ps m v) Q)
    (hw : W[i]? = some 0x94000000#32 := by rfl)
    (hoff : off = F + 4 * i := by omega) (hi : i < W.length := by decide) :
    Reach cpu (P pl ex) (St pl s0 off r sp ps m v) Q := by
  obtain ⟨re, e, hk, hs, ha, hb⟩ := relInfo_elim hr
  exact go_bl hP hrun hC S i e hk hb (by rw [hs]; exact hnw) (target_symbol hs ha hx) h hw hoff hi

/-- `bl` to an external function. -/
theorem go_hook (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    (i : Nat) (off : Nat) (sym : String) {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hr : relInfo off .call26 = some (true, sym, 0, true))
    (hnw : bsslAeadText.weakRefs.contains sym = false)
    (hx : lookup sym bsslAeadText.symbols = none)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.ρ sym) (upd r 30#5 (A pl (off + 4))) sp ps m v) Q)
    (hw : W[i]? = some 0x94000000#32 := by rfl)
    (hoff : off = F + 4 * i := by omega) (hi : i < W.length := by decide) :
    Reach cpu (P pl ex) (St pl s0 off r sp ps m v) Q := by
  obtain ⟨re, e, hk, hs, ha, hb⟩ := relInfo_elim hr
  exact go_bl hP hrun hC S i e hk hb (by rw [hs]; exact hnw) (target_extern hs ha hx) h hw hoff hi

theorem start {s0 : State} {off : Nat} (h : s0.pc = pl.base + BitVec.ofNat 64 off) :
    s0 = St pl s0 off s0.regs.regs s0.sp s0.pstate s0.mem s0.vregs.regs := by
  unfold St A
  rw [← h]; exact (mkS_self s0).symm

/-! ## Instructions -/
theorem zext32_eq_zero (x : BitVec 32) : BitVec.setWidth 64 x = 0#64 ↔ x = 0#32 := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this ⊢
    have := x.isLt
    omega
  · intro h; rw [h]; rfl

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
theorem ex_sub_sp (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUB .sp .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r (sp - imm.zeroExtend 64) ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub]

theorem ex_add_sp (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD .sp .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r (sp + imm.zeroExtend 64) ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst]

theorem ex_subs_shift0 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUBS (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - r k)) sp (AddWithCarry64 (r n) (~~~(r k)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, awc_sub,
    hd, hn, hk]

theorem ex_cbz32 (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W32 false (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if (r t).truncate 32 = 0#32 then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : (r t).truncate 32 = 0#32 <;>
    simp [execInstWithSvc, State.readReg, State.readReg32, zext32_eq_zero, ht, h]

theorem ex_mov_wzr (d : BitVec 5) (hd : d ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) .xzr .xzr .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d 0#64) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift32, State.readReg32, hd]

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
/-! ## Separation logic -/
theorem sat_left {m : Memory} {P Q : SepProp} (h : m ⊨ P ∗ Q) : m ⊨ P := by
  obtain ⟨hh, hp, hm⟩ := h
  obtain ⟨h1, h2, hd, rfl, a, _⟩ := SepProp.holds_sepConj_iff.mp hp
  exact ⟨h1, a, Heap.Matches.of_union_left hm⟩

theorem sat_right {m : Memory} {P Q : SepProp} (h : m ⊨ P ∗ Q) : m ⊨ Q :=
  sat_left (Satisfies.of_eq h (sepConj_comm _ _))

theorem align_sub (x : BitVec 64) (k : Nat) (hk : 16 ∣ k) (hk2 : k < 2 ^ 64) (h : x &&& 0b1111#64 = 0#64) :
    (x - BitVec.ofNat 64 k) &&& 0b1111#64 = 0#64 := by
  have e : ∀ y : BitVec 64, y &&& 0b1111#64 = 0#64 ↔ y.toNat % 16 = 0 := by
    intro y
    rw [← BitVec.toNat_inj, BitVec.toNat_and]
    have : (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 := by decide
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
    simp
  rw [e] at h ⊢
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk2]
  have := x.isLt
  omega

/-! ## Calls -/
/-- The general call rule through a `codeOk` judgment (bytes below `2^48`) whose contract forbids
panics and exits but may allow ending the process for lack of memory (`hoom`). -/
theorem call_codeOk_gen {α : Type} {entry : Placement → BitVec 64}
    {spec : V2.Cpu → LibEnv → Spec α} (x : α)
    (hI : codeOk entry spec) {env : LibEnv} (hE : EnvOk cpu env ex)
    (hpan : ∀ x s s', (spec cpu env).onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', (spec cpu env).onExit x c s s' = ⌜False⌝)
    {sb : State} {tgt : BitVec 64} (htgt : tgt = entry env.pl)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hCL : (P env.pl ex).CodeLoaded m)
    (hpre : m ⊨ UserSpace.within ((spec cpu env).pre x (mkS sb tgt r sp ps m v) ∗ Lent env.pl) ∗ F)
    (hcont : ∀ sf : State, Ret (P env.pl ex) r sp v sf →
      (sf.mem ⊨ (spec cpu env).post x (mkS sb tgt r sp ps m v) sf ∗
        Lent env.pl ∗ F) → Reach cpu (P env.pl ex) sf Q)
    (hoom : ∀ sf : State, sf.status = .OutOfMemory →
      (sf.mem ⊨ (spec cpu env).onOom x (mkS sb tgt r sp ps m v) sf ∗ F) → Q sf) :
    Reach cpu (P env.pl ex) (mkS sb tgt r sp ps m v) Q := by
  have hOk := hI cpu env ex hE
  rw [← htgt] at hOk
  refine call_entry_gen (UserSpace.Spec.within (withData env.pl (spec cpu env))) x hOk F
    hrun hal hCL (fun sf h => ChachaPolyPubfam.steps_cl h hCL)
    (by simpa only [UserSpace.Spec.within, withData, Lent] using hpre)
    (fun sf h1 h2 => hcont sf h1 (Satisfies.of_eq h2 (by
      simp only [UserSpace.Spec.within, withData, Lent, sepConj_assoc]))) ?_
  intro sf hout hst
  rcases hout with ⟨⟨_, _, hr⟩, _⟩ | ⟨hs, ho⟩ | ⟨c, hs, ho⟩ | ⟨hs, ho⟩
  · exact absurd hr hst
  · have : sf.mem ⊨ ⌜False⌝ ∗ F := by
      have := ho; simp only [UserSpace.Spec.within, withData] at this; rwa [hpan] at this
    exact (sat_false this).elim
  · have : sf.mem ⊨ ⌜False⌝ ∗ F := by
      have := ho; simp only [UserSpace.Spec.within, withData] at this; rwa [hexit] at this
    exact (sat_false this).elim
  · exact hoom sf hs (by simpa only [UserSpace.Spec.within, withData] using ho)

/-- A call of `ERR_put_error` (at `0x14bc`) with `w0 = 30`: the error `30:code` is pushed, or, on a
thread without an error state, the process may end for lack of memory. -/
theorem call_put {env : LibEnv} (hE : EnvOk cpu env ex) (q : ErrQ) (e : BitVec 32)
    {sb : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hC : (P env.pl ex).CodeLoaded m)
    (h0 : (r 0#5).truncate 32 = 30#32)
    (he : (((r 0#5).truncate 32 <<< 24) ||| ((r 2#5).truncate 32 &&& 0xfff#32)) = e)
    (hm : m ⊨ libState repC env q ∗ memRegion (sp - 4256#64) 4256 ∗ Lent env.pl ∗ F)
    (hcont : ∀ sf : State, Ret (P env.pl ex) r sp v sf →
      (sf.mem ⊨ libPushed repC env q e ∗ memRegion (sp - 4256#64) 4256 ∗ Lent env.pl ∗ F) →
      Reach cpu (P env.pl ex) sf Q)
    (hoom : q = none → ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ F) → Q sf) :
    Reach cpu (P env.pl ex) (mkS sb (A env.pl 0x14bc) r sp ps m v) Q := by
  have hok := ChachaPolyBoringssl.internalOkAll_ERR_put_error_v2.2 cpu env ex hE
  have hfn : lib.fnAddr env.pl "ERR_put_error" = A env.pl 0x14bc := by
    exact fnAddr_of (by unfold bsslAeadText; decide +kernel)
  replace hok : V2.subroutine_ok V2.isa cpu (P env.pl ex) (A env.pl 0x14bc)
      (withData env.pl (putErrorSpec (fr "ERR_put_error") repC cpu env)) := by
    rw [← hfn]; exact hok
  have hr0 : (mkS sb (A env.pl 0x14bc) r sp ps m v).readReg32 .x0 = 30#32 := h0
  have hr2 : (mkS sb (A env.pl 0x14bc) r sp ps m v).readReg32 .x2 = (r 2#5).truncate 32 := rfl
  have hfr : fr "ERR_put_error" = 4256 := rfl
  refine call_entry_gen (withData env.pl (putErrorSpec (fr "ERR_put_error") repC cpu env)) q hok
    (SepProp.emp ∗ F) hrun hal hC
    (fun sf h => ChachaPolyPubfam.steps_cl h hC) ?_ ?_ ?_
  · refine Satisfies.of_eq (P := ⌜(mkS sb (A env.pl 0x14bc) r sp ps m v).readReg32 .x0 ≠ 2#32 ∨
        (mkS sb (A env.pl 0x14bc) r sp ps m v).readReg32 .x2 ≠ 0#32⌝ ∗
        (libState repC env q ∗ memRegion (sp - 4256#64) 4256 ∗ Lent env.pl ∗ F)) ?_ ?_
    · rw [sat_pure_sep]
      exact ⟨Or.inl (by rw [hr0]; decide), hm⟩
    · simp only [withData, putErrorSpec, Spec.allowOomWhen, hfr, frame, stackFrame, mkS_sp, Lent,
        sepConj_assoc, emp_sepConj]
  · intro sf hret hpost
    refine hcont sf hret (Satisfies.of_eq hpost ?_)
    have hp : packOf (mkS sb (A env.pl 0x14bc) r sp ps m v) = e := by
      unfold packOf; rw [hr0, hr2, ← he, h0]
    simp only [withData, putErrorSpec, Spec.allowOomWhen, hfr, hp, frame, stackFrame, mkS_sp, Lent,
      sepConj_assoc, emp_sepConj]
  · intro sf hout hst
    rcases hout with ⟨⟨_, _, hr⟩, _⟩ | ⟨hs, _⟩ | ⟨c, hs, _⟩ | ⟨hs, ho⟩
    · exact absurd hr hst
    · rename_i h
      exact (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ (SepProp.emp ∗ F) from h)).1.elim
    · rename_i h
      exact (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ (SepProp.emp ∗ F) from h)).1.elim
    · have ho' : sf.mem ⊨ ⌜q = none⌝ ∗ (SepProp.emp ∗ F) := ho
      rw [sat_pure_sep, emp_sepConj] at ho'
      exact hoom ho'.1 sf hs ho'.2

/-- A call of the `memset` hook zeroing `n` bytes at `p`. -/
theorem call_memset {env : LibEnv} (hE : EnvOk cpu env ex)
    {sb : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (p : BitVec 64) (n : Nat) (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hC : (P env.pl ex).CodeLoaded m)
    (h0 : r 0#5 = p) (h1 : r 1#5 = 0#64) (h2 : (r 2#5).toNat = n)
    (hm : m ⊨ memRegion p n ∗ memRegion (sp - 4096#64) 4096 ∗ F)
    (hcont : ∀ sf : State, Ret (P env.pl ex) r sp v sf →
      (sf.mem ⊨ (p ↦ₛ zeros n) ∗ memRegion (sp - 4096#64) 4096 ∗ F) →
      Reach cpu (P env.pl ex) sf Q) :
    Reach cpu (P env.pl ex) (mkS sb (env.pl.ρ "memset") r sp ps m v) Q := by
  refine hook_entry (linkOk hE) extern_memset cryptoMemsetSpec (p, 0#8, n) (memset_hook (hooksOk hE))
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl F hrun hal hC ?_ ?_
  · simp only [cryptoMemsetSpec, cExtern, ProofLib.stackAt]
    rw [sepConj_assoc, sat_pure_sep]
    refine ⟨⟨by simp [h0], by simp [State.readReg32, h1], by simp [h2]⟩, ?_⟩
    refine Satisfies.of_eq hm ?_
    rw [sepConj_assoc]; rfl
  · intro sf hret hpost
    simp only [cryptoMemsetSpec, cExtern, ProofLib.stackAt] at hpost
    rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at hpost
    exact hcont sf hret (by simpa [zeros] using hpost.2)

/-- The spatial part of `IoBuf.pre`. -/
def ioSp (b : IoBuf) : SepProp :=
  match b.mode with
  | .inPlace => b.out ↦ₛ b.o
  | .separate ro => bytesIn ro b.inp b.x ∗ (b.out ↦ₛ b.o)
  | .overlap => b.base ↦ₛ b.buf

theorem ioPre_eq (b : IoBuf) : b.pre = ⌜b.Ok⌝ ∗ ioSp b := by
  unfold IoBuf.pre ioSp; rfl

theorem bv_add_ofNat_toNat_sub (a b : BitVec 64) : b + BitVec.ofNat 64 (a - b).toNat = a := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega

/-- The first `M` bytes of the output region, and the rest of the buffers. -/
theorem io_split (b : IoBuf) (M : Nat) (hok : b.Ok) (hM : M ≤ b.o.length) :
    ∃ Rest : SepProp, (ioSp b ⊢ (b.out ↦ₛ b.o.take M) ∗ Rest) ∧
      ∀ y : List (BitVec 8), y.length = M → ((b.out ↦ₛ y) ∗ Rest ⊢ b.post (y ++ b.o.drop M)) := by
  unfold IoBuf.Ok at hok
  rcases hmode : b.mode with _ | ro | _
  · refine ⟨(b.out + BitVec.ofNat 64 M) ↦ₛ b.o.drop M, ?_, fun y hy => ?_⟩
    · simp only [ioSp, hmode]
      rw [pointsToBytes_split b.out b.o M hM]; exact Entails.refl _
    · simp only [IoBuf.post, hmode]
      rw [pointsToBytes_append, hy]; exact Entails.refl _
  · refine ⟨bytesIn ro b.inp b.x ∗ ((b.out + BitVec.ofNat 64 M) ↦ₛ b.o.drop M), ?_, fun y hy => ?_⟩
    · simp only [ioSp, hmode]
      rw [pointsToBytes_split b.out b.o M hM]; exact Entails.of_eq (by ac_rfl)
    · simp only [IoBuf.post, hmode]
      rw [pointsToBytes_append, hy]; exact Entails.of_eq (by ac_rfl)
  · rw [hmode] at hok
    obtain ⟨-, hb1, hb2, -, hb4, -, ho, -⟩ := hok
    set j := (b.out - b.base).toNat with hj
    have hj' : j = b.out.toNat - b.base.toNat := by
      rw [hj, BitVec.toNat_sub]; have := b.base.isLt; have := b.out.isLt; omega
    have hjl : j + b.o.length ≤ b.buf.length := by omega
    have hbo : b.base + BitVec.ofNat 64 j = b.out := bv_add_ofNat_toNat_sub _ _
    have hoM : b.o.take M = (b.buf.drop j).take M := by
      rw [ho, List.take_take, Nat.min_eq_left hM]
    have hdrop : b.buf.drop (j + M) = b.o.drop M ++ b.buf.drop (j + b.o.length) := by
      have e1 : b.buf.drop j = b.o ++ b.buf.drop (j + b.o.length) := by
        conv => lhs; rw [← List.take_append_drop b.o.length (b.buf.drop j)]
        rw [← ho, List.drop_drop]
      rw [← List.drop_drop, e1, List.drop_append_of_le_length hM]
    refine ⟨(b.base ↦ₛ b.buf.take j) ∗ ((b.out + BitVec.ofNat 64 M) ↦ₛ b.buf.drop (j + M)), ?_,
      fun y hy => ?_⟩
    · simp only [ioSp, hmode]
      rw [pointsToBytes_split b.base b.buf j (by omega), hbo,
        pointsToBytes_split b.out (b.buf.drop j) M (by simp; omega), List.drop_drop, ← hoM]
      exact Entails.of_eq (by ac_rfl)
    · simp only [IoBuf.post, hmode]
      have hl : (y ++ b.o.drop M).length = b.o.length := by simp [hy]; omega
      rw [hl, ← hj, List.append_assoc, List.append_assoc, pointsToBytes_append,
        List.length_take_of_le (by omega), hbo, pointsToBytes_append, hy]
      rw [← hdrop]
      exact Entails.of_eq (by ac_rfl)

/-- A read argument before the call gives its after-state. -/
theorem argPre_post (at_ : ArgAt) (s0 : State) (rs : List (BitVec 64 × Nat)) (a : BitVec 64)
    (bs : List (BitVec 8)) : argPre at_ s0 rs a bs ⊢ argPost at_ a bs := by
  cases at_ with
  | own ro => exact Entails.refl _
  | inside => intro h hh; exact hh.1

/-- `ioSp` is the after-state with the output region unchanged. -/
theorem ioSp_eq_post (b : IoBuf) (hok : b.Ok) : ioSp b = b.post b.o := by
  unfold IoBuf.Ok at hok
  rcases hmode : b.mode with _ | ro | _
  · simp only [ioSp, IoBuf.post, hmode]
  · simp only [ioSp, IoBuf.post, hmode]
  · rw [hmode] at hok
    obtain ⟨-, -, hb2, -, hb4, -, ho, -⟩ := hok
    simp only [ioSp, IoBuf.post, hmode]
    have hj' : (b.out - b.base).toNat = b.out.toNat - b.base.toNat := by
      rw [BitVec.toNat_sub]; have := b.base.isLt; have := b.out.isLt; omega
    congr 1
    conv => lhs; rw [← List.take_append_drop (b.out - b.base).toNat b.buf]
    rw [List.append_assoc]
    congr 1
    conv => lhs; rw [← List.take_append_drop b.o.length (b.buf.drop (b.out - b.base).toNat)]
    rw [← ho, List.drop_drop]

/-- The first `M` bytes of an after-state's output region, and the rest. -/
theorem post_split (b : IoBuf) (hok : b.Ok) (y : List (BitVec 8)) (hy : y.length = b.o.length)
    (M : Nat) (hM : M ≤ y.length) :
    ∃ Rest : SepProp, (b.post y ⊢ (b.out ↦ₛ y.take M) ∗ Rest) ∧
      ∀ z : List (BitVec 8), z.length = M → ((b.out ↦ₛ z) ∗ Rest ⊢ b.post (z ++ y.drop M)) := by
  unfold IoBuf.Ok at hok
  rcases hmode : b.mode with _ | ro | _
  · refine ⟨(b.out + BitVec.ofNat 64 M) ↦ₛ y.drop M, ?_, fun z hz => ?_⟩
    · simp only [IoBuf.post, hmode]
      rw [pointsToBytes_split b.out y M hM]; exact Entails.refl _
    · simp only [IoBuf.post, hmode]
      rw [pointsToBytes_append, hz]; exact Entails.refl _
  · refine ⟨bytesIn ro b.inp b.x ∗ ((b.out + BitVec.ofNat 64 M) ↦ₛ y.drop M), ?_, fun z hz => ?_⟩
    · simp only [IoBuf.post, hmode]
      rw [pointsToBytes_split b.out y M hM]; exact Entails.of_eq (by ac_rfl)
    · simp only [IoBuf.post, hmode]
      rw [pointsToBytes_append, hz]; exact Entails.of_eq (by ac_rfl)
  · rw [hmode] at hok
    obtain ⟨-, -, hb2, -, hb4, -, -, -⟩ := hok
    set j := (b.out - b.base).toNat with hj
    have hj' : j = b.out.toNat - b.base.toNat := by
      rw [hj, BitVec.toNat_sub]; have := b.base.isLt; have := b.out.isLt; omega
    have hjl : j ≤ b.buf.length := by omega
    have hbo : b.base + BitVec.ofNat 64 j = b.out := bv_add_ofNat_toNat_sub _ _
    refine ⟨(b.base ↦ₛ b.buf.take j) ∗ ((b.out + BitVec.ofNat 64 M) ↦ₛ y.drop M) ∗
      ((b.out + BitVec.ofNat 64 y.length) ↦ₛ b.buf.drop (j + y.length)), ?_, fun z hz => ?_⟩
    · simp only [IoBuf.post, hmode]
      rw [← hj, List.append_assoc, pointsToBytes_append b.base, List.length_take_of_le hjl, hbo,
        pointsToBytes_append b.out y, pointsToBytes_split b.out y M hM]
      exact Entails.of_eq (by ac_rfl)
    · simp only [IoBuf.post, hmode]
      have hl : (z ++ y.drop M).length = y.length := by simp [hz]; omega
      rw [hl, ← hj, List.append_assoc, pointsToBytes_append b.base, List.length_take_of_le hjl, hbo,
        pointsToBytes_append b.out (z ++ y.drop M), hl, pointsToBytes_append b.out z, hz]
      exact Entails.of_eq (by ac_rfl)

/-- Bytes read inside an owned block are the same in two memories that both hold it. -/
theorem readBytes_transfer {m m' : Memory} {out : BitVec 64} {o : List (BitVec 8)} {F F' : SepProp}
    (h : m ⊨ (out ↦ₛ o) ∗ F) (h' : m' ⊨ (out ↦ₛ o) ∗ F') :
    ∀ (n : Nat) (a : BitVec 64), (∀ i, i < n → InRegion out o.length (a + BitVec.ofNat 64 i)) →
      m.readBytes a n = m'.readBytes a n
  | 0, _, _ => rfl
  | n + 1, a, hin => by
    simp only [Memory.readBytes]
    have h0 := hin 0 (by omega)
    simp only [InRegion, BitVec.add_zero] at h0
    have ha : out + BitVec.ofNat 64 (a - out).toNat = a := bv_add_ofNat_toNat_sub _ _
    have e1 := (sat_bytes_read h _ h0).1
    have e2 := (sat_bytes_read h' _ h0).1
    rw [ha] at e1 e2
    rw [e1, e2, readBytes_transfer h h' n (a + 1#64) fun i hi => ?_]
    have := hin (i + 1) (by omega)
    rwa [show a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega]

/-- A read argument inside a region shorter than `2^64` is shorter than `2^64`. -/
theorem readInside_lt {s : State} {a out : BitVec 64} {bs : List (BitVec 8)} {L : Nat}
    (hr : ReadInside s a bs [(out, L)]) (hL : L < 2 ^ 64) : bs.length < 2 ^ 64 := by
  by_contra hc
  have hi : (out + BitVec.ofNat 64 L - a).toNat < bs.length := by
    have := (out + BitVec.ofNat 64 L - a).isLt; omega
  obtain ⟨r, hr', hx⟩ := hr.2 _ hi
  simp only [List.mem_singleton] at hr'
  subst hr'
  unfold InRegion at hx
  have e : a + BitVec.ofNat 64 (out + BitVec.ofNat 64 L - a).toNat - out = BitVec.ofNat 64 L := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
  dsimp only at hx
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL] at hx
  omega

/-! ## ChaCha20 lengths (as in `Solutions/ChachaPolyKseal/SealMath.lean`) -/
theorem qround_length (st : List (BitVec 32)) (x y z w : Nat) :
    (qround st x y z w).length = st.length := by
  simp [qround]

theorem innerBlock_length (st : List (BitVec 32)) : (innerBlock st).length = st.length := by
  simp [innerBlock, qround_length]

theorem foldl_innerBlock_length (l : List Nat) (st : List (BitVec 32)) :
    (l.foldl (fun st _ => innerBlock st) st).length = st.length := by
  induction l generalizing st with
  | nil => rfl
  | cons _ l ih => simp [List.foldl_cons, ih, innerBlock_length]

theorem leWords_length (bs : List (BitVec 8)) (n : Nat) : (leWords bs n).length = n := by
  simp [leWords]

theorem initState_length (key : List (BitVec 8)) (c : BitVec 32) (nonce : List (BitVec 8)) :
    (initState key c nonce).length = 16 := by
  simp [initState, leWords_length, constants]

theorem serialize_length (st : List (BitVec 32)) : (serialize st).length = 4 * st.length := by
  induction st with
  | nil => rfl
  | cons w st ih =>
    simp only [serialize, List.flatMap_cons, List.length_append, List.length_map,
      List.length_range] at *
    rw [ih]; simp only [List.length_cons]; omega

theorem chacha20Block_length (key : List (BitVec 8)) (c : BitVec 32) (nonce : List (BitVec 8)) :
    (chacha20Block key c nonce).length = 64 := by
  simp [chacha20Block, serialize_length, foldl_innerBlock_length, initState_length]

theorem xorBytes_length (xs ks : List (BitVec 8)) :
    (xorBytes xs ks).length = min xs.length ks.length := by
  simp [xorBytes]

theorem chacha20Encrypt_nil (key : List (BitVec 8)) (c : BitVec 32) (nonce : List (BitVec 8)) :
    chacha20Encrypt key c nonce [] = [] := by
  simp [chacha20Encrypt]

theorem chacha20Encrypt_cons_block (key : List (BitVec 8)) (c : BitVec 32)
    (nonce x : List (BitVec 8)) (hx : x ≠ []) :
    chacha20Encrypt key c nonce x =
      xorBytes (x.take 64) (chacha20Block key c nonce) ++
        chacha20Encrypt key (c + 1#32) nonce (x.drop 64) := by
  have hl : 0 < x.length := List.length_pos_iff.mpr hx
  unfold chacha20Encrypt
  have : (x.length + 63) / 64 = ((x.drop 64).length + 63) / 64 + 1 := by
    simp only [List.length_drop]; omega
  rw [this, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  simp only [Nat.mul_zero, List.drop_zero, BitVec.add_zero]
  congr 1
  refine congrArg (fun f => List.flatMap f _) (funext fun j => ?_)
  have h1 : 64 * Nat.succ j = 64 + 64 * j := by omega
  have h2 : c + BitVec.ofNat 32 (Nat.succ j) = c + 1#32 + BitVec.ofNat 32 j := by bv_omega
  rw [h1, h2, List.drop_drop]

theorem chacha20Encrypt_length (key : List (BitVec 8)) (c : BitVec 32) (nonce x : List (BitVec 8)) :
    (chacha20Encrypt key c nonce x).length = x.length := by
  suffices h : ∀ k (x : List (BitVec 8)) c, x.length ≤ 64 * k →
      (chacha20Encrypt key c nonce x).length = x.length from h x.length x c (by omega)
  intro k
  induction k with
  | zero =>
    intro x c h
    have : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [chacha20Encrypt_nil]
  | succ k ih =>
    intro x c h
    by_cases hx : x = []
    · subst hx; simp [chacha20Encrypt_nil]
    · rw [chacha20Encrypt_cons_block key c nonce x hx, List.length_append, xorBytes_length,
        chacha20Block_length, ih _ _ (by simp only [List.length_drop]; omega)]
      simp only [List.length_take, List.length_drop]; omega

/-! ## Little-endian words -/
theorem leN_length (n v : Nat) : (leN n v).length = n := by simp [leN]

theorem leN8_byte (v : BitVec 64) (j : Nat) (hj : j < 8) :
    (leN 8 v.toNat)[j]'(by rw [leN_length]; exact hj) = v.extractLsb' (8 * j) 8 := by
  simp only [leN, List.getElem_map, List.getElem_range]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, pow_mul]
  norm_num

theorem unpack64_leN (v : BitVec 64) : unpack64 v = leN 8 v.toNat := by
  apply List.ext_getElem
  · rw [unpack64_length, leN_length]
  · intro i h1 h2
    have hi : i < 8 := by simpa using h1
    rw [unpack64_getElem v i hi, leN8_byte v i hi]

theorem leN8_mod (v : Nat) : leN 8 (v % 2 ^ 64) = leN 8 v := by
  simp only [leN, List.range_succ, List.range_zero, List.nil_append,
    List.map_cons, List.map_nil, List.cons_append]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.toNat_ofNat] <;> omega

theorem leN8_ofNat (v : Nat) : leN 8 (BitVec.ofNat 64 v).toNat = leN 8 v := by
  rw [BitVec.toNat_ofNat, leN8_mod]

theorem cell_bytes (a v : BitVec 64) : (a ↦₆₄ v) = (a ↦ₛ leN 8 v.toNat) := by
  rw [pointsTo64_eq_bytes, unpack64_leN]

/-- Two words on the stack as two cells. -/
theorem wordsAt2 (a v w : BitVec 64) :
    wordsAt a [v, w] = (a ↦₆₄ v) ∗ ((a + 8#64) ↦₆₄ w) := by
  unfold wordsAt
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [pointsToBytes_append, leN_length, cell_bytes, cell_bytes]

/-! ## Flags -/
theorem subs_carry (x y : BitVec 64) :
    (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  have hx := x.isLt; have hy := y.isLt
  have hn : (~~~y).toNat = 2 ^ 64 - 1 - y.toNat := by
    rw [BitVec.toNat_not]
  simp only [AddWithCarry64, if_true, BitVec.msb_eq_decide,
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  congr 1
  apply propext
  simp only [hn]
  omega

theorem stream_length (k : Kind) (key nonce x : List (BitVec 8)) :
    (k.stream key nonce x).length = x.length := by
  cases k <;> simp [Kind.stream, chacha20Encrypt_length]

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
theorem ex_cbnz32 (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W32 true (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if (r t).truncate 32 = 0#32 then pc + 4#64 else pc + off) r sp ps m v := by
  by_cases h : (r t).truncate 32 = 0#32
  · simp [execInstWithSvc, State.readReg, State.readReg32, ht, h]
  · simp [execInstWithSvc, State.readReg, State.readReg32, ht, h]
    intro e; exfalso; apply h
    have := congrArg (BitVec.setWidth 32) e
    simpa using this

theorem ex_ldrb_off (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 1 = true) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read8 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_mov32 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) .xzr (.gpr n) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift32, State.readReg32, hd, hn]

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
/-! # Part F: more tools — stores into cells, the 96-byte frame as twelve cells, frames of
read arguments -/
theorem sat_rot {m : Memory} {A F : SepProp} (h : m ⊨ A ∗ F) : m ⊨ F ∗ A :=
  Satisfies.of_eq h (sepConj_comm _ _)

theorem sat_swap {m : Memory} {A B F : SepProp} (h : m ⊨ A ∗ B ∗ F) : m ⊨ B ∗ A ∗ F :=
  Satisfies.of_eq h (by ac_rfl)

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
/-! ## Instruction shapes with the addresses given -/
theorem ex_stp_at (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) {a1 a2 x y : BitVec 64} (e1 : sp + off = a1)
    (e2 : sp + off + 8#64 = a2) (hx : r a = x) (hy : r b = y)
    (hw1 : m.canWrite a1 8 = true) (hw2 : m.canWrite a2 8 = true) :
    execInstWithSvc svc (.stp .W64 (.gpr a) (.gpr b) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps ((m.write64 a1 x).write64 a2 y) v := by
  subst e1 e2 hx hy; exact ex_stp64_sp a b ha hb off hal hw1 hw2

theorem ex_str_at (a : BitVec 5) (ha : a ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) {a1 x : BitVec 64} (e1 : sp + off = a1) (hx : r a = x)
    (hw : m.canWrite a1 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr a) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 a1 x) v := by
  subst e1 hx; exact ex_str64_sp a ha off hal hw

theorem ex_ldp_at (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5)
    (off : BitVec 64) {a1 a2 x y : BitVec 64} (e1 : r n + off = a1) (e2 : r n + off + 8#64 = a2)
    (hr1 : m.canRead a1 8 = true) (hr2 : m.canRead a2 8 = true)
    (hx : m.read64 a1 = x) (hy : m.read64 a2 = y) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.Offset (.gpr n) off))
        (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) (upd (upd r a x) b y) sp ps m v := by
  subst e1 e2 hx hy; exact ex_ldp64_gpr a b n ha hb hn off hr1 hr2

theorem ex_ldpsp_at (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) {a1 a2 x y : BitVec 64} (e1 : sp + off = a1)
    (e2 : sp + off + 8#64 = a2) (hr1 : m.canRead a1 8 = true) (hr2 : m.canRead a2 8 = true)
    (hx : m.read64 a1 = x) (hy : m.read64 a2 = y) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a x) b y) sp ps m v := by
  subst e1 e2 hx hy; exact ex_ldp64_sp a b ha hb off hal hr1 hr2

theorem ex_ldrsp_at (a : BitVec 5) (ha : a ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) {a1 x : BitVec 64} (e1 : sp + off = a1)
    (hr : m.canRead a1 8 = true) (hx : m.read64 a1 = x) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr a) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r a x) sp ps m v := by
  subst e1 hx; exact ex_ldr64_sp a ha off hal hr

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
/-! ## Stores into cells -/
/-- A store of one word into the cell at the head, which moves to the back. -/
theorem goSt1 (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {F0 : Nat} {W : List (BitVec 32)} (S : Slice F0 W)
    (i : Nat) {off : Nat} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (ins : Instr)
    (hd : W[i]?.bind decode = some ins) {a u val : BitVec 64} {F : SepProp}
    (hm : m ⊨ (a ↦₆₄ u) ∗ F)
    (he : m.canWrite a 8 = true →
      execInstWithSvc (evalSvc (P pl ex).svc) ins (St pl s0 off r sp ps m v) =
        mkS s0 (A pl off + 4#64) r sp ps (m.write64 a val) v)
    (h : ∀ M : Memory, (P pl ex).CodeLoaded M → (M ⊨ F ∗ (a ↦₆₄ val)) →
      Reach cpu (P pl ex) (St pl s0 (off + 4) r sp ps M v) Q)
    (hoff : off = F0 + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 28888 := by omega)
    (hr : bsslAeadText.relocAt? off = none := by decide +kernel)
    (hg : Gate cpu ins := by
      first
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (St pl s0 off r sp ps m v) Q := by
  obtain ⟨-, -, hw⟩ := sat64_read hm
  refine goC hP hrun hC S i ins hd (he hw) (fun hC' => ?_) hoff hr hg
  rw [A4]
  exact h _ hC' (sat_rot (sat64_write hm val))

/-- A store of two words into the two cells at the head, which move to the back. -/
theorem goSt2 (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {F0 : Nat} {W : List (BitVec 32)} (S : Slice F0 W)
    (i : Nat) {off : Nat} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (ins : Instr)
    (hd : W[i]?.bind decode = some ins) {a a2 u u2 val val2 : BitVec 64} {F : SepProp}
    (hm : m ⊨ (a ↦₆₄ u) ∗ (a2 ↦₆₄ u2) ∗ F)
    (he : m.canWrite a 8 = true → m.canWrite a2 8 = true →
      execInstWithSvc (evalSvc (P pl ex).svc) ins (St pl s0 off r sp ps m v) =
        mkS s0 (A pl off + 4#64) r sp ps ((m.write64 a val).write64 a2 val2) v)
    (h : ∀ M : Memory, (P pl ex).CodeLoaded M → (M ⊨ F ∗ (a ↦₆₄ val) ∗ (a2 ↦₆₄ val2)) →
      Reach cpu (P pl ex) (St pl s0 (off + 4) r sp ps M v) Q)
    (hoff : off = F0 + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 28888 := by omega)
    (hr : bsslAeadText.relocAt? off = none := by decide +kernel)
    (hg : Gate cpu ins := by
      first
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (St pl s0 off r sp ps m v) Q := by
  obtain ⟨-, -, hw⟩ := sat64_read hm
  obtain ⟨-, -, hw2⟩ := sat64_read (sat_swap hm)
  refine goC hP hrun hC S i ins hd (he hw hw2) (fun hC' => ?_) hoff hr hg
  rw [A4]
  have h1 := sat64_write (sat_swap (sat64_write hm val)) val2
  exact h _ hC' (Satisfies.of_eq h1 (by ac_rfl))

/-! ## The 96-byte frame as twelve cells -/
theorem cells_step {m : Memory} {a : BitVec 64} {k : Nat} {F : SepProp} (hk : 16 + k < 2 ^ 64)
    (h : m ⊨ memRegion a (16 + k) ∗ F) :
    ∃ v0 v1 : BitVec 64, m ⊨ memRegion (a + 16#64) k ∗ (a ↦₆₄ v0) ∗ ((a + 8#64) ↦₆₄ v1) ∗ F := by
  have h1 := ChachaPolyPubfam.sat_split 16 k hk h
  obtain ⟨v0, v1, h2⟩ := ChachaPolyPubfam.sat_cells2 h1
  exact ⟨v0, v1, Satisfies.of_eq h2 (by ac_rfl)⟩

theorem cells12 {m : Memory} {b : BitVec 64} {F : SepProp} (h : m ⊨ memRegion b 96 ∗ F) :
    ∃ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : BitVec 64,
      m ⊨ (b ↦₆₄ c0) ∗ ((b + 0x08#64) ↦₆₄ c1) ∗ ((b + 0x10#64) ↦₆₄ c2) ∗ ((b + 0x18#64) ↦₆₄ c3) ∗
        ((b + 0x20#64) ↦₆₄ c4) ∗ ((b + 0x28#64) ↦₆₄ c5) ∗ ((b + 0x30#64) ↦₆₄ c6) ∗
        ((b + 0x38#64) ↦₆₄ c7) ∗ ((b + 0x40#64) ↦₆₄ c8) ∗ ((b + 0x48#64) ↦₆₄ c9) ∗
        ((b + 0x50#64) ↦₆₄ c10) ∗ ((b + 0x58#64) ↦₆₄ c11) ∗ F := by
  obtain ⟨c0, c1, h1⟩ := cells_step (k := 80) (by omega) h
  obtain ⟨c2, c3, h2⟩ := cells_step (k := 64) (by omega) h1
  obtain ⟨c4, c5, h3⟩ := cells_step (k := 48) (by omega) h2
  obtain ⟨c6, c7, h4⟩ := cells_step (k := 32) (by omega) h3
  obtain ⟨c8, c9, h5⟩ := cells_step (k := 16) (by omega) h4
  obtain ⟨c10, c11, h6⟩ := ChachaPolyPubfam.sat_cells2 h5
  refine ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, ?_⟩
  rw [show b + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 8#64 = b + 0x58#64 by bv_omega,
    show b + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 = b + 0x50#64 by bv_omega,
    show b + 16#64 + 16#64 + 16#64 + 16#64 + 8#64 = b + 0x48#64 by bv_omega,
    show b + 16#64 + 16#64 + 16#64 + 16#64 = b + 0x40#64 by bv_omega,
    show b + 16#64 + 16#64 + 16#64 + 8#64 = b + 0x38#64 by bv_omega,
    show b + 16#64 + 16#64 + 16#64 = b + 0x30#64 by bv_omega,
    show b + 16#64 + 16#64 + 8#64 = b + 0x28#64 by bv_omega,
    show b + 16#64 + 16#64 = b + 0x20#64 by bv_omega,
    show b + 16#64 + 8#64 = b + 0x18#64 by bv_omega,
    show b + 16#64 = b + 0x10#64 by bv_omega] at h6
  exact Satisfies.of_eq h6 (by ac_rfl)

/-- Six cells back to a region of 48 bytes. -/
theorem region48 {m : Memory} {b : BitVec 64} {c0 c1 c2 c3 c4 c5 : BitVec 64} {F : SepProp}
    (h : m ⊨ (b ↦₆₄ c0) ∗ ((b + 0x08#64) ↦₆₄ c1) ∗ ((b + 0x10#64) ↦₆₄ c2) ∗ ((b + 0x18#64) ↦₆₄ c3) ∗
        ((b + 0x20#64) ↦₆₄ c4) ∗ ((b + 0x28#64) ↦₆₄ c5) ∗ F) : m ⊨ memRegion b 48 ∗ F := by
  have h1 := ChachaPolyPubfam.sat_cells2_region h
  have h2 : m ⊨ ((b + 0x10#64) ↦₆₄ c2) ∗ (((b + 0x10#64) + 8#64) ↦₆₄ c3) ∗ ((b + 0x20#64) ↦₆₄ c4) ∗
      ((b + 0x28#64) ↦₆₄ c5) ∗ memRegion b 16 ∗ F := by
    rw [show (b + 0x10#64) + 8#64 = b + 0x18#64 by bv_omega]; exact Satisfies.of_eq h1 (by ac_rfl)
  have h3 := ChachaPolyPubfam.sat_cells2_region h2
  have h4 : m ⊨ ((b + 0x20#64) ↦₆₄ c4) ∗ (((b + 0x20#64) + 8#64) ↦₆₄ c5) ∗ memRegion b 16 ∗
      memRegion (b + 0x10#64) 16 ∗ F := by
    rw [show (b + 0x20#64) + 8#64 = b + 0x28#64 by bv_omega]; exact Satisfies.of_eq h3 (by ac_rfl)
  have h5 := ChachaPolyPubfam.sat_cells2_region h4
  have h6 : m ⊨ memRegion b 16 ∗ memRegion (b + 0x10#64) 16 ∗ memRegion (b + 0x20#64) 16 ∗ F :=
    Satisfies.of_eq h5 (by ac_rfl)
  have h7 := ChachaPolyPubfam.sat_merge (by bv_omega) (by omega) (by omega) h6
  exact ChachaPolyPubfam.sat_merge (n := 16 + 16) (k := 16) (by bv_omega) (by omega) (by omega) h7

/-! ## Read arguments and frames -/
theorem within_merge' {m : Memory} {P Q R : SepProp}
    (h : m ⊨ UserSpace.within P ∗ UserSpace.within Q ∗ R) : m ⊨ UserSpace.within (P ∗ Q) ∗ R := by
  rw [← sepConj_assoc] at h
  exact sat_sep_mono h (ChachaPolyPubfam.Arm.within_merge P Q)

theorem within_mono' {m : Memory} {P Q R : SepProp} (h : m ⊨ UserSpace.within P ∗ R) (e : P ⊢ Q) :
    m ⊨ UserSpace.within Q ∗ R := sat_sep_mono h (ChachaPolyPubfam.Arm.within_mono e)

theorem argPre_tr (at_ : ArgAt) (s s' : State) (rs rs' : List (BitVec 64 × Nat)) (a : BitVec 64)
    (bs : List (BitVec 8)) (h : at_ = .inside → ReadInside s a bs rs → ReadInside s' a bs rs') :
    argPre at_ s rs a bs ⊢ argPre at_ s' rs' a bs := by
  cases at_ with
  | own ro => exact Entails.refl _
  | inside => intro hh ⟨e, hr⟩; exact ⟨e, h rfl hr⟩

theorem ent_pure_r {φ : Prop} {P Q R : SepProp} (hφ : φ) (h : P ⊢ Q ∗ R) : P ⊢ (⌜φ⌝ ∗ Q) ∗ R := by
  rw [pure_sepConj_eq _ hφ]; exact h

theorem sep_pure_comm (P Q : SepProp) (φ : Prop) : (P ∗ (⌜φ⌝ ∗ Q)) = (⌜φ⌝ ∗ (P ∗ Q)) := by
  ac_rfl

theorem cell_bytes_ofNat (a : BitVec 64) (v : Nat) : (a ↦ₛ leN 8 v) = (a ↦₆₄ BitVec.ofNat 64 v) := by
  rw [cell_bytes, leN8_ofNat]

theorem rr (s : State) (i : BitVec 5) (h : i ≠ 31#5 := by decide) : s.readReg64 (.gpr i) = s.regs.regs i := by
  rw [readGpr_unfold, if_neg h]

theorem readReg32_x0 (s : State) : s.readReg32 .x0 = (s.regs.regs 0#5).truncate 32 := by
  simp only [State.readReg32, rr s 0#5]

theorem upd_hi {r : BitVec 5 → BitVec 64} {i j : BitVec 5} {x : BitVec 64} (h1 : 19 ≤ j.toNat)
    (h2 : j.toNat < 30) (hi : i.toNat < 19 ∨ i.toNat = 30 := by decide) : upd r i x j = r j :=
  upd_ne _ _ (by rintro rfl; omega)

theorem Bnd_cell {a v : BitVec 64} (h : UserSpace.Range a 8) : ChachaPolyPubfam.B.Bnd (a ↦₆₄ v) := by
  rw [pointsTo64_eq_bytes]; exact ChachaPolyPubfam.B.Bnd_bytes _ a h

/-- The output region of non-overlapping buffers, as owned bytes. -/
theorem sat_out {m : Memory} {b : IoBuf} {F : SepProp} (hok : b.Ok) (h : m ⊨ ioSp b ∗ F) :
    ∃ F' : SepProp, m ⊨ (b.out ↦ₛ b.o) ∗ F' := by
  rw [ioSp_eq_post b hok] at h
  obtain ⟨Rest, hs, -⟩ := post_split b hok b.o rfl b.o.length (le_refl _)
  have := sat_sep_mono h hs
  rw [List.take_length, sepConj_assoc] at this
  exact ⟨_, this⟩

theorem bytes2 (a x y : BitVec 64) :
    (a ↦ₛ (leN 8 x.toNat ++ leN 8 y.toNat)) = (a ↦₆₄ x) ∗ ((a + 8#64) ↦₆₄ y) := by
  rw [pointsToBytes_append, leN_length, cell_bytes, cell_bytes]

theorem bytes3 (a x y z : BitVec 64) :
    (a ↦ₛ (leN 8 x.toNat ++ leN 8 y.toNat ++ leN 8 z.toNat)) =
      (a ↦₆₄ x) ∗ ((a + 8#64) ↦₆₄ y) ∗ ((a + 16#64) ↦₆₄ z) := by
  rw [cell_bytes, cell_bytes, cell_bytes, List.append_assoc, pointsToBytes_append, leN_length,
    pointsToBytes_append, leN_length, show a + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = a + 16#64 by bv_omega]

theorem wordsAt1 (a v : BitVec 64) : wordsAt a [v] = (a ↦₆₄ v) := by
  unfold wordsAt
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [cell_bytes]

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
/-! # Part F: the code of `EVP_AEAD_CTX_open_gather` (text offset `0x22d8`)

Frame of 96 bytes below the entry `sp` (`b = sp - 96`): the AAD array length `1` at `b`, the AAD
chunk `{ad, ad_len}` at `b + 8`, the iovec `{out, in, in_len}` at `b + 0x18`; saved `x29`, `x30` at
`b + 0x30`, `x21` at `b + 0x40`, `x20`, `x19` at `b + 0x50` (8 bytes at `b + 0x48` unused). -/
/-- The 36 words of `EVP_AEAD_CTX_open_gather`. -/
def wGather : List (BitVec 32) :=
  [0xd10183ff#32, 0xa9037bfd#32, 0x9100c3fd#32, 0xaa0703e8#32, 0xa9432faa#32, 0xaa0303e9#32,
   0xf90023f5#32, 0xaa0203e3#32, 0x52800035#32, 0xa9054ff4#32, 0xaa0503f3#32, 0xaa0103f4#32,
   0xa90193e1#32, 0x910063e1#32, 0x910023e7#32, 0xf90017e5#32, 0x52800022#32, 0xaa0903e4#32,
   0xaa0603e5#32, 0xaa0803e6#32, 0xa900afea#32, 0xf90003f5#32, 0x94000000#32, 0x350000e0#32,
   0xb40000b3#32, 0xaa1403e0#32, 0x2a1f03e1#32, 0xaa1303e2#32, 0x94000000#32, 0x2a1f03f5#32,
   0xa9454ff4#32, 0x2a1503e0#32, 0xa9437bfd#32, 0xf94023f5#32, 0x910183ff#32, 0xd65f03c0#32]

theorem sl_gather : Slice 0x22d8 wGather := by unfold Slice wGather; decide +kernel

/-- The registers `EVP_AEAD_CTX_open_gather` saves, and the unused 8 bytes. -/
def GSv (s0 : State) : SepProp :=
  ((s0.sp - 96#64 + 0x30#64) ↦₆₄ s0.regs.regs 29#5) ∗ ((s0.sp - 96#64 + 0x38#64) ↦₆₄ s0.regs.regs 30#5) ∗
  ((s0.sp - 96#64 + 0x40#64) ↦₆₄ s0.regs.regs 21#5) ∗ memRegion (s0.sp - 96#64 + 0x48#64) 8 ∗
  ((s0.sp - 96#64 + 0x50#64) ↦₆₄ s0.regs.regs 20#5) ∗ ((s0.sp - 96#64 + 0x58#64) ↦₆₄ s0.regs.regs 19#5)

/-- The locals at the call: `[sp] = 1`, the AAD chunk, the iovec. -/
def GLoc (s0 : State) (adA adL : BitVec 64) : SepProp :=
  ((s0.sp - 96#64) ↦₆₄ 1#64) ∗ ((s0.sp - 96#64 + 0x08#64) ↦₆₄ adA) ∗
  ((s0.sp - 96#64 + 0x10#64) ↦₆₄ adL) ∗ ((s0.sp - 96#64 + 0x18#64) ↦₆₄ s0.regs.regs 1#5) ∗
  ((s0.sp - 96#64 + 0x20#64) ↦₆₄ s0.regs.regs 4#5) ∗ ((s0.sp - 96#64 + 0x28#64) ↦₆₄ s0.regs.regs 5#5)

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
theorem GSv_region {s0 : State} {m : Memory} {G : SepProp} (h : m ⊨ GSv s0 ∗ G) :
    m ⊨ memRegion (s0.sp - 48#64) 48 ∗ G := by
  unfold GSv at h
  simp only [sepConj_assoc] at h
  have h1 := ChachaPolyPubfam.sat_cell_region (Satisfies.of_eq h (by ac_rfl) :
    m ⊨ ((s0.sp - 96#64 + 0x40#64) ↦₆₄ s0.regs.regs 21#5) ∗
      (((s0.sp - 96#64 + 0x30#64) ↦₆₄ s0.regs.regs 29#5) ∗ ((s0.sp - 96#64 + 0x38#64) ↦₆₄ s0.regs.regs 30#5) ∗
      memRegion (s0.sp - 96#64 + 0x48#64) 8 ∗
      ((s0.sp - 96#64 + 0x50#64) ↦₆₄ s0.regs.regs 20#5) ∗ ((s0.sp - 96#64 + 0x58#64) ↦₆₄ s0.regs.regs 19#5) ∗ G))
  have h2 := ChachaPolyPubfam.sat_merge (n := 8) (k := 8) (by bv_omega) (by omega) (by omega)
    (Satisfies.of_eq h1 (by ac_rfl) : m ⊨ memRegion (s0.sp - 96#64 + 0x40#64) 8 ∗
      memRegion (s0.sp - 96#64 + 0x48#64) 8 ∗
      (((s0.sp - 96#64 + 0x30#64) ↦₆₄ s0.regs.regs 29#5) ∗ ((s0.sp - 96#64 + 0x38#64) ↦₆₄ s0.regs.regs 30#5) ∗
      ((s0.sp - 96#64 + 0x50#64) ↦₆₄ s0.regs.regs 20#5) ∗ ((s0.sp - 96#64 + 0x58#64) ↦₆₄ s0.regs.regs 19#5) ∗ G))
  have h3 := ChachaPolyPubfam.sat_cells2_region (a := s0.sp - 96#64 + 0x30#64)
    (Satisfies.of_eq h2 (by rw [show s0.sp - 96#64 + 0x30#64 + 8#64 = s0.sp - 96#64 + 0x38#64 by bv_omega]; ac_rfl) :
      m ⊨ ((s0.sp - 96#64 + 0x30#64) ↦₆₄ s0.regs.regs 29#5) ∗
      ((s0.sp - 96#64 + 0x30#64 + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗
      (memRegion (s0.sp - 96#64 + 0x40#64) (8 + 8) ∗
      ((s0.sp - 96#64 + 0x50#64) ↦₆₄ s0.regs.regs 20#5) ∗ ((s0.sp - 96#64 + 0x58#64) ↦₆₄ s0.regs.regs 19#5) ∗ G))
  have h4 := ChachaPolyPubfam.sat_cells2_region (a := s0.sp - 96#64 + 0x50#64)
    (Satisfies.of_eq h3 (by rw [show s0.sp - 96#64 + 0x50#64 + 8#64 = s0.sp - 96#64 + 0x58#64 by bv_omega]; ac_rfl) :
      m ⊨ ((s0.sp - 96#64 + 0x50#64) ↦₆₄ s0.regs.regs 20#5) ∗
      ((s0.sp - 96#64 + 0x50#64 + 8#64) ↦₆₄ s0.regs.regs 19#5) ∗
      (memRegion (s0.sp - 96#64 + 0x30#64) 16 ∗ memRegion (s0.sp - 96#64 + 0x40#64) (8 + 8) ∗ G))
  have h5 := ChachaPolyPubfam.sat_merge (n := 16) (k := 8 + 8) (by bv_omega) (by omega) (by omega)
    (Satisfies.of_eq h4 (by ac_rfl) : m ⊨ memRegion (s0.sp - 96#64 + 0x30#64) 16 ∗
      memRegion (s0.sp - 96#64 + 0x40#64) (8 + 8) ∗ (memRegion (s0.sp - 96#64 + 0x50#64) 16 ∗ G))
  have h6 := ChachaPolyPubfam.sat_merge (n := 16 + (8 + 8)) (k := 16) (by bv_omega) (by omega) (by omega) h5
  rw [show s0.sp - 96#64 + 0x30#64 = s0.sp - 48#64 by bv_omega] at h6
  exact h6

/-- The registers at the call of `EVP_AEAD_CTX_openv_detached` (index 22). -/
structure GRegs (s0 : State) (r : BitVec 5 → BitVec 64) : Prop where
  x0 : r 0#5 = s0.regs.regs 0#5
  x1 : r 1#5 = s0.sp - 96#64 + 0x18#64
  x2 : r 2#5 = 1#64
  x3 : r 3#5 = s0.regs.regs 2#5
  x4 : r 4#5 = s0.regs.regs 3#5
  x5 : r 5#5 = s0.regs.regs 6#5
  x6 : r 6#5 = s0.regs.regs 7#5
  x7 : r 7#5 = s0.sp - 96#64 + 0x08#64
  x19 : r 19#5 = s0.regs.regs 5#5
  x20 : r 20#5 = s0.regs.regs 1#5
  x21 : r 21#5 = 1#64
  x29 : r 29#5 = s0.sp - 96#64 + 0x30#64
  kept : ∀ k : BitVec 5, 22 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k

theorem sat_third {m : Memory} {A B C F : SepProp} (h : m ⊨ A ∗ B ∗ C ∗ F) : m ⊨ C ∗ A ∗ B ∗ F :=
  Satisfies.of_eq h (by ac_rfl)

theorem sat_back2 {m : Memory} {A B F : SepProp} (h : m ⊨ A ∗ B ∗ F) : m ⊨ F ∗ (A ∗ B) :=
  Satisfies.of_eq h (by ac_rfl)

/-- Indices 0 to 21: the frame, the saved registers, the locals, the arguments of the call. -/
theorem gfront (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    (hC : (P pl ex).CodeLoaded s0.mem) (hal : s0.sp &&& 0b1111#64 = 0#64)
    {adA adL : BitVec 64} {G : SepProp}
    (hm : s0.mem ⊨ memRegion (s0.sp - 96#64) 96 ∗ (s0.sp ↦₆₄ adA) ∗ ((s0.sp + 8#64) ↦₆₄ adL) ∗ G)
    {Q : State → Prop}
    (hk : ∀ (r : BitVec 5 → BitVec 64) (M : Memory), GRegs s0 r → (P pl ex).CodeLoaded M →
      (M ⊨ GLoc s0 adA adL ∗ GSv s0 ∗ (s0.sp ↦₆₄ adA) ∗ ((s0.sp + 8#64) ↦₆₄ adL) ∗ G) →
      Reach cpu (P pl ex) (St pl s0 9008 r (s0.sp - 96#64) s0.pstate M s0.vregs.regs) Q) :
    Reach cpu (P pl ex) (St pl s0 8920 s0.regs.regs s0.sp s0.pstate s0.mem s0.vregs.regs) Q := by
  have S := sl_gather
  set b := s0.sp - 96#64 with hb
  have hal1 : b &&& 0b1111#64 = 0#64 := align_sub _ 96 (by decide) (by decide) hal
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, h0⟩ := cells12 hm
  have h1 : s0.mem ⊨ ((b + 0x30#64) ↦₆₄ c6) ∗ ((b + 0x38#64) ↦₆₄ c7) ∗ (s0.sp ↦₆₄ adA) ∗
      ((s0.sp + 8#64) ↦₆₄ adL) ∗ ((b + 0x40#64) ↦₆₄ c8) ∗ ((b + 0x50#64) ↦₆₄ c10) ∗
      ((b + 0x58#64) ↦₆₄ c11) ∗ ((b + 0x18#64) ↦₆₄ c3) ∗ ((b + 0x20#64) ↦₆₄ c4) ∗
      ((b + 0x28#64) ↦₆₄ c5) ∗ ((b + 0x08#64) ↦₆₄ c1) ∗ ((b + 0x10#64) ↦₆₄ c2) ∗ (b ↦₆₄ c0) ∗
      ((b + 0x48#64) ↦₆₄ c9) ∗ G := Satisfies.of_eq h0 (by ac_rfl)
  -- idx 0: sub sp, sp, #0x60
  refine go hP hrun hC S 0 _ (by rfl) (ex_sub_sp 0x060#12) ?_
  rw [A4, show s0.sp - (0x060#12).zeroExtend 64 = b by rw [hb]; rfl]
  -- idx 1: stp x29, x30, [sp, #0x30]
  refine goSt2 hP hrun hC S 1 _ (by rfl) h1 (fun w1 w2 => ex_stp_at 29#5 30#5 (by decide) (by decide)
    0x30#64 hal1 rfl (by bv_omega) rfl rfl w1 w2) (fun M1 hC1 hM1 => ?_)
  simp only [sepConj_assoc] at hM1
  -- idx 2, 3
  refine go hP hrun hC1 S 2 _ (by rfl) (ex_add_gpr_sp 29#5 (by decide) 0x030#12) ?_
  rw [A4]
  refine go hP hrun hC1 S 3 _ (by rfl) (ex_mov 8#5 7#5 (by decide) (by decide)) ?_
  rw [A4]
  -- idx 4: ldp x10, x11, [x29, #0x30]
  obtain ⟨eA, cA, -⟩ := sat64_read hM1
  obtain ⟨eB, cB, -⟩ := sat64_read (sat_swap hM1)
  have z30 : (0x030#12 : BitVec 12).zeroExtend 64 = 0x30#64 := by decide
  refine go hP hrun hC1 S 4 _ (by rfl) (ex_ldp_at 10#5 11#5 29#5 (by decide) (by decide) (by decide)
    0x30#64 (a1 := s0.sp) (a2 := s0.sp + 8#64) (by simp only [upd_apply, reduceIte, BitVec.reduceEq]; rw [z30, hb]; bv_omega)
    (by simp only [upd_apply, reduceIte, BitVec.reduceEq]; rw [z30, hb]; bv_omega) cA cB eA eB) ?_
  rw [A4]
  have hM1' := sat_back2 hM1
  simp only [sepConj_assoc] at hM1'
  -- idx 5
  refine go hP hrun hC1 S 5 _ (by rfl) (ex_mov 9#5 3#5 (by decide) (by decide)) ?_
  rw [A4]
  -- idx 6: str x21, [sp, #0x40]
  refine goSt1 hP hrun hC1 S 6 _ (by rfl) hM1' (fun w => ex_str_at 21#5 (by decide) 0x40#64 hal1 rfl
    (by simp only [upd_apply, reduceIte, BitVec.reduceEq]; try rfl) w) (fun M2 hC2 hM2 => ?_)
  simp only [sepConj_assoc] at hM2
  -- idx 7, 8
  refine go hP hrun hC2 S 7 _ (by rfl) (ex_mov 3#5 2#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC2 S 8 _ (by rfl) (ex_movz32 21#5 (by decide) 1#16) ?_
  rw [A4]
  -- idx 9: stp x20, x19, [sp, #0x50]
  refine goSt2 hP hrun hC2 S 9 _ (by rfl) hM2 (fun w1 w2 => ex_stp_at 20#5 19#5 (by decide) (by decide)
    0x50#64 hal1 rfl (by bv_omega) (by simp only [upd_apply, reduceIte, BitVec.reduceEq]; try rfl)
    (by simp only [upd_apply, reduceIte, BitVec.reduceEq]; try rfl) w1 w2) (fun M3 hC3 hM3 => ?_)
  simp only [sepConj_assoc] at hM3
  -- idx 10, 11
  refine go hP hrun hC3 S 10 _ (by rfl) (ex_mov 19#5 5#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC3 S 11 _ (by rfl) (ex_mov 20#5 1#5 (by decide) (by decide)) ?_
  rw [A4]
  -- idx 12: stp x1, x4, [sp, #0x18]
  refine goSt2 hP hrun hC3 S 12 _ (by rfl) hM3 (fun w1 w2 => ex_stp_at 1#5 4#5 (by decide) (by decide)
    0x18#64 hal1 rfl (by bv_omega) (by simp only [upd_apply, reduceIte, BitVec.reduceEq]; try rfl)
    (by simp only [upd_apply, reduceIte, BitVec.reduceEq]; try rfl) w1 w2) (fun M4 hC4 hM4 => ?_)
  simp only [sepConj_assoc] at hM4
  -- idx 13, 14
  refine go hP hrun hC4 S 13 _ (by rfl) (ex_add_gpr_sp 1#5 (by decide) 0x018#12) ?_
  rw [A4]
  refine go hP hrun hC4 S 14 _ (by rfl) (ex_add_gpr_sp 7#5 (by decide) 0x008#12) ?_
  rw [A4]
  -- idx 15: str x5, [sp, #0x28]
  refine goSt1 hP hrun hC4 S 15 _ (by rfl) hM4 (fun w => ex_str_at 5#5 (by decide) 0x28#64 hal1 rfl
    (by simp only [upd_apply, reduceIte, BitVec.reduceEq]; try rfl) w) (fun M5 hC5 hM5 => ?_)
  simp only [sepConj_assoc] at hM5
  -- idx 16..19
  refine go hP hrun hC5 S 16 _ (by rfl) (ex_movz32 2#5 (by decide) 1#16) ?_
  rw [A4]
  refine go hP hrun hC5 S 17 _ (by rfl) (ex_mov 4#5 9#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC5 S 18 _ (by rfl) (ex_mov 5#5 6#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC5 S 19 _ (by rfl) (ex_mov 6#5 8#5 (by decide) (by decide)) ?_
  rw [A4]
  -- idx 20: stp x10, x11, [sp, #0x8]
  refine goSt2 hP hrun hC5 S 20 _ (by rfl) hM5 (fun w1 w2 => ex_stp_at 10#5 11#5 (by decide) (by decide)
    0x08#64 hal1 rfl (by bv_omega) (by simp only [upd_apply, reduceIte, BitVec.reduceEq]; try rfl)
    (by simp only [upd_apply, reduceIte, BitVec.reduceEq]; try rfl) w1 w2) (fun M6 hC6 hM6 => ?_)
  simp only [sepConj_assoc] at hM6
  -- idx 21: str x21, [sp]
  have z1 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (1#16))) = 1#64 := by decide
  refine goSt1 hP hrun hC6 S 21 _ (by rfl) hM6 (val := 1#64) (fun w => ex_str_at 21#5 (by decide) 0#64 hal1
    (by bv_omega) (by simp only [upd_apply, reduceIte, BitVec.reduceEq]; exact z1) w) (fun M7 hC7 hM7 => ?_)
  simp only [sepConj_assoc] at hM7
  refine hk _ M7 ?_ hC7 ?_
  · have z8 : (0x008#12 : BitVec 12).zeroExtend 64 = 0x08#64 := by decide
    have z18 : (0x018#12 : BitVec 12).zeroExtend 64 = 0x18#64 := by decide
    have hne : ∀ k : BitVec 5, 22 ≤ k.toNat → k.toNat < 29 →
        k ≠ 0#5 ∧ k ≠ 1#5 ∧ k ≠ 2#5 ∧ k ≠ 3#5 ∧ k ≠ 4#5 ∧ k ≠ 5#5 ∧ k ≠ 6#5 ∧ k ≠ 7#5 ∧ k ≠ 8#5 ∧
          k ≠ 9#5 ∧ k ≠ 10#5 ∧ k ≠ 11#5 ∧ k ≠ 19#5 ∧ k ≠ 20#5 ∧ k ≠ 21#5 := by
      intro k h1 h2
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; simp at h1)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [upd_apply, reduceIte, BitVec.reduceEq]
    · rw [z18]
    · exact z1
    · rw [z8]
    · exact z1
    · rw [z30]
    · intro k h1 h2
      obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n19, n20, n21⟩ := hne k h1 h2
      have n29 : k ≠ 29#5 := by rintro rfl; simp at h2
      simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n19, n20, n21, n29, if_false]
  · have q := ChachaPolyPubfam.sat_cell_region hM7
    unfold GLoc GSv
    rw [← hb]
    exact Satisfies.of_eq q (by ac_rfl)

/-- Callee-saved registers after the epilogue. -/
theorem gkept {s0 : State} {r : BitVec 5 → BitVec 64} {w : BitVec 64}
    (hr : ∀ k : BitVec 5, 22 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k) :
    ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 →
      upd (upd (upd (upd (upd (upd r 20#5 (s0.regs.regs 20#5)) 19#5 (s0.regs.regs 19#5)) 0#5 w) 29#5
        (s0.regs.regs 29#5)) 30#5 (s0.regs.regs 30#5)) 21#5 (s0.regs.regs 21#5) k = s0.regs.regs k := by
  intro k h1 h2
  have hk : k = BitVec.ofNat 5 k.toNat := by simp
  generalize hj : k.toNat = j at hk h1 h2
  subst hk
  interval_cases j <;> simp [upd] <;> exact hr _ (by decide) (by decide)

/-- The epilogue (from index 30): restore the registers, return `w21`. -/
theorem gepi {α : Type} (spec : Spec α) (x : α) (R G : SepProp) (hP : bsslAeadLib.Placeable pl)
    {s0 sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hC : (P pl ex).CodeLoaded m)
    (hal : s0.sp &&& 0b1111#64 = 0#64) (hm : m ⊨ GSv s0 ∗ G)
    (hr : ∀ k : BitVec 5, 22 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hpost : ∀ sf : State, sf.readReg32 .x0 = (r 21#5).truncate 32 →
      (sf.mem ⊨ memRegion (s0.sp - 48#64) 48 ∗ G) → sf.mem ⊨ spec.post x s0 sf ∗ Lent pl ∗ R) :
    Reach cpu (P pl ex) (St pl sb 9040 r (s0.sp - 96#64) ps m v) (Done pl spec x R s0) := by
  have S := sl_gather
  have hal1 : (s0.sp - 96#64) &&& 0b1111#64 = 0#64 := align_sub _ 96 (by decide) (by decide) hal
  have hm0 := hm
  unfold GSv at hm
  simp only [sepConj_assoc] at hm
  obtain ⟨e29, c29, -⟩ := sat64_read hm
  obtain ⟨e30, c30, -⟩ := sat64_read (sat_swap hm)
  have hm2 : m ⊨ ((s0.sp - 96#64 + 0x40#64) ↦₆₄ s0.regs.regs 21#5) ∗
      ((s0.sp - 96#64 + 0x50#64) ↦₆₄ s0.regs.regs 20#5) ∗ ((s0.sp - 96#64 + 0x58#64) ↦₆₄ s0.regs.regs 19#5) ∗
      (((s0.sp - 96#64 + 0x30#64) ↦₆₄ s0.regs.regs 29#5) ∗ ((s0.sp - 96#64 + 0x38#64) ↦₆₄ s0.regs.regs 30#5) ∗
      memRegion (s0.sp - 96#64 + 0x48#64) 8 ∗ G) := Satisfies.of_eq hm (by ac_rfl)
  obtain ⟨e21, c21, -⟩ := sat64_read hm2
  obtain ⟨e20, c20, -⟩ := sat64_read (sat_swap hm2)
  obtain ⟨e19, c19, -⟩ := sat64_read (sat_third hm2)
  refine go hP hrun hC S 30 _ (by rfl) (ex_ldpsp_at 20#5 19#5 (by decide) (by decide) 0x50#64 hal1 rfl
    (by bv_omega) c20 c19 e20 e19) ?_
  rw [A4]
  refine go hP hrun hC S 31 _ (by rfl) (ex_mov32 0#5 21#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC S 32 _ (by rfl) (ex_ldpsp_at 29#5 30#5 (by decide) (by decide) 0x30#64 hal1 rfl
    (by bv_omega) c29 c30 e29 e30) ?_
  rw [A4]
  refine go hP hrun hC S 33 _ (by rfl) (ex_ldrsp_at 21#5 (by decide) 0x40#64 hal1 rfl c21 e21) ?_
  rw [A4]
  refine go hP hrun hC S 34 _ (by rfl) (ex_add_sp 0x060#12) ?_
  rw [A4]
  refine go hP hrun hC S 35 _ (by rfl) ex_ret ?_
  have hsp : s0.sp - 96#64 + (0x060#12).zeroExtend 64 = s0.sp := by
    rw [show (0x060#12 : BitVec 12).zeroExtend 64 = 96#64 by decide]; bv_omega
  rw [hsp]
  refine Reach.done (done_of_mkS hrun (by simp [upd]) rfl (gkept hr) hv ?_)
  exact hpost _ (by simp [State.readReg32, upd]) (GSv_region hm0)

/-- After a successful call (index 23, `w0 ≠ 0`): return 1. -/
theorem gok {α : Type} (spec : Spec α) (x : α) (R G : SepProp) (hP : bsslAeadLib.Placeable pl)
    {s0 sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hC : (P pl ex).CodeLoaded m)
    (hal : s0.sp &&& 0b1111#64 = 0#64) (h0 : (r 0#5).truncate 32 ≠ 0#32) (h21 : r 21#5 = 1#64)
    (hm : m ⊨ GSv s0 ∗ G)
    (hr : ∀ k : BitVec 5, 22 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hpost : ∀ sf : State, sf.readReg32 .x0 = 1#32 →
      (sf.mem ⊨ memRegion (s0.sp - 48#64) 48 ∗ G) → sf.mem ⊨ spec.post x s0 sf ∗ Lent pl ∗ R) :
    Reach cpu (P pl ex) (St pl sb 9012 r (s0.sp - 96#64) ps m v) (Done pl spec x R s0) := by
  have S := sl_gather
  refine go hP hrun hC S 23 _ (by rfl) (ex_cbnz32 0#5 (by decide) 0x1c#64) ?_
  rw [if_neg h0, Abr pl 9012 9040 0x1c#64 (by decide)]
  exact gepi spec x R G hP hrun hC hal hm hr hv (fun sf hx hs => hpost sf (by rw [hx, h21]; rfl) hs)

/-- After a failed call (index 23, `w0 = 0`): `memset(out, 0, in_len)` when `in_len ≠ 0`, return 0. -/
theorem gfail {α : Type} (spec : Spec α) (x : α) (R G : SepProp) {env : LibEnv}
    (hE : EnvOk cpu env ex)
    {s0 sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hC : (P env.pl ex).CodeLoaded m)
    (hal : s0.sp &&& 0b1111#64 = 0#64) (out : BitVec 64) (N : Nat)
    (h0 : (r 0#5).truncate 32 = 0#32) (h19 : (r 19#5).toNat = N) (h20 : r 20#5 = out)
    (hm : m ⊨ memRegion out N ∗ GSv s0 ∗ memRegion (s0.sp - 5584#64) 5488 ∗ G)
    (hr : ∀ k : BitVec 5, 22 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hpost : ∀ sf : State, sf.readReg32 .x0 = 0#32 →
      (sf.mem ⊨ memRegion (s0.sp - 48#64) 48 ∗ (out ↦ₛ zeros N) ∗
        memRegion (s0.sp - 5584#64) 5488 ∗ G) →
      sf.mem ⊨ spec.post x s0 sf ∗ Lent env.pl ∗ R) :
    Reach cpu (P env.pl ex) (St env.pl sb 9012 r (s0.sp - 96#64) ps m v) (Done env.pl spec x R s0) := by
  have S := sl_gather
  have hP := placeable hE
  have hal1 : (s0.sp - 96#64) &&& 0b1111#64 = 0#64 := align_sub _ 96 (by decide) (by decide) hal
  refine go hP hrun hC S 23 _ (by rfl) (ex_cbnz32 0#5 (by decide) 0x1c#64) ?_
  rw [if_pos h0, A4]
  refine go hP hrun hC S 24 _ (by rfl) (ex_cbz 19#5 (by decide) 0x14#64) ?_
  by_cases hz : r 19#5 = 0#64
  · rw [if_pos hz, Abr env.pl 9016 9036 0x14#64 (by decide)]
    have hN : N = 0 := by rw [← h19, hz]; rfl
    subst hN
    have hm' : m ⊨ GSv s0 ∗ ((out ↦ₛ zeros 0) ∗ memRegion (s0.sp - 5584#64) 5488 ∗ G) := by
      obtain ⟨bs, hl, hb⟩ := ChachaPolyPubfam.sat_region_bytes (by omega) hm
      rw [List.length_eq_zero_iff.mp hl] at hb
      exact Satisfies.of_eq hb (by simp only [zeros, List.replicate_zero]; ac_rfl)
    refine go hP hrun hC S 29 _ (by rfl) (ex_mov_wzr 21#5 (by decide)) ?_
    rw [A4]
    refine gepi spec x R _ hP hrun hC hal hm' (fun k h1 h2 => ?_) hv (fun sf h0' hs => hpost sf ?_ hs)
    · have : k ≠ 21#5 := by rintro rfl; simp at h1
      rw [upd_ne _ _ this]; exact hr k h1 h2
    · rw [h0']; simp [upd]
  · rw [if_neg hz, A4]
    refine go hP hrun hC S 25 _ (by rfl) (ex_mov 0#5 20#5 (by decide) (by decide)) ?_
    rw [A4]
    refine go hP hrun hC S 26 _ (by rfl) (ex_mov_wzr 1#5 (by decide)) ?_
    rw [A4]
    refine go hP hrun hC S 27 _ (by rfl) (ex_mov 2#5 19#5 (by decide) (by decide)) ?_
    rw [A4]
    refine go_hook hP hrun hC S 28 9032 "memset" (by decide +kernel) (by decide +kernel)
      (by decide +kernel) ?_
    have hm2 : m ⊨ memRegion out N ∗ memRegion (s0.sp - 96#64 - 4096#64) 4096 ∗
        (memRegion (s0.sp - 5584#64) 1392 ∗ GSv s0 ∗ G) := by
      have h1 : m ⊨ memRegion (s0.sp - 5584#64) (1392 + 4096) ∗ (memRegion out N ∗ GSv s0 ∗ G) :=
        Satisfies.of_eq hm (by ac_rfl)
      have h2 := ChachaPolyPubfam.sat_split 1392 4096 (by omega) h1
      rw [show s0.sp - 5584#64 + BitVec.ofNat 64 1392 = s0.sp - 96#64 - 4096#64 by bv_omega] at h2
      exact Satisfies.of_eq h2 (by ac_rfl)
    refine call_memset hE out N _ hrun hal1 hC (by simp [upd, h20]) (by simp [upd])
      (by simp [upd, h19]) hm2 fun sf hret hpost' => ?_
    have hs : sf = mkS sf (A env.pl (9032 + 4)) sf.regs.regs (s0.sp - 96#64) sf.pstate sf.mem
        sf.vregs.regs := by
      conv => lhs; rw [← mkS_self sf]
      rw [hret.pc, hret.sp, upd_same]
    refine Reach.congr hs.symm ?_
    have hm3 : sf.mem ⊨ memRegion (s0.sp - 5584#64) 1392 ∗ memRegion (s0.sp - 5584#64 +
        BitVec.ofNat 64 1392) 4096 ∗ (GSv s0 ∗ ((out ↦ₛ zeros N) ∗ G)) := by
      rw [show s0.sp - 5584#64 + BitVec.ofNat 64 1392 = s0.sp - 96#64 - 4096#64 by bv_omega]
      exact Satisfies.of_eq hpost' (by ac_rfl)
    have hm4 := ChachaPolyPubfam.sat_merge rfl (by omega) (by omega) hm3
    have hk : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → sf.regs.regs k = r k := by
      intro k h1 h2
      rw [hret.kept k h1 h2]
      have n30 : k ≠ 30#5 := by rintro rfl; simp at h2
      have n0 : k ≠ 0#5 := by rintro rfl; simp at h1
      have n1 : k ≠ 1#5 := by rintro rfl; simp at h1
      have n2 : k ≠ 2#5 := by rintro rfl; simp at h1
      rw [upd_ne _ _ n30, upd_ne _ _ n2, upd_ne _ _ n1, upd_ne _ _ n0]
    refine go hP hret.running hret.code S 29 _ (by rfl) (ex_mov_wzr 21#5 (by decide)) ?_
    rw [A4]
    refine gepi spec x R ((out ↦ₛ zeros N) ∗ memRegion (s0.sp - 5584#64) 5488 ∗ G) hP hret.running
      hret.code hal (Satisfies.of_eq hm4 (by ac_rfl)) (fun k h1 h2 => ?_)
      (fun k h1 h2 => by rw [hret.vkept k h1 h2, hv k h1 h2]) (fun sf' h0' hs => hpost sf' ?_ hs)
    · have : k ≠ 21#5 := by rintro rfl; simp at h1
      rw [upd_ne _ _ this, hk k (by omega) (by omega), hr k h1 h2]
    · rw [h0']; simp [upd]

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
/-! # Part F: `EVP_AEAD_CTX_open_gather` — the entry, the outcomes, the ghosts of the calls -/
/-- Where the tag lies on its own: read-only or owned; inside nothing (then it is empty). -/
def roOf : ArgAt → Bool
  | .own ro => ro
  | .inside => false

theorem tag_pre (at_ : ArgAt) (s0 : State) (a : BitVec 64) (xs : List (BitVec 8))
    (h : at_ = .inside → xs = []) : argPre at_ s0 [] a xs ⊢ bytesIn (roOf at_) a xs := by
  cases at_ with
  | own ro => exact Entails.refl _
  | inside =>
    rw [h rfl]
    intro hh hp
    exact hp.1

theorem tag_post (at_ : ArgAt) (a : BitVec 64) (xs : List (BitVec 8))
    (h : at_ = .inside → xs = []) : bytesIn (roOf at_) a xs ⊢ argPost at_ a xs := by
  cases at_ with
  | own ro => exact Entails.refl _
  | inside =>
    rw [h rfl]
    exact Entails.refl _

/-- The spatial precondition of `EVP_AEAD_CTX_open_gather` without its frame, with the lent data. -/
def GY (env : LibEnv) (g : OneG) (s0 : State) : SepProp :=
  bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ ioSp g.io ∗
    argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x2) g.nonce ∗ argPre g.xAt s0 [] g.xAddr g.xs ∗
    wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗
    argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗ libState repC env g.q ∗ Lent env.pl

/-- `GY` without the AD words, the tag as bytes. -/
def GW (env : LibEnv) (g : OneG) (s0 : State) : SepProp :=
  bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ ioSp g.io ∗
    argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x2) g.nonce ∗ bytesIn (roOf g.xAt) g.xAddr g.xs ∗
    argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗ libState repC env g.q ∗ Lent env.pl

theorem GY_W (env : LibEnv) (g : OneG) (s0 : State) (h : g.xAt = .inside → g.xs = []) :
    GY env g s0 ⊢ wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗ GW env g s0 := by
  unfold GY GW
  refine Entails.trans (Entails.of_eq (Q := argPre g.xAt s0 [] g.xAddr g.xs ∗
    (wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
    ioSp g.io ∗ argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x2) g.nonce ∗
    argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗ libState repC env g.q ∗ Lent env.pl)) (by ac_rfl)) ?_
  refine Entails.trans (sepConj_mono (tag_pre _ s0 _ _ h) (Entails.refl _)) (Entails.of_eq (by ac_rfl))

/-- The pure precondition of `EVP_AEAD_CTX_open_gather`. -/
def GPure (k : Kind) (env : LibEnv) (g : OneG) (s0 : State) : Prop :=
  CtxOk env.pl k g.ctx.key g.ctx.tl g.ctx.c ∧ g.io.inp = s0.readReg64 .x4 ∧
    g.io.out = s0.readReg64 .x1 ∧ (s0.readReg64 .x5).toNat = g.io.x.length ∧ g.io.chk = g.io.x.length ∧
    g.io.o.length = g.io.x.length ∧ (s0.readReg64 .x3).toNat = g.nonce.length ∧
    s0.readReg64 .x6 = g.xAddr ∧ (s0.readReg64 .x7).toNat = g.xs.length

abbrev gatherS (k : Kind) (cpu : V2.Cpu) (env : LibEnv) : Spec OneG :=
  ctxOpenGatherSpec (fr "EVP_AEAD_CTX_open_gather") repC k cpu env

theorem gpre_eq (k : Kind) (cpu : V2.Cpu) (env : LibEnv) (g : OneG) (s0 : State) :
    (gatherS k cpu env).pre g s0 ∗ Lent env.pl =
      ⌜GPure k env g s0⌝ ∗ ⌜g.io.Ok⌝ ∗ (GY env g s0 ∗ frame s0 5584) := by
  simp only [gatherS, ctxOpenGatherSpec, Spec.allowOomWhen, ioPre_eq, GY, GPure]
  have : fr "EVP_AEAD_CTX_open_gather" = 5584 := rfl
  rw [this]
  ac_rfl

theorem gentry {k : Kind} {cpu : V2.Cpu} {env : LibEnv} {g : OneG} {s0 : State} {R : SepProp}
    (hW : s0.mem ⊨ UserSpace.within ((gatherS k cpu env).pre g s0 ∗ Lent env.pl) ∗ R) :
    GPure k env g s0 ∧ g.io.Ok ∧ UserSpace.Range (s0.sp - 5584#64) 5584 ∧
      s0.mem ⊨ memRegion (s0.sp - 5584#64) 5584 ∗ UserSpace.within (GY env g s0) ∗ R := by
  rw [gpre_eq] at hW
  obtain ⟨h1, hW⟩ := ChachaPolyPubfam.B.within_pure (ChachaPolyPubfam.B.within_split' hW)
  obtain ⟨h2, hW⟩ := ChachaPolyPubfam.B.within_pure (ChachaPolyPubfam.B.within_split' hW)
  have hW := ChachaPolyPubfam.B.within_split' hW
  have hW' : s0.mem ⊨ UserSpace.within (frame s0 5584) ∗ (UserSpace.within (GY env g s0) ∗ R) :=
    Satisfies.of_eq hW (by ac_rfl)
  refine ⟨h1, h2, ChachaPolyPubfam.B.rng_stack hW' (by omega), ?_⟩
  exact ChachaPolyPubfam.B.unwithin hW'

theorem gxs_nil {env : LibEnv} {g : OneG} {s0 : State} {R : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (GY env g s0) ∗ R) : g.xAt = .inside → g.xs = [] := by
  intro hat
  have h' : m ⊨ UserSpace.within (argPre g.xAt s0 [] g.xAddr g.xs ∗
      (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ ioSp g.io ∗
      argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x2) g.nonce ∗
      wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗
      argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗ libState repC env g.q ∗ Lent env.pl)) ∗ R :=
    Satisfies.of_eq h (by unfold GY; ac_rfl)
  have h2 := ChachaPolyPubfam.B.within_split' h'
  rw [hat] at h2
  obtain ⟨hr, -⟩ := ChachaPolyPubfam.B.within_pure h2
  exact readInside_nil hr

theorem gad_lt {k : Kind} {env : LibEnv} {g : OneG} {s0 : State} {R : SepProp} {m : Memory}
    (hp : GPure k env g s0) (h : m ⊨ UserSpace.within (GY env g s0) ∗ R) : g.ad.length < 2 ^ 64 := by
  have h' : m ⊨ UserSpace.within (argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗
      (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ ioSp g.io ∗
      argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x2) g.nonce ∗ argPre g.xAt s0 [] g.xAddr g.xs ∗
      wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗ libState repC env g.q ∗ Lent env.pl)) ∗ R :=
    Satisfies.of_eq h (by unfold GY; ac_rfl)
  have h2 := ChachaPolyPubfam.B.within_split' h'
  rcases hat : g.adAt with ro | _
  · rw [hat] at h2
    by_cases h0 : g.ad.length = 0
    · rw [h0]; exact Nat.two_pow_pos 64
    · have := ChachaPolyPubfam.B.rng_bytesIn (ro := ro) h2 (by omega)
      unfold UserSpace.Range at this; omega
  · rw [hat] at h2
    obtain ⟨hr, -⟩ := ChachaPolyPubfam.B.within_pure h2
    have hl : g.io.o.length < 2 ^ 64 := by
      rw [hp.2.2.2.2.2.1, ← hp.2.2.2.1]; exact (s0.readReg64 .x5).isLt
    exact readInside_lt hr hl

end ChachaPolyPubfam.Open.PartF
end


section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
/-- The frame of `EVP_AEAD_CTX_open_gather` from the callee frame, its locals and its saved registers. -/
theorem gframe_merge {m : Memory} {s0 : State} {F : SepProp}
    (h : m ⊨ memRegion (s0.sp - 5584#64) 5488 ∗ memRegion (s0.sp - 96#64) 48 ∗
      memRegion (s0.sp - 48#64) 48 ∗ F) : m ⊨ frame s0 5584 ∗ F := by
  have h1 := ChachaPolyPubfam.sat_merge (by bv_omega) (by omega) (by omega) h
  have h2 := ChachaPolyPubfam.sat_merge (n := 5488 + 48) (k := 48) (by bv_omega) (by omega) (by omega) h1
  exact h2

/-- The outcome of a failing call. -/
theorem gpost_err {k : Kind} {env : LibEnv} {g : OneG} {s0 sf : State} {R : SepProp} {e : BitVec 32}
    (herr : ctxGatherErr k g = some e) (hx0 : sf.readReg32 .x0 = 0#32)
    (h : sf.mem ⊨ frame s0 5584 ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPost g.nonceAt (s0.readReg64 .x2) g.nonce ∗ argPost g.xAt g.xAddr g.xs ∗
      wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗ argPost g.adAt g.adAddr g.ad ∗
      g.io.post (zeros g.io.x.length) ∗ libPushed repC env g.q e ∗ Lent env.pl ∗ R) :
    sf.mem ⊨ (gatherS k cpu env).post g s0 sf ∗ Lent env.pl ∗ R := by
  have e1 : fr "EVP_AEAD_CTX_open_gather" = 5584 := rfl
  simp only [gatherS, ctxOpenGatherSpec, Spec.allowOomWhen, herr, e1]
  refine Satisfies.of_eq (P := ⌜sf.readReg32 .x0 = 0#32⌝ ∗ (frame s0 5584 ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPost g.nonceAt (s0.readReg64 .x2) g.nonce ∗ argPost g.xAt g.xAddr g.xs ∗
      wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗ argPost g.adAt g.adAddr g.ad ∗
      g.io.post (zeros g.io.x.length) ∗ libPushed repC env g.q e ∗ Lent env.pl ∗ R)) ?_ (by ac_rfl)
  rw [sat_pure_sep]; exact ⟨hx0, h⟩

/-- The out-of-memory outcome of a failing call. -/
theorem goom_err {k : Kind} {env : LibEnv} {g : OneG} {s0 sf : State} {R : SepProp} {e : BitVec 32}
    (herr : ctxGatherErr k g = some e) (hq : g.q = none)
    (hs : sf.status = .OutOfMemory) (h : sf.mem ⊨ R) : Outcome env.pl (gatherS k cpu env) g R s0 sf := by
  refine Or.inr (Or.inr (Or.inr ⟨hs, ?_⟩))
  show sf.mem ⊨ ⌜g.q = none ∧ (ctxGatherErr k g).isSome⌝ ∗ R
  rw [sat_pure_sep, herr]; exact ⟨⟨hq, rfl⟩, h⟩

/-- The outcome of a successful call. -/
theorem gpost_ok {k : Kind} {env : LibEnv} {g : OneG} {s0 sf : State} {R : SepProp}
    (herr : ctxGatherErr k g = none) (hx0 : sf.readReg32 .x0 = 1#32)
    (h : sf.mem ⊨ frame s0 5584 ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPost g.nonceAt (s0.readReg64 .x2) g.nonce ∗ argPost g.xAt g.xAddr g.xs ∗
      wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗ argPost g.adAt g.adAddr g.ad ∗
      g.io.post (k.stream g.ctx.key g.nonce g.io.x) ∗ libState repC env g.q ∗ Lent env.pl ∗ R) :
    sf.mem ⊨ (gatherS k cpu env).post g s0 sf ∗ Lent env.pl ∗ R := by
  have e1 : fr "EVP_AEAD_CTX_open_gather" = 5584 := rfl
  simp only [gatherS, ctxOpenGatherSpec, Spec.allowOomWhen, herr, e1]
  refine Satisfies.of_eq (P := ⌜sf.readReg32 .x0 = 1#32⌝ ∗ (frame s0 5584 ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPost g.nonceAt (s0.readReg64 .x2) g.nonce ∗ argPost g.xAt g.xAddr g.xs ∗
      wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗ argPost g.adAt g.adAddr g.ad ∗
      g.io.post (k.stream g.ctx.key g.nonce g.io.x) ∗ libState repC env g.q ∗ Lent env.pl ∗ R))
    ?_ (by ac_rfl)
  rw [sat_pure_sep]; exact ⟨hx0, h⟩

/-! ## The ghosts of the calls -/
/-- The AAD chunk of a single-chunk caller. -/
def chunkOf (g : OneG) : AadChunk := ⟨g.adAt, g.adAddr, g.ad⟩

/-- The ghost of the core call of `EVP_AEAD_CTX_open_gather`. -/
def vgG (g : OneG) : VecG where
  roI := false
  roA := false
  vs := [g.io]
  as := [chunkOf g]
  nonceAt := g.nonceAt
  nonce := g.nonce
  tagBuf := g.xs
  roT := roOf g.xAt
  lenCell := g.lenCell
  q := g.q

@[simp] theorem vgG_vs (g : OneG) : (vgG g).vs = [g.io] := rfl

@[simp] theorem vgG_as (g : OneG) : (vgG g).as = [chunkOf g] := rfl

@[simp] theorem vgG_nonceAt (g : OneG) : (vgG g).nonceAt = g.nonceAt := rfl

@[simp] theorem vgG_nonce (g : OneG) : (vgG g).nonce = g.nonce := rfl

@[simp] theorem vgG_tagBuf (g : OneG) : (vgG g).tagBuf = g.xs := rfl

@[simp] theorem vgG_roT (g : OneG) : (vgG g).roT = roOf g.xAt := rfl

@[simp] theorem vgG_q (g : OneG) : (vgG g).q = g.q := rfl

@[simp] theorem vgG_roI (g : OneG) : (vgG g).roI = false := rfl

@[simp] theorem vgG_roA (g : OneG) : (vgG g).roA = false := rfl

theorem gerrEq (k : Kind) (g : OneG) (hnov : g.io.mode ≠ .overlap) (hx : g.io.x.length < 2 ^ 64)
    (had : g.ad.length < 2 ^ 64) : ctxOpenvDetErr k g.ctx (vgG g) = ctxGatherErr k g := by
  have hS : (vgG g).Sized := by
    constructor
    · simp [vgG, inputs]; exact hx
    · simp [vgG, aadOf, chunkOf]; exact had
  have hA : (vgG g).vs.any (·.mode = .overlap) = false := by
    simp [vgG, hnov]
  unfold ctxOpenvDetErr ctxGatherErr
  rw [if_neg (not_not.mpr hS), hA]
  simp only [Bool.false_eq_true, if_false, if_neg hnov]
  simp [vgG, inputs, aadOf, chunkOf]

/-- The ghost of the overlapping call. -/
def ovG (g : OneG) : OvO where
  roI := false
  roA := false
  inp := g.io.inp
  out := g.io.out
  base := g.io.base
  buf := g.io.buf
  n := g.io.x.length
  adAddr := g.adAddr
  adLen := g.ad.length
  q := g.q

theorem ovG_iovec (g : OneG) : (ovG g).iovec = g.io.iovecBytes := rfl

theorem ovG_ivec (g : OneG) : (ovG g).ivec = (chunkOf g).ivecBytes := rfl

theorem ovG_post (g : OneG) (hov : g.io.mode = .overlap) (hol : g.io.o.length = g.io.x.length) :
    ((ovG g).base ↦ₛ (ovG g).zeroed) = g.io.post (zeros g.io.x.length) := by
  simp only [OvO.zeroed, ovG, IoBuf.post, hov, zeros, List.length_replicate]

/-! ## The locals as the callee sees them -/
/-- The arrays on the stack of `EVP_AEAD_CTX_open_gather` at the call. -/
def GCS (s0 : State) (g : OneG) : SepProp :=
  wordsAt (s0.sp - 96#64) [1#64] ∗ bytesIn false (s0.sp - 96#64 + 0x18#64) g.io.iovecBytes ∗
    bytesIn false (s0.sp - 96#64 + 0x08#64) (chunkOf g).ivecBytes

theorem gloc_cs {s0 : State} {g : OneG} (ho : g.io.out = s0.regs.regs 1#5)
    (hi : g.io.inp = s0.regs.regs 4#5) (hn : (s0.regs.regs 5#5).toNat = g.io.x.length) :
    GLoc s0 g.adAddr (BitVec.ofNat 64 g.ad.length) ⊢ GCS s0 g := by
  have e1 : g.io.iovecBytes = leN 8 (s0.regs.regs 1#5).toNat ++ leN 8 (s0.regs.regs 4#5).toNat ++
      leN 8 (s0.regs.regs 5#5).toNat := by
    simp only [IoBuf.iovecBytes, ho, hi, hn]
  have e2 : (chunkOf g).ivecBytes = leN 8 g.adAddr.toNat ++ leN 8 (BitVec.ofNat 64 g.ad.length).toNat := by
    simp only [AadChunk.ivecBytes, chunkOf, leN8_ofNat]
  simp only [GLoc, GCS, e1, e2, bytesIn, if_false, Bool.false_eq_true, bytes2, bytes3, wordsAt1]
  rw [show s0.sp - 96#64 + 0x18#64 + 8#64 = s0.sp - 96#64 + 0x20#64 by bv_omega,
    show s0.sp - 96#64 + 0x18#64 + 16#64 = s0.sp - 96#64 + 0x28#64 by bv_omega,
    show s0.sp - 96#64 + 0x08#64 + 8#64 = s0.sp - 96#64 + 0x10#64 by bv_omega]
  exact Entails.of_eq (by ac_rfl)

/-- Back to the 48 bytes of locals. -/
theorem gcs_region {m : Memory} {s0 : State} {g : OneG} {F : SepProp}
    (h : m ⊨ GCS s0 g ∗ F) : m ⊨ memRegion (s0.sp - 96#64) 48 ∗ F := by
  unfold GCS bytesIn at h
  simp only [if_false, Bool.false_eq_true, sepConj_assoc] at h
  have l1 : (g.io.iovecBytes).length = 24 := by simp [IoBuf.iovecBytes, leN_length]
  have l2 : ((chunkOf g).ivecBytes).length = 16 := by simp [AadChunk.ivecBytes, leN_length]
  have l3 : ((([1#64] : List (BitVec 64)).flatMap fun v => leN 8 v.toNat)).length = 8 := by
    simp [leN_length]
  unfold wordsAt at h
  have h1 := ChachaPolyPubfam.sat_bytes_region 8 l3 h
  have h2 := ChachaPolyPubfam.sat_bytes_region 16 l2 (Satisfies.of_eq h1 (by ac_rfl) :
    m ⊨ ((s0.sp - 96#64 + 0x08#64) ↦ₛ (chunkOf g).ivecBytes) ∗ (memRegion (s0.sp - 96#64) 8 ∗
      ((s0.sp - 96#64 + 0x18#64) ↦ₛ g.io.iovecBytes) ∗ F))
  have h3 := ChachaPolyPubfam.sat_bytes_region 24 l1 (Satisfies.of_eq h2 (by ac_rfl) :
    m ⊨ ((s0.sp - 96#64 + 0x18#64) ↦ₛ g.io.iovecBytes) ∗ (memRegion (s0.sp - 96#64) 8 ∗
      memRegion (s0.sp - 96#64 + 0x08#64) 16 ∗ F))
  have h4 := ChachaPolyPubfam.sat_merge (n := 8) (k := 16) (by bv_omega) (by omega) (by omega)
    (Satisfies.of_eq h3 (by ac_rfl) : m ⊨ memRegion (s0.sp - 96#64) 8 ∗
      memRegion (s0.sp - 96#64 + 0x08#64) 16 ∗ (memRegion (s0.sp - 96#64 + 0x18#64) 24 ∗ F))
  exact ChachaPolyPubfam.sat_merge (n := 8 + 16) (k := 24) (by bv_omega) (by omega) (by omega) h4

theorem Bnd_gloc {s0 : State} {a l : BitVec 64} (h : UserSpace.Range (s0.sp - 96#64) 48) :
    ChachaPolyPubfam.B.Bnd (GLoc s0 a l) := by
  have r : ∀ o : Nat, o + 8 ≤ 48 → UserSpace.Range (s0.sp - 96#64 + BitVec.ofNat 64 o) 8 :=
    fun o ho => ChachaPolyPubfam.B.Range_add_ofNat h ho
  have r0 : UserSpace.Range (s0.sp - 96#64) 8 := ChachaPolyPubfam.B.Range_mono h (by omega)
  unfold GLoc
  refine ChachaPolyPubfam.B.Bnd_sep (Bnd_cell r0) (ChachaPolyPubfam.B.Bnd_sep (Bnd_cell (r 8 (by omega)))
    (ChachaPolyPubfam.B.Bnd_sep (Bnd_cell (r 16 (by omega)))
    (ChachaPolyPubfam.B.Bnd_sep (Bnd_cell (r 24 (by omega))) (ChachaPolyPubfam.B.Bnd_sep
    (Bnd_cell (r 32 (by omega))) (Bnd_cell (r 40 (by omega)))))))

/-- A read argument inside the output region, read again from a later memory holding the region,
lies in any list of regions containing the output region. -/
theorem readInside_tr {s s' : State} {out a : BitVec 64} {o bs : List (BitVec 8)} {F F' : SepProp}
    (h : s.mem ⊨ (out ↦ₛ o) ∗ F) (h' : s'.mem ⊨ (out ↦ₛ o) ∗ F')
    (hr : ReadInside s a bs [(out, o.length)]) (rs : List (BitVec 64 × Nat))
    (hin : (out, o.length) ∈ rs) : ReadInside s' a bs rs := by
  obtain ⟨h1, h2⟩ := hr
  have hin' : ∀ i, i < bs.length → InRegion out o.length (a + BitVec.ofNat 64 i) := by
    intro i hi
    obtain ⟨r, hr, hx⟩ := h2 i hi
    simp only [List.mem_singleton] at hr
    subst hr; exact hx
  refine ⟨?_, fun i hi => ⟨_, hin, hin' i hi⟩⟩
  rw [← readBytes_transfer h h' bs.length a hin']; exact h1

/-! # Part F: `EVP_AEAD_CTX_open_gather` — the call of `EVP_AEAD_CTX_openv_detached` -/
theorem gshape (g : OneG) : (vgG g).InsideShape := fun _ => ⟨rfl, rfl⟩

theorem iovecsPre_one (v : IoBuf) :
    iovecsPre [v] = ⌜v.o.length = v.x.length ∧ v.chk = v.x.length⌝ ∗ v.pre := by
  simp only [iovecsPre, List.map, sepAll]

theorem iovecsPost_one (v : IoBuf) (y : List (BitVec 8)) : iovecsPost [v] [y] = v.post y := by
  simp only [iovecsPost, List.zip_cons_cons, List.zip_nil_right, List.map, sepAll]

theorem cutLike_one (v : IoBuf) (ct : List (BitVec 8)) : cutLike [v] ct = [ct.take v.x.length] := by
  simp [cutLike]

theorem extra_nil_own (g : VecG) : Extra.own g ((false, []) : Extra) = SepProp.emp := rfl

theorem gent_core {k : Kind} {env : LibEnv} {g : OneG} {s0 s' : State}
    (hsp : s'.sp = s0.sp - 96#64)
    (h0 : s'.readReg64 .x0 = s0.readReg64 .x0) (h1 : s'.readReg64 .x1 = s0.sp - 96#64 + 0x18#64)
    (h2 : s'.readReg64 .x2 = 1#64) (h3 : s'.readReg64 .x3 = s0.readReg64 .x2)
    (h4 : s'.readReg64 .x4 = s0.readReg64 .x3) (h5 : s'.readReg64 .x5 = g.xAddr)
    (h6 : s'.readReg64 .x6 = s0.readReg64 .x7) (h7 : s'.readReg64 .x7 = s0.sp - 96#64 + 0x08#64)
    (hp : GPure k env g s0) (hok : g.io.Ok)
    (hT : ∀ a bs (rs : List (BitVec 64 × Nat)), (g.io.out, g.io.o.length) ∈ rs →
      ReadInside s0 a bs g.outRegion → ReadInside s' a bs rs) :
    GW env g s0 ∗ GCS s0 g ∗ memRegion (s0.sp - 5584#64) 5488 ⊢
      (openvDetCoreSpec k cpu env).pre ((g.ctx, vgG g), ((false, []) : Extra)) s' ∗ Lent env.pl := by
  obtain ⟨hctx, hinp, hout, hn, hchk, hol, hnl, hxa, hxl⟩ := hp
  have hψ : g.io.o.length = g.io.x.length ∧ g.io.chk = g.io.x.length := ⟨hol, hchk⟩
  have hfr : fr "EVP_AEAD_CTX_openv_detached" = 5488 := rfl
  simp only [openvDetCoreSpec, Spec.allowOomWhen, vgG_vs, vgG_as, vgG_nonceAt, vgG_nonce, vgG_tagBuf,
    vgG_roT, vgG_q, vgG_roI, vgG_roA, iovecsPre_one, aadPre, List.map, sepAll, arraysPre,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_singleton, extra_nil_own,
    emp_sepConj]
  refine ent_pure_r ⟨hctx, by rw [h2]; rfl, by rw [h4]; exact hnl, by rw [h6]; exact hxl,
    gshape g, fun h => absurd h (by decide)⟩ ?_
  rw [ioPre_eq, pure_sepConj_eq _ hψ, pure_sepConj_eq _ hok]
  simp only [h0, h1, h3, h5, h7, hsp, hfr, frame, stackFrame, chunkOf]
  rw [show s0.sp - 96#64 - BitVec.ofNat 64 5488 = s0.sp - 5584#64 by bv_omega]
  unfold GW GCS
  have hA : argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x2) g.nonce ⊢
      argPre g.nonceAt s' (Extra.regions (vgG g) ((false, []) : Extra))
        (s0.readReg64 .x2) g.nonce :=
    argPre_tr _ _ _ _ _ _ _ fun _ h => hT _ _ _ (by simp [Extra.regions, Extra.tlen]) h
  have hB : argPre g.adAt s0 g.outRegion g.adAddr g.ad ⊢
      argPre g.adAt s' (Extra.regions (vgG g) ((false, []) : Extra))
        g.adAddr g.ad :=
    argPre_tr _ _ _ _ _ _ _ fun _ h => hT _ _ _ (by simp [Extra.regions, Extra.tlen]) h
  refine Entails.trans (Entails.of_eq (Q := (argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x2) g.nonce ∗
      argPre g.adAt s0 g.outRegion g.adAddr g.ad) ∗
      (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ ioSp g.io ∗ bytesIn (roOf g.xAt) g.xAddr g.xs ∗
      libState repC env g.q ∗ Lent env.pl ∗ wordsAt (s0.sp - 96#64) [1#64] ∗
      bytesIn false (s0.sp - 96#64 + 0x18#64) g.io.iovecBytes ∗
      bytesIn false (s0.sp - 96#64 + 0x08#64) (chunkOf g).ivecBytes ∗
      memRegion (s0.sp - 5584#64) 5488)) (by ac_rfl))
    (Entails.trans (sepConj_mono (sepConj_mono hA hB) (Entails.refl _))
      (Entails.of_eq (by simp only [chunkOf]; ac_rfl)))

theorem gpathCore {k : Kind} {env : LibEnv} (hE : EnvOk cpu env ex) {g : OneG} {s0 : State}
    {R : SepProp} (hrun : s0.status = .Running) (hal : s0.sp &&& 0b1111#64 = 0#64)
    (hp : GPure k env g s0) (hok : g.io.Ok) (hnov : g.io.mode ≠ .overlap)
    (hRng : UserSpace.Range (s0.sp - 5584#64) 5584) (had : g.ad.length < 2 ^ 64)
    (hxs : g.xAt = .inside → g.xs = [])
    (hRI : ∀ (s' : State) (F' : SepProp), (s'.mem ⊨ (g.io.out ↦ₛ g.io.o) ∗ F') →
      ∀ a bs (rs : List (BitVec 64 × Nat)), (g.io.out, g.io.o.length) ∈ rs →
        ReadInside s0 a bs g.outRegion → ReadInside s' a bs rs)
    {r : BitVec 5 → BitVec 64} {M : Memory} (hcr : GRegs s0 r) (hC : (P env.pl ex).CodeLoaded M)
    (hM : M ⊨ GLoc s0 g.adAddr (BitVec.ofNat 64 g.ad.length) ∗ GSv s0 ∗ (s0.sp ↦₆₄ g.adAddr) ∗
      ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗
      (memRegion (s0.sp - 5584#64) 5488 ∗ UserSpace.within (GW env g s0) ∗ R)) :
    Reach cpu (P env.pl ex) (St env.pl s0 9008 r (s0.sp - 96#64) s0.pstate M s0.vregs.regs)
      (Outcome env.pl (gatherS k cpu env) g R s0) := by
  have S := sl_gather
  have hP := placeable hE
  have hal1 : (s0.sp - 96#64) &&& 0b1111#64 = 0#64 := align_sub _ 96 (by decide) (by decide) hal
  obtain ⟨hctx, hinp, hout, hn, hchk, hol, hnl, hxa, hxl⟩ := hp
  have hp : GPure k env g s0 := ⟨hctx, hinp, hout, hn, hchk, hol, hnl, hxa, hxl⟩
  refine go_call hP hrun hC S 22 9008 0x1e60 "EVP_AEAD_CTX_openv_detached" (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  -- ranges
  have hRb : UserSpace.Range (s0.sp - 96#64) 48 := by
    have := ChachaPolyPubfam.B.Range_add_ofNat (o := 5488) (k := 48) hRng (by omega)
    rwa [show s0.sp - 5584#64 + BitVec.ofNat 64 5488 = s0.sp - 96#64 by bv_omega] at this
  have hRf : UserSpace.Range (s0.sp - 5584#64) 5488 := ChachaPolyPubfam.B.Range_mono hRng (by omega)
  -- the output region in `M`
  have hW' := ChachaPolyPubfam.B.unwithin (sat_right (sat_right (sat_right (sat_right (sat_right hM)))))
  unfold GW at hW'
  obtain ⟨F', hOut⟩ := sat_out hok (Satisfies.of_eq hW' (by ac_rfl) : M ⊨ ioSp g.io ∗
    (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
    argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x2) g.nonce ∗ bytesIn (roOf g.xAt) g.xAddr g.xs ∗
    argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗ libState repC env g.q ∗ Lent env.pl ∗ R))
  -- the precondition of the call
  have n1 : M ⊨ GLoc s0 g.adAddr (BitVec.ofNat 64 g.ad.length) ∗ (memRegion (s0.sp - 5584#64) 5488 ∗
      (UserSpace.within (GW env g s0) ∗ ((s0.sp ↦₆₄ g.adAddr) ∗
      ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ GSv s0 ∗ R))) := Satisfies.of_eq hM (by ac_rfl)
  have n2 := ChachaPolyPubfam.B.within_pre (Bnd_gloc hRb) n1
  have n3 := ChachaPolyPubfam.B.within_pre (ChachaPolyPubfam.B.Bnd_memRegion _ _ hRf)
    (Satisfies.of_eq n2 (by ac_rfl) : M ⊨ memRegion (s0.sp - 5584#64) 5488 ∗
      (UserSpace.within (GLoc s0 g.adAddr (BitVec.ofNat 64 g.ad.length)) ∗ (UserSpace.within (GW env g s0) ∗
      ((s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ GSv s0 ∗ R))))
  have hout1 : g.io.out = s0.regs.regs 1#5 := by rw [hout, rr s0 1#5]
  have hinp1 : g.io.inp = s0.regs.regs 4#5 := by rw [hinp, rr s0 4#5]
  have hn5 : (s0.regs.regs 5#5).toNat = g.io.x.length := by rw [← rr s0 5#5]; exact hn
  have n4 := within_mono' (Satisfies.of_eq n3 (by ac_rfl) :
    M ⊨ UserSpace.within (GLoc s0 g.adAddr (BitVec.ofNat 64 g.ad.length)) ∗
      (UserSpace.within (memRegion (s0.sp - 5584#64) 5488) ∗ UserSpace.within (GW env g s0) ∗
      ((s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ GSv s0 ∗ R)))
    (gloc_cs hout1 hinp1 hn5)
  have n6 := within_merge' n4
  have n7 := within_merge' (Satisfies.of_eq n6 (by ac_rfl) :
    M ⊨ UserSpace.within (GW env g s0) ∗
      UserSpace.within (GCS s0 g ∗ memRegion (s0.sp - 5584#64) 5488) ∗
      ((s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ GSv s0 ∗ R))
  -- the registers of the call
  set s' := mkS s0 (A env.pl 0x1e60) (upd r 30#5 (A env.pl (9008 + 4))) (s0.sp - 96#64)
    s0.pstate M s0.vregs.regs with hs'
  have g0 : s'.readReg64 .x0 = s0.readReg64 .x0 := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x0, rr s0 0#5]
  have g1 : s'.readReg64 .x1 = s0.sp - 96#64 + 0x18#64 := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x1]
  have g2 : s'.readReg64 .x2 = 1#64 := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x2]
  have g3 : s'.readReg64 .x3 = s0.readReg64 .x2 := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x3, rr s0 2#5]
  have g4 : s'.readReg64 .x4 = s0.readReg64 .x3 := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x4, rr s0 3#5]
  have g5 : s'.readReg64 .x5 = g.xAddr := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x5, ← rr s0 6#5, hxa]
  have g6 : s'.readReg64 .x6 = s0.readReg64 .x7 := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x6, rr s0 7#5]
  have g7 : s'.readReg64 .x7 = s0.sp - 96#64 + 0x08#64 := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x7]
  have hT : ∀ a bs (rs : List (BitVec 64 × Nat)), (g.io.out, g.io.o.length) ∈ rs →
      ReadInside s0 a bs g.outRegion → ReadInside s' a bs rs :=
    fun a bs rs hin h => hRI s' F' hOut a bs rs hin h
  have hnl64 : g.io.x.length < 2 ^ 64 := by rw [← hn]; exact (s0.readReg64 .x5).isLt
  have herrEq : ctxOpenvDetErr k g.ctx (vgG g) = ctxGatherErr k g := gerrEq k g hnov hnl64 had
  have n8 := within_mono' n7 (gent_core (k := k) (cpu := cpu) rfl g0 g1 g2 g3 g4 g5 g6 g7 hp hok hT)
  refine call_codeOk_gen ((g.ctx, vgG g), ((false, []) : Extra)) (openvDetCore_ok k).2 hE (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fnAddr_of (by unfold bsslAeadText; decide +kernel)).symm _ hrun hal1 hC n8
    (fun sf hret hpost => ?_) (fun sf hs hsf => ?_)
  rotate_left
  · have h' := hsf
    simp only [openvDetCoreSpec, Spec.allowOomWhen] at h'
    rw [sat_pure_sep] at h'
    obtain ⟨⟨hq, hsome⟩, hF⟩ := h'
    rw [herrEq] at hsome
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hsome
    exact goom_err he hq hs (sat_right (sat_right (sat_right hF)))
  have gsp : s'.sp = s0.sp - 96#64 := rfl
  have hpost' : sf.mem ⊨ (openvDetCoreSpec k cpu env).post ((g.ctx, vgG g), ((false, []) : Extra)) s' sf ∗
      Lent env.pl ∗ ((s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗
      GSv s0 ∗ R) := hpost
  have hfr : fr "EVP_AEAD_CTX_openv_detached" = 5488 := rfl
  simp only [openvDetCoreSpec, Spec.allowOomWhen, herrEq, g0, g1, g3, g5, g7, gsp, hfr, frame,
    stackFrame, vgG_vs, vgG_as, vgG_roI, vgG_roA, vgG_nonceAt, vgG_nonce, vgG_tagBuf, vgG_roT,
    vgG_q, List.length_singleton, aadPost, List.map, sepAll, arraysPre, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, chunkOf, extra_nil_own, emp_sepConj, cutLike_one,
    zerosLike, iovecsPost_one] at hpost'
  rw [show s0.sp - 96#64 - BitVec.ofNat 64 5488 = s0.sp - 5584#64 by bv_omega] at hpost'
  have hs : sf = mkS sf (A env.pl 9012) sf.regs.regs (s0.sp - 96#64) sf.pstate sf.mem sf.vregs.regs := by
    conv => lhs; rw [← mkS_self sf]
    rw [hret.pc, hret.sp, upd_same]
  refine Reach.congr hs.symm ?_
  have hk : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → sf.regs.regs j = r j := by
    intro j h1 h2; rw [hret.kept j h1 h2]; exact upd_hi h1 h2
  have hkr : ∀ j : BitVec 5, 22 ≤ j.toNat → j.toNat < 29 → sf.regs.regs j = s0.regs.regs j :=
    fun j h1 h2 => by rw [hk j (by omega) (by omega), hcr.kept j h1 h2]
  rcases hce : ctxGatherErr k g with _ | e <;> simp only [hce] at hpost'
  · -- success
    simp only [sepConj_assoc, sep_pure_comm] at hpost'
    rw [sat_pure_sep] at hpost'
    obtain ⟨hx0, hpost'⟩ := hpost'
    have hcl := stream_length k g.ctx.key g.nonce g.io.x
    have hin : inputs [g.io] = g.io.x := by simp [inputs]
    rw [hin, List.take_of_length_le (by omega)] at hpost'
    have h0 : (sf.regs.regs 0#5).truncate 32 ≠ 0#32 := by
      rw [readReg32_x0] at hx0; rw [hx0]; decide
    set pt := k.stream g.ctx.key g.nonce g.io.x with hpt
    set G : SepProp := GCS s0 g ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPost g.adAt g.adAddr g.ad ∗ argPost g.nonceAt (s0.readReg64 .x2) g.nonce ∗
      bytesIn (roOf g.xAt) g.xAddr g.xs ∗ memRegion (s0.sp - 5584#64) 5488 ∗ g.io.post pt ∗
      libState repC env g.q ∗ Lent env.pl ∗ (s0.sp ↦₆₄ g.adAddr) ∗
      ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ R with hG
    have q1 : sf.mem ⊨ GSv s0 ∗ G := Satisfies.of_eq hpost' (by rw [hG]; simp only [GCS, chunkOf]; ac_rfl)
    refine Reach.mono (gok (gatherS k cpu env) g R G hP hret.running hret.code hal h0
      (by rw [hk 21#5 (by decide) (by decide), hcr.x21]) q1 hkr (fun j h1 h2 => hret.vkept j h1 h2)
      (fun sf' hx0' hs' => ?_)) (fun _ hd => outcome_of_done hd)
    refine gpost_ok hce hx0' ?_
    rw [hG] at hs'
    have r1 := gcs_region (Satisfies.of_eq hs' (by ac_rfl) : sf'.mem ⊨ GCS s0 g ∗
      (memRegion (s0.sp - 48#64) 48 ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPost g.adAt g.adAddr g.ad ∗ argPost g.nonceAt (s0.readReg64 .x2) g.nonce ∗
      bytesIn (roOf g.xAt) g.xAddr g.xs ∗ memRegion (s0.sp - 5584#64) 5488 ∗ g.io.post pt ∗
      libState repC env g.q ∗ Lent env.pl ∗ (s0.sp ↦₆₄ g.adAddr) ∗
      ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ R))
    have r3 := sat_sep_mono (Satisfies.of_eq r1 (by ac_rfl) : sf'.mem ⊨ bytesIn (roOf g.xAt) g.xAddr g.xs ∗
      (memRegion (s0.sp - 96#64) 48 ∗ memRegion (s0.sp - 48#64) 48 ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPost g.adAt g.adAddr g.ad ∗ argPost g.nonceAt (s0.readReg64 .x2) g.nonce ∗
      memRegion (s0.sp - 5584#64) 5488 ∗ g.io.post pt ∗
      libState repC env g.q ∗ Lent env.pl ∗ (s0.sp ↦₆₄ g.adAddr) ∗
      ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ R)) (tag_post _ _ _ hxs)
    have r4 : sf'.mem ⊨ memRegion (s0.sp - 5584#64) 5488 ∗ memRegion (s0.sp - 96#64) 48 ∗
        memRegion (s0.sp - 48#64) 48 ∗ (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
        argPost g.nonceAt (s0.readReg64 .x2) g.nonce ∗ argPost g.xAt g.xAddr g.xs ∗
        ((s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length)) ∗
        argPost g.adAt g.adAddr g.ad ∗ g.io.post pt ∗ libState repC env g.q ∗ Lent env.pl ∗ R) :=
      Satisfies.of_eq r3 (by ac_rfl)
    rw [← wordsAt2] at r4
    exact gframe_merge r4
  · -- failure
    simp only [sepConj_assoc, sep_pure_comm] at hpost'
    rw [sat_pure_sep] at hpost'
    obtain ⟨hx0, hpost'⟩ := hpost'
    rw [readReg32_x0] at hx0
    rw [hol] at hpost'
    set n := g.io.x.length with hnd
    obtain ⟨Rest, hs1, hj1⟩ := post_split g.io hok (zeros n) (by simp [zeros, hol]) n (by simp [zeros])
    have q1 : sf.mem ⊨ g.io.post (zeros n) ∗ (GCS s0 g ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
        argPost g.adAt g.adAddr g.ad ∗ argPost g.nonceAt (s0.readReg64 .x2) g.nonce ∗
        bytesIn (roOf g.xAt) g.xAddr g.xs ∗ memRegion (s0.sp - 5584#64) 5488 ∗
        libPushed repC env g.q e ∗ Lent env.pl ∗ (s0.sp ↦₆₄ g.adAddr) ∗
        ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ GSv s0 ∗ R) :=
      Satisfies.of_eq hpost' (by simp only [GCS, chunkOf]; ac_rfl)
    have q2 := sat_sep_mono q1 hs1
    rw [sepConj_assoc, List.take_of_length_le (by simp [zeros])] at q2
    have q3 := ChachaPolyPubfam.sat_bytes_region n (by simp [zeros]) q2
    set G : SepProp := Rest ∗ GCS s0 g ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
        argPost g.adAt g.adAddr g.ad ∗ argPost g.nonceAt (s0.readReg64 .x2) g.nonce ∗
        bytesIn (roOf g.xAt) g.xAddr g.xs ∗ libPushed repC env g.q e ∗ Lent env.pl ∗
        (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ R with hG
    have q4 : sf.mem ⊨ memRegion g.io.out n ∗ GSv s0 ∗ memRegion (s0.sp - 5584#64) 5488 ∗ G :=
      Satisfies.of_eq q3 (by rw [hG]; ac_rfl)
    refine Reach.mono (gfail (gatherS k cpu env) g R G hE hret.running hret.code hal g.io.out n hx0
      (by rw [hk 19#5 (by decide) (by decide), hcr.x19]; exact hn5)
      (by rw [hk 20#5 (by decide) (by decide), hcr.x20, hout1]) q4 hkr
      (fun j h1 h2 => hret.vkept j h1 h2) (fun sf' hx0' hs' => ?_)) (fun _ hd => outcome_of_done hd)
    refine gpost_err hce hx0' ?_
    rw [hG] at hs'
    have r1 := sat_sep_mono (Satisfies.of_eq hs' (by ac_rfl) : sf'.mem ⊨ ((g.io.out ↦ₛ zeros n) ∗ Rest) ∗
      (memRegion (s0.sp - 48#64) 48 ∗ memRegion (s0.sp - 5584#64) 5488 ∗ GCS s0 g ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPost g.adAt g.adAddr g.ad ∗ argPost g.nonceAt (s0.readReg64 .x2) g.nonce ∗
      bytesIn (roOf g.xAt) g.xAddr g.xs ∗ libPushed repC env g.q e ∗ Lent env.pl ∗
      (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ R))
      (hj1 (zeros n) (by simp [zeros]))
    rw [List.drop_eq_nil_of_le (by simp [zeros]), List.append_nil] at r1
    have r2 := gcs_region (Satisfies.of_eq r1 (by ac_rfl) : sf'.mem ⊨ GCS s0 g ∗
      (g.io.post (zeros n) ∗ memRegion (s0.sp - 48#64) 48 ∗ memRegion (s0.sp - 5584#64) 5488 ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPost g.adAt g.adAddr g.ad ∗ argPost g.nonceAt (s0.readReg64 .x2) g.nonce ∗
      bytesIn (roOf g.xAt) g.xAddr g.xs ∗ libPushed repC env g.q e ∗ Lent env.pl ∗
      (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ R))
    have r3 := sat_sep_mono (Satisfies.of_eq r2 (by ac_rfl) : sf'.mem ⊨ bytesIn (roOf g.xAt) g.xAddr g.xs ∗
      (memRegion (s0.sp - 96#64) 48 ∗ g.io.post (zeros n) ∗ memRegion (s0.sp - 48#64) 48 ∗
      memRegion (s0.sp - 5584#64) 5488 ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPost g.adAt g.adAddr g.ad ∗ argPost g.nonceAt (s0.readReg64 .x2) g.nonce ∗
      libPushed repC env g.q e ∗ Lent env.pl ∗
      (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ R)) (tag_post _ _ _ hxs)
    have r4 : sf'.mem ⊨ memRegion (s0.sp - 5584#64) 5488 ∗ memRegion (s0.sp - 96#64) 48 ∗
        memRegion (s0.sp - 48#64) 48 ∗ (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
        argPost g.nonceAt (s0.readReg64 .x2) g.nonce ∗ argPost g.xAt g.xAddr g.xs ∗
        ((s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length)) ∗
        argPost g.adAt g.adAddr g.ad ∗ g.io.post (zeros n) ∗ libPushed repC env g.q e ∗ Lent env.pl ∗ R) :=
      Satisfies.of_eq r3 (by ac_rfl)
    rw [← wordsAt2] at r4
    exact gframe_merge r4

/-! # Part F: `EVP_AEAD_CTX_open_gather` — an overlapping iovec, the call of
`EVP_AEAD_CTX_openv_detached` under `openvDetOverlapSpec` -/
/-- The clauses of `GW` the overlapping call does not touch, as they are after the call. -/
def GJ (g : OneG) (s0 : State) : SepProp :=
  bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ argPost g.nonceAt (s0.readReg64 .x2) g.nonce ∗
    bytesIn (roOf g.xAt) g.xAddr g.xs ∗ argPost g.adAt g.adAddr g.ad

theorem gent_ov {env : LibEnv} {g : OneG} {s0 s' : State} {k : Kind}
    (hsp : s'.sp = s0.sp - 96#64) (h1 : s'.readReg64 .x1 = s0.sp - 96#64 + 0x18#64)
    (h2 : s'.readReg64 .x2 = 1#64) (h7 : s'.readReg64 .x7 = s0.sp - 96#64 + 0x08#64)
    (hp : GPure k env g s0) (hok : g.io.Ok) (hov : g.io.mode = .overlap) :
    GW env g s0 ∗ GCS s0 g ∗ memRegion (s0.sp - 5584#64) 5488 ⊢
      ((openvDetOverlapSpec cpu env).pre (ovG g) s' ∗ Lent env.pl) ∗ GJ g s0 := by
  obtain ⟨-, -, -, -, hchk, hol, -, -, -⟩ := hp
  have hok' := hok
  simp only [IoBuf.Ok, hov] at hok'
  obtain ⟨hne, hbi, hbo, hie, hoe, -, -, hmeet⟩ := hok'
  have hfr : fr "EVP_AEAD_CTX_openv_detached" = 5488 := rfl
  simp only [openvDetOverlapSpec, Spec.allowOomWhen]
  rw [ovG_iovec, ovG_ivec]
  simp only [sepConj_assoc]
  refine Entails.trans ?_ (Entails.of_eq (sepConj_assoc _ _ _))
  rw [hchk] at hmeet
  rw [hol] at hoe
  apply ent_pure_r
  · exact ⟨by rw [h2]; rfl, hne, hmeet, hbi, hbo, hie, hoe⟩
  simp only [h1, h7, hsp, hfr, frame, stackFrame]
  rw [show s0.sp - 96#64 - BitVec.ofNat 64 5488 = s0.sp - 5584#64 by bv_omega]
  unfold GW GCS GJ
  simp only [ioSp, hov]
  refine Entails.trans (Entails.of_eq (Q := (argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x2) g.nonce ∗
      argPre g.adAt s0 g.outRegion g.adAddr g.ad) ∗
      (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ (g.io.base ↦ₛ g.io.buf) ∗
      bytesIn (roOf g.xAt) g.xAddr g.xs ∗
      libState repC env g.q ∗ Lent env.pl ∗ wordsAt (s0.sp - 96#64) [1#64] ∗
      bytesIn false (s0.sp - 96#64 + 0x18#64) g.io.iovecBytes ∗
      bytesIn false (s0.sp - 96#64 + 0x08#64) (chunkOf g).ivecBytes ∗
      memRegion (s0.sp - 5584#64) 5488)) (by ac_rfl))
    (Entails.trans (sepConj_mono (sepConj_mono (argPre_post _ _ _ _ _) (argPre_post _ _ _ _ _))
      (Entails.refl _)) (Entails.of_eq (by simp only [ovG, chunkOf]; ac_rfl)))

theorem gerr_ov (k : Kind) (g : OneG) (hov : g.io.mode = .overlap) (s : State)
    (h6 : (s.readReg64 .x6).toNat = g.xs.length) : ctxGatherErr k g = some (OvO.err s) := by
  unfold ctxGatherErr OvO.err
  rw [h6]
  by_cases h : 320 < g.xs.length <;> simp [h, hov]

theorem gpathOv {k : Kind} {env : LibEnv} (hE : EnvOk cpu env ex) {g : OneG} {s0 : State}
    {R : SepProp} (hrun : s0.status = .Running) (hal : s0.sp &&& 0b1111#64 = 0#64)
    (hp : GPure k env g s0) (hok : g.io.Ok) (hov : g.io.mode = .overlap)
    (hRng : UserSpace.Range (s0.sp - 5584#64) 5584) (had : g.ad.length < 2 ^ 64)
    (hxs : g.xAt = .inside → g.xs = [])
    {r : BitVec 5 → BitVec 64} {M : Memory} (hcr : GRegs s0 r) (hC : (P env.pl ex).CodeLoaded M)
    (hM : M ⊨ GLoc s0 g.adAddr (BitVec.ofNat 64 g.ad.length) ∗ GSv s0 ∗ (s0.sp ↦₆₄ g.adAddr) ∗
      ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗
      (memRegion (s0.sp - 5584#64) 5488 ∗ UserSpace.within (GW env g s0) ∗ R)) :
    Reach cpu (P env.pl ex) (St env.pl s0 9008 r (s0.sp - 96#64) s0.pstate M s0.vregs.regs)
      (Outcome env.pl (gatherS k cpu env) g R s0) := by
  have S := sl_gather
  have hP := placeable hE
  have hal1 : (s0.sp - 96#64) &&& 0b1111#64 = 0#64 := align_sub _ 96 (by decide) (by decide) hal
  obtain ⟨hctx, hinp, hout, hn, hchk, hol, hnl, hxa, hxl⟩ := hp
  have hp : GPure k env g s0 := ⟨hctx, hinp, hout, hn, hchk, hol, hnl, hxa, hxl⟩
  refine go_call hP hrun hC S 22 9008 0x1e60 "EVP_AEAD_CTX_openv_detached" (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  -- ranges
  have hRb : UserSpace.Range (s0.sp - 96#64) 48 := by
    have := ChachaPolyPubfam.B.Range_add_ofNat (o := 5488) (k := 48) hRng (by omega)
    rwa [show s0.sp - 5584#64 + BitVec.ofNat 64 5488 = s0.sp - 96#64 by bv_omega] at this
  have hRf : UserSpace.Range (s0.sp - 5584#64) 5488 := ChachaPolyPubfam.B.Range_mono hRng (by omega)
  -- the output region in `M`
  have hW' := ChachaPolyPubfam.B.unwithin (sat_right (sat_right (sat_right (sat_right (sat_right hM)))))
  unfold GW at hW'
  obtain ⟨F', hOut⟩ := sat_out hok (Satisfies.of_eq hW' (by ac_rfl) : M ⊨ ioSp g.io ∗
    (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
    argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x2) g.nonce ∗ bytesIn (roOf g.xAt) g.xAddr g.xs ∗
    argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗ libState repC env g.q ∗ Lent env.pl ∗ R))
  -- the precondition of the call
  have n1 : M ⊨ GLoc s0 g.adAddr (BitVec.ofNat 64 g.ad.length) ∗ (memRegion (s0.sp - 5584#64) 5488 ∗
      (UserSpace.within (GW env g s0) ∗ ((s0.sp ↦₆₄ g.adAddr) ∗
      ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ GSv s0 ∗ R))) := Satisfies.of_eq hM (by ac_rfl)
  have n2 := ChachaPolyPubfam.B.within_pre (Bnd_gloc hRb) n1
  have n3 := ChachaPolyPubfam.B.within_pre (ChachaPolyPubfam.B.Bnd_memRegion _ _ hRf)
    (Satisfies.of_eq n2 (by ac_rfl) : M ⊨ memRegion (s0.sp - 5584#64) 5488 ∗
      (UserSpace.within (GLoc s0 g.adAddr (BitVec.ofNat 64 g.ad.length)) ∗ (UserSpace.within (GW env g s0) ∗
      ((s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ GSv s0 ∗ R))))
  have hout1 : g.io.out = s0.regs.regs 1#5 := by rw [hout, rr s0 1#5]
  have hinp1 : g.io.inp = s0.regs.regs 4#5 := by rw [hinp, rr s0 4#5]
  have hn5 : (s0.regs.regs 5#5).toNat = g.io.x.length := by rw [← rr s0 5#5]; exact hn
  have n4 := within_mono' (Satisfies.of_eq n3 (by ac_rfl) :
    M ⊨ UserSpace.within (GLoc s0 g.adAddr (BitVec.ofNat 64 g.ad.length)) ∗
      (UserSpace.within (memRegion (s0.sp - 5584#64) 5488) ∗ UserSpace.within (GW env g s0) ∗
      ((s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ GSv s0 ∗ R)))
    (gloc_cs hout1 hinp1 hn5)
  have n6 := within_merge' n4
  have n7 := within_merge' (Satisfies.of_eq n6 (by ac_rfl) :
    M ⊨ UserSpace.within (GW env g s0) ∗
      UserSpace.within (GCS s0 g ∗ memRegion (s0.sp - 5584#64) 5488) ∗
      ((s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ GSv s0 ∗ R))
  -- the registers of the call
  set s' := mkS s0 (A env.pl 0x1e60) (upd r 30#5 (A env.pl (9008 + 4))) (s0.sp - 96#64)
    s0.pstate M s0.vregs.regs with hs'
  have g0 : s'.readReg64 .x0 = s0.readReg64 .x0 := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x0, rr s0 0#5]
  have g1 : s'.readReg64 .x1 = s0.sp - 96#64 + 0x18#64 := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x1]
  have g2 : s'.readReg64 .x2 = 1#64 := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x2]
  have g3 : s'.readReg64 .x3 = s0.readReg64 .x2 := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x3, rr s0 2#5]
  have g4 : s'.readReg64 .x4 = s0.readReg64 .x3 := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x4, rr s0 3#5]
  have g5 : s'.readReg64 .x5 = g.xAddr := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x5, ← rr s0 6#5, hxa]
  have g6 : s'.readReg64 .x6 = s0.readReg64 .x7 := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x6, rr s0 7#5]
  have g7 : s'.readReg64 .x7 = s0.sp - 96#64 + 0x08#64 := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x7]
  have hxl6 : (s'.readReg64 .x6).toNat = g.xs.length := by rw [g6]; exact hxl
  have he := gerr_ov k g hov s' hxl6
  have n8 := within_mono' n7 (gent_ov (k := k) (cpu := cpu) rfl g1 g2 g7 hp hok hov)
  have n9 := ChachaPolyPubfam.B.within_split' n8
  refine call_codeOk_gen (ovG g) openvDetOverlap_ok.2 hE (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fnAddr_of (by unfold bsslAeadText; decide +kernel)).symm _ hrun hal1 hC n9
    (fun sf hret hpost => ?_) (fun sf hs hsf => ?_)
  rotate_left
  · have h' := hsf
    simp only [openvDetOverlapSpec, Spec.allowOomWhen] at h'
    rw [sat_pure_sep] at h'
    obtain ⟨hq, hF⟩ := h'
    exact goom_err he hq hs (sat_right (sat_right (sat_right (sat_right hF))))
  have gsp : s'.sp = s0.sp - 96#64 := rfl
  have hfr : fr "EVP_AEAD_CTX_openv_detached" = 5488 := rfl
  have hpost' : sf.mem ⊨ (openvDetOverlapSpec cpu env).post (ovG g) s' sf ∗ Lent env.pl ∗
      (UserSpace.within (GJ g s0) ∗ ((s0.sp ↦₆₄ g.adAddr) ∗
      ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ GSv s0 ∗ R)) := hpost
  have o1 : (ovG g).roI = false := rfl
  have o2 : (ovG g).roA = false := rfl
  have o3 : (ovG g).q = g.q := rfl
  simp only [openvDetOverlapSpec, Spec.allowOomWhen, g1, g7, gsp, hfr, frame, stackFrame,
    ovG_iovec, ovG_ivec, o1, o2, o3] at hpost'
  rw [ovG_post g hov hol] at hpost'
  rw [show s0.sp - 96#64 - BitVec.ofNat 64 5488 = s0.sp - 5584#64 by bv_omega] at hpost'
  have hs : sf = mkS sf (A env.pl 9012) sf.regs.regs (s0.sp - 96#64) sf.pstate sf.mem sf.vregs.regs := by
    conv => lhs; rw [← mkS_self sf]
    rw [hret.pc, hret.sp, upd_same]
  refine Reach.congr hs.symm ?_
  have hk : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → sf.regs.regs j = r j := by
    intro j h1 h2; rw [hret.kept j h1 h2]; exact upd_hi h1 h2
  have hkr : ∀ j : BitVec 5, 22 ≤ j.toNat → j.toNat < 29 → sf.regs.regs j = s0.regs.regs j :=
    fun j h1 h2 => by rw [hk j (by omega) (by omega), hcr.kept j h1 h2]
  set e := OvO.err s' with hee
  simp only [sepConj_assoc] at hpost'
  rw [sat_pure_sep] at hpost'
  obtain ⟨hx0, hpost'⟩ := hpost'
  rw [readReg32_x0] at hx0
  have hpost2 := ChachaPolyPubfam.B.unwithin (Satisfies.of_eq hpost' (by ac_rfl) :
    sf.mem ⊨ UserSpace.within (GJ g s0) ∗ (wordsAt (s0.sp - 96#64) [1#64] ∗
      bytesIn false (s0.sp - 96#64 + 0x18#64) g.io.iovecBytes ∗
      bytesIn false (s0.sp - 96#64 + 0x08#64) (chunkOf g).ivecBytes ∗
      g.io.post (zeros g.io.x.length) ∗ libPushed repC env g.q e ∗
      memRegion (s0.sp - 5584#64) 5488 ∗ Lent env.pl ∗ (s0.sp ↦₆₄ g.adAddr) ∗
      ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ GSv s0 ∗ R))
  unfold GJ at hpost2
  set n := g.io.x.length with hnd
  obtain ⟨Rest, hs1, hj1⟩ := post_split g.io hok (zeros n) (by simp [zeros, hol]) n (by simp [zeros])
  have q1 : sf.mem ⊨ g.io.post (zeros n) ∗ (GCS s0 g ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPost g.adAt g.adAddr g.ad ∗ argPost g.nonceAt (s0.readReg64 .x2) g.nonce ∗
      bytesIn (roOf g.xAt) g.xAddr g.xs ∗ memRegion (s0.sp - 5584#64) 5488 ∗
      libPushed repC env g.q e ∗ Lent env.pl ∗ (s0.sp ↦₆₄ g.adAddr) ∗
      ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ GSv s0 ∗ R) :=
    Satisfies.of_eq hpost2 (by simp only [GCS]; ac_rfl)
  have q2 := sat_sep_mono q1 hs1
  rw [sepConj_assoc, List.take_of_length_le (by simp [zeros])] at q2
  have q3 := ChachaPolyPubfam.sat_bytes_region n (by simp [zeros]) q2
  set G : SepProp := Rest ∗ GCS s0 g ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPost g.adAt g.adAddr g.ad ∗ argPost g.nonceAt (s0.readReg64 .x2) g.nonce ∗
      bytesIn (roOf g.xAt) g.xAddr g.xs ∗ libPushed repC env g.q e ∗ Lent env.pl ∗
      (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ R with hG
  have q4 : sf.mem ⊨ memRegion g.io.out n ∗ GSv s0 ∗ memRegion (s0.sp - 5584#64) 5488 ∗ G :=
    Satisfies.of_eq q3 (by rw [hG]; ac_rfl)
  refine Reach.mono (gfail (gatherS k cpu env) g R G hE hret.running hret.code hal g.io.out n hx0
    (by rw [hk 19#5 (by decide) (by decide), hcr.x19]; exact hn5)
    (by rw [hk 20#5 (by decide) (by decide), hcr.x20, hout1]) q4 hkr
    (fun j h1 h2 => hret.vkept j h1 h2) (fun sf' hx0' hs' => ?_)) (fun _ hd => outcome_of_done hd)
  refine gpost_err he hx0' ?_
  rw [hG] at hs'
  have r1 := sat_sep_mono (Satisfies.of_eq hs' (by ac_rfl) : sf'.mem ⊨ ((g.io.out ↦ₛ zeros n) ∗ Rest) ∗
    (memRegion (s0.sp - 48#64) 48 ∗ memRegion (s0.sp - 5584#64) 5488 ∗ GCS s0 g ∗
    bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
    argPost g.adAt g.adAddr g.ad ∗ argPost g.nonceAt (s0.readReg64 .x2) g.nonce ∗
    bytesIn (roOf g.xAt) g.xAddr g.xs ∗ libPushed repC env g.q e ∗ Lent env.pl ∗
    (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ R))
    (hj1 (zeros n) (by simp [zeros]))
  rw [List.drop_eq_nil_of_le (by simp [zeros]), List.append_nil] at r1
  have r2 := gcs_region (Satisfies.of_eq r1 (by ac_rfl) : sf'.mem ⊨ GCS s0 g ∗
    (g.io.post (zeros n) ∗ memRegion (s0.sp - 48#64) 48 ∗ memRegion (s0.sp - 5584#64) 5488 ∗
    bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
    argPost g.adAt g.adAddr g.ad ∗ argPost g.nonceAt (s0.readReg64 .x2) g.nonce ∗
    bytesIn (roOf g.xAt) g.xAddr g.xs ∗ libPushed repC env g.q e ∗ Lent env.pl ∗
    (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ R))
  have r3 := sat_sep_mono (Satisfies.of_eq r2 (by ac_rfl) : sf'.mem ⊨ bytesIn (roOf g.xAt) g.xAddr g.xs ∗
    (memRegion (s0.sp - 96#64) 48 ∗ g.io.post (zeros n) ∗ memRegion (s0.sp - 48#64) 48 ∗
    memRegion (s0.sp - 5584#64) 5488 ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
    argPost g.adAt g.adAddr g.ad ∗ argPost g.nonceAt (s0.readReg64 .x2) g.nonce ∗
    libPushed repC env g.q e ∗ Lent env.pl ∗
    (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ R)) (tag_post _ _ _ hxs)
  have r4 : sf'.mem ⊨ memRegion (s0.sp - 5584#64) 5488 ∗ memRegion (s0.sp - 96#64) 48 ∗
      memRegion (s0.sp - 48#64) 48 ∗ (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPost g.nonceAt (s0.readReg64 .x2) g.nonce ∗ argPost g.xAt g.xAddr g.xs ∗
      ((s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length)) ∗
      argPost g.adAt g.adAddr g.ad ∗ g.io.post (zeros n) ∗ libPushed repC env g.q e ∗ Lent env.pl ∗ R) :=
    Satisfies.of_eq r3 (by ac_rfl)
  rw [← wordsAt2] at r4
  exact gframe_merge r4

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
/-! # Part F: `EVP_AEAD_CTX_open_gather` (text offset `0x22d8`) -/
/-- Part F. -/
theorem gather_pub (k : Kind) :
    publicOk "EVP_AEAD_CTX_open_gather"
      (ctxOpenGatherSpec (fr "EVP_AEAD_CTX_open_gather") repC k) := by
  refine publicOk_of 0x22d8 (by unfold bsslAeadLib; decide +kernel) (by unfold bsslAeadText; decide +kernel)
    (by unfold bsslAeadText; decide +kernel) (codeOk_of' ?_)
  rintro cpu env ex g R s0 ⟨hE, hpc, hrun, -, hal, hCL⟩ hW
  obtain ⟨hp, hok, hRng, hm⟩ := gentry (k := k) (cpu := cpu) hW
  have hP := placeable hE
  refine Reach.congr (start (off := 8920) hpc).symm ?_
  have hY : s0.mem ⊨ UserSpace.within (GY env g s0) ∗ (memRegion (s0.sp - 5584#64) 5584 ∗ R) :=
    Satisfies.of_eq hm (by ac_rfl)
  have had := gad_lt hp hY
  have hxs := gxs_nil hY
  -- the reads inside the output region
  have hY1 := ChachaPolyPubfam.B.unwithin hY
  unfold GY at hY1
  obtain ⟨F0, hOut0⟩ := sat_out hok (Satisfies.of_eq hY1 (by ac_rfl) : s0.mem ⊨ ioSp g.io ∗
    (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
    argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x2) g.nonce ∗ argPre g.xAt s0 [] g.xAddr g.xs ∗
    wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗
    argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗ libState repC env g.q ∗ Lent env.pl ∗
    (memRegion (s0.sp - 5584#64) 5584 ∗ R)))
  have hRI : ∀ (s' : State) (F' : SepProp), (s'.mem ⊨ (g.io.out ↦ₛ g.io.o) ∗ F') →
      ∀ a bs (rs : List (BitVec 64 × Nat)), (g.io.out, g.io.o.length) ∈ rs →
        ReadInside s0 a bs g.outRegion → ReadInside s' a bs rs :=
    fun s' F' h' a bs rs hin hr => readInside_tr hOut0 h' hr rs hin
  -- the AD words and the frame
  have hm1 := within_mono' hY (GY_W env g s0 hxs)
  have hm2 := ChachaPolyPubfam.B.within_split' hm1
  have hm3 := ChachaPolyPubfam.B.unwithin hm2
  rw [wordsAt2] at hm3
  have hm4 := ChachaPolyPubfam.sat_split 5488 96 (by omega) (Satisfies.of_eq hm3 (by ac_rfl) :
    s0.mem ⊨ memRegion (s0.sp - 5584#64) 5584 ∗ ((s0.sp ↦₆₄ g.adAddr) ∗
      ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ UserSpace.within (GW env g s0) ∗ R))
  rw [show s0.sp - 5584#64 + BitVec.ofNat 64 5488 = s0.sp - 96#64 by bv_omega] at hm4
  refine gfront hP hrun hCL hal (Satisfies.of_eq hm4 (by ac_rfl : _ = memRegion (s0.sp - 96#64) 96 ∗
    (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗
    (memRegion (s0.sp - 5584#64) 5488 ∗ UserSpace.within (GW env g s0) ∗ R)))
    (fun r M hr hC hM => ?_)
  by_cases hov : g.io.mode = .overlap
  · exact gpathOv hE hrun hal hp hok hov hRng had hxs hr hC hM
  · exact gpathCore hE hrun hal hp hok hov hRng had hxs hRI hr hC hM

/-! # Part F: the code of `EVP_AEAD_CTX_open` (text offset `0x1d10`)

Frame of 96 bytes below the entry `sp` (`b = sp - 96`): the AAD array length `1` at `b`, the AAD
chunk `{ad, ad_len}` at `b + 8`, the iovec `{out, in, in_len - tl}` at `b + 0x18`; saved `x29`, `x30` at
`b + 0x30`, `x22`, `x21` at `b + 0x40`, `x20`, `x19` at `b + 0x50`. -/
/-- The 84 words of `EVP_AEAD_CTX_open`. -/
def wOpen : List (BitVec 32) :=
  [0xd10183ff#32, 0xa9037bfd#32, 0x9100c3fd#32, 0x3948e008#32, 0xa94327aa#32, 0xa90457f6#32,
   0xa9054ff4#32, 0xaa0303f4#32, 0xaa0203f3#32, 0xaa0103f5#32, 0xb4000168#32, 0xeb0800f6#32,
   0x54000262#32, 0x90000003#32, 0x91000063#32, 0x528003c0#32, 0x2a1f03e1#32, 0x52800ca2#32,
   0x52802fc4#32, 0x94000000#32, 0x14000033#32, 0xeb07029f#32, 0x54000262#32, 0x90000003#32,
   0x91000063#32, 0x528003c0#32, 0x2a1f03e1#32, 0x52800ce2#32, 0x52803384#32, 0x94000000#32,
   0x14000029#32, 0xeb16029f#32, 0x540002a2#32, 0x90000003#32, 0x91000063#32, 0x528003c0#32,
   0x2a1f03e1#32, 0x52800ce2#32, 0x52803064#32, 0x94000000#32, 0x1400001f#32, 0xa9019bf5#32,
   0x910063e1#32, 0x910023e6#32, 0xf90017e7#32, 0x52800022#32, 0xaa1303e3#32, 0x52800027#32,
   0xa900a7ea#32, 0x52800036#32, 0x94000000#32, 0x36000280#32, 0x1400001a#32, 0xa900a7ea#32,
   0xaa0503e9#32, 0x5280002a#32, 0xa9019bf5#32, 0x910063e1#32, 0x8b1600c5#32, 0x910023e7#32,
   0x52800022#32, 0xaa0403e3#32, 0xaa0903e4#32, 0xaa0803e6#32, 0xf90017f6#32, 0xf90003ea#32,
   0x94000000#32, 0x34000080#32, 0xf9000276#32, 0x52800036#32, 0x14000008#32, 0xb40000b4#32,
   0xaa1503e0#32, 0x2a1f03e1#32, 0xaa1403e2#32, 0x94000000#32, 0x2a1f03f6#32, 0xf900027f#32,
   0x2a1603e0#32, 0xa9454ff4#32, 0xa94457f6#32, 0xa9437bfd#32, 0x910183ff#32, 0xd65f03c0#32]

theorem sl_open : Slice 0x1d10 wOpen := by unfold Slice wOpen; decide +kernel

/-- The registers `EVP_AEAD_CTX_open` saves. -/
def OSv (s0 : State) : SepProp :=
  ((s0.sp - 96#64 + 0x30#64) ↦₆₄ s0.regs.regs 29#5) ∗ ((s0.sp - 96#64 + 0x38#64) ↦₆₄ s0.regs.regs 30#5) ∗
  ((s0.sp - 96#64 + 0x40#64) ↦₆₄ s0.regs.regs 22#5) ∗ ((s0.sp - 96#64 + 0x48#64) ↦₆₄ s0.regs.regs 21#5) ∗
  ((s0.sp - 96#64 + 0x50#64) ↦₆₄ s0.regs.regs 20#5) ∗ ((s0.sp - 96#64 + 0x58#64) ↦₆₄ s0.regs.regs 19#5)

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
theorem OSv_region {s0 : State} {m : Memory} {G : SepProp} (h : m ⊨ OSv s0 ∗ G) :
    m ⊨ memRegion (s0.sp - 48#64) 48 ∗ G := by
  unfold OSv at h
  simp only [sepConj_assoc] at h
  rw [show s0.sp - 96#64 + 0x58#64 = s0.sp - 48#64 + 0x28#64 by bv_omega,
    show s0.sp - 96#64 + 0x50#64 = s0.sp - 48#64 + 0x20#64 by bv_omega,
    show s0.sp - 96#64 + 0x48#64 = s0.sp - 48#64 + 0x18#64 by bv_omega,
    show s0.sp - 96#64 + 0x40#64 = s0.sp - 48#64 + 0x10#64 by bv_omega,
    show s0.sp - 96#64 + 0x38#64 = s0.sp - 48#64 + 0x08#64 by bv_omega,
    show s0.sp - 96#64 + 0x30#64 = s0.sp - 48#64 by bv_omega] at h
  exact region48 h

/-- Callee-saved registers after the epilogue. -/
theorem okept {s0 : State} {r : BitVec 5 → BitVec 64} {w : BitVec 64}
    (hr : ∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k) :
    ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 →
      upd (upd (upd (upd (upd (upd (upd r 0#5 w) 20#5 (s0.regs.regs 20#5)) 19#5 (s0.regs.regs 19#5))
        22#5 (s0.regs.regs 22#5)) 21#5 (s0.regs.regs 21#5)) 29#5 (s0.regs.regs 29#5)) 30#5
        (s0.regs.regs 30#5) k = s0.regs.regs k := by
  intro k h1 h2
  have hk : k = BitVec.ofNat 5 k.toNat := by simp
  generalize hj : k.toNat = j at hk h1 h2
  subst hk
  interval_cases j <;> simp [upd] <;> exact hr _ (by decide) (by decide)

/-- The epilogue (from index 78): return `w22`, restore the registers. -/
theorem oepi {α : Type} (spec : Spec α) (x : α) (R G : SepProp) (hP : bsslAeadLib.Placeable pl)
    {s0 sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hC : (P pl ex).CodeLoaded m)
    (hal : s0.sp &&& 0b1111#64 = 0#64) (hm : m ⊨ OSv s0 ∗ G)
    (hr : ∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hpost : ∀ sf : State, sf.readReg32 .x0 = (r 22#5).truncate 32 →
      (sf.mem ⊨ memRegion (s0.sp - 48#64) 48 ∗ G) → sf.mem ⊨ spec.post x s0 sf ∗ Lent pl ∗ R) :
    Reach cpu (P pl ex) (St pl sb 7752 r (s0.sp - 96#64) ps m v) (Done pl spec x R s0) := by
  have S := sl_open
  have hal1 : (s0.sp - 96#64) &&& 0b1111#64 = 0#64 := align_sub _ 96 (by decide) (by decide) hal
  have hm0 := hm
  unfold OSv at hm
  simp only [sepConj_assoc] at hm
  obtain ⟨e29, c29, -⟩ := sat64_read hm
  obtain ⟨e30, c30, -⟩ := sat64_read (sat_swap hm)
  have hm2 : m ⊨ ((s0.sp - 96#64 + 0x40#64) ↦₆₄ s0.regs.regs 22#5) ∗
      ((s0.sp - 96#64 + 0x48#64) ↦₆₄ s0.regs.regs 21#5) ∗
      ((s0.sp - 96#64 + 0x50#64) ↦₆₄ s0.regs.regs 20#5) ∗ ((s0.sp - 96#64 + 0x58#64) ↦₆₄ s0.regs.regs 19#5) ∗
      (((s0.sp - 96#64 + 0x30#64) ↦₆₄ s0.regs.regs 29#5) ∗ ((s0.sp - 96#64 + 0x38#64) ↦₆₄ s0.regs.regs 30#5) ∗
      G) := Satisfies.of_eq hm (by ac_rfl)
  obtain ⟨e22, c22, -⟩ := sat64_read hm2
  obtain ⟨e21, c21, -⟩ := sat64_read (sat_swap hm2)
  have hm3 : m ⊨ ((s0.sp - 96#64 + 0x50#64) ↦₆₄ s0.regs.regs 20#5) ∗
      ((s0.sp - 96#64 + 0x58#64) ↦₆₄ s0.regs.regs 19#5) ∗ ((s0.sp - 96#64 + 0x40#64) ↦₆₄ s0.regs.regs 22#5) ∗
      ((s0.sp - 96#64 + 0x48#64) ↦₆₄ s0.regs.regs 21#5) ∗
      (((s0.sp - 96#64 + 0x30#64) ↦₆₄ s0.regs.regs 29#5) ∗ ((s0.sp - 96#64 + 0x38#64) ↦₆₄ s0.regs.regs 30#5) ∗
      G) := Satisfies.of_eq hm (by ac_rfl)
  obtain ⟨e20, c20, -⟩ := sat64_read hm3
  obtain ⟨e19, c19, -⟩ := sat64_read (sat_swap hm3)
  refine go hP hrun hC S 78 _ (by rfl) (ex_mov32 0#5 22#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC S 79 _ (by rfl) (ex_ldpsp_at 20#5 19#5 (by decide) (by decide) 0x50#64 hal1 rfl
    (by bv_omega) c20 c19 e20 e19) ?_
  rw [A4]
  refine go hP hrun hC S 80 _ (by rfl) (ex_ldpsp_at 22#5 21#5 (by decide) (by decide) 0x40#64 hal1 rfl
    (by bv_omega) c22 c21 e22 e21) ?_
  rw [A4]
  refine go hP hrun hC S 81 _ (by rfl) (ex_ldpsp_at 29#5 30#5 (by decide) (by decide) 0x30#64 hal1 rfl
    (by bv_omega) c29 c30 e29 e30) ?_
  rw [A4]
  refine go hP hrun hC S 82 _ (by rfl) (ex_add_sp 0x060#12) ?_
  rw [A4]
  refine go hP hrun hC S 83 _ (by rfl) ex_ret ?_
  have hsp : s0.sp - 96#64 + (0x060#12).zeroExtend 64 = s0.sp := by
    rw [show (0x060#12 : BitVec 12).zeroExtend 64 = 96#64 by decide]; bv_omega
  rw [hsp]
  refine Reach.done (done_of_mkS hrun (by simp [upd]) rfl (okept hr) hv ?_)
  exact hpost _ (by simp [State.readReg32, upd]) (OSv_region hm0)

/-- From index 76: `w22 := 0`, `*out_len := 0`, the epilogue. -/
theorem ofin0 {α : Type} (spec : Spec α) (x : α) (R G : SepProp) (hP : bsslAeadLib.Placeable pl)
    {s0 sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hC : (P pl ex).CodeLoaded m)
    (hal : s0.sp &&& 0b1111#64 = 0#64) (lenp : BitVec 64) (h19 : r 19#5 = lenp)
    (hm : m ⊨ memRegion lenp 8 ∗ OSv s0 ∗ G)
    (hr : ∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hpost : ∀ sf : State, sf.readReg32 .x0 = 0#32 →
      (sf.mem ⊨ memRegion (s0.sp - 48#64) 48 ∗ (lenp ↦ₛ zeros 8) ∗ G) →
      sf.mem ⊨ spec.post x s0 sf ∗ Lent pl ∗ R) :
    Reach cpu (P pl ex) (St pl sb 7744 r (s0.sp - 96#64) ps m v) (Done pl spec x R s0) := by
  have S := sl_open
  refine go hP hrun hC S 76 _ (by rfl) (ex_mov_wzr 22#5 (by decide)) ?_
  rw [A4]
  obtain ⟨c, hc⟩ := ChachaPolyPubfam.sat_cell hm
  obtain ⟨-, -, cw⟩ := sat64_read hc
  have e19 : upd r 22#5 0#64 19#5 + 0#64 = lenp := by simp [upd, h19]
  refine goC hP hrun hC S 77 _ (by rfl)
    (ex_str64_xzr 19#5 (by decide) 0#64 (by rw [e19]; exact cw)) (fun hC' => ?_)
  rw [A4, e19]
  rw [e19] at hC'
  have hw := sat64_write hc 0#64
  refine oepi spec x R ((lenp ↦₆₄ 0#64) ∗ G) hP hrun hC' hal
    (Satisfies.of_eq hw (by ac_rfl)) (fun k h1 h2 => ?_) hv (fun sf h0 hs => hpost sf (by simpa [upd] using h0) ?_)
  · have : k ≠ 22#5 := by rintro rfl; simp at h1
    rw [upd_ne _ _ this]; exact hr k h1 h2
  · rw [pointsTo64_eq_bytes, show unpack64 0#64 = zeros 8 by decide] at hs
    exact hs

/-- The zeroing tail (from index 71): `memset(out, 0, max_out_len)` when `max_out_len ≠ 0`, then
`ofin0`. -/
theorem otail {α : Type} (spec : Spec α) (x : α) (R G : SepProp) {env : LibEnv}
    (hE : EnvOk cpu env ex)
    {s0 sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hC : (P env.pl ex).CodeLoaded m)
    (hal : s0.sp &&& 0b1111#64 = 0#64) (out lenp : BitVec 64) (M : Nat)
    (h20 : (r 20#5).toNat = M) (h21 : r 21#5 = out) (h19 : r 19#5 = lenp)
    (hm : m ⊨ memRegion out M ∗ memRegion lenp 8 ∗ OSv s0 ∗ memRegion (s0.sp - 6144#64) 6048 ∗ G)
    (hr : ∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hpost : ∀ sf : State, sf.readReg32 .x0 = 0#32 →
      (sf.mem ⊨ memRegion (s0.sp - 48#64) 48 ∗ (lenp ↦ₛ zeros 8) ∗ (out ↦ₛ zeros M) ∗
        memRegion (s0.sp - 6144#64) 6048 ∗ G) →
      sf.mem ⊨ spec.post x s0 sf ∗ Lent env.pl ∗ R) :
    Reach cpu (P env.pl ex) (St env.pl sb 7724 r (s0.sp - 96#64) ps m v) (Done env.pl spec x R s0) := by
  have S := sl_open
  have hP := placeable hE
  have hal1 : (s0.sp - 96#64) &&& 0b1111#64 = 0#64 := align_sub _ 96 (by decide) (by decide) hal
  refine go hP hrun hC S 71 _ (by rfl) (ex_cbz 20#5 (by decide) 0x14#64) ?_
  by_cases hz : r 20#5 = 0#64
  · rw [if_pos hz, Abr env.pl 7724 7744 0x14#64 (by decide)]
    have hM : M = 0 := by rw [← h20, hz]; rfl
    subst hM
    have hm' : m ⊨ memRegion lenp 8 ∗ OSv s0 ∗ ((out ↦ₛ zeros 0) ∗ memRegion (s0.sp - 6144#64) 6048 ∗ G) := by
      obtain ⟨bs, hl, hb⟩ := ChachaPolyPubfam.sat_region_bytes (by omega) hm
      rw [List.length_eq_zero_iff.mp hl] at hb
      exact Satisfies.of_eq hb (by simp only [zeros, List.replicate_zero]; ac_rfl)
    exact ofin0 spec x R _ hP hrun hC hal lenp h19 hm' hr hv
      (fun sf h0 hs => hpost sf h0 (Satisfies.of_eq hs (by ac_rfl)))
  · rw [if_neg hz, A4]
    refine go hP hrun hC S 72 _ (by rfl) (ex_mov 0#5 21#5 (by decide) (by decide)) ?_
    rw [A4]
    refine go hP hrun hC S 73 _ (by rfl) (ex_mov_wzr 1#5 (by decide)) ?_
    rw [A4]
    refine go hP hrun hC S 74 _ (by rfl) (ex_mov 2#5 20#5 (by decide) (by decide)) ?_
    rw [A4]
    refine go_hook hP hrun hC S 75 7740 "memset" (by decide +kernel) (by decide +kernel)
      (by decide +kernel) ?_
    have hm2 : m ⊨ memRegion out M ∗ memRegion (s0.sp - 96#64 - 4096#64) 4096 ∗
        (memRegion (s0.sp - 6144#64) 1952 ∗ memRegion lenp 8 ∗ OSv s0 ∗ G) := by
      have h1 : m ⊨ memRegion (s0.sp - 6144#64) (1952 + 4096) ∗ (memRegion out M ∗ memRegion lenp 8 ∗
          OSv s0 ∗ G) := Satisfies.of_eq hm (by ac_rfl)
      have h2 := ChachaPolyPubfam.sat_split 1952 4096 (by omega) h1
      rw [show s0.sp - 6144#64 + BitVec.ofNat 64 1952 = s0.sp - 96#64 - 4096#64 by bv_omega] at h2
      exact Satisfies.of_eq h2 (by ac_rfl)
    refine call_memset hE out M _ hrun hal1 hC (by simp [upd, h21]) (by simp [upd])
      (by simp [upd, h20]) hm2 fun sf hret hpost' => ?_
    have hs : sf = mkS sf (A env.pl (7740 + 4)) sf.regs.regs (s0.sp - 96#64) sf.pstate sf.mem
        sf.vregs.regs := by
      conv => lhs; rw [← mkS_self sf]
      rw [hret.pc, hret.sp, upd_same]
    refine Reach.congr hs.symm ?_
    have hm3 : sf.mem ⊨ memRegion (s0.sp - 6144#64) 1952 ∗ memRegion (s0.sp - 6144#64 +
        BitVec.ofNat 64 1952) 4096 ∗ (memRegion lenp 8 ∗ OSv s0 ∗ ((out ↦ₛ zeros M) ∗ G)) := by
      rw [show s0.sp - 6144#64 + BitVec.ofNat 64 1952 = s0.sp - 96#64 - 4096#64 by bv_omega]
      exact Satisfies.of_eq hpost' (by ac_rfl)
    have hm4 := ChachaPolyPubfam.sat_merge rfl (by omega) (by omega) hm3
    have hk : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → sf.regs.regs k = r k := by
      intro k h1 h2
      rw [hret.kept k h1 h2]
      have n30 : k ≠ 30#5 := by rintro rfl; simp at h2
      have n0 : k ≠ 0#5 := by rintro rfl; simp at h1
      have n1 : k ≠ 1#5 := by rintro rfl; simp at h1
      have n2 : k ≠ 2#5 := by rintro rfl; simp at h1
      rw [upd_ne _ _ n30, upd_ne _ _ n2, upd_ne _ _ n1, upd_ne _ _ n0]
    refine ofin0 spec x R ((out ↦ₛ zeros M) ∗ memRegion (s0.sp - 6144#64) 6048 ∗ G) hP hret.running
      hret.code hal lenp (by rw [hk 19#5 (by decide) (by decide), h19])
      (Satisfies.of_eq hm4 (by ac_rfl))
      (fun k h1 h2 => by rw [hk k (by omega) (by omega), hr k h1 h2])
      (fun k h1 h2 => by rw [hret.vkept k h1 h2, hv k h1 h2])
      (fun sf h0 hs => hpost sf h0 (Satisfies.of_eq hs (by ac_rfl)))

/-- After a successful call (index 67, `w0 ≠ 0`): `*out_len := in_len - tl`, return 1. -/
theorem ook {α : Type} (spec : Spec α) (x : α) (R G : SepProp) (hP : bsslAeadLib.Placeable pl)
    {s0 sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hC : (P pl ex).CodeLoaded m)
    (hal : s0.sp &&& 0b1111#64 = 0#64) (lenp : BitVec 64) (h19 : r 19#5 = lenp)
    (h0 : (r 0#5).truncate 32 ≠ 0#32)
    (hm : m ⊨ memRegion lenp 8 ∗ OSv s0 ∗ G)
    (hr : ∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hpost : ∀ sf : State, sf.readReg32 .x0 = 1#32 →
      (sf.mem ⊨ memRegion (s0.sp - 48#64) 48 ∗ (lenp ↦₆₄ r 22#5) ∗ G) →
      sf.mem ⊨ spec.post x s0 sf ∗ Lent pl ∗ R) :
    Reach cpu (P pl ex) (St pl sb 7708 r (s0.sp - 96#64) ps m v) (Done pl spec x R s0) := by
  have S := sl_open
  refine go hP hrun hC S 67 _ (by rfl) (ex_cbz32 0#5 (by decide) 0x10#64) ?_
  rw [if_neg h0, A4]
  obtain ⟨c, hc⟩ := ChachaPolyPubfam.sat_cell hm
  obtain ⟨-, -, cw⟩ := sat64_read hc
  have e19 : r 19#5 + 0#64 = lenp := by rw [h19]; bv_omega
  refine goC hP hrun hC S 68 _ (by rfl)
    (ex_str64_gpr 22#5 19#5 (by decide) (by decide) 0#64 (by rw [e19]; exact cw)) (fun hC' => ?_)
  rw [A4, e19]
  rw [e19] at hC'
  refine go hP hrun hC' S 69 _ (by rfl) (ex_movz32 22#5 (by decide) 1#16) ?_
  rw [A4]
  refine go hP hrun hC' S 70 _ (by rfl) (ex_b 0x20#64) ?_
  rw [Abr pl (7708 + 4 + 4 + 4) 7752 0x20#64 (by decide)]
  have hw := sat64_write hc (r 22#5)
  refine oepi spec x R ((lenp ↦₆₄ r 22#5) ∗ G) hP hrun hC' hal
    (Satisfies.of_eq hw (by ac_rfl)) (fun k h1 h2 => ?_) hv (fun sf h0' hs => hpost sf ?_ hs)
  · have : k ≠ 22#5 := by rintro rfl; simp at h1
    rw [upd_ne _ _ this]; exact hr k h1 h2
  · rw [h0']; simp [upd]

/-- After a failed call (index 67, `w0 = 0`): the zeroing tail. -/
theorem ofail {α : Type} (spec : Spec α) (x : α) (R G : SepProp) {env : LibEnv}
    (hE : EnvOk cpu env ex)
    {s0 sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hC : (P env.pl ex).CodeLoaded m)
    (hal : s0.sp &&& 0b1111#64 = 0#64) (out lenp : BitVec 64) (M : Nat)
    (h0 : (r 0#5).truncate 32 = 0#32)
    (h20 : (r 20#5).toNat = M) (h21 : r 21#5 = out) (h19 : r 19#5 = lenp)
    (hm : m ⊨ memRegion out M ∗ memRegion lenp 8 ∗ OSv s0 ∗ memRegion (s0.sp - 6144#64) 6048 ∗ G)
    (hr : ∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hpost : ∀ sf : State, sf.readReg32 .x0 = 0#32 →
      (sf.mem ⊨ memRegion (s0.sp - 48#64) 48 ∗ (lenp ↦ₛ zeros 8) ∗ (out ↦ₛ zeros M) ∗
        memRegion (s0.sp - 6144#64) 6048 ∗ G) →
      sf.mem ⊨ spec.post x s0 sf ∗ Lent env.pl ∗ R) :
    Reach cpu (P env.pl ex) (St env.pl sb 7708 r (s0.sp - 96#64) ps m v) (Done env.pl spec x R s0) := by
  have S := sl_open
  have hP := placeable hE
  refine go hP hrun hC S 67 _ (by rfl) (ex_cbz32 0#5 (by decide) 0x10#64) ?_
  rw [if_pos h0, Abr env.pl 7708 7724 0x10#64 (by decide)]
  exact otail spec x R G hE hrun hC hal out lenp M h20 h21 h19 hm hr hv hpost

/-! # Part F: `EVP_AEAD_CTX_open` — the prologue, the two length checks, the call setup -/
/-- The registers after the prologue (index 10). -/
structure ORegs (s0 : State) (tl : Nat) (adA adL : BitVec 64) (r : BitVec 5 → BitVec 64) : Prop where
  lo : ∀ k : BitVec 5, k.toNat < 8 → r k = s0.regs.regs k
  x8 : r 8#5 = BitVec.ofNat 64 tl
  x9 : r 9#5 = adL
  x10 : r 10#5 = adA
  x19 : r 19#5 = s0.regs.regs 2#5
  x20 : r 20#5 = s0.regs.regs 3#5
  x21 : r 21#5 = s0.regs.regs 1#5
  x29 : r 29#5 = s0.sp - 96#64 + 0x30#64
  kept : ∀ k : BitVec 5, 22 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k

theorem o_back2 {m : Memory} {A B F : SepProp} (h : m ⊨ A ∗ B ∗ F) : m ⊨ F ∗ (A ∗ B) :=
  Satisfies.of_eq h (by ac_rfl)

theorem zext8 (tl : Nat) (h : tl < 256) :
    ((BitVec.ofNat 8 tl).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 tl := by
  apply BitVec.eq_of_toNat_eq; simp; omega

/-- Indices 0 to 9: the frame, the saved registers, the tag length, the AD words. -/
theorem ofront (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    (hC : (P pl ex).CodeLoaded s0.mem) (hal : s0.sp &&& 0b1111#64 = 0#64)
    {adA adL : BitVec 64} {G : SepProp} {tl : Nat} (htl : tl < 256)
    (hm : s0.mem ⊨ memRegion (s0.sp - 96#64) 96 ∗ (s0.sp ↦₆₄ adA) ∗ ((s0.sp + 8#64) ↦₆₄ adL) ∗ G)
    (hrd : ∀ (M : Memory) (F : SepProp), (M ⊨ F ∗ G) →
      M.read8 (s0.regs.regs 0#5 + 0x238#64) = BitVec.ofNat 8 tl ∧
        M.canRead (s0.regs.regs 0#5 + 0x238#64) 1 = true)
    {Q : State → Prop}
    (hk : ∀ (r : BitVec 5 → BitVec 64) (M : Memory), ORegs s0 tl adA adL r → (P pl ex).CodeLoaded M →
      (M ⊨ memRegion (s0.sp - 96#64) 48 ∗ OSv s0 ∗ (s0.sp ↦₆₄ adA) ∗ ((s0.sp + 8#64) ↦₆₄ adL) ∗ G) →
      Reach cpu (P pl ex) (St pl s0 7480 r (s0.sp - 96#64) s0.pstate M s0.vregs.regs) Q) :
    Reach cpu (P pl ex) (St pl s0 7440 s0.regs.regs s0.sp s0.pstate s0.mem s0.vregs.regs) Q := by
  have S := sl_open
  set b := s0.sp - 96#64 with hb
  have hal1 : b &&& 0b1111#64 = 0#64 := align_sub _ 96 (by decide) (by decide) hal
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, h0⟩ := cells12 hm
  have h1 : s0.mem ⊨ ((b + 0x30#64) ↦₆₄ c6) ∗ ((b + 0x38#64) ↦₆₄ c7) ∗ (s0.sp ↦₆₄ adA) ∗
      ((s0.sp + 8#64) ↦₆₄ adL) ∗ ((b + 0x40#64) ↦₆₄ c8) ∗ ((b + 0x48#64) ↦₆₄ c9) ∗
      ((b + 0x50#64) ↦₆₄ c10) ∗ ((b + 0x58#64) ↦₆₄ c11) ∗ (b ↦₆₄ c0) ∗ ((b + 0x08#64) ↦₆₄ c1) ∗
      ((b + 0x10#64) ↦₆₄ c2) ∗ ((b + 0x18#64) ↦₆₄ c3) ∗ ((b + 0x20#64) ↦₆₄ c4) ∗
      ((b + 0x28#64) ↦₆₄ c5) ∗ G := Satisfies.of_eq h0 (by ac_rfl)
  -- idx 0: sub sp, sp, #0x60
  refine go hP hrun hC S 0 _ (by rfl) (ex_sub_sp 0x060#12) ?_
  rw [A4, show s0.sp - (0x060#12).zeroExtend 64 = b by rw [hb]; rfl]
  -- idx 1: stp x29, x30, [sp, #0x30]
  refine goSt2 hP hrun hC S 1 _ (by rfl) h1 (fun w1 w2 => ex_stp_at 29#5 30#5 (by decide) (by decide)
    0x30#64 hal1 rfl (by bv_omega) rfl rfl w1 w2) (fun M1 hC1 hM1 => ?_)
  simp only [sepConj_assoc] at hM1
  -- idx 2: add x29, sp, #0x30
  refine go hP hrun hC1 S 2 _ (by rfl) (ex_add_gpr_sp 29#5 (by decide) 0x030#12) ?_
  rw [A4]
  -- idx 3: ldrb w8, [x0, #0x238]
  obtain ⟨hb8, hc8⟩ := hrd M1 ((s0.sp ↦₆₄ adA) ∗ ((s0.sp + 8#64) ↦₆₄ adL) ∗ ((b + 0x40#64) ↦₆₄ c8) ∗
      ((b + 0x48#64) ↦₆₄ c9) ∗ ((b + 0x50#64) ↦₆₄ c10) ∗ ((b + 0x58#64) ↦₆₄ c11) ∗ (b ↦₆₄ c0) ∗
      ((b + 0x08#64) ↦₆₄ c1) ∗ ((b + 0x10#64) ↦₆₄ c2) ∗ ((b + 0x18#64) ↦₆₄ c3) ∗
      ((b + 0x20#64) ↦₆₄ c4) ∗ ((b + 0x28#64) ↦₆₄ c5) ∗ ((b + 0x30#64) ↦₆₄ s0.regs.regs 29#5) ∗
      ((b + 0x38#64) ↦₆₄ s0.regs.regs 30#5)) (Satisfies.of_eq hM1 (by ac_rfl))
  refine go hP hrun hC1 S 3 _ (by rfl) (ex_ldrb_off 8#5 0#5 (by decide) (by decide) 0x238#64
    (by simp only [upd_apply, reduceIte, BitVec.reduceEq]; exact hc8)) ?_
  rw [A4]
  -- idx 4: ldp x10, x9, [x29, #0x30]
  obtain ⟨eA, cA, -⟩ := sat64_read hM1
  obtain ⟨eB, cB, -⟩ := sat64_read (sat_swap hM1)
  have z30 : (0x030#12 : BitVec 12).zeroExtend 64 = 0x30#64 := by decide
  refine go hP hrun hC1 S 4 _ (by rfl) (ex_ldp_at 10#5 9#5 29#5 (by decide) (by decide) (by decide)
    0x30#64 (a1 := s0.sp) (a2 := s0.sp + 8#64)
    (by simp only [upd_apply, reduceIte, BitVec.reduceEq]; rw [z30, hb]; bv_omega)
    (by simp only [upd_apply, reduceIte, BitVec.reduceEq]; rw [z30, hb]; bv_omega) cA cB eA eB) ?_
  rw [A4]
  have hM1' := o_back2 hM1
  simp only [sepConj_assoc] at hM1'
  -- idx 5: stp x22, x21, [sp, #0x40]
  refine goSt2 hP hrun hC1 S 5 _ (by rfl) hM1' (fun w1 w2 => ex_stp_at 22#5 21#5 (by decide) (by decide)
    0x40#64 hal1 rfl (by bv_omega) (by simp only [upd_apply, reduceIte, BitVec.reduceEq]; try rfl)
    (by simp only [upd_apply, reduceIte, BitVec.reduceEq]; try rfl) w1 w2) (fun M2 hC2 hM2 => ?_)
  simp only [sepConj_assoc] at hM2
  -- idx 6: stp x20, x19, [sp, #0x50]
  refine goSt2 hP hrun hC2 S 6 _ (by rfl) hM2 (fun w1 w2 => ex_stp_at 20#5 19#5 (by decide) (by decide)
    0x50#64 hal1 rfl (by bv_omega) (by simp only [upd_apply, reduceIte, BitVec.reduceEq]; try rfl)
    (by simp only [upd_apply, reduceIte, BitVec.reduceEq]; try rfl) w1 w2) (fun M3 hC3 hM3 => ?_)
  simp only [sepConj_assoc] at hM3
  -- idx 7..9
  refine go hP hrun hC3 S 7 _ (by rfl) (ex_mov 20#5 3#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC3 S 8 _ (by rfl) (ex_mov 19#5 2#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC3 S 9 _ (by rfl) (ex_mov 21#5 1#5 (by decide) (by decide)) ?_
  rw [A4]
  refine hk _ M3 ?_ hC3 ?_
  · have hne : ∀ k : BitVec 5, k.toNat < 8 ∨ (22 ≤ k.toNat ∧ k.toNat < 29) →
        k ≠ 8#5 ∧ k ≠ 9#5 ∧ k ≠ 10#5 ∧ k ≠ 19#5 ∧ k ≠ 20#5 ∧ k ≠ 21#5 ∧ k ≠ 29#5 := by
      intro k h
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; simp at h)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      obtain ⟨n8, n9, n10, n19, n20, n21, n29⟩ := hne k (Or.inl hk)
      simp only [upd_apply, n8, n9, n10, n19, n20, n21, n29, if_false]
    · simp only [upd_apply, reduceIte, BitVec.reduceEq]; rw [hb8]; exact zext8 tl htl
    · simp only [upd_apply, reduceIte, BitVec.reduceEq]
    · simp only [upd_apply, reduceIte, BitVec.reduceEq]
    · simp only [upd_apply, reduceIte, BitVec.reduceEq]
    · simp only [upd_apply, reduceIte, BitVec.reduceEq]
    · simp only [upd_apply, reduceIte, BitVec.reduceEq]
    · simp only [upd_apply, reduceIte, BitVec.reduceEq]; rw [z30]
    · intro k h1 h2
      obtain ⟨n8, n9, n10, n19, n20, n21, n29⟩ := hne k (Or.inr ⟨h1, h2⟩)
      simp only [upd_apply, n8, n9, n10, n19, n20, n21, n29, if_false]
  · have q := region48 hM3
    unfold OSv
    rw [← hb]
    exact Satisfies.of_eq q (by ac_rfl)

/-- Indices 10 to 12: `tl ≠ 0`; `x22 := in_len - tl`; on to index 31 when `tl ≤ in_len`. -/
theorem obr1 (hP : bsslAeadLib.Placeable pl) {sb : State} (hrun : sb.status = .Running)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (hC : (P pl ex).CodeLoaded m) (h8 : r 8#5 ≠ 0#64) {Q : State → Prop}
    (hlt : (r 7#5).toNat < (r 8#5).toNat →
      Reach cpu (P pl ex) (St pl sb 7492 (upd r 22#5 (r 7#5 - r 8#5)) sp
        (AddWithCarry64 (r 7#5) (~~~(r 8#5)) true).2 m v) Q)
    (hge : (r 8#5).toNat ≤ (r 7#5).toNat →
      Reach cpu (P pl ex) (St pl sb 7564 (upd r 22#5 (r 7#5 - r 8#5)) sp
        (AddWithCarry64 (r 7#5) (~~~(r 8#5)) true).2 m v) Q) :
    Reach cpu (P pl ex) (St pl sb 7480 r sp ps m v) Q := by
  have S := sl_open
  refine go hP hrun hC S 10 _ (by rfl) (ex_cbz 8#5 (by decide) 0x2c#64) ?_
  rw [if_neg h8, A4]
  refine go hP hrun hC S 11 _ (by rfl) (ex_subs_shift0 22#5 7#5 8#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC S 12 _ (by rfl) (ex_bcond .CS 0x4c#64) ?_
  have e7 : upd r 22#5 (r 7#5 - r 8#5) 7#5 = r 7#5 := by simp [upd]
  by_cases hc : (r 8#5).toNat ≤ (r 7#5).toNat
  · have hc' : ConditionHolds .CS (AddWithCarry64 (r 7#5) (~~~(r 8#5)) true).2 = true := by
      simp only [ConditionHolds, subs_carry, decide_eq_true_eq]; exact hc
    rw [if_pos hc', Abr pl (7480 + 4 + 4) 7564 0x4c#64 (by decide)]
    exact hge hc
  · have hc' : ConditionHolds .CS (AddWithCarry64 (r 7#5) (~~~(r 8#5)) true).2 = false := by
      simp only [ConditionHolds, subs_carry, decide_eq_false_iff_not]; exact hc
    simp only [hc', Bool.false_eq_true, if_false]
    rw [A4]
    exact hlt (by omega)

/-- Indices 31 and 32: on to index 53 when `in_len - tl ≤ max_out_len`. -/
theorem obr2 (hP : bsslAeadLib.Placeable pl) {sb : State} (hrun : sb.status = .Running)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (hC : (P pl ex).CodeLoaded m) {Q : State → Prop}
    (hlt : (r 20#5).toNat < (r 22#5).toNat →
      Reach cpu (P pl ex) (St pl sb 7572 r sp (AddWithCarry64 (r 20#5) (~~~(r 22#5)) true).2 m v) Q)
    (hge : (r 22#5).toNat ≤ (r 20#5).toNat →
      Reach cpu (P pl ex) (St pl sb 7652 r sp (AddWithCarry64 (r 20#5) (~~~(r 22#5)) true).2 m v) Q) :
    Reach cpu (P pl ex) (St pl sb 7564 r sp ps m v) Q := by
  have S := sl_open
  refine go hP hrun hC S 31 _ (by rfl) (ex_cmp_reg 20#5 22#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC S 32 _ (by rfl) (ex_bcond .CS 0x54#64) ?_
  by_cases hc : (r 22#5).toNat ≤ (r 20#5).toNat
  · have hc' : ConditionHolds .CS (AddWithCarry64 (r 20#5) (~~~(r 22#5)) true).2 = true := by
      simp only [ConditionHolds, subs_carry, decide_eq_true_eq]; exact hc
    rw [if_pos hc', Abr pl (7564 + 4) 7652 0x54#64 (by decide)]
    exact hge hc
  · have hc' : ConditionHolds .CS (AddWithCarry64 (r 20#5) (~~~(r 22#5)) true).2 = false := by
      simp only [ConditionHolds, subs_carry, decide_eq_false_iff_not]; exact hc
    simp only [hc', Bool.false_eq_true, if_false]
    rw [A4]
    exact hlt (by omega)

/-- Indices 13 to 20: `ERR_put_error(CIPHER, 0, BAD_DECRYPT, ...)`, on to index 71. -/
theorem operr1 {env : LibEnv} (hE : EnvOk cpu env ex) {s0 sb : State} (hrun : sb.status = .Running)
    {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (hC : (P env.pl ex).CodeLoaded m) (hal : s0.sp &&& 0b1111#64 = 0#64) (q : ErrQ) (F : SepProp)
    {Q : State → Prop}
    (hm : m ⊨ libState repC env q ∗ memRegion (s0.sp - 96#64 - 4256#64) 4256 ∗ Lent env.pl ∗ F)
    (hcont : ∀ sf : State, sf.status = .Running → (P env.pl ex).CodeLoaded sf.mem →
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → sf.regs.regs j = r j) →
      (∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 → (sf.vregs.regs j).truncate 64 = (v j).truncate 64) →
      (sf.mem ⊨ libPushed repC env q eBadDecrypt ∗ memRegion (s0.sp - 96#64 - 4256#64) 4256 ∗
        Lent env.pl ∗ F) →
      Reach cpu (P env.pl ex) (St env.pl sf 7724 sf.regs.regs (s0.sp - 96#64) sf.pstate sf.mem
        sf.vregs.regs) Q)
    (hoom : q = none → ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ F) → Q sf) :
    Reach cpu (P env.pl ex) (St env.pl sb 7492 r (s0.sp - 96#64) ps m v) Q := by
  have S := sl_open
  have hP := placeable hE
  have hal1 : (s0.sp - 96#64) &&& 0b1111#64 = 0#64 := align_sub _ 96 (by decide) (by decide) hal
  refine go_adrp hP hrun hC S 13 7492 3#5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun t => ?_)
  refine go hP hrun hC S 15 _ (by rfl) (ex_movz32 0#5 (by decide) 0x1e#16) ?_
  rw [A4]
  refine go hP hrun hC S 16 _ (by rfl) (ex_mov_wzr 1#5 (by decide)) ?_
  rw [A4]
  refine go hP hrun hC S 17 _ (by rfl) (ex_movz32 2#5 (by decide) 0x65#16) ?_
  rw [A4]
  refine go hP hrun hC S 18 _ (by rfl) (ex_movz32 4#5 (by decide) 0x17e#16) ?_
  rw [A4]
  refine go_call hP hrun hC S 19 7516 0x14bc "ERR_put_error" (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  refine call_put hE q eBadDecrypt F hrun hal1 hC (by simp [upd]) (by simp [upd]; rfl)
    hm (fun sf hret hpost => ?_) hoom
  have hs : sf = mkS sf (A env.pl (7516 + 4)) sf.regs.regs (s0.sp - 96#64) sf.pstate sf.mem
      sf.vregs.regs := by
    conv => lhs; rw [← mkS_self sf]
    rw [hret.pc, hret.sp, upd_same]
  refine Reach.congr hs.symm ?_
  refine go hP hret.running hret.code S 20 _ (by rfl) (ex_b 0xcc#64) ?_
  rw [Abr env.pl (7516 + 4) 7724 0xcc#64 (by decide)]
  refine hcont sf hret.running hret.code (fun j h1 h2 => ?_) (fun j h1 h2 => hret.vkept j h1 h2) hpost
  rw [hret.kept j h1 h2]; repeat rw [upd_hi h1 h2]

/-- Indices 33 to 40: `ERR_put_error(CIPHER, 0, BUFFER_TOO_SMALL, ...)`, on to index 71. -/
theorem operr2 {env : LibEnv} (hE : EnvOk cpu env ex) {s0 sb : State} (hrun : sb.status = .Running)
    {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (hC : (P env.pl ex).CodeLoaded m) (hal : s0.sp &&& 0b1111#64 = 0#64) (q : ErrQ) (F : SepProp)
    {Q : State → Prop}
    (hm : m ⊨ libState repC env q ∗ memRegion (s0.sp - 96#64 - 4256#64) 4256 ∗ Lent env.pl ∗ F)
    (hcont : ∀ sf : State, sf.status = .Running → (P env.pl ex).CodeLoaded sf.mem →
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → sf.regs.regs j = r j) →
      (∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 → (sf.vregs.regs j).truncate 64 = (v j).truncate 64) →
      (sf.mem ⊨ libPushed repC env q eBufferTooSmall ∗ memRegion (s0.sp - 96#64 - 4256#64) 4256 ∗
        Lent env.pl ∗ F) →
      Reach cpu (P env.pl ex) (St env.pl sf 7724 sf.regs.regs (s0.sp - 96#64) sf.pstate sf.mem
        sf.vregs.regs) Q)
    (hoom : q = none → ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ F) → Q sf) :
    Reach cpu (P env.pl ex) (St env.pl sb 7572 r (s0.sp - 96#64) ps m v) Q := by
  have S := sl_open
  have hP := placeable hE
  have hal1 : (s0.sp - 96#64) &&& 0b1111#64 = 0#64 := align_sub _ 96 (by decide) (by decide) hal
  refine go_adrp hP hrun hC S 33 7572 3#5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun t => ?_)
  refine go hP hrun hC S 35 _ (by rfl) (ex_movz32 0#5 (by decide) 0x1e#16) ?_
  rw [A4]
  refine go hP hrun hC S 36 _ (by rfl) (ex_mov_wzr 1#5 (by decide)) ?_
  rw [A4]
  refine go hP hrun hC S 37 _ (by rfl) (ex_movz32 2#5 (by decide) 0x67#16) ?_
  rw [A4]
  refine go hP hrun hC S 38 _ (by rfl) (ex_movz32 4#5 (by decide) 0x183#16) ?_
  rw [A4]
  refine go_call hP hrun hC S 39 7596 0x14bc "ERR_put_error" (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  refine call_put hE q eBufferTooSmall F hrun hal1 hC (by simp [upd]) (by simp [upd]; rfl)
    hm (fun sf hret hpost => ?_) hoom
  have hs : sf = mkS sf (A env.pl (7596 + 4)) sf.regs.regs (s0.sp - 96#64) sf.pstate sf.mem
      sf.vregs.regs := by
    conv => lhs; rw [← mkS_self sf]
    rw [hret.pc, hret.sp, upd_same]
  refine Reach.congr hs.symm ?_
  refine go hP hret.running hret.code S 40 _ (by rfl) (ex_b 0x7c#64) ?_
  rw [Abr env.pl (7596 + 4) 7724 0x7c#64 (by decide)]
  refine hcont sf hret.running hret.code (fun j h1 h2 => ?_) (fun j h1 h2 => hret.vkept j h1 h2) hpost
  rw [hret.kept j h1 h2]; repeat rw [upd_hi h1 h2]

/-- The locals at the call: `[sp] = 1`, the AAD chunk, the iovec `{out, in, in_len - tl}`. -/
def OLoc (s0 : State) (tl : Nat) (adA adL : BitVec 64) : SepProp :=
  ((s0.sp - 96#64) ↦₆₄ 1#64) ∗ ((s0.sp - 96#64 + 0x08#64) ↦₆₄ adA) ∗
  ((s0.sp - 96#64 + 0x10#64) ↦₆₄ adL) ∗ ((s0.sp - 96#64 + 0x18#64) ↦₆₄ s0.regs.regs 1#5) ∗
  ((s0.sp - 96#64 + 0x20#64) ↦₆₄ s0.regs.regs 6#5) ∗
  ((s0.sp - 96#64 + 0x28#64) ↦₆₄ (s0.regs.regs 7#5 - BitVec.ofNat 64 tl))

/-- The registers at the call of `EVP_AEAD_CTX_openv_detached` (index 66). -/
structure OCRegs (s0 : State) (tl : Nat) (r : BitVec 5 → BitVec 64) : Prop where
  x0 : r 0#5 = s0.regs.regs 0#5
  x1 : r 1#5 = s0.sp - 96#64 + 0x18#64
  x2 : r 2#5 = 1#64
  x3 : r 3#5 = s0.regs.regs 4#5
  x4 : r 4#5 = s0.regs.regs 5#5
  x5 : r 5#5 = s0.regs.regs 6#5 + (s0.regs.regs 7#5 - BitVec.ofNat 64 tl)
  x6 : r 6#5 = BitVec.ofNat 64 tl
  x7 : r 7#5 = s0.sp - 96#64 + 0x08#64
  x19 : r 19#5 = s0.regs.regs 2#5
  x20 : r 20#5 = s0.regs.regs 3#5
  x21 : r 21#5 = s0.regs.regs 1#5
  x22 : r 22#5 = s0.regs.regs 7#5 - BitVec.ofNat 64 tl
  kept : ∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k

/-- Indices 53 to 65: the locals and the arguments of the call. -/
theorem osetup (hP : bsslAeadLib.Placeable pl) {s0 sb : State} (hrun : sb.status = .Running)
    {r0 : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (hC : (P pl ex).CodeLoaded m) (hal : s0.sp &&& 0b1111#64 = 0#64)
    {tl : Nat} {adA adL : BitVec 64} (hr : ORegs s0 tl adA adL r0) {G : SepProp}
    (hm : m ⊨ memRegion (s0.sp - 96#64) 48 ∗ G) {Q : State → Prop}
    (hk : ∀ (r : BitVec 5 → BitVec 64) (M : Memory), OCRegs s0 tl r → (P pl ex).CodeLoaded M →
      (M ⊨ OLoc s0 tl adA adL ∗ G) →
      Reach cpu (P pl ex) (St pl sb 7704 r (s0.sp - 96#64) ps M v) Q) :
    Reach cpu (P pl ex) (St pl sb 7652 (upd r0 22#5 (r0 7#5 - r0 8#5)) (s0.sp - 96#64) ps m v) Q := by
  have S := sl_open
  set b := s0.sp - 96#64 with hb
  have hal1 : b &&& 0b1111#64 = 0#64 := align_sub _ 96 (by decide) (by decide) hal
  obtain ⟨v0, v1, h1⟩ := cells_step (k := 32) (by omega) hm
  obtain ⟨v2, v3, h2⟩ := cells_step (k := 16) (by omega) h1
  obtain ⟨v4, v5, h3⟩ := ChachaPolyPubfam.sat_cells2 h2
  rw [show b + 16#64 + 16#64 + 8#64 = b + 0x28#64 by bv_omega,
    show b + 16#64 + 16#64 = b + 0x20#64 by bv_omega,
    show b + 16#64 + 8#64 = b + 0x18#64 by bv_omega,
    show b + 16#64 = b + 0x10#64 by bv_omega,
    show b + 8#64 = b + 0x08#64 by rfl] at h3
  have p0 : m ⊨ ((b + 0x08#64) ↦₆₄ v1) ∗ ((b + 0x10#64) ↦₆₄ v2) ∗ ((b + 0x18#64) ↦₆₄ v3) ∗
      ((b + 0x20#64) ↦₆₄ v4) ∗ ((b + 0x28#64) ↦₆₄ v5) ∗ (b ↦₆₄ v0) ∗ G := Satisfies.of_eq h3 (by ac_rfl)
  -- idx 53: stp x10, x9, [sp, #8]
  refine goSt2 hP hrun hC S 53 _ (by rfl) p0 (fun w1 w2 => ex_stp_at 10#5 9#5 (by decide) (by decide)
    0x08#64 hal1 rfl (by bv_omega) (by simp only [upd_apply, reduceIte, BitVec.reduceEq]; exact hr.x10)
    (by simp only [upd_apply, reduceIte, BitVec.reduceEq]; exact hr.x9) w1 w2) (fun M1 hC1 hM1 => ?_)
  simp only [sepConj_assoc] at hM1
  -- idx 54, 55
  refine go hP hrun hC1 S 54 _ (by rfl) (ex_mov 9#5 5#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC1 S 55 _ (by rfl) (ex_movz32 10#5 (by decide) 1#16) ?_
  rw [A4]
  -- idx 56: stp x21, x6, [sp, #0x18]
  refine goSt2 hP hrun hC1 S 56 _ (by rfl) hM1 (fun w1 w2 => ex_stp_at 21#5 6#5 (by decide) (by decide)
    0x18#64 hal1 rfl (by bv_omega) (by simp only [upd_apply, reduceIte, BitVec.reduceEq]; exact hr.x21)
    (by simp only [upd_apply, reduceIte, BitVec.reduceEq]; exact hr.lo 6#5 (by decide)) w1 w2)
    (fun M2 hC2 hM2 => ?_)
  simp only [sepConj_assoc] at hM2
  -- idx 57..63
  refine go hP hrun hC2 S 57 _ (by rfl) (ex_add_gpr_sp 1#5 (by decide) 0x018#12) ?_
  rw [A4]
  refine go hP hrun hC2 S 58 _ (by rfl) (ex_add_shift0 5#5 6#5 22#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC2 S 59 _ (by rfl) (ex_add_gpr_sp 7#5 (by decide) 0x008#12) ?_
  rw [A4]
  refine go hP hrun hC2 S 60 _ (by rfl) (ex_movz32 2#5 (by decide) 1#16) ?_
  rw [A4]
  refine go hP hrun hC2 S 61 _ (by rfl) (ex_mov 3#5 4#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC2 S 62 _ (by rfl) (ex_mov 4#5 9#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC2 S 63 _ (by rfl) (ex_mov 6#5 8#5 (by decide) (by decide)) ?_
  rw [A4]
  -- idx 64: str x22, [sp, #0x28]
  have e22 : r0 7#5 - r0 8#5 = s0.regs.regs 7#5 - BitVec.ofNat 64 tl := by
    rw [hr.lo 7#5 (by decide), hr.x8]
  refine goSt1 hP hrun hC2 S 64 _ (by rfl) hM2 (fun w => ex_str_at 22#5 (by decide) 0x28#64 hal1 rfl
    (by simp only [upd_apply, reduceIte, BitVec.reduceEq]; exact e22) w) (fun M3 hC3 hM3 => ?_)
  simp only [sepConj_assoc] at hM3
  -- idx 65: str x10, [sp]
  have z1 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (1#16))) = 1#64 := by decide
  refine goSt1 hP hrun hC3 S 65 _ (by rfl) hM3 (val := 1#64) (fun w => ex_str_at 10#5 (by decide) 0#64 hal1
    (by bv_omega) (by simp only [upd_apply, reduceIte, BitVec.reduceEq]; exact z1) w) (fun M4 hC4 hM4 => ?_)
  simp only [sepConj_assoc] at hM4
  refine hk _ M4 ?_ hC4 ?_
  · have z8 : (0x008#12 : BitVec 12).zeroExtend 64 = 0x08#64 := by decide
    have z18 : (0x018#12 : BitVec 12).zeroExtend 64 = 0x18#64 := by decide
    have hne : ∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 →
        k ≠ 1#5 ∧ k ≠ 2#5 ∧ k ≠ 3#5 ∧ k ≠ 4#5 ∧ k ≠ 5#5 ∧ k ≠ 6#5 ∧ k ≠ 7#5 ∧
          k ≠ 9#5 ∧ k ≠ 10#5 ∧ k ≠ 22#5 := by
      intro k h1 h2
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; simp at h1)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [upd_apply, reduceIte, BitVec.reduceEq]
    · exact hr.lo 0#5 (by decide)
    · rw [z18]
    · exact z1
    · exact hr.lo 4#5 (by decide)
    · exact hr.lo 5#5 (by decide)
    · rw [hr.lo 6#5 (by decide), e22]
    · exact hr.x8
    · rw [z8]
    · exact hr.x19
    · exact hr.x20
    · exact hr.x21
    · exact e22
    · intro k h1 h2
      obtain ⟨n1, n2, n3, n4, n5, n6, n7, n9, n10, n22⟩ := hne k h1 h2
      simp only [n1, n2, n3, n4, n5, n6, n7, n9, n10, n22, if_false]
      exact hr.kept k (by omega) h2
  · unfold OLoc
    rw [← hb]
    exact Satisfies.of_eq hM4 (by ac_rfl)

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
/-! # Part F: `EVP_AEAD_CTX_open` — the entry, the outcomes, the zeroing exit after a length check -/
/-- The spatial precondition of `EVP_AEAD_CTX_open` without its frame, with the lent data. -/
def OY (env : LibEnv) (g : OneG) (s0 : State) : SepProp :=
  bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ ioSp g.io ∗ (s0.readReg64 .x2 ↦ₛ g.lenCell) ∗
    argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ∗
    wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗
    argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗ libState repC env g.q ∗ Lent env.pl

/-- The caller's buffers and arguments. -/
def OJ (g : OneG) (s0 : State) : SepProp :=
  bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ ioSp g.io ∗ (s0.readReg64 .x2 ↦ₛ g.lenCell) ∗
    argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ∗ argPre g.adAt s0 g.outRegion g.adAddr g.ad

/-- `OY` without the AD words. -/
def OW (env : LibEnv) (g : OneG) (s0 : State) : SepProp :=
  OJ g s0 ∗ libState repC env g.q ∗ Lent env.pl

theorem OY_W (env : LibEnv) (g : OneG) (s0 : State) :
    OY env g s0 = wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗ OW env g s0 := by
  unfold OY OW OJ; ac_rfl

/-- The pure precondition of `EVP_AEAD_CTX_open`. -/
def OPure (k : Kind) (env : LibEnv) (g : OneG) (s0 : State) : Prop :=
  CtxOk env.pl k g.ctx.key g.ctx.tl g.ctx.c ∧ g.io.inp = s0.readReg64 .x6 ∧
    g.io.out = s0.readReg64 .x1 ∧ (s0.readReg64 .x7).toNat = g.io.x.length ∧
    g.io.chk = g.io.x.length - g.ctx.tl ∧
    g.io.o.length = outRegionLen g.io g.io.x.length (s0.readReg64 .x3).toNat ∧
    (s0.readReg64 .x5).toNat = g.nonce.length ∧ g.lenCell.length = 8

abbrev openS (k : Kind) (cpu : V2.Cpu) (env : LibEnv) : Spec OneG :=
  ctxOpenSpec (fr "EVP_AEAD_CTX_open") repC k cpu env

theorem ope_eq (k : Kind) (cpu : V2.Cpu) (env : LibEnv) (g : OneG) (s0 : State) :
    (openS k cpu env).pre g s0 ∗ Lent env.pl =
      ⌜OPure k env g s0⌝ ∗ ⌜g.io.Ok⌝ ∗ (OY env g s0 ∗ frame s0 6144) := by
  simp only [openS, ctxOpenSpec, Spec.allowOomWhen, ioPre_eq, OY, OPure]
  have : fr "EVP_AEAD_CTX_open" = 6144 := rfl
  rw [this]
  ac_rfl

theorem oentry {k : Kind} {cpu : V2.Cpu} {env : LibEnv} {g : OneG} {s0 : State} {R : SepProp}
    (hW : s0.mem ⊨ UserSpace.within ((openS k cpu env).pre g s0 ∗ Lent env.pl) ∗ R) :
    OPure k env g s0 ∧ g.io.Ok ∧ UserSpace.Range (s0.sp - 6144#64) 6144 ∧
      s0.mem ⊨ memRegion (s0.sp - 6144#64) 6144 ∗ UserSpace.within (OY env g s0) ∗ R := by
  rw [ope_eq] at hW
  obtain ⟨h1, hW⟩ := ChachaPolyPubfam.B.within_pure (ChachaPolyPubfam.B.within_split' hW)
  obtain ⟨h2, hW⟩ := ChachaPolyPubfam.B.within_pure (ChachaPolyPubfam.B.within_split' hW)
  have hW := ChachaPolyPubfam.B.within_split' hW
  have hW' : s0.mem ⊨ UserSpace.within (frame s0 6144) ∗ (UserSpace.within (OY env g s0) ∗ R) :=
    Satisfies.of_eq hW (by ac_rfl)
  refine ⟨h1, h2, ChachaPolyPubfam.B.rng_stack hW' (by omega), ?_⟩
  exact ChachaPolyPubfam.B.unwithin hW'

/-- The frame of `EVP_AEAD_CTX_open` from the region below its locals, its locals and its saved
registers. -/
theorem oframe_merge {m : Memory} {s0 : State} {F : SepProp}
    (h : m ⊨ memRegion (s0.sp - 6144#64) 6048 ∗ memRegion (s0.sp - 96#64) 48 ∗
      memRegion (s0.sp - 48#64) 48 ∗ F) : m ⊨ frame s0 6144 ∗ F := by
  have h1 := ChachaPolyPubfam.sat_merge (by bv_omega) (by omega) (by omega) h
  have h2 := ChachaPolyPubfam.sat_merge (n := 6048 + 48) (k := 48) (by bv_omega) (by omega) (by omega) h1
  exact h2

/-- The outcome of a failing call. -/
theorem opost_err {k : Kind} {env : LibEnv} {g : OneG} {s0 sf : State} {R : SepProp} {e : BitVec 32}
    (herr : ctxOpenErr k g (s0.readReg64 .x3).toNat = some e) (hx0 : sf.readReg32 .x0 = 0#32)
    (h : sf.mem ⊨ frame s0 6144 ∗ (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗
      wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗ argPost g.adAt g.adAddr g.ad ∗
      g.io.post (zeros (s0.readReg64 .x3).toNat ++ g.io.o.drop (s0.readReg64 .x3).toNat) ∗
      (s0.readReg64 .x2 ↦ₛ zeros 8) ∗ libPushed repC env g.q e ∗ Lent env.pl ∗ R)) :
    sf.mem ⊨ (openS k cpu env).post g s0 sf ∗ Lent env.pl ∗ R := by
  have e1 : fr "EVP_AEAD_CTX_open" = 6144 := rfl
  simp only [openS, ctxOpenSpec, Spec.allowOomWhen, herr, e1]
  refine Satisfies.of_eq (P := ⌜sf.readReg32 .x0 = 0#32⌝ ∗ (frame s0 6144 ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗
      wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗ argPost g.adAt g.adAddr g.ad ∗
      g.io.post (zeros (s0.readReg64 .x3).toNat ++ g.io.o.drop (s0.readReg64 .x3).toNat) ∗
      (s0.readReg64 .x2 ↦ₛ zeros 8) ∗ libPushed repC env g.q e ∗ Lent env.pl ∗ R)) ?_ (by ac_rfl)
  rw [sat_pure_sep]; exact ⟨hx0, h⟩

/-- The out-of-memory outcome of a failing call. -/
theorem ooom_err {k : Kind} {env : LibEnv} {g : OneG} {s0 sf : State} {R : SepProp} {e : BitVec 32}
    (herr : ctxOpenErr k g (s0.readReg64 .x3).toNat = some e) (hq : g.q = none)
    (hs : sf.status = .OutOfMemory) (h : sf.mem ⊨ R) : Outcome env.pl (openS k cpu env) g R s0 sf := by
  refine Or.inr (Or.inr (Or.inr ⟨hs, ?_⟩))
  show sf.mem ⊨ ⌜g.q = none ∧ (ctxOpenErr k g (s0.readReg64 .x3).toNat).isSome⌝ ∗ R
  rw [sat_pure_sep, herr]; exact ⟨⟨hq, rfl⟩, h⟩

/-- The outcome of a successful call. -/
theorem opost_ok {k : Kind} {env : LibEnv} {g : OneG} {s0 sf : State} {R : SepProp}
    (herr : ctxOpenErr k g (s0.readReg64 .x3).toNat = none) (hx0 : sf.readReg32 .x0 = 1#32)
    (h : sf.mem ⊨ frame s0 6144 ∗ (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗
      wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗ argPost g.adAt g.adAddr g.ad ∗
      g.io.post (k.stream g.ctx.key g.nonce (g.io.x.take (g.io.x.length - g.ctx.tl)) ++
        g.io.o.drop (g.io.x.length - g.ctx.tl)) ∗
      (s0.readReg64 .x2 ↦ₛ leN 8 (g.io.x.length - g.ctx.tl)) ∗ libState repC env g.q ∗
      Lent env.pl ∗ R)) :
    sf.mem ⊨ (openS k cpu env).post g s0 sf ∗ Lent env.pl ∗ R := by
  have e1 : fr "EVP_AEAD_CTX_open" = 6144 := rfl
  simp only [openS, ctxOpenSpec, Spec.allowOomWhen, herr, e1]
  refine Satisfies.of_eq (P := ⌜sf.readReg32 .x0 = 1#32⌝ ∗ (frame s0 6144 ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗
      wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗ argPost g.adAt g.adAddr g.ad ∗
      g.io.post (k.stream g.ctx.key g.nonce (g.io.x.take (g.io.x.length - g.ctx.tl)) ++
        g.io.o.drop (g.io.x.length - g.ctx.tl)) ∗
      (s0.readReg64 .x2 ↦ₛ leN 8 (g.io.x.length - g.ctx.tl)) ∗ libState repC env g.q ∗
      Lent env.pl ∗ R)) ?_ (by ac_rfl)
  rw [sat_pure_sep]; exact ⟨hx0, h⟩

/-- What the two length checks leave besides the library state and the frame of `ERR_put_error`. -/
def OF (g : OneG) (s0 : State) (R : SepProp) : SepProp :=
  memRegion (s0.sp - 6144#64) 1792 ∗ memRegion (s0.sp - 96#64) 48 ∗ OSv s0 ∗
    (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ OJ g s0 ∗ R

theorem oF_R {m : Memory} {g : OneG} {s0 : State} {R : SepProp} (h : m ⊨ OF g s0 R) : m ⊨ R := by
  unfold OF OJ at h
  simp only [← sepConj_assoc] at h
  exact sat_right h

/-- After `ERR_put_error` for a length check (from index 71): zero the output region, `*out_len`,
return 0. -/
theorem oerrFin {k : Kind} {env : LibEnv} (hE : EnvOk cpu env ex) {g : OneG} {s0 : State}
    {R : SepProp} (hal : s0.sp &&& 0b1111#64 = 0#64) (hp : OPure k env g s0) (hok : g.io.Ok)
    {e : BitVec 32} (herr : ctxOpenErr k g (s0.readReg64 .x3).toNat = some e)
    {sf : State} (hrun : sf.status = .Running) (hC : (P env.pl ex).CodeLoaded sf.mem)
    (h19 : sf.regs.regs 19#5 = s0.regs.regs 2#5) (h20 : sf.regs.regs 20#5 = s0.regs.regs 3#5)
    (h21 : sf.regs.regs 21#5 = s0.regs.regs 1#5)
    (hkept : ∀ j : BitVec 5, 23 ≤ j.toNat → j.toNat < 29 → sf.regs.regs j = s0.regs.regs j)
    (hv : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
      (sf.vregs.regs j).truncate 64 = (s0.vregs.regs j).truncate 64)
    (hm : sf.mem ⊨ libPushed repC env g.q e ∗ memRegion (s0.sp - 96#64 - 4256#64) 4256 ∗ Lent env.pl ∗
      OF g s0 R) :
    Reach cpu (P env.pl ex) (St env.pl sf 7724 sf.regs.regs (s0.sp - 96#64) sf.pstate sf.mem sf.vregs.regs)
      (Outcome env.pl (openS k cpu env) g R s0) := by
  obtain ⟨hctx, hinp, hout, hn, hchk, hol, hnl, hlc⟩ := hp
  set M := (s0.readReg64 .x3).toNat with hM
  have hMo : M ≤ g.io.o.length := by rw [hol]; unfold outRegionLen; split <;> omega
  obtain ⟨Rest, hsp, hjoin⟩ := io_split g.io M hok hMo
  unfold OF OJ at hm
  have q1 : sf.mem ⊨ ioSp g.io ∗ ((s0.readReg64 .x2 ↦ₛ g.lenCell) ∗ memRegion (s0.sp - 6144#64) 1792 ∗
      memRegion (s0.sp - 96#64 - 4256#64) 4256 ∗ OSv s0 ∗ memRegion (s0.sp - 96#64) 48 ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ∗
      (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗
      argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗ libPushed repC env g.q e ∗
      Lent env.pl ∗ R) := Satisfies.of_eq hm (by ac_rfl)
  have q2 := sat_sep_mono q1 hsp
  rw [sepConj_assoc] at q2
  have q3 := ChachaPolyPubfam.sat_bytes_region M (by simp; omega) q2
  have q4 : sf.mem ⊨ (s0.readReg64 .x2 ↦ₛ g.lenCell) ∗ (memRegion g.io.out M ∗ Rest ∗
      memRegion (s0.sp - 6144#64) 1792 ∗
      memRegion (s0.sp - 96#64 - 4256#64) 4256 ∗ OSv s0 ∗ memRegion (s0.sp - 96#64) 48 ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ∗
      (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗
      argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗ libPushed repC env g.q e ∗
      Lent env.pl ∗ R) := Satisfies.of_eq q3 (by ac_rfl)
  have q5 := ChachaPolyPubfam.sat_bytes_region 8 hlc q4
  have q6 : sf.mem ⊨ memRegion (s0.sp - 6144#64) 1792 ∗ memRegion (s0.sp - 96#64 - 4256#64) 4256 ∗
      (memRegion g.io.out M ∗ memRegion (s0.readReg64 .x2) 8 ∗ Rest ∗ OSv s0 ∗
      memRegion (s0.sp - 96#64) 48 ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ∗
      (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗
      argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗ libPushed repC env g.q e ∗
      Lent env.pl ∗ R) := Satisfies.of_eq q5 (by ac_rfl)
  have q7 := ChachaPolyPubfam.sat_merge (by bv_omega) (by omega) (by omega) q6
  set G : SepProp := memRegion (s0.sp - 96#64) 48 ∗ Rest ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ∗
      (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗
      argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗ libPushed repC env g.q e ∗
      Lent env.pl ∗ R with hG
  have q8 : sf.mem ⊨ memRegion g.io.out M ∗ memRegion (s0.readReg64 .x2) 8 ∗ OSv s0 ∗
      memRegion (s0.sp - 6144#64) 6048 ∗ G := Satisfies.of_eq q7 (by rw [hG]; ac_rfl)
  refine Reach.mono (otail (openS k cpu env) g R G hE hrun hC hal g.io.out
    (s0.readReg64 .x2) M (by rw [h20, hM, rr s0 3#5])
    (by rw [h21, hout, rr s0 1#5])
    (by rw [h19, rr s0 2#5]) q8 hkept hv (fun sf' hx0 hs' => ?_)) (fun _ hd => outcome_of_done hd)
  refine opost_err herr hx0 ?_
  rw [hG] at hs'
  have r1 : sf'.mem ⊨ ((g.io.out ↦ₛ zeros M) ∗ Rest) ∗ (memRegion (s0.sp - 48#64) 48 ∗
      (s0.readReg64 .x2 ↦ₛ zeros 8) ∗ memRegion (s0.sp - 6144#64) 6048 ∗
      memRegion (s0.sp - 96#64) 48 ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ∗
      (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗
      argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗ libPushed repC env g.q e ∗
      Lent env.pl ∗ R) := Satisfies.of_eq hs' (by ac_rfl)
  have r2 := sat_sep_mono r1 (hjoin (zeros M) (by simp [zeros]))
  have r3 : sf'.mem ⊨ argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ∗
      (argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗ g.io.post (zeros M ++ g.io.o.drop M) ∗
      memRegion (s0.sp - 48#64) 48 ∗
      (s0.readReg64 .x2 ↦ₛ zeros 8) ∗ memRegion (s0.sp - 6144#64) 6048 ∗
      memRegion (s0.sp - 96#64) 48 ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗
      libPushed repC env g.q e ∗ Lent env.pl ∗ R) := Satisfies.of_eq r2 (by ac_rfl)
  have r4 := sat_sep_mono r3 (argPre_post _ _ _ _ _)
  have r5 : sf'.mem ⊨ argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗
      (argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗ g.io.post (zeros M ++ g.io.o.drop M) ∗
      memRegion (s0.sp - 48#64) 48 ∗
      (s0.readReg64 .x2 ↦ₛ zeros 8) ∗ memRegion (s0.sp - 6144#64) 6048 ∗
      memRegion (s0.sp - 96#64) 48 ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗
      libPushed repC env g.q e ∗ Lent env.pl ∗ R) := Satisfies.of_eq r4 (by ac_rfl)
  have r6 := sat_sep_mono r5 (argPre_post _ _ _ _ _)
  have r7 : sf'.mem ⊨ memRegion (s0.sp - 6144#64) 6048 ∗ memRegion (s0.sp - 96#64) 48 ∗
      memRegion (s0.sp - 48#64) 48 ∗ (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗
      ((s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length)) ∗
      argPost g.adAt g.adAddr g.ad ∗ g.io.post (zeros M ++ g.io.o.drop M) ∗
      (s0.readReg64 .x2 ↦ₛ zeros 8) ∗ libPushed repC env g.q e ∗ Lent env.pl ∗ R) :=
    Satisfies.of_eq r6 (by ac_rfl)
  rw [← wordsAt2] at r7
  exact oframe_merge r7

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
/-! # Part F: `EVP_AEAD_CTX_open` — the ghost of the call of `EVP_AEAD_CTX_openv_detached`

The iovec covers the first `in_len - tl` bytes; the tag is the next `tl` bytes of the input (in place:
owned, inside the output region; separate: read-only or owned as the input); the rest of the output
region is the extra bytes of the run (`Extra`) the callee gives back unchanged. -/
/-- Read-only flag of the tag: that of a separate input, else owned. -/
def tagRo (b : IoBuf) : Bool :=
  match b.mode with
  | .separate ro => ro
  | _ => false

/-- The length of the iovec: `in_len - tl`. -/
abbrev pO (g : OneG) : Nat := g.io.x.length - g.ctx.tl

/-- The iovec `EVP_AEAD_CTX_open` passes. -/
def vO (g : OneG) : IoBuf :=
  { g.io with x := g.io.x.take (pO g), o := g.io.o.take (pO g), chk := pO g }

/-- Where the tag lies. -/
def tagAddr (g : OneG) : BitVec 64 := g.io.inp + BitVec.ofNat 64 (pO g)

/-- The rest of the output region: beyond the input in place, beyond the iovec else. -/
def exAddr (g : OneG) : BitVec 64 :=
  if g.io.mode = .inPlace then g.io.out + BitVec.ofNat 64 g.io.x.length
  else g.io.out + BitVec.ofNat 64 (pO g)

def exBytes (g : OneG) : List (BitVec 8) :=
  if g.io.mode = .inPlace then g.io.o.drop g.io.x.length else g.io.o.drop (pO g)

/-- The run after the iovec: the tag (in place), then the rest of the output region. -/
def exO (g : OneG) : Extra := (decide (g.io.mode = .inPlace), exBytes g)

/-- The ghost of the core call. -/
def vgO (g : OneG) : VecG where
  roI := false
  roA := false
  vs := [vO g]
  as := [chunkOf g]
  nonceAt := g.nonceAt
  nonce := g.nonce
  tagBuf := g.io.x.drop (pO g)
  roT := tagRo g.io
  lenCell := g.lenCell
  q := g.q

@[simp] theorem vgO_vs (g : OneG) : (vgO g).vs = [vO g] := rfl

@[simp] theorem vgO_as (g : OneG) : (vgO g).as = [chunkOf g] := rfl

@[simp] theorem vgO_nonceAt (g : OneG) : (vgO g).nonceAt = g.nonceAt := rfl

@[simp] theorem vgO_nonce (g : OneG) : (vgO g).nonce = g.nonce := rfl

@[simp] theorem vgO_tagBuf (g : OneG) : (vgO g).tagBuf = g.io.x.drop (pO g) := rfl

@[simp] theorem vgO_roT (g : OneG) : (vgO g).roT = tagRo g.io := rfl

@[simp] theorem vgO_q (g : OneG) : (vgO g).q = g.q := rfl

@[simp] theorem vgO_roI (g : OneG) : (vgO g).roI = false := rfl

@[simp] theorem vgO_roA (g : OneG) : (vgO g).roA = false := rfl

theorem bytesIn_split (ro : Bool) (a : BitVec 64) (bs : List (BitVec 8)) (p : Nat) (hp : p ≤ bs.length) :
    bytesIn ro a bs = bytesIn ro a (bs.take p) ∗ bytesIn ro (a + BitVec.ofNat 64 p) (bs.drop p) := by
  cases ro
  · simp only [bytesIn, Bool.false_eq_true, if_false]; exact pointsToBytes_split a bs p hp
  · simp only [bytesIn, if_true]; exact pointsToBytesRO_split a bs p hp

/-- The layout facts the split needs. -/
structure OLay (g : OneG) (m : Nat) : Prop where
  nov : g.io.mode ≠ .overlap
  ok : g.io.Ok
  tl : g.ctx.tl ≤ g.io.x.length
  pm : pO g ≤ m
  ol : g.io.o.length = outRegionLen g.io g.io.x.length m

theorem OLay.po {g : OneG} {m : Nat} (h : OLay g m) : pO g ≤ g.io.o.length := by
  have hpO : pO g = g.io.x.length - g.ctx.tl := rfl
  rw [h.ol]; unfold outRegionLen; have := h.pm; split <;> omega

theorem exO_tlen {g : OneG} {m : Nat} (h : OLay g m) :
    Extra.tlen (vgO g) (exO g) = if g.io.mode = .inPlace then g.ctx.tl else 0 := by
  have hpO : pO g = g.io.x.length - g.ctx.tl := rfl
  have htl := h.tl
  unfold Extra.tlen exO
  by_cases hm : g.io.mode = .inPlace
  · simp only [hm, decide_true, if_true, vgO_tagBuf, List.length_drop]; omega
  · simp only [hm, decide_false, Bool.false_eq_true, if_false]

theorem vO_olen {g : OneG} {m : Nat} (h : OLay g m) : (vO g).o.length = pO g := by
  have := h.po
  simp only [vO, List.length_take]; omega

theorem exO_at {g : OneG} {m : Nat} (h : OLay g m) : Extra.at (vgO g) (exO g) = exAddr g := by
  have hpO : pO g = g.io.x.length - g.ctx.tl := rfl
  have htl := h.tl
  simp only [Extra.at, vgO_vs]
  rw [exO_tlen h, vO_olen h]
  have e : (vO g).out = g.io.out := rfl
  rw [e]
  unfold exAddr
  by_cases hm : g.io.mode = .inPlace
  · simp only [hm, if_true]; congr 2; omega
  · simp only [hm, if_false, Nat.add_zero]

theorem exO_own {g : OneG} {m : Nat} (h : OLay g m) :
    Extra.own (vgO g) (exO g) = (exAddr g ↦ₛ exBytes g) := by
  unfold Extra.own; rw [exO_at h]; rfl

/-- The run is the whole output region. -/
theorem exO_regions {g : OneG} {m : Nat} (h : OLay g m) :
    Extra.regions (vgO g) (exO g) = [(g.io.out, g.io.o.length)] := by
  have hpO : pO g = g.io.x.length - g.ctx.tl := rfl
  have hpo := h.po
  have htl := h.tl
  simp only [Extra.regions, vgO_vs]
  rw [exO_tlen h, vO_olen h]
  have e : (vO g).out = g.io.out := rfl
  rw [e]
  by_cases hm : g.io.mode = .inPlace
  · have hok := h.ok
    unfold IoBuf.Ok at hok
    rw [hm] at hok
    obtain ⟨-, hn, -⟩ := hok
    simp only [exO, exBytes, hm, if_true, List.length_drop]
    congr 2; omega
  · simp only [exO, exBytes, hm, if_false, List.length_drop]
    congr 2; omega

/-- In place, the tag is owned and follows the iovec's output. -/
theorem exO_ok {g : OneG} {m : Nat} (h : OLay g m) : Extra.Ok (vgO g) (tagAddr g) (exO g) := by
  intro hb
  have hm : g.io.mode = .inPlace := by simpa [exO] using hb
  have hok := h.ok
  unfold IoBuf.Ok at hok
  rw [hm] at hok
  obtain ⟨hio, -, -⟩ := hok
  refine ⟨by simp only [vgO_roT, tagRo, hm], vO g, rfl, ?_⟩
  rw [vO_olen h]; unfold tagAddr; rw [hio]; rfl

/-- In place, the output region beyond the iovec: the tag, then the rest. -/
theorem inplace_tail {g : OneG} {m : Nat} (h : OLay g m) (hmode : g.io.mode = .inPlace) :
    ((g.io.out + BitVec.ofNat 64 (pO g)) ↦ₛ g.io.o.drop (pO g)) =
      ((g.io.out + BitVec.ofNat 64 (pO g)) ↦ₛ g.io.x.drop (pO g)) ∗
        ((g.io.out + BitVec.ofNat 64 g.io.x.length) ↦ₛ g.io.o.drop g.io.x.length) := by
  have hpO : pO g = g.io.x.length - g.ctx.tl := rfl
  have hok := h.ok
  unfold IoBuf.Ok at hok
  rw [hmode] at hok
  obtain ⟨-, hn, hx⟩ := hok
  have htl := h.tl
  have e1 : g.io.x.drop (pO g) = (g.io.o.drop (pO g)).take g.ctx.tl := by
    rw [← hx, List.drop_take]; congr 1; omega
  rw [pointsToBytes_split _ (g.io.o.drop (pO g)) g.ctx.tl (by simp; omega), ← e1, List.drop_drop,
    show g.io.out + BitVec.ofNat 64 (pO g) + BitVec.ofNat 64 g.ctx.tl =
      g.io.out + BitVec.ofNat 64 g.io.x.length by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega,
    show pO g + g.ctx.tl = g.io.x.length by omega]

/-- The buffers before the call: the iovec's, the tag, the rest of the output region. -/
theorem osplit {g : OneG} {m : Nat} (h : OLay g m) :
    ioSp g.io = ioSp (vO g) ∗ bytesIn (tagRo g.io) (tagAddr g) (g.io.x.drop (pO g)) ∗
      (exAddr g ↦ₛ exBytes g) := by
  have hpO : pO g = g.io.x.length - g.ctx.tl := rfl
  have hpo := h.po
  rcases hmode : g.io.mode with _ | ro | _
  · have hok := h.ok
    unfold IoBuf.Ok at hok
    rw [hmode] at hok
    obtain ⟨hio, -, -⟩ := hok
    simp only [ioSp, vO, tagRo, exAddr, exBytes, tagAddr, hmode, if_true, bytesIn, Bool.false_eq_true,
      if_false]
    rw [pointsToBytes_split g.io.out g.io.o (pO g) hpo, inplace_tail h hmode, hio]
  · simp only [ioSp, vO, tagRo, exAddr, exBytes, tagAddr, hmode, reduceCtorEq, if_false]
    rw [bytesIn_split ro g.io.inp g.io.x (pO g) (by omega),
      pointsToBytes_split g.io.out g.io.o (pO g) hpo]
    ac_rfl
  · exact absurd hmode h.nov

/-- The buffers after the call, the iovec's output holding `y`. -/
theorem ojoin {g : OneG} {m : Nat} (h : OLay g m) (y : List (BitVec 8)) (hy : y.length = pO g) :
    (vO g).post y ∗ bytesIn (tagRo g.io) (tagAddr g) (g.io.x.drop (pO g)) ∗ (exAddr g ↦ₛ exBytes g) =
      g.io.post (y ++ g.io.o.drop (pO g)) := by
  have hpO : pO g = g.io.x.length - g.ctx.tl := rfl
  have hpo := h.po
  rcases hmode : g.io.mode with _ | ro | _
  · have hok := h.ok
    unfold IoBuf.Ok at hok
    rw [hmode] at hok
    obtain ⟨hio, -, -⟩ := hok
    simp only [IoBuf.post, vO, tagRo, exAddr, exBytes, tagAddr, hmode, if_true, bytesIn,
      Bool.false_eq_true, if_false]
    rw [pointsToBytes_append, hy, inplace_tail h hmode, hio]
  · simp only [IoBuf.post, vO, tagRo, exAddr, exBytes, tagAddr, hmode, reduceCtorEq, if_false]
    rw [bytesIn_split ro g.io.inp g.io.x (pO g) (by omega), pointsToBytes_append, hy]
    ac_rfl
  · exact absurd hmode h.nov

theorem vO_ok {g : OneG} {m : Nat} (h : OLay g m) : (vO g).Ok := by
  have hpO : pO g = g.io.x.length - g.ctx.tl := rfl
  have hok := h.ok
  unfold IoBuf.Ok at hok ⊢
  rcases hmode : g.io.mode with _ | ro | _
  · rw [hmode] at hok
    obtain ⟨hio, hn, hx⟩ := hok
    simp only [vO, hmode]
    refine ⟨hio, by simp; omega, ?_⟩
    rw [← hx, List.take_take, List.take_take]
    congr 1; simp; omega
  · simp only [vO, hmode]
  · exact absurd hmode h.nov

theorem vO_len {g : OneG} {m : Nat} (h : OLay g m) :
    (vO g).o.length = (vO g).x.length ∧ (vO g).chk = (vO g).x.length := by
  have hpO : pO g = g.io.x.length - g.ctx.tl := rfl
  have hpo := h.po
  simp only [vO]
  constructor <;> simp <;> omega

theorem oerrEq (k : Kind) (g : OneG) {m : Nat} (h : OLay g m) (h16 : g.ctx.tl ≤ 16)
    (hx : g.io.x.length < 2 ^ 64) (had : g.ad.length < 2 ^ 64) :
    ctxOpenvDetErr k g.ctx (vgO g) = ctxOpenErr k g m := by
  have hpO : pO g = g.io.x.length - g.ctx.tl := rfl
  have htl := h.tl
  have hpm := h.pm
  have htb : (g.io.x.drop (pO g)).length = g.ctx.tl := by simp; omega
  have hS : (vgO g).Sized := by
    constructor
    · simp [vgO, vO, inputs]; omega
    · simp [vgO, aadOf, chunkOf]; exact had
  have hA : (vgO g).vs.any (·.mode = .overlap) = false := by
    simp [vgO, vO, h.nov]
  unfold ctxOpenvDetErr ctxOpenErr
  rw [if_neg (not_not.mpr hS), hA]
  simp only [vgO_tagBuf, htb, show ¬ (320 < g.ctx.tl) by omega, if_false, Bool.false_eq_true,
    show ¬ (g.io.x.length < g.ctx.tl) by omega, show ¬ (m < g.io.x.length - g.ctx.tl) by omega,
    if_neg h.nov]
  simp [vgO, vO, inputs, aadOf, chunkOf, pO]

/-! ## Reads inside the output region -/
theorem readInside_cov {s s' : State} {out a : BitVec 64} {o bs : List (BitVec 8)} {F F' : SepProp}
    (h : s.mem ⊨ (out ↦ₛ o) ∗ F) (h' : s'.mem ⊨ (out ↦ₛ o) ∗ F')
    (hr : ReadInside s a bs [(out, o.length)]) (rs : List (BitVec 64 × Nat))
    (hcov : ∀ x, InRegion out o.length x → ∃ r ∈ rs, InRegion r.1 r.2 x) : ReadInside s' a bs rs := by
  obtain ⟨h1, h2⟩ := hr
  have hin' : ∀ i, i < bs.length → InRegion out o.length (a + BitVec.ofNat 64 i) := by
    intro i hi
    obtain ⟨r, hr, hx⟩ := h2 i hi
    simp only [List.mem_singleton] at hr
    subst hr; exact hx
  refine ⟨?_, fun i hi => hcov _ (hin' i hi)⟩
  rw [← readBytes_transfer h h' bs.length a hin']; exact h1

theorem cover2 (out x : BitVec 64) (L p : Nat) (hp : p ≤ L) (hL : L < 2 ^ 64)
    (hx : InRegion out L x) :
    InRegion out p x ∨ InRegion (out + BitVec.ofNat 64 p) (L - p) x := by
  unfold InRegion at hx ⊢
  by_cases h : (x - out).toNat < p
  · exact Or.inl h
  · right
    have e : (x - (out + BitVec.ofNat 64 p)).toNat = (x - out).toNat - p := by
      rw [show x - (out + BitVec.ofNat 64 p) = (x - out) - BitVec.ofNat 64 p by bv_omega,
        BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

/-- The regions the core call sees cover the output region. -/
theorem ocover {g : OneG} {m : Nat} (h : OLay g m) (hL : g.io.o.length < 2 ^ 64) :
    ∀ x, InRegion g.io.out g.io.o.length x →
      ∃ r ∈ outRegions [vO g] ++ [(tagAddr g, (g.io.x.drop (pO g)).length)] ++
        [(exAddr g, (exBytes g).length)], InRegion r.1 r.2 x := by
  have hpO : pO g = g.io.x.length - g.ctx.tl := rfl
  intro x hx
  have hpo := h.po
  have ht : (g.io.o.take (pO g)).length = pO g := by simp; omega
  rcases cover2 g.io.out x g.io.o.length (pO g) hpo hL hx with h1 | h1
  · exact ⟨(g.io.out, (g.io.o.take (pO g)).length), by simp [outRegions, vO], by rw [ht]; exact h1⟩
  · rcases hmode : g.io.mode with _ | ro | _
    · have hok := h.ok
      unfold IoBuf.Ok at hok
      rw [hmode] at hok
      obtain ⟨hio, hn, -⟩ := hok
      have htl := h.tl
      have hb : g.io.out + BitVec.ofNat 64 (pO g) + BitVec.ofNat 64 g.ctx.tl =
          g.io.out + BitVec.ofNat 64 g.io.x.length := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
      rcases cover2 (g.io.out + BitVec.ofNat 64 (pO g)) x (g.io.o.length - pO g) g.ctx.tl
        (by omega) (by omega) h1 with h2 | h2
      · refine ⟨(tagAddr g, (g.io.x.drop (pO g)).length), by simp, ?_⟩
        simp only [tagAddr, hio]
        rw [show (g.io.x.drop (pO g)).length = g.ctx.tl by simp; omega]; exact h2
      · refine ⟨(exAddr g, (exBytes g).length), by simp, ?_⟩
        simp only [exAddr, exBytes, hmode, if_true, List.length_drop]
        rw [← hb, show g.io.o.length - g.io.x.length = g.io.o.length - pO g - g.ctx.tl by omega]
        exact h2
    · refine ⟨(exAddr g, (exBytes g).length), by simp, ?_⟩
      simp only [exAddr, exBytes, hmode, reduceCtorEq, if_false, List.length_drop]
      exact h1
    · exact absurd hmode h.nov

/-! ## The arrays on the stack -/
def OCS (s0 : State) (g : OneG) : SepProp :=
  wordsAt (s0.sp - 96#64) [1#64] ∗ bytesIn false (s0.sp - 96#64 + 0x18#64) (vO g).iovecBytes ∗
    bytesIn false (s0.sp - 96#64 + 0x08#64) (chunkOf g).ivecBytes

theorem oloc_cs {s0 : State} {g : OneG} (ho : g.io.out = s0.regs.regs 1#5)
    (hi : g.io.inp = s0.regs.regs 6#5)
    (hn : (s0.regs.regs 7#5 - BitVec.ofNat 64 g.ctx.tl).toNat = pO g) :
    OLoc s0 g.ctx.tl g.adAddr (BitVec.ofNat 64 g.ad.length) ⊢ OCS s0 g := by
  have e1 : (vO g).iovecBytes = leN 8 (s0.regs.regs 1#5).toNat ++ leN 8 (s0.regs.regs 6#5).toNat ++
      leN 8 (s0.regs.regs 7#5 - BitVec.ofNat 64 g.ctx.tl).toNat := by
    simp only [IoBuf.iovecBytes, vO, ho, hi, hn, List.length_take]
    congr 2; simp [pO]
  have e2 : (chunkOf g).ivecBytes = leN 8 g.adAddr.toNat ++ leN 8 (BitVec.ofNat 64 g.ad.length).toNat := by
    simp only [AadChunk.ivecBytes, chunkOf, leN8_ofNat]
  simp only [OLoc, OCS, e1, e2, bytesIn, if_false, Bool.false_eq_true, bytes2, bytes3, wordsAt1]
  rw [show s0.sp - 96#64 + 0x18#64 + 8#64 = s0.sp - 96#64 + 0x20#64 by bv_omega,
    show s0.sp - 96#64 + 0x18#64 + 16#64 = s0.sp - 96#64 + 0x28#64 by bv_omega,
    show s0.sp - 96#64 + 0x08#64 + 8#64 = s0.sp - 96#64 + 0x10#64 by bv_omega]
  exact Entails.of_eq (by ac_rfl)

theorem ocs_region {m : Memory} {s0 : State} {g : OneG} {F : SepProp}
    (h : m ⊨ OCS s0 g ∗ F) : m ⊨ memRegion (s0.sp - 96#64) 48 ∗ F := by
  unfold OCS bytesIn at h
  simp only [if_false, Bool.false_eq_true, sepConj_assoc] at h
  have l1 : ((vO g).iovecBytes).length = 24 := by simp [IoBuf.iovecBytes, leN_length]
  have l2 : ((chunkOf g).ivecBytes).length = 16 := by simp [AadChunk.ivecBytes, leN_length]
  have l3 : ((([1#64] : List (BitVec 64)).flatMap fun v => leN 8 v.toNat)).length = 8 := by
    simp [leN_length]
  unfold wordsAt at h
  have h1 := ChachaPolyPubfam.sat_bytes_region 8 l3 h
  have h2 := ChachaPolyPubfam.sat_bytes_region 16 l2 (Satisfies.of_eq h1 (by ac_rfl) :
    m ⊨ ((s0.sp - 96#64 + 0x08#64) ↦ₛ (chunkOf g).ivecBytes) ∗ (memRegion (s0.sp - 96#64) 8 ∗
      ((s0.sp - 96#64 + 0x18#64) ↦ₛ (vO g).iovecBytes) ∗ F))
  have h3 := ChachaPolyPubfam.sat_bytes_region 24 l1 (Satisfies.of_eq h2 (by ac_rfl) :
    m ⊨ ((s0.sp - 96#64 + 0x18#64) ↦ₛ (vO g).iovecBytes) ∗ (memRegion (s0.sp - 96#64) 8 ∗
      memRegion (s0.sp - 96#64 + 0x08#64) 16 ∗ F))
  have h4 := ChachaPolyPubfam.sat_merge (n := 8) (k := 16) (by bv_omega) (by omega) (by omega)
    (Satisfies.of_eq h3 (by ac_rfl) : m ⊨ memRegion (s0.sp - 96#64) 8 ∗
      memRegion (s0.sp - 96#64 + 0x08#64) 16 ∗ (memRegion (s0.sp - 96#64 + 0x18#64) 24 ∗ F))
  exact ChachaPolyPubfam.sat_merge (n := 8 + 16) (k := 24) (by bv_omega) (by omega) (by omega) h4

theorem Bnd_oloc {s0 : State} {tl : Nat} {a l : BitVec 64} (h : UserSpace.Range (s0.sp - 96#64) 48) :
    ChachaPolyPubfam.B.Bnd (OLoc s0 tl a l) := by
  have r : ∀ o : Nat, o + 8 ≤ 48 → UserSpace.Range (s0.sp - 96#64 + BitVec.ofNat 64 o) 8 :=
    fun o ho => ChachaPolyPubfam.B.Range_add_ofNat h ho
  have r0 : UserSpace.Range (s0.sp - 96#64) 8 := ChachaPolyPubfam.B.Range_mono h (by omega)
  unfold OLoc
  refine ChachaPolyPubfam.B.Bnd_sep (Bnd_cell r0) (ChachaPolyPubfam.B.Bnd_sep (Bnd_cell (r 8 (by omega)))
    (ChachaPolyPubfam.B.Bnd_sep (Bnd_cell (r 16 (by omega)))
    (ChachaPolyPubfam.B.Bnd_sep (Bnd_cell (r 24 (by omega))) (ChachaPolyPubfam.B.Bnd_sep
    (Bnd_cell (r 32 (by omega))) (Bnd_cell (r 40 (by omega)))))))

end ChachaPolyPubfam.Open.PartF
end


section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
/-! # Part F: `EVP_AEAD_CTX_open` — the call of `EVP_AEAD_CTX_openv_detached` under
`openvDetCoreSpec` -/
theorem sub_tl (a : BitVec 64) (n tl : Nat) (hn : a.toNat = n) (h : tl ≤ n) :
    a - BitVec.ofNat 64 tl = BitVec.ofNat 64 (n - tl) := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega),
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem oent_core {k : Kind} {env : LibEnv} {g : OneG} {s0 s' : State} {m : Nat}
    (hsp : s'.sp = s0.sp - 96#64)
    (h0 : s'.readReg64 .x0 = s0.readReg64 .x0) (h1 : s'.readReg64 .x1 = s0.sp - 96#64 + 0x18#64)
    (h2 : s'.readReg64 .x2 = 1#64) (h3 : s'.readReg64 .x3 = s0.readReg64 .x4)
    (h4 : s'.readReg64 .x4 = s0.readReg64 .x5) (h5 : s'.readReg64 .x5 = tagAddr g)
    (h6 : s'.readReg64 .x6 = BitVec.ofNat 64 g.ctx.tl) (h7 : s'.readReg64 .x7 = s0.sp - 96#64 + 0x08#64)
    (hp : OPure k env g s0) (hL : OLay g m)
    (hT : ∀ a bs (rs : List (BitVec 64 × Nat)),
      (∀ x, InRegion g.io.out g.io.o.length x → ∃ r ∈ rs, InRegion r.1 r.2 x) →
      ReadInside s0 a bs g.outRegion → ReadInside s' a bs rs)
    (hcov : ∀ x, InRegion g.io.out g.io.o.length x →
      ∃ r ∈ outRegions [vO g] ++ [(tagAddr g, (g.io.x.drop (pO g)).length)] ++
        [(exAddr g, (exBytes g).length)], InRegion r.1 r.2 x) :
    OW env g s0 ∗ OCS s0 g ∗ memRegion (s0.sp - 5584#64) 5488 ⊢
      ((openvDetCoreSpec k cpu env).pre ((g.ctx, vgO g), exO g) s' ∗ Lent env.pl) ∗
        (s0.readReg64 .x2 ↦ₛ g.lenCell) := by
  obtain ⟨hctx, hinp, hout, hn, hchk, hol, hnl, hlc⟩ := hp
  have h16 : g.ctx.tl ≤ 16 := hctx.2.2.2.2.2.2
  have hψ := vO_len hL
  have hokv := vO_ok hL
  have hfr : fr "EVP_AEAD_CTX_openv_detached" = 5488 := rfl
  have htb : (g.io.x.drop (pO g)).length = g.ctx.tl := by
    have := hL.tl; simp only [List.length_drop, pO]; omega
  simp only [openvDetCoreSpec, Spec.allowOomWhen, vgO_vs, vgO_as, vgO_nonceAt, vgO_nonce, vgO_tagBuf,
    vgO_roT, vgO_q, vgO_roI, vgO_roA, iovecsPre_one, aadPre, List.map, sepAll, arraysPre,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_singleton, exO_own hL, exO_regions hL]
  refine Entails.trans ?_ (Entails.of_eq (sepConj_assoc _ _ _).symm)
  refine ent_pure_r ⟨hctx, by rw [h2]; rfl, by rw [h4]; exact hnl,
    by rw [h6, htb, BitVec.toNat_ofNat]; omega, fun _ => ⟨rfl, rfl⟩, by rw [h5]; exact exO_ok hL⟩ ?_
  rw [ioPre_eq, pure_sepConj_eq _ hψ, pure_sepConj_eq _ hokv]
  simp only [h0, h1, h3, h5, h7, hsp, hfr, frame, stackFrame, chunkOf]
  rw [show s0.sp - 96#64 - BitVec.ofNat 64 5488 = s0.sp - 5584#64 by bv_omega]
  unfold OW OJ OCS
  rw [osplit hL]
  have hA : argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ⊢
      argPre g.nonceAt s' [(g.io.out, g.io.o.length)] (s0.readReg64 .x4) g.nonce :=
    argPre_tr _ _ _ _ _ _ _ fun _ h => hT _ _ _ (fun x hx => ⟨_, List.mem_singleton_self _, hx⟩) h
  have hB : argPre g.adAt s0 g.outRegion g.adAddr g.ad ⊢
      argPre g.adAt s' [(g.io.out, g.io.o.length)] g.adAddr g.ad :=
    argPre_tr _ _ _ _ _ _ _ fun _ h => hT _ _ _ (fun x hx => ⟨_, List.mem_singleton_self _, hx⟩) h
  refine Entails.trans (Entails.of_eq (Q := (argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ∗
      argPre g.adAt s0 g.outRegion g.adAddr g.ad) ∗
      (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ ioSp (vO g) ∗
      bytesIn (tagRo g.io) (tagAddr g) (g.io.x.drop (pO g)) ∗ (exAddr g ↦ₛ exBytes g) ∗
      (s0.readReg64 .x2 ↦ₛ g.lenCell) ∗
      libState repC env g.q ∗ Lent env.pl ∗ wordsAt (s0.sp - 96#64) [1#64] ∗
      bytesIn false (s0.sp - 96#64 + 0x18#64) (vO g).iovecBytes ∗
      bytesIn false (s0.sp - 96#64 + 0x08#64) (chunkOf g).ivecBytes ∗
      memRegion (s0.sp - 5584#64) 5488)) (by ac_rfl))
    (Entails.trans (sepConj_mono (sepConj_mono hA hB) (Entails.refl _))
      (Entails.of_eq (by simp only [chunkOf]; ac_rfl)))

/-- After a failed call (index 67, `w0 = 0`), the output region holding `in_len - tl` zero bytes
then its old bytes: zero `max_out_len` bytes of it, `*out_len`, return 0. -/
theorem ofailFin {k : Kind} {env : LibEnv} (hE : EnvOk cpu env ex) {g : OneG} {s0 : State}
    {R : SepProp} (hal : s0.sp &&& 0b1111#64 = 0#64) (hp : OPure k env g s0) (hok : g.io.Ok)
    (hpo : pO g ≤ g.io.o.length)
    {e : BitVec 32} (herr : ctxOpenErr k g (s0.readReg64 .x3).toNat = some e)
    {sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState} {M : Memory}
    {v : BitVec 5 → BitVec 128} (hC : (P env.pl ex).CodeLoaded M) (hpm : pO g ≤ (s0.readReg64 .x3).toNat)
    (h0 : (r 0#5).truncate 32 = 0#32)
    (h19 : r 19#5 = s0.regs.regs 2#5) (h20 : r 20#5 = s0.regs.regs 3#5)
    (h21 : r 21#5 = s0.regs.regs 1#5)
    (hkept : ∀ j : BitVec 5, 23 ≤ j.toNat → j.toNat < 29 → r j = s0.regs.regs j)
    (hv : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 → (v j).truncate 64 = (s0.vregs.regs j).truncate 64)
    (hm : M ⊨ g.io.post (zeros (pO g) ++ g.io.o.drop (pO g)) ∗ (s0.readReg64 .x2 ↦ₛ g.lenCell) ∗
      memRegion (s0.sp - 6144#64) 6048 ∗ OSv s0 ∗ memRegion (s0.sp - 96#64) 48 ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗
      argPost g.adAt g.adAddr g.ad ∗ (s0.sp ↦₆₄ g.adAddr) ∗
      ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ libPushed repC env g.q e ∗ Lent env.pl ∗ R) :
    Reach cpu (P env.pl ex) (St env.pl sb 7708 r (s0.sp - 96#64) ps M v)
      (Outcome env.pl (openS k cpu env) g R s0) := by
  obtain ⟨hctx, hinp, hout, hn, hchk, hol, hnl, hlc⟩ := hp
  set mm := (s0.readReg64 .x3).toNat with hmm
  set y := zeros (pO g) ++ g.io.o.drop (pO g) with hyd
  have hy : y.length = g.io.o.length := by simp [hyd, zeros]; omega
  have hMo : mm ≤ g.io.o.length := by rw [hol]; unfold outRegionLen; split <;> omega
  obtain ⟨Rest, hs1, hj1⟩ := post_split g.io hok y hy mm (by omega)
  have q1 := sat_sep_mono hm hs1
  rw [sepConj_assoc] at q1
  have q2 := ChachaPolyPubfam.sat_bytes_region mm (by simp; omega) q1
  have q3 : M ⊨ (s0.readReg64 .x2 ↦ₛ g.lenCell) ∗ (memRegion g.io.out mm ∗ Rest ∗
      memRegion (s0.sp - 6144#64) 6048 ∗ OSv s0 ∗ memRegion (s0.sp - 96#64) 48 ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗
      argPost g.adAt g.adAddr g.ad ∗ (s0.sp ↦₆₄ g.adAddr) ∗
      ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ libPushed repC env g.q e ∗ Lent env.pl ∗ R) :=
    Satisfies.of_eq q2 (by ac_rfl)
  have q4 := ChachaPolyPubfam.sat_bytes_region 8 hlc q3
  set G : SepProp := Rest ∗ memRegion (s0.sp - 96#64) 48 ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗
      argPost g.adAt g.adAddr g.ad ∗ (s0.sp ↦₆₄ g.adAddr) ∗
      ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ libPushed repC env g.q e ∗ Lent env.pl ∗ R with hG
  have q5 : M ⊨ memRegion g.io.out mm ∗ memRegion (s0.readReg64 .x2) 8 ∗ OSv s0 ∗
      memRegion (s0.sp - 6144#64) 6048 ∗ G := Satisfies.of_eq q4 (by rw [hG]; ac_rfl)
  refine Reach.mono (ofail (openS k cpu env) g R G hE hrun hC hal g.io.out (s0.readReg64 .x2) mm h0
    (by rw [h20, hmm, rr s0 3#5]) (by rw [h21, hout, rr s0 1#5]) (by rw [h19, rr s0 2#5]) q5 hkept hv
    (fun sf' hx0 hs' => ?_)) (fun _ hd => outcome_of_done hd)
  refine opost_err herr hx0 ?_
  rw [hG] at hs'
  have r1 := sat_sep_mono (Satisfies.of_eq hs' (by ac_rfl) : sf'.mem ⊨ ((g.io.out ↦ₛ zeros mm) ∗ Rest) ∗
    (memRegion (s0.sp - 48#64) 48 ∗ (s0.readReg64 .x2 ↦ₛ zeros 8) ∗ memRegion (s0.sp - 6144#64) 6048 ∗
      memRegion (s0.sp - 96#64) 48 ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗
      argPost g.adAt g.adAddr g.ad ∗ (s0.sp ↦₆₄ g.adAddr) ∗
      ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ libPushed repC env g.q e ∗ Lent env.pl ∗ R))
    (hj1 (zeros mm) (by simp [zeros]))
  have hyd' : y.drop mm = g.io.o.drop mm := by
    have hzl : (zeros (pO g)).length = pO g := by unfold zeros; simp
    rw [hyd, List.drop_append, List.drop_eq_nil_of_le (by rw [hzl]; omega), List.nil_append,
      List.drop_drop, hzl]
    congr 1; omega
  rw [hyd'] at r1
  have r2 : sf'.mem ⊨ memRegion (s0.sp - 6144#64) 6048 ∗ memRegion (s0.sp - 96#64) 48 ∗
      memRegion (s0.sp - 48#64) 48 ∗ (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗
      ((s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length)) ∗
      argPost g.adAt g.adAddr g.ad ∗ g.io.post (zeros mm ++ g.io.o.drop mm) ∗
      (s0.readReg64 .x2 ↦ₛ zeros 8) ∗ libPushed repC env g.q e ∗ Lent env.pl ∗ R) :=
    Satisfies.of_eq r1 (by ac_rfl)
  rw [← wordsAt2] at r2
  exact oframe_merge r2

/-! # Part F: `EVP_AEAD_CTX_open` — the core call and its two outcomes -/
/-- What the call keeps beside its locals: the saved registers, the AD words, the rest. -/
abbrev OKeep (g : OneG) (s0 : State) (R : SepProp) : SepProp :=
  OSv s0 ∗ (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ R

theorem opathCore {k : Kind} {env : LibEnv} (hE : EnvOk cpu env ex) {g : OneG} {s0 : State}
    {R : SepProp} (hrun : s0.status = .Running) (hal : s0.sp &&& 0b1111#64 = 0#64)
    (hp : OPure k env g s0) (hok : g.io.Ok) (hL : OLay g (s0.readReg64 .x3).toNat)
    (hRng : UserSpace.Range (s0.sp - 6144#64) 6144) (had : g.ad.length < 2 ^ 64)
    (hRI : ∀ (s' : State) (F' : SepProp), (s'.mem ⊨ (g.io.out ↦ₛ g.io.o) ∗ F') →
      ∀ a bs (rs : List (BitVec 64 × Nat)),
        (∀ x, InRegion g.io.out g.io.o.length x → ∃ r ∈ rs, InRegion r.1 r.2 x) →
        ReadInside s0 a bs g.outRegion → ReadInside s' a bs rs)
    {r : BitVec 5 → BitVec 64} {ps : PState} {M : Memory} (hcr : OCRegs s0 g.ctx.tl r)
    (hC : (P env.pl ex).CodeLoaded M)
    (hM : M ⊨ OLoc s0 g.ctx.tl g.adAddr (BitVec.ofNat 64 g.ad.length) ∗
      (OSv s0 ∗ (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗
      (memRegion (s0.sp - 6144#64) 6048 ∗ UserSpace.within (OW env g s0) ∗ R))) :
    Reach cpu (P env.pl ex) (St env.pl s0 7704 r (s0.sp - 96#64) ps M s0.vregs.regs)
      (Outcome env.pl (openS k cpu env) g R s0) := by
  have S := sl_open
  have hP := placeable hE
  have hal1 : (s0.sp - 96#64) &&& 0b1111#64 = 0#64 := align_sub _ 96 (by decide) (by decide) hal
  have hp0 := hp
  obtain ⟨hctx, hinp, hout, hn, hchk, hol, hnl, hlc⟩ := hp
  have h16 : g.ctx.tl ≤ 16 := hctx.2.2.2.2.2.2
  have htl := hL.tl
  have hpm := hL.pm
  have hpo := hL.po
  have hpO : pO g = g.io.x.length - g.ctx.tl := rfl
  refine go_call hP hrun hC S 66 7704 0x1e60 "EVP_AEAD_CTX_openv_detached" (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  -- ranges
  have hRb : UserSpace.Range (s0.sp - 96#64) 48 := by
    have := ChachaPolyPubfam.B.Range_add_ofNat (o := 6048) (k := 48) hRng (by omega)
    rwa [show s0.sp - 6144#64 + BitVec.ofNat 64 6048 = s0.sp - 96#64 by bv_omega] at this
  have hRf : UserSpace.Range (s0.sp - 5584#64) 5488 := by
    have := ChachaPolyPubfam.B.Range_add_ofNat (o := 560) (k := 5488) hRng (by omega)
    rwa [show s0.sp - 6144#64 + BitVec.ofNat 64 560 = s0.sp - 5584#64 by bv_omega] at this
  -- the frame below the locals: 560 bytes kept, 5488 for the callee
  have hM6 : M ⊨ memRegion (s0.sp - 6144#64) 6048 ∗ (OLoc s0 g.ctx.tl g.adAddr (BitVec.ofNat 64 g.ad.length) ∗
      UserSpace.within (OW env g s0) ∗ OKeep g s0 R) :=
    Satisfies.of_eq hM (by simp only [OKeep]; ac_rfl)
  have hm1 := ChachaPolyPubfam.sat_split 560 5488 (by omega) (hM6 :
    M ⊨ memRegion (s0.sp - 6144#64) (560 + 5488) ∗ (OLoc s0 g.ctx.tl g.adAddr (BitVec.ofNat 64 g.ad.length) ∗
      UserSpace.within (OW env g s0) ∗ OKeep g s0 R))
  rw [show s0.sp - 6144#64 + BitVec.ofNat 64 560 = s0.sp - 5584#64 by bv_omega] at hm1
  -- the output region in `M`
  have hW' := ChachaPolyPubfam.B.unwithin (Satisfies.of_eq hm1 (by ac_rfl) :
    M ⊨ UserSpace.within (OW env g s0) ∗ (memRegion (s0.sp - 6144#64) 560 ∗
      memRegion (s0.sp - 5584#64) 5488 ∗ OLoc s0 g.ctx.tl g.adAddr (BitVec.ofNat 64 g.ad.length) ∗
      OKeep g s0 R))
  unfold OW OJ at hW'
  obtain ⟨F', hOut⟩ := sat_out hok (Satisfies.of_eq hW' (by ac_rfl) : M ⊨ ioSp g.io ∗
    (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ (s0.readReg64 .x2 ↦ₛ g.lenCell) ∗
    argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ∗
    argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗ libState repC env g.q ∗ Lent env.pl ∗
    (memRegion (s0.sp - 6144#64) 560 ∗
      memRegion (s0.sp - 5584#64) 5488 ∗ OLoc s0 g.ctx.tl g.adAddr (BitVec.ofNat 64 g.ad.length) ∗
      OKeep g s0 R)))
  -- the precondition of the call
  have n1 : M ⊨ OLoc s0 g.ctx.tl g.adAddr (BitVec.ofNat 64 g.ad.length) ∗
      (memRegion (s0.sp - 5584#64) 5488 ∗ (UserSpace.within (OW env g s0) ∗
      (memRegion (s0.sp - 6144#64) 560 ∗ OKeep g s0 R))) := Satisfies.of_eq hm1 (by ac_rfl)
  have n2 := ChachaPolyPubfam.B.within_pre (Bnd_oloc hRb) n1
  have n3 := ChachaPolyPubfam.B.within_pre (ChachaPolyPubfam.B.Bnd_memRegion _ _ hRf)
    (Satisfies.of_eq n2 (by ac_rfl) : M ⊨ memRegion (s0.sp - 5584#64) 5488 ∗
      (UserSpace.within (OLoc s0 g.ctx.tl g.adAddr (BitVec.ofNat 64 g.ad.length)) ∗
      (UserSpace.within (OW env g s0) ∗ (memRegion (s0.sp - 6144#64) 560 ∗ OKeep g s0 R))))
  have hout1 : g.io.out = s0.regs.regs 1#5 := by rw [hout, rr s0 1#5]
  have hinp1 : g.io.inp = s0.regs.regs 6#5 := by rw [hinp, rr s0 6#5]
  have hn7 : (s0.regs.regs 7#5).toNat = g.io.x.length := by rw [← rr s0 7#5]; exact hn
  have hsub : s0.regs.regs 7#5 - BitVec.ofNat 64 g.ctx.tl = BitVec.ofNat 64 (pO g) :=
    sub_tl _ _ _ hn7 htl
  have hnl64 : g.io.x.length < 2 ^ 64 := by rw [← hn]; exact (s0.readReg64 .x7).isLt
  have hsubN : (s0.regs.regs 7#5 - BitVec.ofNat 64 g.ctx.tl).toNat = pO g := by
    rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have n4 := within_mono' (Satisfies.of_eq n3 (by ac_rfl) :
    M ⊨ UserSpace.within (OLoc s0 g.ctx.tl g.adAddr (BitVec.ofNat 64 g.ad.length)) ∗
      (UserSpace.within (memRegion (s0.sp - 5584#64) 5488) ∗ UserSpace.within (OW env g s0) ∗
      (memRegion (s0.sp - 6144#64) 560 ∗ OKeep g s0 R)))
    (oloc_cs hout1 hinp1 hsubN)
  have n6 := within_merge' n4
  have n7 := within_merge' (Satisfies.of_eq n6 (by ac_rfl) :
    M ⊨ UserSpace.within (OW env g s0) ∗
      UserSpace.within (OCS s0 g ∗ memRegion (s0.sp - 5584#64) 5488) ∗
      (memRegion (s0.sp - 6144#64) 560 ∗ OKeep g s0 R))
  -- the registers of the call
  set s' := mkS s0 (A env.pl 0x1e60) (upd r 30#5 (A env.pl (7704 + 4))) (s0.sp - 96#64)
    ps M s0.vregs.regs with hs'
  have g0 : s'.readReg64 .x0 = s0.readReg64 .x0 := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x0, rr s0 0#5]
  have g1 : s'.readReg64 .x1 = s0.sp - 96#64 + 0x18#64 := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x1]
  have g2 : s'.readReg64 .x2 = 1#64 := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x2]
  have g3 : s'.readReg64 .x3 = s0.readReg64 .x4 := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x3, rr s0 4#5]
  have g4 : s'.readReg64 .x4 = s0.readReg64 .x5 := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x4, rr s0 5#5]
  have g5 : s'.readReg64 .x5 = tagAddr g := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]
    rw [hcr.x5, hsub, tagAddr, hinp1]
  have g6 : s'.readReg64 .x6 = BitVec.ofNat 64 g.ctx.tl := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x6]
  have g7 : s'.readReg64 .x7 = s0.sp - 96#64 + 0x08#64 := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x7]
  have hT : ∀ a bs (rs : List (BitVec 64 × Nat)),
      (∀ x, InRegion g.io.out g.io.o.length x → ∃ r ∈ rs, InRegion r.1 r.2 x) →
      ReadInside s0 a bs g.outRegion → ReadInside s' a bs rs :=
    fun a bs rs hc h => hRI s' F' hOut a bs rs hc h
  have hm3 : (s0.readReg64 .x3).toNat < 2 ^ 64 := (s0.readReg64 .x3).isLt
  have hL64 : g.io.o.length < 2 ^ 64 := by
    rw [hol]; unfold outRegionLen; split <;> omega
  have herrEq : ctxOpenvDetErr k g.ctx (vgO g) = ctxOpenErr k g (s0.readReg64 .x3).toNat :=
    oerrEq k g hL h16 hnl64 had
  have n8 := within_mono' n7 (oent_core (k := k) (cpu := cpu) rfl g0 g1 g2 g3 g4 g5 g6 g7 hp0 hL hT
    (ocover hL hL64))
  have n9 := ChachaPolyPubfam.B.within_split' n8
  refine call_codeOk_gen ((g.ctx, vgO g), exO g) (openvDetCore_ok k).2 hE (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fnAddr_of (by unfold bsslAeadText; decide +kernel)).symm _ hrun hal1 hC n9
    (fun sf hret hpost => ?_) (fun sf hs hsf => ?_)
  rotate_left
  · have h' := hsf
    simp only [openvDetCoreSpec, Spec.allowOomWhen] at h'
    rw [sat_pure_sep] at h'
    obtain ⟨⟨hq, hsome⟩, hF⟩ := h'
    rw [herrEq] at hsome
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hsome
    simp only [OKeep] at hF
    exact ooom_err he hq hs (sat_right (sat_right (sat_right (sat_right (sat_right hF)))))
  have gsp : s'.sp = s0.sp - 96#64 := rfl
  have hpost' : sf.mem ⊨ (openvDetCoreSpec k cpu env).post ((g.ctx, vgO g), exO g) s' sf ∗
      Lent env.pl ∗ (UserSpace.within (s0.readReg64 .x2 ↦ₛ g.lenCell) ∗
      (memRegion (s0.sp - 6144#64) 560 ∗ OKeep g s0 R)) := hpost
  have hfr : fr "EVP_AEAD_CTX_openv_detached" = 5488 := rfl
  simp only [openvDetCoreSpec, Spec.allowOomWhen, herrEq, g0, g1, g3, g5, g7, gsp, hfr, frame,
    stackFrame, vgO_vs, vgO_as, vgO_roI, vgO_roA, vgO_nonceAt, vgO_nonce, vgO_tagBuf, vgO_roT,
    vgO_q, List.length_singleton, aadPost, List.map, sepAll, arraysPre, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, exO_own hL, emp_sepConj, cutLike_one,
    zerosLike, iovecsPost_one] at hpost'
  rw [show s0.sp - 96#64 - BitVec.ofNat 64 5488 = s0.sp - 5584#64 by bv_omega] at hpost'
  have hs : sf = mkS sf (A env.pl 7708) sf.regs.regs (s0.sp - 96#64) sf.pstate sf.mem sf.vregs.regs := by
    conv => lhs; rw [← mkS_self sf]
    rw [hret.pc, hret.sp, upd_same]
  refine Reach.congr hs.symm ?_
  have hk : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → sf.regs.regs j = r j := by
    intro j h1 h2; rw [hret.kept j h1 h2]; exact upd_hi h1 h2
  have hkr : ∀ j : BitVec 5, 23 ≤ j.toNat → j.toNat < 29 → sf.regs.regs j = s0.regs.regs j :=
    fun j h1 h2 => by rw [hk j (by omega) (by omega), hcr.kept j h1 h2]
  have hv : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
      (sf.vregs.regs j).truncate 64 = (s0.vregs.regs j).truncate 64 :=
    fun j h1 h2 => hret.vkept j h1 h2
  rcases hce : ctxOpenErr k g (s0.readReg64 .x3).toNat with _ | e <;> simp only [hce] at hpost'
  · -- success
    simp only [sepConj_assoc, sep_pure_comm] at hpost'
    rw [sat_pure_sep] at hpost'
    obtain ⟨hx0, hpost'⟩ := hpost'
    have hin : inputs [vO g] = g.io.x.take (pO g) := by simp [inputs, vO]
    have hcl := stream_length k g.ctx.key g.nonce (g.io.x.take (pO g))
    have hxl : (g.io.x.take (pO g)).length = pO g := by simp only [List.length_take]; omega
    rw [hin, List.take_of_length_le (by simp only [vO]; try omega)] at hpost'
    have h0 : (sf.regs.regs 0#5).truncate 32 ≠ 0#32 := by
      rw [readReg32_x0] at hx0; rw [hx0]; decide
    set pt := k.stream g.ctx.key g.nonce (g.io.x.take (pO g)) with hpt
    have q0 := ChachaPolyPubfam.B.unwithin (Satisfies.of_eq hpost' (by ac_rfl) :
      sf.mem ⊨ UserSpace.within (s0.readReg64 .x2 ↦ₛ g.lenCell) ∗
        (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ wordsAt (s0.sp - 96#64) [1#64] ∗
        bytesIn false (s0.sp - 96#64 + 0x18#64) (vO g).iovecBytes ∗
        bytesIn false (s0.sp - 96#64 + 0x08#64) (chunkOf g).ivecBytes ∗
        argPost g.adAt g.adAddr g.ad ∗ argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗
        bytesIn (tagRo g.io) (tagAddr g) (g.io.x.drop (pO g)) ∗ (exAddr g ↦ₛ exBytes g) ∗
        memRegion (s0.sp - 5584#64) 5488 ∗ (vO g).post pt ∗ libState repC env g.q ∗ Lent env.pl ∗
        memRegion (s0.sp - 6144#64) 560 ∗ OKeep g s0 R))
    have q1 := ChachaPolyPubfam.sat_bytes_region 8 hlc q0
    set G : SepProp := OCS s0 g ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
        argPost g.adAt g.adAddr g.ad ∗ argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗
        ((vO g).post pt ∗ bytesIn (tagRo g.io) (tagAddr g) (g.io.x.drop (pO g)) ∗ (exAddr g ↦ₛ exBytes g)) ∗
        memRegion (s0.sp - 5584#64) 5488 ∗ memRegion (s0.sp - 6144#64) 560 ∗ libState repC env g.q ∗
        Lent env.pl ∗ (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ R with hG
    have q2 : sf.mem ⊨ memRegion (s0.readReg64 .x2) 8 ∗ OSv s0 ∗ G :=
      Satisfies.of_eq q1 (by rw [hG]; simp only [OCS, OKeep]; ac_rfl)
    refine Reach.mono (ook (openS k cpu env) g R G hP hret.running hret.code hal (s0.readReg64 .x2)
      (by rw [hk 19#5 (by decide) (by decide), hcr.x19, rr s0 2#5]) h0 q2 hkr hv
      (fun sf' hx0' hs' => ?_)) (fun _ hd => outcome_of_done hd)
    refine opost_ok hce hx0' ?_
    rw [hk 22#5 (by decide) (by decide), hcr.x22, hsub, ← cell_bytes_ofNat] at hs'
    rw [hG] at hs'
    have r1 : sf'.mem ⊨ ((vO g).post pt ∗ bytesIn (tagRo g.io) (tagAddr g) (g.io.x.drop (pO g)) ∗
        (exAddr g ↦ₛ exBytes g)) ∗ (OCS s0 g ∗ (memRegion (s0.sp - 48#64) 48 ∗
        (s0.readReg64 .x2 ↦ₛ leN 8 (pO g)) ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
        argPost g.adAt g.adAddr g.ad ∗ argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗
        memRegion (s0.sp - 5584#64) 5488 ∗ memRegion (s0.sp - 6144#64) 560 ∗ libState repC env g.q ∗
        Lent env.pl ∗ (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ R)) :=
      Satisfies.of_eq hs' (by ac_rfl)
    rw [ojoin hL pt (by rw [hpt, hcl, hxl])] at r1
    have r2 := ocs_region (Satisfies.of_eq r1 (by ac_rfl) : sf'.mem ⊨ OCS s0 g ∗
        (g.io.post (pt ++ g.io.o.drop (pO g)) ∗ memRegion (s0.sp - 48#64) 48 ∗
        (s0.readReg64 .x2 ↦ₛ leN 8 (pO g)) ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
        argPost g.adAt g.adAddr g.ad ∗ argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗
        memRegion (s0.sp - 5584#64) 5488 ∗ memRegion (s0.sp - 6144#64) 560 ∗ libState repC env g.q ∗
        Lent env.pl ∗ (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ R))
    have r3 : sf'.mem ⊨ memRegion (s0.sp - 6144#64) 560 ∗ memRegion (s0.sp - 5584#64) 5488 ∗
        (memRegion (s0.sp - 96#64) 48 ∗ g.io.post (pt ++ g.io.o.drop (pO g)) ∗ memRegion (s0.sp - 48#64) 48 ∗
        (s0.readReg64 .x2 ↦ₛ leN 8 (pO g)) ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
        argPost g.adAt g.adAddr g.ad ∗ argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗
        libState repC env g.q ∗
        Lent env.pl ∗ (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ R) :=
      Satisfies.of_eq r2 (by ac_rfl)
    have r4 := ChachaPolyPubfam.sat_merge (by bv_omega) (by omega) (by omega) r3
    have r5 : sf'.mem ⊨ memRegion (s0.sp - 6144#64) 6048 ∗ memRegion (s0.sp - 96#64) 48 ∗
        memRegion (s0.sp - 48#64) 48 ∗ (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
        argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗
        ((s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length)) ∗
        argPost g.adAt g.adAddr g.ad ∗ g.io.post (pt ++ g.io.o.drop (pO g)) ∗
        (s0.readReg64 .x2 ↦ₛ leN 8 (pO g)) ∗ libState repC env g.q ∗ Lent env.pl ∗ R) :=
      Satisfies.of_eq r4 (by ac_rfl)
    rw [← wordsAt2] at r5
    exact oframe_merge r5
  · -- failure
    simp only [sepConj_assoc, sep_pure_comm] at hpost'
    rw [sat_pure_sep] at hpost'
    obtain ⟨hx0, hpost'⟩ := hpost'
    rw [readReg32_x0] at hx0
    have hz : (vO g).o.length = pO g := by simp only [vO, List.length_take]; omega
    rw [hz] at hpost'
    have q0 := ChachaPolyPubfam.B.unwithin (Satisfies.of_eq hpost' (by simp only [OCS, chunkOf]; ac_rfl) :
      sf.mem ⊨ UserSpace.within (s0.readReg64 .x2 ↦ₛ g.lenCell) ∗
        (((vO g).post (zeros (pO g)) ∗ bytesIn (tagRo g.io) (tagAddr g) (g.io.x.drop (pO g)) ∗
        (exAddr g ↦ₛ exBytes g)) ∗ OCS s0 g ∗
        bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
        argPost g.adAt g.adAddr g.ad ∗ argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗
        memRegion (s0.sp - 5584#64) 5488 ∗ libPushed repC env g.q e ∗ Lent env.pl ∗
        memRegion (s0.sp - 6144#64) 560 ∗ OKeep g s0 R))
    rw [ojoin hL (zeros (pO g)) (by unfold zeros; simp)] at q0
    have q1 := ocs_region (Satisfies.of_eq q0 (by ac_rfl) : sf.mem ⊨ OCS s0 g ∗
      (memRegion (s0.sp - 6144#64) 560 ∗ memRegion (s0.sp - 5584#64) 5488 ∗
      (g.io.post (zeros (pO g) ++ g.io.o.drop (pO g)) ∗ (s0.readReg64 .x2 ↦ₛ g.lenCell) ∗
        bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
        argPost g.adAt g.adAddr g.ad ∗ argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗
        libPushed repC env g.q e ∗ Lent env.pl ∗ OKeep g s0 R)))
    have q2 := ChachaPolyPubfam.sat_merge (by bv_omega) (by omega) (by omega)
      (Satisfies.of_eq q1 (by ac_rfl) : sf.mem ⊨ memRegion (s0.sp - 6144#64) 560 ∗
        memRegion (s0.sp - 5584#64) 5488 ∗ (memRegion (s0.sp - 96#64) 48 ∗
        g.io.post (zeros (pO g) ++ g.io.o.drop (pO g)) ∗ (s0.readReg64 .x2 ↦ₛ g.lenCell) ∗
        bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
        argPost g.adAt g.adAddr g.ad ∗ argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗
        libPushed repC env g.q e ∗ Lent env.pl ∗ OKeep g s0 R))
    exact ofailFin hE hal hp0 hok hpo hce hret.running hret.code hpm hx0
      (by rw [hk 19#5 (by decide) (by decide), hcr.x19])
      (by rw [hk 20#5 (by decide) (by decide), hcr.x20])
      (by rw [hk 21#5 (by decide) (by decide), hcr.x21]) hkr hv
      (Satisfies.of_eq q2 (by simp only [OKeep]; ac_rfl))

/-! # Part F: `EVP_AEAD_CTX_open` — overlapping buffers, the call of `EVP_AEAD_CTX_openv_detached`
under `openvDetOverlapSpec` -/
/-- The ghost of the overlapping call of `EVP_AEAD_CTX_open`: the iovec holds the ciphertext. -/
def ovO (g : OneG) : OvO where
  roI := false
  roA := false
  inp := g.io.inp
  out := g.io.out
  base := g.io.base
  buf := g.io.buf
  n := pO g
  adAddr := g.adAddr
  adLen := g.ad.length
  q := g.q

theorem ovO_iovec (g : OneG) : (ovO g).iovec = (vO g).iovecBytes := by
  have hpO : pO g = g.io.x.length - g.ctx.tl := rfl
  show leN 8 g.io.out.toNat ++ leN 8 g.io.inp.toNat ++ leN 8 (pO g) =
    leN 8 g.io.out.toNat ++ leN 8 g.io.inp.toNat ++ leN 8 (g.io.x.take (pO g)).length
  rw [List.length_take_of_le (by omega)]

theorem ovO_ivec (g : OneG) : (ovO g).ivec = (chunkOf g).ivecBytes := rfl

theorem ovO_post (g : OneG) (hov : g.io.mode = .overlap) (hok : g.io.Ok) (hpo : pO g ≤ g.io.o.length) :
    ((ovO g).base ↦ₛ (ovO g).zeroed) = g.io.post (zeros (pO g) ++ g.io.o.drop (pO g)) := by
  have hok' := hok
  simp only [IoBuf.Ok, hov] at hok'
  obtain ⟨-, -, -, -, -, -, ho, -⟩ := hok'
  have hzl : (zeros (pO g)).length = pO g := by unfold zeros; simp
  have hl : (zeros (pO g) ++ g.io.o.drop (pO g)).length = g.io.o.length := by
    rw [List.length_append, hzl, List.length_drop]; omega
  simp only [OvO.zeroed, ovO, IoBuf.post, hov]
  rw [hl]
  have hd : g.io.buf.drop ((g.io.out - g.io.base).toNat + pO g) =
      g.io.o.drop (pO g) ++ g.io.buf.drop ((g.io.out - g.io.base).toNat + g.io.o.length) := by
    rw [← List.drop_drop, ← List.drop_drop]
    conv_lhs => rw [← List.take_append_drop g.io.o.length (g.io.buf.drop (g.io.out - g.io.base).toNat)]
    rw [List.drop_append, ← ho, Nat.sub_eq_zero_of_le hpo, List.drop_zero]
  rw [hd]; simp only [List.append_assoc]

theorem oerr_ov (k : Kind) (g : OneG) (hov : g.io.mode = .overlap) (htl : g.ctx.tl ≤ g.io.x.length)
    (h16 : g.ctx.tl ≤ 16) (m : Nat) (hpm : pO g ≤ m) (s : State)
    (h6 : (s.readReg64 .x6).toNat = g.ctx.tl) : ctxOpenErr k g m = some (OvO.err s) := by
  have hpO : pO g = g.io.x.length - g.ctx.tl := rfl
  unfold ctxOpenErr OvO.err
  rw [h6]
  have a1 : ¬ g.io.x.length < g.ctx.tl := by omega
  have a2 : ¬ m < g.io.x.length - g.ctx.tl := by omega
  have a3 : ¬ 320 < g.ctx.tl := by omega
  simp only [a1, a2, a3, hov, if_false, if_true]

/-- The clauses of `OW` the overlapping call does not touch, as they are after the call. -/
def OJo (g : OneG) (s0 : State) : SepProp :=
  bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ (s0.readReg64 .x2 ↦ₛ g.lenCell) ∗
    argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗ argPost g.adAt g.adAddr g.ad

theorem oent_ov {env : LibEnv} {g : OneG} {s0 s' : State}
    (hsp : s'.sp = s0.sp - 96#64) (h1 : s'.readReg64 .x1 = s0.sp - 96#64 + 0x18#64)
    (h2 : s'.readReg64 .x2 = 1#64) (h7 : s'.readReg64 .x7 = s0.sp - 96#64 + 0x08#64)
    (hok : g.io.Ok) (hov : g.io.mode = .overlap) (hchk : g.io.chk = g.io.x.length - g.ctx.tl)
    (hpo : pO g ≤ g.io.o.length) :
    OW env g s0 ∗ OCS s0 g ∗ memRegion (s0.sp - 5584#64) 5488 ⊢
      ((openvDetOverlapSpec cpu env).pre (ovO g) s' ∗ Lent env.pl) ∗ OJo g s0 := by
  have hok' := hok
  simp only [IoBuf.Ok, hov] at hok'
  obtain ⟨hne, hbi, hbo, hie, hoe, -, -, hmeet⟩ := hok'
  have hpO : pO g = g.io.x.length - g.ctx.tl := rfl
  have hfr : fr "EVP_AEAD_CTX_openv_detached" = 5488 := rfl
  simp only [openvDetOverlapSpec, Spec.allowOomWhen]
  rw [ovO_iovec, ovO_ivec]
  simp only [sepConj_assoc]
  refine Entails.trans ?_ (Entails.of_eq (sepConj_assoc _ _ _))
  rw [hchk] at hmeet
  apply ent_pure_r
  · refine ⟨by rw [h2]; rfl, hne, hmeet, hbi, hbo, ?_, ?_⟩
    · show g.io.inp.toNat + pO g ≤ g.io.base.toNat + g.io.buf.length
      omega
    · show g.io.out.toNat + pO g ≤ g.io.base.toNat + g.io.buf.length
      omega
  simp only [h1, h7, hsp, hfr, frame, stackFrame]
  rw [show s0.sp - 96#64 - BitVec.ofNat 64 5488 = s0.sp - 5584#64 by bv_omega]
  unfold OW OJ OCS OJo
  simp only [ioSp, hov]
  refine Entails.trans (Entails.of_eq (Q := (argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ∗
      argPre g.adAt s0 g.outRegion g.adAddr g.ad) ∗
      (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ (g.io.base ↦ₛ g.io.buf) ∗
      (s0.readReg64 .x2 ↦ₛ g.lenCell) ∗
      libState repC env g.q ∗ Lent env.pl ∗ wordsAt (s0.sp - 96#64) [1#64] ∗
      bytesIn false (s0.sp - 96#64 + 0x18#64) (vO g).iovecBytes ∗
      bytesIn false (s0.sp - 96#64 + 0x08#64) (chunkOf g).ivecBytes ∗
      memRegion (s0.sp - 5584#64) 5488)) (by ac_rfl))
    (Entails.trans (sepConj_mono (sepConj_mono (argPre_post _ _ _ _ _) (argPre_post _ _ _ _ _))
      (Entails.refl _)) (Entails.of_eq (by simp only [ovO, chunkOf]; ac_rfl)))

theorem opathOv {k : Kind} {env : LibEnv} (hE : EnvOk cpu env ex) {g : OneG} {s0 : State}
    {R : SepProp} (hrun : s0.status = .Running) (hal : s0.sp &&& 0b1111#64 = 0#64)
    (hp : OPure k env g s0) (hok : g.io.Ok) (hov : g.io.mode = .overlap)
    (htl : g.ctx.tl ≤ g.io.x.length) (hpm : pO g ≤ (s0.readReg64 .x3).toNat)
    (hRng : UserSpace.Range (s0.sp - 6144#64) 6144)
    {r : BitVec 5 → BitVec 64} {ps : PState} {M : Memory} (hcr : OCRegs s0 g.ctx.tl r)
    (hC : (P env.pl ex).CodeLoaded M)
    (hM : M ⊨ OLoc s0 g.ctx.tl g.adAddr (BitVec.ofNat 64 g.ad.length) ∗
      (OSv s0 ∗ (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗
      (memRegion (s0.sp - 6144#64) 6048 ∗ UserSpace.within (OW env g s0) ∗ R))) :
    Reach cpu (P env.pl ex) (St env.pl s0 7704 r (s0.sp - 96#64) ps M s0.vregs.regs)
      (Outcome env.pl (openS k cpu env) g R s0) := by
  have S := sl_open
  have hP := placeable hE
  have hal1 : (s0.sp - 96#64) &&& 0b1111#64 = 0#64 := align_sub _ 96 (by decide) (by decide) hal
  have hp0 := hp
  obtain ⟨hctx, hinp, hout, hn, hchk, hol, hnl, hlc⟩ := hp
  have h16 : g.ctx.tl ≤ 16 := hctx.2.2.2.2.2.2
  have hpO : pO g = g.io.x.length - g.ctx.tl := rfl
  have hpo : pO g ≤ g.io.o.length := by rw [hol]; unfold outRegionLen; split <;> omega
  refine go_call hP hrun hC S 66 7704 0x1e60 "EVP_AEAD_CTX_openv_detached" (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  -- ranges
  have hRb : UserSpace.Range (s0.sp - 96#64) 48 := by
    have := ChachaPolyPubfam.B.Range_add_ofNat (o := 6048) (k := 48) hRng (by omega)
    rwa [show s0.sp - 6144#64 + BitVec.ofNat 64 6048 = s0.sp - 96#64 by bv_omega] at this
  have hRf : UserSpace.Range (s0.sp - 5584#64) 5488 := by
    have := ChachaPolyPubfam.B.Range_add_ofNat (o := 560) (k := 5488) hRng (by omega)
    rwa [show s0.sp - 6144#64 + BitVec.ofNat 64 560 = s0.sp - 5584#64 by bv_omega] at this
  -- the frame below the locals: 560 bytes kept, 5488 for the callee
  have hM6 : M ⊨ memRegion (s0.sp - 6144#64) 6048 ∗ (OLoc s0 g.ctx.tl g.adAddr (BitVec.ofNat 64 g.ad.length) ∗
      UserSpace.within (OW env g s0) ∗ OKeep g s0 R) :=
    Satisfies.of_eq hM (by simp only [OKeep]; ac_rfl)
  have hm1 := ChachaPolyPubfam.sat_split 560 5488 (by omega) (hM6 :
    M ⊨ memRegion (s0.sp - 6144#64) (560 + 5488) ∗ (OLoc s0 g.ctx.tl g.adAddr (BitVec.ofNat 64 g.ad.length) ∗
      UserSpace.within (OW env g s0) ∗ OKeep g s0 R))
  rw [show s0.sp - 6144#64 + BitVec.ofNat 64 560 = s0.sp - 5584#64 by bv_omega] at hm1
  -- the precondition of the call
  have n1 : M ⊨ OLoc s0 g.ctx.tl g.adAddr (BitVec.ofNat 64 g.ad.length) ∗
      (memRegion (s0.sp - 5584#64) 5488 ∗ (UserSpace.within (OW env g s0) ∗
      (memRegion (s0.sp - 6144#64) 560 ∗ OKeep g s0 R))) := Satisfies.of_eq hm1 (by ac_rfl)
  have n2 := ChachaPolyPubfam.B.within_pre (Bnd_oloc hRb) n1
  have n3 := ChachaPolyPubfam.B.within_pre (ChachaPolyPubfam.B.Bnd_memRegion _ _ hRf)
    (Satisfies.of_eq n2 (by ac_rfl) : M ⊨ memRegion (s0.sp - 5584#64) 5488 ∗
      (UserSpace.within (OLoc s0 g.ctx.tl g.adAddr (BitVec.ofNat 64 g.ad.length)) ∗
      (UserSpace.within (OW env g s0) ∗ (memRegion (s0.sp - 6144#64) 560 ∗ OKeep g s0 R))))
  have hout1 : g.io.out = s0.regs.regs 1#5 := by rw [hout, rr s0 1#5]
  have hinp1 : g.io.inp = s0.regs.regs 6#5 := by rw [hinp, rr s0 6#5]
  have hn7 : (s0.regs.regs 7#5).toNat = g.io.x.length := by rw [← rr s0 7#5]; exact hn
  have hsub : s0.regs.regs 7#5 - BitVec.ofNat 64 g.ctx.tl = BitVec.ofNat 64 (pO g) :=
    sub_tl _ _ _ hn7 htl
  have hsubN : (s0.regs.regs 7#5 - BitVec.ofNat 64 g.ctx.tl).toNat = pO g := by
    have hnl64 : g.io.x.length < 2 ^ 64 := by rw [← hn]; exact (s0.readReg64 .x7).isLt
    rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have n4 := within_mono' (Satisfies.of_eq n3 (by ac_rfl) :
    M ⊨ UserSpace.within (OLoc s0 g.ctx.tl g.adAddr (BitVec.ofNat 64 g.ad.length)) ∗
      (UserSpace.within (memRegion (s0.sp - 5584#64) 5488) ∗ UserSpace.within (OW env g s0) ∗
      (memRegion (s0.sp - 6144#64) 560 ∗ OKeep g s0 R)))
    (oloc_cs hout1 hinp1 hsubN)
  have n6 := within_merge' n4
  have n7 := within_merge' (Satisfies.of_eq n6 (by ac_rfl) :
    M ⊨ UserSpace.within (OW env g s0) ∗
      UserSpace.within (OCS s0 g ∗ memRegion (s0.sp - 5584#64) 5488) ∗
      (memRegion (s0.sp - 6144#64) 560 ∗ OKeep g s0 R))
  -- the registers of the call
  set s' := mkS s0 (A env.pl 0x1e60) (upd r 30#5 (A env.pl (7704 + 4))) (s0.sp - 96#64)
    ps M s0.vregs.regs with hs'
  have g1 : s'.readReg64 .x1 = s0.sp - 96#64 + 0x18#64 := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x1]
  have g2 : s'.readReg64 .x2 = 1#64 := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x2]
  have g6 : s'.readReg64 .x6 = BitVec.ofNat 64 g.ctx.tl := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x6]
  have g7 : s'.readReg64 .x7 = s0.sp - 96#64 + 0x08#64 := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x7]
  have h6 : (s'.readReg64 .x6).toNat = g.ctx.tl := by
    rw [g6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have he := oerr_ov k g hov htl h16 _ hpm s' h6
  have n8 := within_mono' n7 (oent_ov (cpu := cpu) (env := env) rfl g1 g2 g7 hok hov hchk hpo)
  have n9 := ChachaPolyPubfam.B.within_split' n8
  refine call_codeOk_gen (ovO g) openvDetOverlap_ok.2 hE (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fnAddr_of (by unfold bsslAeadText; decide +kernel)).symm _ hrun hal1 hC n9
    (fun sf hret hpost => ?_) (fun sf hs hsf => ?_)
  rotate_left
  · have h' := hsf
    simp only [openvDetOverlapSpec, Spec.allowOomWhen] at h'
    rw [sat_pure_sep] at h'
    obtain ⟨hq, hF⟩ := h'
    simp only [OKeep] at hF
    exact ooom_err he hq hs (sat_right (sat_right (sat_right (sat_right (sat_right hF)))))
  have gsp : s'.sp = s0.sp - 96#64 := rfl
  have hfr : fr "EVP_AEAD_CTX_openv_detached" = 5488 := rfl
  have hpost' : sf.mem ⊨ (openvDetOverlapSpec cpu env).post (ovO g) s' sf ∗ Lent env.pl ∗
      (UserSpace.within (OJo g s0) ∗ (memRegion (s0.sp - 6144#64) 560 ∗ OKeep g s0 R)) := hpost
  have o1 : (ovO g).roI = false := rfl
  have o2 : (ovO g).roA = false := rfl
  have o3 : (ovO g).q = g.q := rfl
  simp only [openvDetOverlapSpec, Spec.allowOomWhen, g1, g7, gsp, hfr, frame, stackFrame,
    ovO_iovec, ovO_ivec, o1, o2, o3] at hpost'
  rw [ovO_post g hov hok hpo] at hpost'
  rw [show s0.sp - 96#64 - BitVec.ofNat 64 5488 = s0.sp - 5584#64 by bv_omega] at hpost'
  have hs : sf = mkS sf (A env.pl 7708) sf.regs.regs (s0.sp - 96#64) sf.pstate sf.mem sf.vregs.regs := by
    conv => lhs; rw [← mkS_self sf]
    rw [hret.pc, hret.sp, upd_same]
  refine Reach.congr hs.symm ?_
  have hk : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → sf.regs.regs j = r j := by
    intro j h1 h2; rw [hret.kept j h1 h2]; exact upd_hi h1 h2
  have hkr : ∀ j : BitVec 5, 23 ≤ j.toNat → j.toNat < 29 → sf.regs.regs j = s0.regs.regs j :=
    fun j h1 h2 => by rw [hk j (by omega) (by omega), hcr.kept j h1 h2]
  have hv : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
      (sf.vregs.regs j).truncate 64 = (s0.vregs.regs j).truncate 64 :=
    fun j h1 h2 => hret.vkept j h1 h2
  simp only [sepConj_assoc] at hpost'
  rw [sat_pure_sep] at hpost'
  obtain ⟨hx0, hpost'⟩ := hpost'
  rw [readReg32_x0] at hx0
  set e := OvO.err s' with hee
  have q0 := ChachaPolyPubfam.B.unwithin (Satisfies.of_eq hpost' (by simp only [OCS]; ac_rfl) :
    sf.mem ⊨ UserSpace.within (OJo g s0) ∗ (OCS s0 g ∗
      g.io.post (zeros (pO g) ++ g.io.o.drop (pO g)) ∗ libPushed repC env g.q e ∗
      memRegion (s0.sp - 5584#64) 5488 ∗ Lent env.pl ∗ memRegion (s0.sp - 6144#64) 560 ∗ OKeep g s0 R))
  unfold OJo at q0
  have q1 := ocs_region (Satisfies.of_eq q0 (by ac_rfl) : sf.mem ⊨ OCS s0 g ∗
    (memRegion (s0.sp - 6144#64) 560 ∗ memRegion (s0.sp - 5584#64) 5488 ∗
    (g.io.post (zeros (pO g) ++ g.io.o.drop (pO g)) ∗ (s0.readReg64 .x2 ↦ₛ g.lenCell) ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPost g.adAt g.adAddr g.ad ∗ argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗
      libPushed repC env g.q e ∗ Lent env.pl ∗ OKeep g s0 R)))
  have q2 := ChachaPolyPubfam.sat_merge (by bv_omega) (by omega) (by omega)
    (Satisfies.of_eq q1 (by ac_rfl) : sf.mem ⊨ memRegion (s0.sp - 6144#64) 560 ∗
      memRegion (s0.sp - 5584#64) 5488 ∗ (memRegion (s0.sp - 96#64) 48 ∗
      g.io.post (zeros (pO g) ++ g.io.o.drop (pO g)) ∗ (s0.readReg64 .x2 ↦ₛ g.lenCell) ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPost g.adAt g.adAddr g.ad ∗ argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗
      libPushed repC env g.q e ∗ Lent env.pl ∗ OKeep g s0 R))
  exact ofailFin hE hal hp0 hok hpo he hret.running hret.code hpm hx0
    (by rw [hk 19#5 (by decide) (by decide), hcr.x19])
    (by rw [hk 20#5 (by decide) (by decide), hcr.x20])
    (by rw [hk 21#5 (by decide) (by decide), hcr.x21]) hkr hv
    (Satisfies.of_eq q2 (by simp only [OKeep]; ac_rfl))

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
/-! # Part F: `EVP_AEAD_CTX_open` (text offset `0x1d10`) -/
theorem oad_lt {k : Kind} {env : LibEnv} {g : OneG} {s0 : State} {R : SepProp} {m : Memory}
    (hp : OPure k env g s0) (h : m ⊨ UserSpace.within (OY env g s0) ∗ R) : g.ad.length < 2 ^ 64 := by
  have h' : m ⊨ UserSpace.within (argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗
      (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ ioSp g.io ∗ (s0.readReg64 .x2 ↦ₛ g.lenCell) ∗
      argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ∗
      wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗ libState repC env g.q ∗ Lent env.pl)) ∗ R :=
    Satisfies.of_eq h (by unfold OY; ac_rfl)
  have h2 := ChachaPolyPubfam.B.within_split' h'
  rcases hat : g.adAt with ro | _
  · rw [hat] at h2
    by_cases h0 : g.ad.length = 0
    · rw [h0]; exact Nat.two_pow_pos 64
    · have := ChachaPolyPubfam.B.rng_bytesIn (ro := ro) h2 (by omega)
      unfold UserSpace.Range at this; omega
  · rw [hat] at h2
    obtain ⟨hr, -⟩ := ChachaPolyPubfam.B.within_pure h2
    obtain ⟨-, -, -, hn, -, hol, -, -⟩ := hp
    have hl : g.io.o.length < 2 ^ 64 := by
      have h3 := (s0.readReg64 .x3).isLt
      have h7 := (s0.readReg64 .x7).isLt
      rw [hol]; unfold outRegionLen; split <;> omega
    exact readInside_lt hr hl

/-- The memory of a length-check failure, arranged for `operr1` / `operr2` and `oerrFin`. -/
theorem oerr_mem {env : LibEnv} {g : OneG} {s0 : State} {R : SepProp} {M : Memory}
    (hM : M ⊨ memRegion (s0.sp - 96#64) 48 ∗ OSv s0 ∗ (s0.sp ↦₆₄ g.adAddr) ∗
      ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗
      (memRegion (s0.sp - 6144#64) 6048 ∗ UserSpace.within (OW env g s0) ∗ R)) :
    M ⊨ libState repC env g.q ∗ memRegion (s0.sp - 96#64 - 4256#64) 4256 ∗ Lent env.pl ∗ OF g s0 R := by
  have h1 := ChachaPolyPubfam.B.unwithin (Satisfies.of_eq hM (by ac_rfl) :
    M ⊨ UserSpace.within (OW env g s0) ∗ (memRegion (s0.sp - 6144#64) 6048 ∗
      memRegion (s0.sp - 96#64) 48 ∗ OSv s0 ∗ (s0.sp ↦₆₄ g.adAddr) ∗
      ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ R))
  have h1' : M ⊨ memRegion (s0.sp - 6144#64) 6048 ∗ (OW env g s0 ∗
      memRegion (s0.sp - 96#64) 48 ∗ OSv s0 ∗ (s0.sp ↦₆₄ g.adAddr) ∗
      ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ R) := Satisfies.of_eq h1 (by ac_rfl)
  have h2 := ChachaPolyPubfam.sat_split 1792 4256 (by omega) (h1' :
    M ⊨ memRegion (s0.sp - 6144#64) (1792 + 4256) ∗ (OW env g s0 ∗
      memRegion (s0.sp - 96#64) 48 ∗ OSv s0 ∗ (s0.sp ↦₆₄ g.adAddr) ∗
      ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ R))
  rw [show s0.sp - 6144#64 + BitVec.ofNat 64 1792 = s0.sp - 96#64 - 4256#64 by bv_omega] at h2
  unfold OF
  exact Satisfies.of_eq h2 (by unfold OW; ac_rfl)

/-! # Part F of the open-family Blueprint

`ChachaPolyPubfam.Open.PartF.openvDet_pub`, `.gather_pub` and `.open_pub`: the public contracts of
`EVP_AEAD_CTX_openv_detached`, `EVP_AEAD_CTX_open_gather` and `EVP_AEAD_CTX_open`, from Part E's
`openvDetCore_ok` and `openvDetOverlap_ok`. -/
/-- Part F. -/
theorem open_pub (k : Kind) :
    publicOk "EVP_AEAD_CTX_open" (ctxOpenSpec (fr "EVP_AEAD_CTX_open") repC k) := by
  refine publicOk_of 0x1d10 (by unfold bsslAeadLib; decide +kernel) (by unfold bsslAeadText; decide +kernel)
    (by unfold bsslAeadText; decide +kernel) (codeOk_of' ?_)
  rintro cpu env ex g R s0 ⟨hE, hpc, hrun, -, hal, hCL⟩ hW
  obtain ⟨hp, hok, hRng, hm⟩ := oentry (k := k) (cpu := cpu) hW
  have hP := placeable hE
  refine Reach.congr (start (off := 7440) hpc).symm ?_
  have hY : s0.mem ⊨ UserSpace.within (OY env g s0) ∗ (memRegion (s0.sp - 6144#64) 6144 ∗ R) :=
    Satisfies.of_eq hm (by ac_rfl)
  have had := oad_lt hp hY
  -- the reads inside the output region
  have hY1 := ChachaPolyPubfam.B.unwithin hY
  unfold OY at hY1
  obtain ⟨F0, hOut0⟩ := sat_out hok (Satisfies.of_eq hY1 (by ac_rfl) : s0.mem ⊨ ioSp g.io ∗
    (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ (s0.readReg64 .x2 ↦ₛ g.lenCell) ∗
    argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ∗
    wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗
    argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗ libState repC env g.q ∗ Lent env.pl ∗
    (memRegion (s0.sp - 6144#64) 6144 ∗ R)))
  have hRI : ∀ (s' : State) (F' : SepProp), (s'.mem ⊨ (g.io.out ↦ₛ g.io.o) ∗ F') →
      ∀ a bs (rs : List (BitVec 64 × Nat)),
        (∀ x, InRegion g.io.out g.io.o.length x → ∃ r ∈ rs, InRegion r.1 r.2 x) →
        ReadInside s0 a bs g.outRegion → ReadInside s' a bs rs :=
    fun s' F' h' a bs rs hc hr => readInside_cov hOut0 h' hr rs hc
  -- the AD words and the frame
  rw [OY_W] at hY
  have hm2 := ChachaPolyPubfam.B.within_split' hY
  have hm3 := ChachaPolyPubfam.B.unwithin hm2
  rw [wordsAt2] at hm3
  have hm3' : s0.mem ⊨ memRegion (s0.sp - 6144#64) 6144 ∗ ((s0.sp ↦₆₄ g.adAddr) ∗
      ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ UserSpace.within (OW env g s0) ∗ R) :=
    Satisfies.of_eq hm3 (by ac_rfl)
  have hm4 := ChachaPolyPubfam.sat_split 6048 96 (by omega) (hm3' :
    s0.mem ⊨ memRegion (s0.sp - 6144#64) (6048 + 96) ∗ ((s0.sp ↦₆₄ g.adAddr) ∗
      ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ UserSpace.within (OW env g s0) ∗ R))
  rw [show s0.sp - 6144#64 + BitVec.ofNat 64 6048 = s0.sp - 96#64 by bv_omega] at hm4
  have hp0 := hp
  obtain ⟨hctx, hinp, hout, hn, hchk, hol, hnl, hlc⟩ := hp
  obtain ⟨hlen0, -, -, -, htlb, htl1, h16⟩ := hctx
  have hlen : g.ctx.c.length = 576 := hlen0
  refine ofront hP hrun hCL hal (tl := g.ctx.tl) (by omega) (Satisfies.of_eq hm4 (by ac_rfl :
    _ = memRegion (s0.sp - 96#64) 96 ∗
    (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗
    (memRegion (s0.sp - 6144#64) 6048 ∗ UserSpace.within (OW env g s0) ∗ R))) ?_
    (fun r M hr hC hM => ?_)
  · -- the tag length byte of the context
    intro M F hMF
    have h1 := ChachaPolyPubfam.B.unwithin (Satisfies.of_eq hMF (by ac_rfl) :
      M ⊨ UserSpace.within (OW env g s0) ∗ (F ∗ memRegion (s0.sp - 6144#64) 6048 ∗ R))
    unfold OW OJ at h1
    simp only [sepConj_assoc] at h1
    have hrc := readable_of_bytesIn h1
    have htlc : g.ctx.c[568]'(by omega) = BitVec.ofNat 8 g.ctx.tl := by
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at htlb
    rw [← rr s0 0#5]
    exact ⟨(read8_of hrc 568 (by omega)).trans htlc, canRead_slice hrc 568 1 (by omega)⟩
  -- the length checks
  have h8 : r 8#5 ≠ 0#64 := by
    rw [hr.x8]; intro h
    have h' := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at h'
    omega
  have e7 : (r 7#5).toNat = g.io.x.length := by rw [hr.lo 7#5 (by decide), ← rr s0 7#5]; exact hn
  have e8 : (r 8#5).toNat = g.ctx.tl := by rw [hr.x8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hkeep : ∀ (x : BitVec 64) (sf : State),
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → sf.regs.regs j = upd r 22#5 x j) →
      sf.regs.regs 19#5 = s0.regs.regs 2#5 ∧ sf.regs.regs 20#5 = s0.regs.regs 3#5 ∧
      sf.regs.regs 21#5 = s0.regs.regs 1#5 ∧
      (∀ j : BitVec 5, 23 ≤ j.toNat → j.toNat < 29 → sf.regs.regs j = s0.regs.regs j) := by
    intro x sf hk
    refine ⟨?_, ?_, ?_, fun j h1 h2 => ?_⟩
    · rw [hk 19#5 (by decide) (by decide), upd_ne _ _ (by decide), hr.x19]
    · rw [hk 20#5 (by decide) (by decide), upd_ne _ _ (by decide), hr.x20]
    · rw [hk 21#5 (by decide) (by decide), upd_ne _ _ (by decide), hr.x21]
    · rw [hk j (by omega) (by omega), upd_ne _ _ (fun h => by rw [h] at h1; simp at h1),
        hr.kept j (by omega) h2]
  have hFm := oerr_mem hM
  refine obr1 hP hrun hC h8 (fun hlt => ?_) (fun hge => ?_)
  · -- `in_len < tag_len`
    rw [e7, e8] at hlt
    have herr : ctxOpenErr k g (s0.readReg64 .x3).toNat = some eBadDecrypt := by
      unfold ctxOpenErr; simp only [hlt, if_true]
    refine operr1 hE hrun hC hal g.q (OF g s0 R) hFm (fun sf hrs hCs hk hv hms => ?_)
      (fun hq sf hs hF => ooom_err herr hq hs (oF_R hF))
    obtain ⟨k19, k20, k21, kk⟩ := hkeep _ sf hk
    exact oerrFin hE hal hp0 hok herr hrs hCs k19 k20 k21 kk hv hms
  rw [e7, e8] at hge
  have hpO : pO g = g.io.x.length - g.ctx.tl := rfl
  have e20 : ((upd r 22#5 (r 7#5 - r 8#5)) 20#5).toNat = (s0.readReg64 .x3).toNat := by
    rw [upd_ne _ _ (by decide), hr.x20, rr s0 3#5]
  have e22 : ((upd r 22#5 (r 7#5 - r 8#5)) 22#5).toNat = pO g := by
    rw [upd_same, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega), e7, e8]
  refine obr2 hP hrun hC (fun hlt => ?_) (fun hge2 => ?_)
  · -- `max_out_len < in_len - tag_len`
    rw [e20, e22] at hlt
    have herr : ctxOpenErr k g (s0.readReg64 .x3).toNat = some eBufferTooSmall := by
      have a1 : ¬ g.io.x.length < g.ctx.tl := by omega
      have a2 : (s0.readReg64 .x3).toNat < g.io.x.length - g.ctx.tl := by omega
      unfold ctxOpenErr; simp only [a1, a2, if_true, if_false]
    refine operr2 hE hrun hC hal g.q (OF g s0 R) hFm (fun sf hrs hCs hk hv hms => ?_)
      (fun hq sf hs hF => ooom_err herr hq hs (oF_R hF))
    obtain ⟨k19, k20, k21, kk⟩ := hkeep _ sf hk
    exact oerrFin hE hal hp0 hok herr hrs hCs k19 k20 k21 kk hv hms
  rw [e20, e22] at hge2
  refine osetup hP hrun hC hal hr hM (fun r2 M2 hcr hC2 hM2 => ?_)
  by_cases hov : g.io.mode = .overlap
  · exact opathOv hE hrun hal hp0 hok hov hge hge2 hRng hcr hC2 hM2
  · exact opathCore hE hrun hal hp0 hok ⟨hov, hok, hge, hge2, hol⟩ hRng had hRI hcr hC2 hM2

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
alias open_pub := ChachaPolyPubfam.Open.PartF.open_pub

alias gather_pub := ChachaPolyPubfam.Open.PartF.gather_pub

end ChachaPolyPubfam.Open
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE
/-! # Part G: the code of `EVP_AEAD_CTX_openv` and of its internal callees

Code slices of `EVP_AEAD_CTX_openv` (text `0x2008`, 180 words),
`MaybeInplaceArray<crypto_iovec_st, 16>::CopyFrom` (`0x2368`, 41 words),
`iovec::GetAndRemoveSuffix` (`0x240c`, 64 words), `Array<crypto_iovec_st>::CopyFrom` (`0x25dc`,
50 words) and the ChaCha20-Poly1305 `openv_detached` method wrapper (`0xb8`, 12 words), and the
instruction lemmas the framework and Part E lack. The stepping helpers (`go`, `goC`, `go_call`, ...)
are Part E's (`ChachaPolyPubfam.Open.PartE`, imported). -/
/-! ## Words -/

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
/-! ## Instructions -/

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE

/-! ## Symbols -/

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
/-! # Part G: shared helpers

The SIMD gate, the calls `OPENSSL_malloc(n)` / `OPENSSL_free`, a general call rule for `codeOkAll`
contracts that may run out of memory, byte-list splicing, and the 24-byte record copy loop that both
`MaybeInplaceArray::CopyFrom` (inline) and `Array::CopyFrom` (heap) run. -/
/-! ## SIMD gate -/

/-! ## Library calls -/

/-! ## Splicing -/

/-! ## The record copy loop -/

/-! # Part G: the 24-byte record copy loop

`ldr t, [a, #16]; ldr q0, [a], #24; subs c, c, #24; str t, [d, #16]; str q0, [d], #24; b.ne`,
as compiled in both `CopyFrom`s. -/

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE
/-! # Part G: `bssl::Array<CRYPTO_IOVEC>::CopyFrom` (text `0x25dc`)

Called by `MaybeInplaceArray::CopyFrom` for more than 16 iovecs, on an empty array: frees the old
(NULL) data, checks the count, `OPENSSL_malloc(24 n)`; NULL → return 0 (the error pushed by
`OPENSSL_malloc`); else copy the `n` records and return 1. -/

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
/-! # Part G: `OPENSSL_free(NULL)`

`OPENSSL_free` (text `0x271c`) returns at once on `NULL` (`cbz x0`), touching only its 32-byte
frame. Stepping that path gives a contract without the allocator's pool, so that a caller keeps
the library state it owns as it was (`MaybeInplaceArray::CopyFrom`'s inline path frees its `NULL`
heap pointer). -/

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE
/-! # Part G: `bssl::MaybeInplaceArray<CRYPTO_IOVEC, 16>::CopyFrom` (text `0x2368`)

On an empty array (`this`: data and size words zero, the 16 inline records, the inline size byte
at `this + 0x190` zero): up to 16 records are copied inline (after an overlap check that aborts,
excluded by the precondition), more go through `Array::CopyFrom` (`arr_ok`). -/

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE
/-! # Part G: the contract of `GetAndRemoveSuffix` (text `0x240c`), definitions and facts

`GetAndRemoveSuffix(out = x0, tl = x1, iovecs = x2, n = x3)` with the result (an optional span:
pointer, length, engaged byte) at `x8`. It takes the last `tl` input bytes of the `n` iovec
records off the end of the inputs: it shortens the records' lengths (scanning from the end), and
returns a pointer to the bytes, inside the last nonempty input when they all lie there, else copied
(with `memmove`) to `out`; with fewer than `tl` input bytes it returns nothing. -/

/-! ## List facts -/

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
/-! # Part G: `GetAndRemoveSuffix`, the `memmove` call, the frame, the epilogue -/

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE
/-! # Part G: `GetAndRemoveSuffix`, facts about the records by index -/

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
/-! # Part G: `GetAndRemoveSuffix`, the exits (indices 20–22 and 56–57) and the two postconditions -/

/-! # Part G: `GetAndRemoveSuffix`, the tag inside the last input (indices 41–45) and the last
copy (indices 46–55) -/

/-! # Part G: `GetAndRemoveSuffix`, the copy loop (indices 29–40) -/

/-! # Part G: `GetAndRemoveSuffix`, the copy loop's body (indices 33–40) and the loop -/

/-! # Part G: `GetAndRemoveSuffix`, the last nonempty record (indices 25–28) and the backward scan
for it (indices 15–19) -/

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE VerifiedLibraries.Musl
/-! # Part G: the contract of `GetAndRemoveSuffix` (text `0x240c`): the prologue (indices 0–14) -/

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE
/-! # Part G: `EVP_AEAD_CTX_openv`, the contract and its list facts

`ovCoreSpec k` is `ctxOpenvSpec` with no argument inside written memory (`NoIn`; the public contract
reduces to it in `PartG`). The iovecs `vs` reach the method cut to their first `ls` bytes
(`cutVs`, `ls = cutLens` of the input lengths at the ciphertext length): each iovec's memory splits
into the cut iovec's and a tail (`tailP`), which after the method joins back (`joinOut`). -/
/-! ## The contract proved -/

/-! ## The errors -/

/-! ## Iovecs as segments -/

/-! # Part G: `EVP_AEAD_CTX_openv`, list facts of the cut

The records `GetAndRemoveSuffix` leaves are those of the cut iovecs, whose inputs are the ciphertext;
the method's outputs joined with the tails are `openvOuts`; when the tag lies in the last nonempty
input, it is that input's tail. -/
/-! ## Lengths -/

/-! ## The records -/

/-! ## The ciphertext -/

/-! ## The tag in the last nonempty input -/

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
/-! # Part G: `EVP_AEAD_CTX_openv`, prologue and epilogue

Indices 0–12 (the twelve saved registers at `T = sp - 0x60`, `sp := T - 0x210`, `x20 := n`,
`x19 := out_total_bytes`, `x21 := iovec`, `x24 := 24 n`) and 77–84. -/

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
/-! # Part G: `EVP_AEAD_CTX_openv`, the zeroing loop and the end

Indices 63–74 (for each iovec of the caller's array with a nonzero length, `memset(out, 0, len)`;
adapted from Part E's zeroing loop: `x20` the count then the cursor, `x24` the byte counter, `x21` the
array), 75 (`*out_total_bytes = 0`), 76 (`w0 := w22`) and the epilogue. -/
/-! ## The end -/

/-! ## The zeroing loop -/

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
/-! # Part G: `EVP_AEAD_CTX_openv`, the front checks

Indices 13–21 (`IsValid(iovecs)`: the lengths add up below `2^64`), 22–30 (`IsValid(aadvecs)`)
and 31–47 (the alias loop), adapted from Part E's loops to `openv`'s registers: the iovec array in
`x21`, its count in `x20` (and `x2`), `24 *` the count in `x24`, the AAD array in `x6` and its count
in `x7`. -/
/-! ## `IsValid(iovecs)` (indices 13–21) -/

/-! ## `IsValid(aadvecs)` (indices 22–30) -/

/-! ## The alias loop (indices 31–47) -/

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
/-! # Part G: `EVP_AEAD_CTX_openv`, the outcomes

The posts of `ovCoreSpec` (a failure with an error, the copy's allocation failure, a success), the
out-of-memory outcome, the frame joined back, and the run from index 63 (the zeroing loop, index 75,
the epilogue) to the end of a failure. -/

/-! # Part G: `EVP_AEAD_CTX_openv`, the error pushes

`OUTPUT_ALIASES_INPUT` (index 48, on to 61), `TOO_LARGE` (index 55) and the call of
`ERR_put_error(30, 0, reason, file, line)` at index 61, then `w22 := 0` (index 62); `BAD_DECRYPT`
(index 165) with its call at index 171. -/

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
/-! # Part G: `EVP_AEAD_CTX_openv`, the success count and the free

Indices 140–157 (after the method returned nonzero: the lengths of the cut iovecs added up into
`*out_total_bytes`, `w23 = w22 = 1`) and 172–178 (`w23 = w22 = 0` on a failure; then
`OPENSSL_free` of the array's heap pointer and the branch on `w23`: index 76 on success, the zeroing
path at index 63 otherwise). -/
/-! ## The free (indices 174–178) -/

/-! ## The count (indices 140–157) -/

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
/-! # Part G: `EVP_AEAD_CTX_openv`, the method table and the copy of the iovec array

Indices 85–98 (the `aead` table: its slot `0x20` is `NULL`, the tag length nonzero, the
`openv_detached` slot set), 99–108 (the arguments saved, the array `{NULL, 0}` and the inline count
0 at `sp + 0x70`) and the call of `MaybeInplaceArray::CopyFrom` at index 109, through its contract
`copy_internalOkAll`. -/

/-! # Part G: `EVP_AEAD_CTX_openv`, indices 110–125: the tag length and `GetAndRemoveSuffix`

After a successful copy (`w0` bit 0 set): `w1 = ctx->tag_len` (at most 16, so the `b.cs` to the
`0x41` check never branches), the array (inline at `sp + 0x80` when the heap count is 0, else the
heap block) and its count, the call `GetAndRemoveSuffix(&tag, tl, array, count)` into the 24-byte
result at `sp + 0x18`, and the test of its `has_value` byte: too few input bytes go to index 165
(`CIPHER_R_BAD_DECRYPT`), else on to index 126. -/

/-! # Part G: `EVP_AEAD_CTX_openv`, indices 126–138: the method call

The arguments of `ctx->aead->open_gather`'s `openv_detached` method: the context, the cut array
(inline or on the heap) and its count, the nonce, the tag found by `GetAndRemoveSuffix` and its
length, and the AAD array with its count stored at `sp`. With no argument inside written memory
(`NoIn`), the method's precondition (Part E's `MPre`, with no extra regions) is what the caller
owns; `ov_disp` takes the library state with its `within` (`Lb := W (libState ..)`). -/

/-! # Part G: `EVP_AEAD_CTX_openv`, the ends of the runs

* `ov_err_tail`: from index 63 with an error pushed: the zeroing loop, `*out_total_bytes = 0`,
  the epilogue, the post of a failure.
* `ov_fail_tail`: from index 172 (a failure after the copy): `OPENSSL_free` of the heap array (or
  of `NULL`), then `ov_err_tail`.
* `ov_ok_tail`: from index 174 after a success: `OPENSSL_free`, `w0 := 1`, the epilogue. -/

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE VerifiedLibraries.Musl
/-! # Part G: `EVP_AEAD_CTX_openv`, helpers for the run

* `cutG g tl rT`: the ghost the method sees: the iovecs cut to the ciphertext (`keepOf`), the copied
  array (owned), the tag the last `tl` input bytes (at `rT`).
* the frame's locals joined back into one region;
* `within` re-established for clauses that went through a call. -/
/-! ## The ghost of the method -/

/-! ## The locals -/

/-! # Part G: `EVP_AEAD_CTX_openv`, `within` and the tag

* the inputs' ranges, and `within` put back on clauses that went through a call;
* the tag the method reads: copied to the stack, or in place in the last nonempty input (taken out
  of that iovec's tail), with the way back;
* the copy's destination is not inside the iovec array. -/

/-! ## Ranges -/

/-! ## The tag -/

/-! ## The copy's destination -/

/-! # Part G: `EVP_AEAD_CTX_openv`, the outputs joined back and the locals

* after the method, the cut iovecs' outputs and the tails make the iovecs' outputs again (`cut_join`
  for a failure, zeroed by the loop at index 63);
* the locals at the end of each path, joined back into the frame's 528 bytes. -/
/-! ## The outputs -/

/-! ## The locals -/

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
/-! # Part G: `EVP_AEAD_CTX_openv`, after the method (index 139 on)

What the method returns for `cutG g tl rT` read as `openv`'s outcome: a failure (its error, or a
wrong tag) goes through index 172 (free, zero the outputs); a success adds the cut lengths into
`*out_total_bytes` (index 140) and frees the array (index 174). -/

/-! # Part G: `EVP_AEAD_CTX_openv`, from the method's return (index 139) to the end -/

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE VerifiedLibraries.Musl
/-! # Part G: `EVP_AEAD_CTX_openv`, the dispatch as a hypothesis

`DispOk … Lf`: `ov_disp`'s statement with the library state given to the method as
`Lf (libState …)`. `ov_disp` proves it for `Lf = within`; the heap path, where the state comes from
`OPENSSL_malloc`'s post without `within`, needs it for `Lf = id` (`PartG_OvSorry`). -/

/-! ## The callee area below the locals -/

/-! # Part G: `EVP_AEAD_CTX_openv`, the memory moves of the run after the copy

Rearrangements over abstract clauses, instantiated in `ov_after_copy`. -/

/-! # Part G: `EVP_AEAD_CTX_openv`, from a successful copy (index 110) to the end

`GetAndRemoveSuffix`; too few input bytes push `CIPHER_R_BAD_DECRYPT`; else the method on the cut
ghost `cutG g tl rT` (`DispOk`), then `ov_mret`. The array is at `arr` (inline or heap), `ARR`
the rest of its storage, `Lf (libState …)` the library state as the copy leaves it. -/

/-! # Part G: `EVP_AEAD_CTX_openv`, the memory moves of the run up to the copy

Rearrangements over abstract clauses, instantiated in `ov_run`. -/

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
/-! # Part G: the method call on the heap path, XChaCha20-Poly1305

`PartE_MethX`'s `meth_x` with the library state not under `UserSpace.within` (`MPreH`): the call
goes through the `internalOkAll` statement
`internalOkAll_aead_xchacha20_poly1305_openv_detached_readRun_v2`, whose precondition bounds
everything but the library state. Adapted (copied) from Part E. -/

/-! # Part G: the method call on the heap path, ChaCha20-Poly1305

`PartE_MethC`'s `glue_call` / `meth_c` (the wrapper at `0xb8` and the glue call) with the library
state not under `UserSpace.within`, through
`internalOkAll_chacha20_poly1305_openv_detached_readRun_v2`. Adapted (copied) from Part E. -/

/-! ## The glue call -/

/-! # Part G: `EVP_AEAD_CTX_openv`, indices 126–138 on the heap path

`ov_disp` (`PartG_OvK`) with the library state as `OPENSSL_malloc` leaves it (no `within`); the
method calls are `meth_cH` / `meth_xH`. -/

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE VerifiedLibraries.Musl
/-! # Part G: the dispatch on the heap path

On the heap path (more than 16 iovecs) `CopyFrom` calls `OPENSSL_malloc`, whose contract
(`opensslMallocSpec`) gives the library state back as `libState …` without `UserSpace.within`.
`ov_disp_heap` is `ov_disp` with the library state as it is (`fun X => X`): `ov_dispH`
(`PartG_HpD`), whose method calls use the `internalOkAll` statements, which bound everything but
the library state. -/

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE VerifiedLibraries.Musl
/-! # Part G: `EVP_AEAD_CTX_openv` from offset 8252, after the prologue

The two `IsValid` loops (`CIPHER_R_TOO_LARGE`), the alias loop (`CIPHER_R_OUTPUT_ALIASES_INPUT`),
`CopyFrom` (the iovec array copied inline for at most 16 iovecs, else to the heap; its allocation
failure gives `ERR_R_MALLOC_FAILURE`), then `ov_after_copy`. The heap path uses `ov_disp_heap`. -/

/-! # Part G: `EVP_AEAD_CTX_openv` meets `ovCoreSpec`

The entry: the precondition unpacked, the frame split (the 96 bytes of saved registers, 528 bytes
of locals, 5424 bytes for the callees), the prologue (`ov_pro`), then `ov_run`. -/

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE
/-! # Part G: `EVP_AEAD_CTX_openv` meets its public contract

`openv_pub`, restated verbatim from `OpenBP`. The public contract `ctxOpenvSpec` follows from
`ovCoreSpec` (`PartG_Entry`): with `rs = []` an argument `inside` written memory must be empty, so it
may as well be `own false` (`normO`), and then no argument is inside (`NoIn`). The consequence rule
and the normalisation follow Part B's (copied, not imported: Part B is of the seal family). -/
/-! ## Consequence rule for `codeOk` -/

/-! ## Normalising the arguments -/

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw

end ChachaPolyPubfam.Open
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
open ChachaPolyPubfam
open ChachaPolyPubfam.Open
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
theorem solution :
    ∀ k : Kind,
      publicOk "EVP_AEAD_CTX_openv_detached" (ctxOpenvDetachedSpec (fr "EVP_AEAD_CTX_openv_detached") repC k) ∧
      publicOk "EVP_AEAD_CTX_open" (ctxOpenSpec (fr "EVP_AEAD_CTX_open") repC k) ∧
      publicOk "EVP_AEAD_CTX_open_gather" (ctxOpenGatherSpec (fr "EVP_AEAD_CTX_open_gather") repC k) := by
  exact fun k => ⟨ChachaPolyPubfam.Open.openvDet_pub k, ChachaPolyPubfam.Open.open_pub k, ChachaPolyPubfam.Open.gather_pub k⟩
end
