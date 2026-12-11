-- Prove2me | solution 1 for AeadNoLeaksBoringssl.publicOk_seal_family
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-10T19:46:34.583476+00:00
-- url     : https://prove2.me/submissions/b0c64ca8-3a3b-49b6-b103-94db34d7bef5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Mathlib.Data.List.Induction
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_c4.hex_7c.Def_AeadNoLeaksBoringssl_Leaves
import Theorems.hex_02.hex_22.Thm_UserSpace_range_of_owns
import Theorems.hex_a7.hex_60.Thm_AeadNoLeaksBoringssl_internalOkAll_ERR_put_error
import Theorems.hex_08.hex_79.Thm_AeadNoLeaksBoringssl_internalOk_chacha20_poly1305_sealv
import Theorems.hex_07.hex_69.Thm_AeadNoLeaksBoringssl_internalOk_aead_xchacha20_poly1305_sealv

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
theorem holds_pure_iff {φ : Prop} {h : Heap} : (⌜φ⌝ : SepProp).holds h ↔ h = Heap.empty ∧ φ :=
  Iff.rfl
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

end AeadNoLeaksFw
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

namespace AeadNoLeaksFw

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl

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

end AeadNoLeaksFw
end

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

end AeadNoLeaksFw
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

namespace AeadNoLeaksFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl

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

end AeadNoLeaksFw
end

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

theorem read64_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) (j : Nat) (hj : j < 8) :
    (m.read64 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 = bs[off + j]'(by omega) := by
  rw [read64_byte _ _ _ hj, add_add_ofNat]
  exact (h (off + j) (by omega)).1

/-! ## Writing -/

end AeadNoLeaksFw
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

namespace AeadNoLeaksFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl
open VerifiedLibraries.Musl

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

theorem memset_hook (h : HooksOk env ex) : HookSat ex "memset" cryptoMemsetSpec.keepsTrace := h.1

end

theorem extern_memset : "memset" ∈ bsslAeadText.externs := by rw [text_externs]; decide

end AeadNoLeaksFw
end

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

end ChachaPolyPort
end

section
/-! # The shared stepping library for Debian's AArch64 AES-GCM (everything)

Import this module, or the parts: `MkS` (abstract states), `Exec` (`Reach`, loop rules),
`Program` (environment, hooks, fetch through code slices), `Int` / `Vec` (instruction lemmas),
`Reloc` (relocated instructions), `Mem` (loads and stores in owned bytes), `Call` (judgments,
calls, hooks). Namespace `AeadNoLeaksFw` (heap and separation-logic lemmas are in `Arm64`). -/
end

section
set_option autoImplicit false
namespace AeadNoLeaksQu.Frozen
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

end AeadNoLeaksQu.Frozen
end

section
section
/-! # Rules shared by the error and allocation layer proofs: 32-bit memory, `ldst32` and
non-adjacent GOT relocations, a few instructions, and calls to functions that may end the process
for lack of memory. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksSeal

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog

variable {cpu : V2.Cpu}

theorem steps_cl {p : Program} {s sf : State} (h : V2.Steps V2.isa cpu p s sf)
    (hL : p.CodeLoaded s.mem) : p.CodeLoaded sf.mem := AeadNoLeaksQu.Frozen.steps_cl h p hL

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

end AeadNoLeaksSeal
end

section
/-! # The bound `UserSpace.within` through separating conjunctions and the stack region

A callee's precondition is stated under `UserSpace.within`, which bounds the heap of the
precondition below `2^48`. A caller that owns the buffers inside its own `within` assertion keeps the
bound by splitting it with the conjunction (`within_split`, `within_merge`), and recovers it for a
region it has written to from the region's range (`memRegion_within`). -/

set_option autoImplicit false

namespace AeadNoLeaksSeal.Arm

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

end AeadNoLeaksSeal.Arm


/-! # Bounded assertions: the `UserSpace.within` side of a call

A callee's precondition is stated under `UserSpace.within`. `Bnd P` says every heap satisfying `P` has
all its bytes below `2^48`; it is closed under `∗` and holds for owned bytes in a `UserSpace.Range`.
`within_pre` turns `P ∗ F` and `Bnd P` into `within P ∗ F`. At a function entry, `Rng_of_within`
recovers the `Range` of an owned block from `within`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksSeal.B

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog

open AeadNoLeaksSeal.Arm in
/-- Every heap satisfying `P` is below `2^48`. -/
def Bnd (P : SepProp) : Prop := ∀ h : Heap, P.holds h → UserSpace.HeapOk h

theorem Bnd_sep {P Q : SepProp} (hp : Bnd P) (hq : Bnd Q) : Bnd (P ∗ Q) := by
  intro h hh
  obtain ⟨h₁, h₂, hd, rfl, hp', hq'⟩ := SepProp.holds_sepConj_iff.mp hh
  exact AeadNoLeaksSeal.Arm.heapOk_union.mpr ⟨hp _ hp', hq _ hq'⟩

theorem Bnd_emp : Bnd emp := by
  intro h hh
  rw [hh]; exact AeadNoLeaksSeal.Arm.heapOk_empty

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
  have := AeadNoLeaksSeal.Arm.memRegion_within a n x
    (SepProp.holds_sepConj_iff.mpr ⟨Heap.empty, x, Heap.disjoint_empty_left x,
      (Heap.union_empty_left x).symm, ⟨rfl, h⟩, hx⟩)
  exact this.2


theorem within_pre {P F : SepProp} {m : Memory} (hb : Bnd P) (h : m ⊨ P ∗ F) :
    m ⊨ UserSpace.within P ∗ F := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, hp, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  exact ⟨_, SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, ⟨hp, hb _ hp⟩, hf⟩, hm⟩

theorem unwithin {X R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within X ∗ R) : m ⊨ X ∗ R :=
  sat_sep_mono h (AeadNoLeaksSeal.Arm.within_elim X)

theorem within_split' {P Q R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within (P ∗ Q) ∗ R) :
    m ⊨ UserSpace.within P ∗ UserSpace.within Q ∗ R := by
  have := sat_sep_mono h (AeadNoLeaksSeal.Arm.within_split P Q)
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
  have := sat_sep_mono h (AeadNoLeaksSeal.Arm.memRegion_range a n)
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

theorem within_exists {α : Type} {P : α → SepProp} {R : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (∃∗ x, P x) ∗ R) : ∃ x, m ⊨ UserSpace.within (P x) ∗ R := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, ⟨hp, hok⟩, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  obtain ⟨x, hx⟩ := SepProp.holds_sepExists_iff.mp hp
  exact ⟨x, _, SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, ⟨hx, hok⟩, hf⟩, hm⟩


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

end AeadNoLeaksSeal.B
end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
/-! # Blueprint: the seal family of the public `EVP_AEAD` API

`EVP_AEAD_CTX_seal` and `EVP_AEAD_CTX_seal_scatter` both call `EVP_AEAD_CTX_sealv` (text offset
`0x1a5c`) with iovecs and an AAD array they build on their own stacks. So the proof goes through two
internal contracts of `EVP_AEAD_CTX_sealv`, proved once:

* `sealvCoreSpec k`: the public contract `ctxSealvSpec` generalised the way the glue
  `chacha20_poly1305_sealv` (`gSealvSpec`) is: the nonce and an AAD chunk may lie inside the outputs
  (`sealRegions`, `SealInsideShape`), and with two iovecs the second input may lie inside the first
  output (`in2Inside`, the shape `EVP_AEAD_CTX_seal_scatter` passes with `extra_in` inside `out`).
  Every iovec owns its own memory (`iovecsPreAt`), the tag buffer is separate.
* `sealvOverlapSpec`: the one shape `sealvCoreSpec` cannot express, `EVP_AEAD_CTX_seal` with
  overlapping input and output, where the tag buffer `out + in_len` lies inside the same buffer as
  the iovec. `EVP_AEAD_CTX_sealv` then fails in its alias check before reading the context, the nonce
  or the AAD; it pushes `CIPHER_R_OUTPUT_ALIASES_INPUT` and zeroes the output and the tag buffer.

Stubs: `sealvCore_ok`, `sealvOverlap_ok` (Part A); `sealv_pub`, `seal_pub`, `scatter_pub`
(Parts B, C, D). -/
/-- The general internal contract of `EVP_AEAD_CTX_sealv` (see the module docstring). Registers as in
`ctxSealvSpec`: `x0` ctx, `x1`/`x2` the iovec array, `x3` `out_tag`, `x4` `out_tag_len`, `x5`
`max_out_tag_len`, `x6`/`x7` the nonce, on the stack the AAD array and its length. -/
def sealvCoreSpec (k : Kind) (_cpu : V2.Cpu) (env : LibEnv) : Spec (CtxG × VecG × TlBlocks) :=
  Spec.allowOomWhen
  { pre := fun (x, g, o) s0 =>
      let rs := g.sealRegions (s0.readReg64 .x3, g.tagBuf.length)
      ⌜CtxOk env.pl k x.key x.tl x.c ∧ (s0.readReg64 .x2).toNat = g.vs.length ∧
        (s0.readReg64 .x5).toNat = g.tagBuf.length ∧ g.lenCell.length = 8 ∧
        (s0.readReg64 .x7).toNat = g.nonce.length ∧ g.SealInsideShape⌝ ∗
      bytesIn x.ro (s0.readReg64 .x0) x.c ∗
      (∃∗ av : BitVec 64, wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
        arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
      g.iovecsPreAt s0 ∗ aadPre s0 rs g.as ∗ (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗
      (s0.readReg64 .x4 ↦ₛ g.lenCell) ∗ argPre g.nonceAt s0 rs (s0.readReg64 .x6) g.nonce ∗
      libState repC env o (allocLog s0.trace) ∗ frame s0 (fr "EVP_AEAD_CTX_sealv")
    post := fun (x, g, o) s0 sf =>
      bytesIn x.ro (s0.readReg64 .x0) x.c ∗
      (let av := s0.mem.read64 s0.sp; wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
        arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
      aadPost g.as ∗ argPost g.nonceAt (s0.readReg64 .x6) g.nonce ∗ frame s0 (fr "EVP_AEAD_CTX_sealv") ∗
      iovecsAnyAt g ∗ memRegion (s0.readReg64 .x3) g.tagBuf.length ∗ memRegion (s0.readReg64 .x4) 8 ∗
      libAfter repC env .grow o [] [] s0 sf }
  (fun (_, _, o) s0 _ => NoRoom env s0 o.missing)

/-- Ghost of `sealvOverlapSpec`: the iovec array's and the AAD array's read-only flags, the input and
output pointers, the owned buffer `buf` at `base` holding both, the input length `n`, the output
region length `m` (`out_tag = out + n`, `max_out_tag_len = m - n`), the AAD chunk's address and
length, the `out_tag_len` cell and the error state. -/
structure OvG where
  roI : Bool
  roA : Bool
  inp : BitVec 64
  out : BitVec 64
  base : BitVec 64
  buf : List (BitVec 8)
  n : Nat
  m : Nat
  adAddr : BitVec 64
  adLen : Nat
  lenCell : List (BitVec 8)
  o : TlBlocks

/-- The 24 bytes of the single iovec `{out, in, n}`. -/
def OvG.iovec (g : OvG) : List (BitVec 8) := leN 8 g.out.toNat ++ leN 8 g.inp.toNat ++ leN 8 g.n

/-- The 16 bytes of the single AAD chunk `{ad, ad_len}`. -/
def OvG.ivec (g : OvG) : List (BitVec 8) := leN 8 g.adAddr.toNat ++ leN 8 g.adLen

/-- `buf` with the `m` bytes at `out` zero. -/
def OvG.zeroed (g : OvG) : List (BitVec 8) :=
  let j := (g.out - g.base).toNat
  g.buf.take j ++ zeros g.m ++ g.buf.drop (j + g.m)

/-- The contract of `EVP_AEAD_CTX_sealv` for the call `EVP_AEAD_CTX_seal` makes with overlapping
input and output: one iovec `{out, in, n}` whose input and output overlap (`in ≠ out`, the first `n`
bytes from each intersect), both inside the owned buffer `buf` at `base` together with the tag buffer
`out_tag = out + n` of `max_out_tag_len = m - n` bytes, and one AAD chunk. It returns 0 with
`CIPHER_R_OUTPUT_ALIASES_INPUT` pushed, the `m` bytes at `out` zero and 0 at `out_tag_len`; or, when
the thread has no error state yet, the process ends for lack of memory. -/
def sealvOverlapSpec (_cpu : V2.Cpu) (env : LibEnv) : Spec OvG :=
  Spec.allowOomWhen
  { pre := fun g s0 =>
      ⌜(s0.readReg64 .x2).toNat = 1 ∧ s0.readReg64 .x3 = g.out + BitVec.ofNat 64 g.n ∧
        (s0.readReg64 .x5).toNat = g.m - g.n ∧ g.n ≤ g.m ∧ g.lenCell.length = 8 ∧
        g.inp ≠ g.out ∧ RangesMeet g.inp g.out g.n ∧
        g.base.toNat ≤ g.inp.toNat ∧ g.base.toNat ≤ g.out.toNat ∧
        g.inp.toNat + g.n ≤ g.base.toNat + g.buf.length ∧
        g.out.toNat + g.m ≤ g.base.toNat + g.buf.length⌝ ∗
      (∃∗ av : BitVec 64, wordsAt s0.sp [av, 1#64] ∗
        bytesIn g.roI (s0.readReg64 .x1) g.iovec ∗ bytesIn g.roA av g.ivec) ∗
      (g.base ↦ₛ g.buf) ∗ (s0.readReg64 .x4 ↦ₛ g.lenCell) ∗ libState repC env g.o (allocLog s0.trace) ∗
      frame s0 (fr "EVP_AEAD_CTX_sealv")
    post := fun g s0 sf =>
      ⌜sf.readReg32 .x0 = 0#32⌝ ∗
      (let av := s0.mem.read64 s0.sp; wordsAt s0.sp [av, 1#64] ∗
        bytesIn g.roI (s0.readReg64 .x1) g.iovec ∗ bytesIn g.roA av g.ivec) ∗
      (g.base ↦ₛ g.zeroed) ∗ (s0.readReg64 .x4 ↦ₛ zeros 8) ∗
      libAfter repC env .grow g.o [] [] s0 sf ∗ frame s0 (fr "EVP_AEAD_CTX_sealv") }
  (fun g s0 _ => NoRoom env s0 g.o.missing)

end AeadNoLeaksSeal.Seal
end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartA
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
/-! # Part A: the code of `EVP_AEAD_CTX_sealv` and of the ChaCha20-Poly1305 method wrapper

Code slices (text offsets `0x1a5c`, 108 words, and `0x88`, 12 words), stepping helpers (adapted from
the ccp-api group's `ChachaPolyApi/Common.lean`), instruction lemmas the framework lacks, and the
method tables' `sealv` slots. -/
/-! ## Words -/
def wS : List (BitVec 32) :=
  [0xd10143ff#32, 0x8b020448#32, 0xa9025ff8#32, 0xaa0103f7#32, 0xa90357f6#32, 0xaa0203f6#32,
   0xaa0303f5#32, 0xd37df118#32, 0xa9044ff4#32, 0xaa0503f4#32, 0xaa0403f3#32, 0xa9017bfd#32,
   0x910043fd#32, 0xb4000122#32, 0x910042e8#32, 0x92800009#32, 0xaa1803ea#32, 0xf841850b#32,
   0xeb0b0129#32, 0x540004a3#32, 0xf100614a#32, 0x54ffff81#32, 0xa94427a8#32, 0xb4000129#32,
   0xd37ced2a#32, 0x9100210b#32, 0x9280000c#32, 0xf841056d#32, 0xeb0d018c#32, 0x54000363#32,
   0xf100414a#32, 0x54ffff81#32, 0xb4000716#32, 0x910042ea#32, 0xaa1603eb#32, 0x14000004#32,
   0xf100056b#32, 0x9100614a#32, 0x54000640#32, 0xa97f314d#32, 0xeb0d019f#32, 0x54ffff60#32,
   0xf940014e#32, 0x8b0c01cf#32, 0xeb0d01ff#32, 0x54fffee9#32, 0x8b0d01cd#32, 0xeb0c01bf#32,
   0x54fffe89#32, 0x90000003#32, 0x91000063#32, 0x528003c0#32, 0x2a1f03e1#32, 0x52800e62#32,
   0x52802b24#32, 0x14000007#32, 0x90000003#32, 0x91000063#32, 0x528003c0#32, 0x2a1f03e1#32,
   0x52800ea2#32, 0x52802a04#32, 0x94000000#32, 0xb4000196#32, 0x910042f6#32, 0x14000004#32,
   0xf1006318#32, 0x910062d6#32, 0x540000e0#32, 0xf94002c2#32, 0xb4ffff82#32, 0xf85f02c0#32,
   0x2a1f03e1#32, 0x94000000#32, 0x17fffff8#32, 0xb40000b4#32, 0xaa1503e0#32, 0x2a1f03e1#32,
   0xaa1403e2#32, 0x94000000#32, 0x2a1f03e0#32, 0xf900027f#32, 0xa9444ff4#32, 0xa94357f6#32,
   0xa9425ff8#32, 0xa9417bfd#32, 0x910143ff#32, 0xd65f03c0#32, 0xf940000a#32, 0xf940154a#32,
   0xb400016a#32, 0xaa1703e1#32, 0xaa1603e2#32, 0xaa1503e3#32, 0xaa1403e4#32, 0xaa1303e5#32,
   0xa90027e8#32, 0xd63f0140#32, 0x34fffba0#32, 0x52800020#32, 0x17ffffee#32, 0x90000003#32,
   0x91000063#32, 0x528003c0#32, 0x2a1f03e1#32, 0x52800d02#32, 0x52802bc4#32, 0x17ffffd3#32]

theorem sl_S : Slice 0x1a5c wS := by unfold Slice wS; decide +kernel

def wW : List (BitVec 32) :=
  [0xd100c3ff#32, 0xa9027bfd#32, 0x910083fd#32, 0x3948e00a#32, 0xa94127a8#32, 0x91002000#32,
   0xa900abe9#32, 0xf90003e8#32, 0x94000000#32, 0xa9427bfd#32, 0x9100c3ff#32, 0xd65f03c0#32]

theorem sl_W : Slice 0x88 wW := by unfold Slice wW; decide +kernel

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

end AeadNoLeaksSeal.Seal.PartA
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartA
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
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

end AeadNoLeaksSeal.Seal.PartA
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartA
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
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

theorem ex_cbz32 (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W32 false (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if (r t).truncate 32 = 0#32 then pc + off else pc + 4#64) r sp ps m v := by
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

end AeadNoLeaksSeal.Seal.PartA
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartA
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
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

/-! ## Symbols -/
theorem look_sealv : lookup "EVP_AEAD_CTX_sealv" bsslAeadText.symbols = some 0x1a5c := by
  unfold bsslAeadText; decide +kernel

theorem mem_sealv : "EVP_AEAD_CTX_sealv" ∈ bsslAeadText.symbols.map Prod.fst := by
  unfold bsslAeadText; decide +kernel

end AeadNoLeaksSeal.Seal.PartA
end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartA
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
/-! # Part A: the front checks of `EVP_AEAD_CTX_sealv`

The two `IsValid` loops (the iovec input lengths and the AAD lengths add up to less than `2^64`) and
the alias loop over the iovecs. They only read memory. -/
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

end AeadNoLeaksSeal.Seal.PartA
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartA
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
/-! ## `IsValid(iovecs)` (indices 13–21) -/
/-- Where the first `IsValid` loop goes: index 22 when the lengths add up to less than `2^64`,
else the `TOO_LARGE` error at index 56. -/
def V1Goal (pl : Placement) (s0 : State) (lens : List Nat) (r0 : BitVec 5 → BitVec 64)
    (sp : BitVec 64) (m : Memory) (v : BitVec 5 → BitVec 128) : State → Prop :=
  fun s => ∃ r' ps', s = St pl s0 (if lens.sum < 2 ^ 64 then 6836 else 6972) r' sp ps' m v ∧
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
      Reach cpu (P pl ex) (St pl s0 6816 r sp ps m v) (V1Goal pl s0 lens r0 sp m v) := by
  intro j
  induction j with
  | zero => ?_
  | succ j ih => ?_
  all_goals
    intro i r ps hij hS h8 h9 h10 hk
    have hi : i < lens.length := by omega
    obtain ⟨c8, x8⟩ := hrd i hi
    refine go hP hrun hC sl_S 17 _ (by rfl)
      (ex_ldr64_post 11#5 8#5 (by decide) (by decide) (by decide) 24#64 (by rw [h8]; exact c8)) ?_
    rw [A4]
    refine go hP hrun hC sl_S 18 _ (by rfl) (ex_subs_shift0 9#5 9#5 11#5 (by decide) (by decide) (by decide)) ?_
    rw [A4]
    refine go hP hrun hC sl_S 19 _ (by rfl) (ex_bcond .CC _) ?_
    have hS1 := sum_take_succ' lens i hi
    have hL := hlt i hi
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
    rw [h8, x8, h9, cc_sub, neg1_toNat _ hS, ofNat_toNat_lt _ hL]
    by_cases hc : 2 ^ 64 - 1 - (lens.take i).sum < lens[i]
    · -- too large
      rw [if_pos (by simpa using hc), Abr pl (6824) 6972 _ (by decide)]
      have hsum : ¬ lens.sum < 2 ^ 64 := by
        have := sum_take_le lens (i + 1); omega
      refine Reach.done ⟨_, _, by rw [if_neg hsum], ?_⟩
      exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) hk))
    rw [if_neg (by simpa using hc), A4]
    refine go hP hrun hC sl_S 20 _ (by rfl) (ex_subs_imm 10#5 10#5 (by decide) (by decide) 0x018#12) ?_
    rw [A4]
    refine go hP hrun hC sl_S 21 _ (by rfl) (ex_bcond .NE _) ?_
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
      Abr pl 6832 6816 _ (by decide)]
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
    (h2 : r 2#5 = BitVec.ofNat 64 lens.length) (h23 : r 23#5 = iv)
    (h24 : r 24#5 = BitVec.ofNat 64 (24 * lens.length)) :
    Reach cpu (P pl ex) (St pl s0 6800 r sp ps m v) (V1Goal pl s0 lens r sp m v) := by
  refine go hP hrun hC sl_S 13 _ (by rfl) (ex_cbz 2#5 (by decide) 0x24#64) ?_
  by_cases h0 : lens.length = 0
  · rw [if_pos (by simp [h2, h0]), Abr pl 6800 6836 _ (by decide)]
    have : lens = [] := List.eq_nil_of_length_eq_zero h0
    subst this
    exact Reach.done ⟨r, ps, by simp, KeepX.refl _ _⟩
  rw [if_neg (by
    rw [h2]; intro he
    have := congrArg BitVec.toNat he
    rw [ofNat_toNat_lt _ (by omega)] at this
    exact h0 (by simpa using this)), A4]
  refine go hP hrun hC sl_S 14 _ (by rfl) (ex_add_imm 8#5 23#5 (by decide) (by decide) 0x010#12) ?_
  rw [A4]
  refine go hP hrun hC sl_S 15 _ (by rfl) (ex_movn 9#5 (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_S 16 _ (by rfl) (ex_mov 10#5 24#5 (by decide) (by decide)) ?_
  rw [A4]
  refine v1_loop hP hrun hC iv lens hlt hrd hn24 r (lens.length - 1) 0 _ _ (by omega) (by simp)
    ?_ ?_ ?_ ?_
  · simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h23]; rfl
  · simp only [upd_apply, BitVec.reduceEq, if_true, if_false]; simp
  · simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h24]
    congr 2; omega
  · exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide)
      (KeepX.refl _ _)))

/-! ## `IsValid(aadvecs)` (indices 22–31) -/
def V2Goal (pl : Placement) (s0 : State) (lens : List Nat) (r0 : BitVec 5 → BitVec 64)
    (sp : BitVec 64) (m : Memory) (v : BitVec 5 → BitVec 128) : State → Prop :=
  fun s => ∃ r' ps', s = St pl s0 (if lens.sum < 2 ^ 64 then 6876 else 6972) r' sp ps' m v ∧
    KeepX [10#5, 11#5, 12#5, 13#5] r' r0

theorem v2_loop (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) (av : BitVec 64) (lens : List Nat)
    (hlt : ∀ i (hi : i < lens.length), lens[i] < 2 ^ 64)
    (hrd : ∀ i (hi : i < lens.length), m.canRead (av + BitVec.ofNat 64 (16 * i + 8)) 8 = true ∧
      m.read64 (av + BitVec.ofNat 64 (16 * i + 8)) = BitVec.ofNat 64 lens[i])
    (hn16 : 16 * lens.length < 2 ^ 64) (r0 : BitVec 5 → BitVec 64) {sp : BitVec 64}
    {v : BitVec 5 → BitVec 128} :
    ∀ (j i : Nat) (r : BitVec 5 → BitVec 64) (ps : PState), i + (j + 1) = lens.length →
      (lens.take i).sum < 2 ^ 64 →
      r 11#5 = av + BitVec.ofNat 64 (16 * i + 8) → r 12#5 = -1#64 - BitVec.ofNat 64 (lens.take i).sum →
      r 10#5 = BitVec.ofNat 64 (16 * (j + 1)) → KeepX [10#5, 11#5, 12#5, 13#5] r r0 →
      Reach cpu (P pl ex) (St pl s0 6856 r sp ps m v) (V2Goal pl s0 lens r0 sp m v) := by
  intro j
  induction j with
  | zero => ?_
  | succ j ih => ?_
  all_goals
    intro i r ps hij hS h11 h12 h10 hk
    have hi : i < lens.length := by omega
    obtain ⟨c8, x8⟩ := hrd i hi
    refine go hP hrun hC sl_S 27 _ (by rfl)
      (ex_ldr64_post 13#5 11#5 (by decide) (by decide) (by decide) 16#64 (by rw [h11]; exact c8)) ?_
    rw [A4]
    refine go hP hrun hC sl_S 28 _ (by rfl) (ex_subs_shift0 12#5 12#5 13#5 (by decide) (by decide) (by decide)) ?_
    rw [A4]
    refine go hP hrun hC sl_S 29 _ (by rfl) (ex_bcond .CC _) ?_
    have hS1 := sum_take_succ' lens i hi
    have hL := hlt i hi
    simp only [upd_apply, BitVec.reduceEq, if_false]
    rw [if_pos trivial]
    rw [h11, x8, h12, cc_sub, neg1_toNat _ hS, ofNat_toNat_lt _ hL]
    by_cases hc : 2 ^ 64 - 1 - (lens.take i).sum < lens[i]
    · rw [if_pos (by simpa using hc), Abr pl 6864 6972 _ (by decide)]
      have hsum : ¬ lens.sum < 2 ^ 64 := by
        have := sum_take_le lens (i + 1); omega
      refine Reach.done ⟨_, _, by rw [if_neg hsum], ?_⟩
      exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) hk))
    rw [if_neg (by simpa using hc), A4]
    refine go hP hrun hC sl_S 30 _ (by rfl) (ex_subs_imm 10#5 10#5 (by decide) (by decide) 0x010#12) ?_
    rw [A4]
    refine go hP hrun hC sl_S 31 _ (by rfl) (ex_bcond .NE _) ?_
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
      Abr pl 6872 6856 _ (by decide)]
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

/-- From index 22: the AAD array `[x29 + 0x40]`, `[x29 + 0x48]` = `(av, na)` loaded into `x8`, `x9`,
then the second `IsValid` loop. -/
theorem valid2 (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) (av : BitVec 64) (lens : List Nat)
    (hlt : ∀ i (hi : i < lens.length), lens[i] < 2 ^ 64)
    (hrd : ∀ i (hi : i < lens.length), m.canRead (av + BitVec.ofNat 64 (16 * i + 8)) 8 = true ∧
      m.read64 (av + BitVec.ofNat 64 (16 * i + 8)) = BitVec.ofNat 64 lens[i])
    (hn16 : 16 * lens.length < 2 ^ 64) {r : BitVec 5 → BitVec 64} {ps : PState} {sp : BitVec 64}
    {v : BitVec 5 → BitVec 128}
    (c0 : m.canRead (r 29#5 + 0x40#64) 8 = true) (c1 : m.canRead (r 29#5 + 0x40#64 + 8#64) 8 = true)
    (x0 : m.read64 (r 29#5 + 0x40#64) = av)
    (x1 : m.read64 (r 29#5 + 0x40#64 + 8#64) = BitVec.ofNat 64 lens.length) :
    Reach cpu (P pl ex) (St pl s0 6836 r sp ps m v)
      (V2Goal pl s0 lens (upd (upd r 8#5 av) 9#5 (BitVec.ofNat 64 lens.length)) sp m v) := by
  refine go hP hrun hC sl_S 22 _ (by rfl)
    (ex_ldp64_gpr 8#5 9#5 29#5 (by decide) (by decide) (by decide) 0x40#64 c0 c1) ?_
  rw [A4, x0, x1]
  refine go hP hrun hC sl_S 23 _ (by rfl) (ex_cbz 9#5 (by decide) 0x24#64) ?_
  by_cases h0 : lens.length = 0
  · rw [if_pos (by simp [upd, h0]), Abr pl 6840 6876 _ (by decide)]
    have : lens = [] := List.eq_nil_of_length_eq_zero h0
    subst this
    exact Reach.done ⟨_, ps, by simp, KeepX.refl _ _⟩
  rw [if_neg (by
    simp only [upd_apply, BitVec.reduceEq, if_true]; intro he
    have := congrArg BitVec.toNat he
    rw [ofNat_toNat_lt _ (by omega)] at this
    exact h0 (by simpa using this)), A4]
  refine go hP hrun hC sl_S 24 _ (by rfl) (ex_bitfield .UBFM 10#5 9#5 (by decide) (by decide) 60 59) ?_
  rw [A4, lsl4']
  refine go hP hrun hC sl_S 25 _ (by rfl) (ex_add_imm 11#5 8#5 (by decide) (by decide) 0x008#12) ?_
  rw [A4]
  refine go hP hrun hC sl_S 26 _ (by rfl) (ex_movn 12#5 (by decide)) ?_
  rw [A4]
  refine v2_loop hP hrun hC av lens hlt hrd hn16 _ (lens.length - 1) 0 _ _ (by omega) (by simp)
    ?_ ?_ ?_ ?_
  · simp only [upd_apply, BitVec.reduceEq, if_true, if_false, ↓reduceIte]; rfl
  · simp only [upd_apply, BitVec.reduceEq, if_true, if_false, ↓reduceIte]; simp
  · simp only [upd_apply, BitVec.reduceEq, if_true, if_false, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, ofNat_toNat_lt _ (by omega), ofNat_toNat_lt _ (by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  · exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide)
      (KeepX.refl _ _)))

/-! ## The alias loop (indices 32–48) -/
/-- The code's alias test on one iovec `(out, in, len)`. -/
def AliasB (e : BitVec 64 × BitVec 64 × BitVec 64) : Bool :=
  decide (e.2.1 ≠ e.1 ∧ ¬ (e.2.2 + e.2.1).toNat ≤ e.1.toNat ∧ ¬ (e.2.2 + e.1).toNat ≤ e.2.1.toNat)

def AGoal (pl : Placement) (s0 : State) (es : List (BitVec 64 × BitVec 64 × BitVec 64))
    (r0 : BitVec 5 → BitVec 64) (sp : BitVec 64) (m : Memory) (v : BitVec 5 → BitVec 128) :
    State → Prop :=
  fun s => ∃ r' ps', s = St pl s0 (if es.any AliasB then 6944 else 7100) r' sp ps' m v ∧
    KeepX [10#5, 11#5, 12#5, 13#5, 14#5, 15#5] r' r0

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
    r 10#5 = iv + BitVec.ofNat 64 (24 * (i + 1) + 16) → r 11#5 = BitVec.ofNat 64 (1 * (j' + 1)) →
    KeepX [10#5, 11#5, 12#5, 13#5, 14#5, 15#5] r r0 →
    Reach cpu (P pl ex) (St pl s0 6904 r sp ps m v) (AGoal pl s0 es r0 sp m v)

theorem alias_skip (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) (iv : BitVec 64)
    (es : List (BitVec 64 × BitVec 64 × BitVec 64)) (hn : es.length < 2 ^ 64)
    (r0 : BitVec 5 → BitVec 64) {sp : BitVec 64} {v : BitVec 5 → BitVec 128}
    (j i : Nat) (r : BitVec 5 → BitVec 64) (ps : PState) (hij : i + (j + 1) = es.length)
    (hpre : ∀ k (hk : k < es.length), k < i → AliasB es[k] = false)
    (hA : ∀ (hi : i < es.length), AliasB es[i] = false)
    (h10 : r 10#5 = iv + BitVec.ofNat 64 (24 * i + 16)) (h11 : r 11#5 = BitVec.ofNat 64 (1 * (j + 1)))
    (hk : KeepX [10#5, 11#5, 12#5, 13#5, 14#5, 15#5] r r0)
    (next : ANext (ex := ex) (cpu := cpu) pl s0 m iv es r0 sp v j i) :
    Reach cpu (P pl ex) (St pl s0 6892 r sp ps m v) (AGoal pl s0 es r0 sp m v) := by
  have hpre' : ∀ k (hk : k < es.length), k < i + 1 → AliasB es[k] = false := by
    intro k hk hki
    by_cases e : k < i
    · exact hpre k hk e
    · have : k = i := by omega
      subst this; exact hA hk
  refine go hP hrun hC sl_S 36 _ (by rfl)
    (ex_subs_imm 11#5 11#5 (by decide) (by decide) 0x001#12) ?_
  rw [A4]
  refine go hP hrun hC sl_S 37 _ (by rfl) (ex_add_imm 10#5 10#5 (by decide) (by decide) 0x018#12) ?_
  rw [A4]
  refine go hP hrun hC sl_S 38 _ (by rfl) (ex_bcond .EQ _) ?_
  simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]
  rw [eq_sub, h11]
  cases j with
  | zero =>
    rw [if_pos (by decide), Abr pl 6900 7100 _ (by decide)]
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
    (h10 : r 10#5 = iv + BitVec.ofNat 64 (24 * i + 16)) (h11 : r 11#5 = BitVec.ofNat 64 (1 * (j + 1)))
    (hk : KeepX [10#5, 11#5, 12#5, 13#5, 14#5, 15#5] r r0)
    (next : ANext (ex := ex) (cpu := cpu) pl s0 m iv es r0 sp v j i) :
    Reach cpu (P pl ex) (St pl s0 6904 r sp ps m v) (AGoal pl s0 es r0 sp m v) := by
  have hi : i < es.length := by omega
  obtain ⟨c0, c1, c2, x0, x1, x2⟩ := hrd i hi
  have a0 : r 10#5 + 0xfffffffffffffff0#64 = iv + BitVec.ofNat 64 (24 * i) := by
    rw [h10]; exact addr_m16 iv _
  refine go hP hrun hC sl_S 39 _ (by rfl)
    (ex_ldp64_gpr 13#5 12#5 10#5 (by decide) (by decide) (by decide) 0xfffffffffffffff0#64
      (by rw [a0]; exact c0) (by rw [a0, addr_p8]; exact c1)) ?_
  rw [A4, a0, addr_p8, x0, x1]
  refine go hP hrun hC sl_S 40 _ (by rfl) (ex_cmp_reg 12#5 13#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_S 41 _ (by rfl) (ex_bcond .EQ _) ?_
  simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]
  rw [eq_sub]
  have sk := alias_skip (cpu := cpu) (sp := sp) (v := v) hP hrun hC iv es hn r0 j i
  by_cases e1 : es[i].2.1 = es[i].1
  · rw [if_pos (by simpa using e1), Abr pl 6912 6892 _ (by decide)]
    refine sk _ _ hij hpre (fun _ => by unfold AliasB; exact decide_eq_false (fun h => h.1 e1)) ?_ ?_ ?_ next
    · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]; exact h10
    · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]; exact h11
    · exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) hk)
  rw [if_neg (by simpa using e1), A4]
  refine go hP hrun hC sl_S 42 _ (by rfl)
    (ex_ldr64_gpr 14#5 10#5 (by decide) (by decide) 0#64 (by simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]; rw [BitVec.add_zero, h10]; exact c2)) ?_
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]
  rw [BitVec.add_zero, h10, x2]
  refine go hP hrun hC sl_S 43 _ (by rfl) (ex_add_shift0 15#5 14#5 12#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_S 44 _ (by rfl) (ex_cmp_reg 15#5 13#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_S 45 _ (by rfl) (ex_bcond .LS _) ?_
  simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]
  rw [ls_sub]
  by_cases e2 : (es[i].2.2 + es[i].2.1).toNat ≤ es[i].1.toNat
  · rw [if_pos (by simpa using e2), Abr pl 6928 6892 _ (by decide)]
    refine sk _ _ hij hpre (fun _ => by unfold AliasB; exact decide_eq_false (fun h => h.2.1 e2)) ?_ ?_ ?_ next
    · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]; exact h10
    · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]; exact h11
    · exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide)
        (KeepX.upd' _ (by decide) hk)))
  rw [if_neg (by simpa using e2), A4]
  refine go hP hrun hC sl_S 46 _ (by rfl) (ex_add_shift0 13#5 14#5 13#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_S 47 _ (by rfl) (ex_cmp_reg 13#5 12#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_S 48 _ (by rfl) (ex_bcond .LS _) ?_
  simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]
  rw [ls_sub]
  by_cases e3 : (es[i].2.2 + es[i].1).toNat ≤ es[i].2.1.toNat
  · rw [if_pos (by simpa using e3), Abr pl 6940 6892 _ (by decide)]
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
      r 10#5 = iv + BitVec.ofNat 64 (24 * i + 16) → r 11#5 = BitVec.ofNat 64 (1 * (j + 1)) →
      KeepX [10#5, 11#5, 12#5, 13#5, 14#5, 15#5] r r0 →
      Reach cpu (P pl ex) (St pl s0 6904 r sp ps m v) (AGoal pl s0 es r0 sp m v) := by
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

/-- From index 32: `cbz x22` on the iovec count, then the alias loop. -/
theorem aliasChk (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) (iv : BitVec 64)
    (es : List (BitVec 64 × BitVec 64 × BitVec 64)) (hrd : AHyp m iv es) (hn : es.length < 2 ^ 64)
    {r : BitVec 5 → BitVec 64} {ps : PState} {sp : BitVec 64} {v : BitVec 5 → BitVec 128}
    (h22 : r 22#5 = BitVec.ofNat 64 es.length) (h23 : r 23#5 = iv) :
    Reach cpu (P pl ex) (St pl s0 6876 r sp ps m v) (AGoal pl s0 es r sp m v) := by
  refine go hP hrun hC sl_S 32 _ (by rfl) (ex_cbz 22#5 (by decide) 0xe0#64) ?_
  by_cases h0 : es.length = 0
  · rw [if_pos (by simp [h22, h0]), Abr pl 6876 7100 _ (by decide)]
    have : es = [] := List.eq_nil_of_length_eq_zero h0
    subst this
    exact Reach.done ⟨r, ps, by simp, KeepX.refl _ _⟩
  rw [if_neg (by
    rw [h22]; intro he
    have := congrArg BitVec.toNat he
    rw [ofNat_toNat_lt _ (by omega)] at this
    exact h0 (by simpa using this)), A4]
  refine go hP hrun hC sl_S 33 _ (by rfl) (ex_add_imm 10#5 23#5 (by decide) (by decide) 0x010#12) ?_
  rw [A4]
  refine go hP hrun hC sl_S 34 _ (by rfl) (ex_mov 11#5 22#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_S 35 _ (by rfl) (ex_b _) ?_
  rw [Abr pl 6888 6904 _ (by decide)]
  refine alias_loop hP hrun hC iv es hrd hn r (es.length - 1) 0 _ _ (by omega)
    (fun k _ hk => absurd hk (by omega)) ?_ ?_ ?_
  · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte, h23]; rfl
  · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte, h22]
    congr 1; omega
  · exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.refl _ _))

end AeadNoLeaksSeal.Seal.PartA
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartA
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
/-! # Part A: shared pieces of `EVP_AEAD_CTX_sealv`'s proof

Separation-logic and reading helpers (copied from the ccp-api group's `ChachaPolyApi/Common.lean`),
the calls `ERR_put_error` and `memset`, the prologue (indices 0–12) and the epilogue (82–87). -/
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

theorem unpack64_zero : unpack64 0#64 = zeros 8 := by decide

end AeadNoLeaksSeal.Seal.PartA
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartA
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
/-! ## Calls -/
/-- A call of `ERR_put_error` (at `0x14bc`). -/
theorem call_put {env : LibEnv} (hE : EnvOk cpu env ex) (o : TlBlocks)
    {sb : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hC : (P env.pl ex).CodeLoaded m)
    (hm : m ⊨ libState repC env o (Libc.AllocLog.allocLog sb.trace) ∗ memRegion (sp - 4256#64) 4256 ∗ Lent env.pl ∗ F)
    (hcont : ∀ sf : State, Ret (P env.pl ex) r sp v sf →
      (sf.mem ⊨ libAfter repC env .create o [] [] sb sf ∗ memRegion (sp - 4256#64) 4256 ∗ Lent env.pl ∗ F) →
      Reach cpu (P env.pl ex) sf Q)
    (hoom : NoRoom env sb o.missing → ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ F) → Q sf) :
    Reach cpu (P env.pl ex) (mkS sb (A env.pl 0x14bc) r sp ps m v) Q := by
  have hok := AeadNoLeaksBoringssl.internalOkAll_ERR_put_error.2 cpu env ex hE
  have hfn : lib.fnAddr env.pl "ERR_put_error" = A env.pl 0x14bc := by
    exact fnAddr_of (by unfold bsslAeadText; decide +kernel)
  replace hok : V2.subroutine_ok V2.isa cpu (P env.pl ex) (A env.pl 0x14bc)
      (withData env.pl (putErrorSpec (fr "ERR_put_error") repC cpu env)) := by
    rw [← hfn]; exact hok
  have hfr : fr "ERR_put_error" = 4256 := rfl
  refine call_entry_gen (withData env.pl (putErrorSpec (fr "ERR_put_error") repC cpu env)) o hok
    (SepProp.emp ∗ F) hrun hal hC
    (fun sf h => AeadNoLeaksQu.Frozen.steps_cl h _ hC) ?_ ?_ ?_
  · refine Satisfies.of_eq hm ?_
    simp only [withData, putErrorSpec, Spec.allowOomWhen, hfr, frame, stackFrame, mkS_sp, Lent,
      sepConj_assoc, emp_sepConj]
    rfl
  · intro sf hret hpost
    refine hcont sf hret (Satisfies.of_eq hpost ?_)
    simp only [withData, putErrorSpec, Spec.allowOomWhen, hfr, frame, stackFrame, mkS_sp, Lent,
      sepConj_assoc, emp_sepConj]
    rfl
  · intro sf hout hst
    rcases hout with ⟨⟨_, _, hr⟩, _⟩ | ⟨hs, _⟩ | ⟨c, hs, _⟩ | ⟨hs, ho⟩
    · exact absurd hr hst
    · rename_i h
      exact (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ (SepProp.emp ∗ F) from h)).1.elim
    · rename_i h
      exact (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ (SepProp.emp ∗ F) from h)).1.elim
    · have ho' : sf.mem ⊨ ⌜NoRoom env (mkS sb (A env.pl 0x14bc) r sp ps m v) o.missing⌝ ∗ (SepProp.emp ∗ F) := ho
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
    (hcont : ∀ sf : State, Ret (P env.pl ex) r sp v sf → sf.trace = sb.trace →
      (sf.mem ⊨ (p ↦ₛ zeros n) ∗ memRegion (sp - 4096#64) 4096 ∗ F) →
      Reach cpu (P env.pl ex) sf Q) :
    Reach cpu (P env.pl ex) (mkS sb (env.pl.ρ "memset") r sp ps m v) Q := by
  refine hook_entry (linkOk hE) extern_memset cryptoMemsetSpec.keepsTrace (p, 0#8, n)
    (memset_hook (hooksOk hE)) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl F
    hrun hal hC ?_ ?_
  · simp only [Spec.keepsTrace, cryptoMemsetSpec, cExtern, ProofLib.stackAt, externStack, mkS_sp]
    rw [sepConj_assoc, sat_pure_sep]
    refine ⟨⟨?_, ?_, ?_⟩, Satisfies.of_eq hm (by simp only [sepConj_assoc])⟩
    · show r 0#5 = p; exact h0
    · show ((r 1#5).truncate 32).truncate 8 = 0#8; rw [h1]; rfl
    · show (r 2#5).toNat = n; exact h2
  · intro sf hret hpost
    simp only [Spec.keepsTrace, cryptoMemsetSpec, cExtern, ProofLib.stackAt, externStack, mkS_sp] at hpost
    rw [sepConj_assoc, sat_pure_sep] at hpost
    obtain ⟨htr, hpost⟩ := hpost
    refine hcont sf hret htr ?_
    have h' : sf.mem ⊨ ⌜sf.readReg64 .x0 = p⌝ ∗ ((p ↦ₛ List.replicate n 0#8) ∗
        memRegion (sp - 4096#64) 4096 ∗ F) := Satisfies.of_eq hpost (by simp only [sepConj_assoc])
    rw [sat_pure_sep] at h'
    exact h'.2

/-! ## Saved registers -/
/-- The eight saved registers in the frame at `S` (`S = sp - 80`). -/
def Saved (S : BitVec 64) (r : BitVec 5 → BitVec 64) : SepProp :=
  ((S + 16#64) ↦₆₄ r 29#5) ∗ ((S + 16#64 + 8#64) ↦₆₄ r 30#5) ∗
  ((S + 32#64) ↦₆₄ r 24#5) ∗ ((S + 32#64 + 8#64) ↦₆₄ r 23#5) ∗
  ((S + 48#64) ↦₆₄ r 22#5) ∗ ((S + 48#64 + 8#64) ↦₆₄ r 21#5) ∗
  ((S + 64#64) ↦₆₄ r 20#5) ∗ ((S + 64#64 + 8#64) ↦₆₄ r 19#5)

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
  r' 23#5 = r 1#5 ∧ r' 22#5 = r 2#5 ∧ r' 21#5 = r 3#5 ∧
  r' 24#5 = BitVec.ofNat 64 (24 * (r 2#5).toNat) ∧ r' 20#5 = r 5#5 ∧ r' 19#5 = r 4#5 ∧
  r' 29#5 = S + 16#64 ∧ KeepX [8#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 29#5] r' r

theorem split80 {m : Memory} {S : BitVec 64} {F : SepProp} (hm : m ⊨ memRegion S 80 ∗ F) :
    m ⊨ memRegion S 16 ∗ memRegion (S + 16#64) 16 ∗ memRegion (S + 32#64) 16 ∗
      memRegion (S + 48#64) 16 ∗ memRegion (S + 64#64) 16 ∗ F := by
  have h1 := sat_split 16 64 (by omega) hm
  have h2 := sat_split (a := S + BitVec.ofNat 64 16) 16 48 (by omega)
    (Satisfies.of_eq h1 (by ac_rfl) : m ⊨ memRegion (S + BitVec.ofNat 64 16) (16 + 48) ∗
      (memRegion S 16 ∗ F))
  have h3 := sat_split (a := S + BitVec.ofNat 64 16 + BitVec.ofNat 64 16) 16 32 (by omega)
    (Satisfies.of_eq h2 (by ac_rfl) : m ⊨ memRegion (S + BitVec.ofNat 64 16 + BitVec.ofNat 64 16)
      (16 + 32) ∗ (memRegion (S + BitVec.ofNat 64 16) 16 ∗ memRegion S 16 ∗ F))
  have h4 := sat_split (a := S + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16)
    16 16 (by omega)
    (Satisfies.of_eq h3 (by ac_rfl) : m ⊨ memRegion (S + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 +
      BitVec.ofNat 64 16) (16 + 16) ∗ (memRegion (S + BitVec.ofNat 64 16 + BitVec.ofNat 64 16) 16 ∗
        memRegion (S + BitVec.ofNat 64 16) 16 ∗ memRegion S 16 ∗ F))
  have e2 : S + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 = S + 32#64 := by
    rw [BitVec.add_assoc]; rfl
  have e3 : S + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 = S + 48#64 := by
    rw [e2, BitVec.add_assoc]; rfl
  have e4 : S + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 +
      BitVec.ofNat 64 16 = S + 64#64 := by
    rw [e3, BitVec.add_assoc]; rfl
  rw [e4, e3, e2] at h4
  exact Satisfies.of_eq h4 (by ac_rfl)

theorem merge80 {m : Memory} {S : BitVec 64} {F : SepProp}
    (hm : m ⊨ memRegion S 16 ∗ memRegion (S + 16#64) 16 ∗ memRegion (S + 32#64) 16 ∗
      memRegion (S + 48#64) 16 ∗ memRegion (S + 64#64) 16 ∗ F) : m ⊨ memRegion S 80 ∗ F := by
  have e2 : S + 16#64 + BitVec.ofNat 64 16 = S + 32#64 := by rw [BitVec.add_assoc]; rfl
  have e3 : S + 32#64 + BitVec.ofNat 64 16 = S + 48#64 := by rw [BitVec.add_assoc]; rfl
  have e4 : S + 48#64 + BitVec.ofNat 64 16 = S + 64#64 := by rw [BitVec.add_assoc]; rfl
  have h1 := sat_merge (a := S + 48#64) (b := S + 64#64) (n := 16) (k := 16) e4.symm (by omega)
    (by omega) (Satisfies.of_eq hm (by ac_rfl) : m ⊨ memRegion (S + 48#64) 16 ∗
      memRegion (S + 64#64) 16 ∗ (memRegion S 16 ∗ memRegion (S + 16#64) 16 ∗
        memRegion (S + 32#64) 16 ∗ F))
  have h2 := sat_merge (a := S + 32#64) (b := S + 48#64) (n := 16) (k := 32) e3.symm (by omega)
    (by omega) (Satisfies.of_eq h1 (by ac_rfl) : m ⊨ memRegion (S + 32#64) 16 ∗
      memRegion (S + 48#64) (16 + 16) ∗ (memRegion S 16 ∗ memRegion (S + 16#64) 16 ∗ F))
  have h3 := sat_merge (a := S + 16#64) (b := S + 32#64) (n := 16) (k := 48) e2.symm (by omega)
    (by omega) (Satisfies.of_eq h2 (by ac_rfl) : m ⊨ memRegion (S + 16#64) 16 ∗
      memRegion (S + 32#64) (16 + 32) ∗ (memRegion S 16 ∗ F))
  exact sat_merge (a := S) (b := S + 16#64) (n := 16) (k := 64) rfl (by omega) (by omega)
    (Satisfies.of_eq h3 (by ac_rfl) : m ⊨ memRegion S 16 ∗ memRegion (S + 16#64) (16 + 48) ∗ F)

theorem saved_region {m : Memory} {S : BitVec 64} {r : BitVec 5 → BitVec 64} {F : SepProp}
    (hm : m ⊨ Saved S r ∗ memRegion S 16 ∗ F) : m ⊨ memRegion S 80 ∗ F := by
  unfold Saved at hm
  have a1 := sat_cells2_region (Satisfies.of_eq hm (by ac_rfl) : m ⊨ ((S + 16#64) ↦₆₄ r 29#5) ∗
    ((S + 16#64 + 8#64) ↦₆₄ r 30#5) ∗ (((S + 32#64) ↦₆₄ r 24#5) ∗ ((S + 32#64 + 8#64) ↦₆₄ r 23#5) ∗
    ((S + 48#64) ↦₆₄ r 22#5) ∗ ((S + 48#64 + 8#64) ↦₆₄ r 21#5) ∗
    ((S + 64#64) ↦₆₄ r 20#5) ∗ ((S + 64#64 + 8#64) ↦₆₄ r 19#5) ∗ memRegion S 16 ∗ F))
  have a2 := sat_cells2_region (Satisfies.of_eq a1 (by ac_rfl) : m ⊨ ((S + 32#64) ↦₆₄ r 24#5) ∗
    ((S + 32#64 + 8#64) ↦₆₄ r 23#5) ∗ (memRegion (S + 16#64) 16 ∗
    ((S + 48#64) ↦₆₄ r 22#5) ∗ ((S + 48#64 + 8#64) ↦₆₄ r 21#5) ∗
    ((S + 64#64) ↦₆₄ r 20#5) ∗ ((S + 64#64 + 8#64) ↦₆₄ r 19#5) ∗ memRegion S 16 ∗ F))
  have a3 := sat_cells2_region (Satisfies.of_eq a2 (by ac_rfl) : m ⊨ ((S + 48#64) ↦₆₄ r 22#5) ∗
    ((S + 48#64 + 8#64) ↦₆₄ r 21#5) ∗ (memRegion (S + 32#64) 16 ∗ memRegion (S + 16#64) 16 ∗
    ((S + 64#64) ↦₆₄ r 20#5) ∗ ((S + 64#64 + 8#64) ↦₆₄ r 19#5) ∗ memRegion S 16 ∗ F))
  have a4 := sat_cells2_region (Satisfies.of_eq a3 (by ac_rfl) : m ⊨ ((S + 64#64) ↦₆₄ r 20#5) ∗
    ((S + 64#64 + 8#64) ↦₆₄ r 19#5) ∗ (memRegion (S + 48#64) 16 ∗ memRegion (S + 32#64) 16 ∗
    memRegion (S + 16#64) 16 ∗ memRegion S 16 ∗ F))
  exact merge80 (Satisfies.of_eq a4 (by ac_rfl))

theorem ofNat24 (x : BitVec 64) : (x + x <<< 1) <<< 3 = BitVec.ofNat 64 (24 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- The prologue, indices 0–12. -/
theorem prologue (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {v : BitVec 5 → BitVec 128} {F : SepProp} {Q : State → Prop}
    (hal : sp &&& 0b1111#64 = 0#64) (hm : m ⊨ memRegion (sp - 80#64) 80 ∗ F)
    (hk : ∀ (m' : Memory) (r' : BitVec 5 → BitVec 64), (P pl ex).CodeLoaded m' →
      (m' ⊨ Saved (sp - 80#64) r ∗ memRegion (sp - 80#64) 16 ∗ F) → ProRegs r r' (sp - 80#64) →
      Reach cpu (P pl ex) (St pl s0 6800 r' (sp - 80#64) ps m' v) Q) :
    Reach cpu (P pl ex) (St pl s0 6748 r sp ps m v) Q := by
  have hal' : (sp - 80#64) &&& 0b1111#64 = 0#64 := align_sub sp 80 (by decide) (by decide) hal
  generalize hS : sp - 80#64 = S at hm hk hal'
  have m1 := split80 hm
  obtain ⟨a0, a1, m2⟩ := sat_cells2 (Satisfies.of_eq m1 (by ac_rfl) : m ⊨ memRegion (S + 32#64) 16 ∗
    (memRegion S 16 ∗ memRegion (S + 16#64) 16 ∗ memRegion (S + 48#64) 16 ∗
      memRegion (S + 64#64) 16 ∗ F))
  obtain ⟨b0, b1, m3⟩ := sat_cells2 (Satisfies.of_eq m2 (by ac_rfl) : m ⊨ memRegion (S + 48#64) 16 ∗
    (((S + 32#64) ↦₆₄ a0) ∗ ((S + 32#64 + 8#64) ↦₆₄ a1) ∗ memRegion S 16 ∗
      memRegion (S + 16#64) 16 ∗ memRegion (S + 64#64) 16 ∗ F))
  obtain ⟨c0, c1, m4⟩ := sat_cells2 (Satisfies.of_eq m3 (by ac_rfl) : m ⊨ memRegion (S + 64#64) 16 ∗
    (((S + 48#64) ↦₆₄ b0) ∗ ((S + 48#64 + 8#64) ↦₆₄ b1) ∗ ((S + 32#64) ↦₆₄ a0) ∗
      ((S + 32#64 + 8#64) ↦₆₄ a1) ∗ memRegion S 16 ∗ memRegion (S + 16#64) 16 ∗ F))
  obtain ⟨d0, d1, m5⟩ := sat_cells2 (Satisfies.of_eq m4 (by ac_rfl) : m ⊨ memRegion (S + 16#64) 16 ∗
    (((S + 64#64) ↦₆₄ c0) ∗ ((S + 64#64 + 8#64) ↦₆₄ c1) ∗ ((S + 48#64) ↦₆₄ b0) ∗
      ((S + 48#64 + 8#64) ↦₆₄ b1) ∗ ((S + 32#64) ↦₆₄ a0) ∗ ((S + 32#64 + 8#64) ↦₆₄ a1) ∗
      memRegion S 16 ∗ F))
  -- 0: sub sp, sp, #80
  refine go hP hrun hC sl_S 0 _ (by rfl) (ex_sub_sp 0x050#12) ?_
  rw [A4, show (0x050#12 : BitVec 12).zeroExtend 64 = 80#64 from rfl, hS]
  -- 1: add x8, x2, x2, lsl #1
  refine go hP hrun hC sl_S 1 _ (by rfl)
    (ex_add_shift 8#5 2#5 2#5 (by decide) (by decide) (by decide) .LSL 1) ?_
  rw [A4]
  -- 2: stp x24, x23, [sp, #32]
  obtain ⟨w1, w2, n1⟩ := stp_sat (x := r 24#5) (y := r 23#5)
    (Satisfies.of_eq m5 (by ac_rfl) : m ⊨ ((S + 32#64) ↦₆₄ a0) ∗ ((S + 32#64 + 8#64) ↦₆₄ a1) ∗
      (((S + 16#64) ↦₆₄ d0) ∗ ((S + 16#64 + 8#64) ↦₆₄ d1) ∗ ((S + 64#64) ↦₆₄ c0) ∗
        ((S + 64#64 + 8#64) ↦₆₄ c1) ∗ ((S + 48#64) ↦₆₄ b0) ∗ ((S + 48#64 + 8#64) ↦₆₄ b1) ∗
        memRegion S 16 ∗ F))
  refine goC hP hrun hC sl_S 2 _ (by rfl)
    (ex_stp64_sp 24#5 23#5 (by decide) (by decide) 32#64 hal' w1 w2) (fun hC2 => ?_)
  simp only [upd_apply, BitVec.reduceEq, if_false] at hC2 ⊢
  rw [A4]
  generalize (m.write64 (S + 32#64) (r 24#5)).write64 (S + 32#64 + 8#64) (r 23#5) = M2 at n1 hC2 ⊢
  -- 3: mov x23, x1
  refine go hP hrun hC2 sl_S 3 _ (by rfl) (ex_mov 23#5 1#5 (by decide) (by decide)) ?_
  rw [A4]
  -- 4: stp x22, x21, [sp, #48]
  obtain ⟨w1, w2, n2⟩ := stp_sat (x := r 22#5) (y := r 21#5)
    (Satisfies.of_eq n1 (by ac_rfl) : M2 ⊨ ((S + 48#64) ↦₆₄ b0) ∗ ((S + 48#64 + 8#64) ↦₆₄ b1) ∗
      (((S + 32#64) ↦₆₄ r 24#5) ∗ ((S + 32#64 + 8#64) ↦₆₄ r 23#5) ∗
        ((S + 16#64) ↦₆₄ d0) ∗ ((S + 16#64 + 8#64) ↦₆₄ d1) ∗
        ((S + 64#64) ↦₆₄ c0) ∗ ((S + 64#64 + 8#64) ↦₆₄ c1) ∗ memRegion S 16 ∗ F))
  refine goC hP hrun hC2 sl_S 4 _ (by rfl)
    (ex_stp64_sp 22#5 21#5 (by decide) (by decide) 48#64 hal' w1 w2) (fun hC3 => ?_)
  simp only [upd_apply, BitVec.reduceEq, if_false] at hC3 ⊢
  rw [A4]
  generalize (M2.write64 (S + 48#64) (r 22#5)).write64 (S + 48#64 + 8#64) (r 21#5) = M3 at n2 hC3 ⊢
  -- 5, 6: mov x22, x2; mov x21, x3
  refine go hP hrun hC3 sl_S 5 _ (by rfl) (ex_mov 22#5 2#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC3 sl_S 6 _ (by rfl) (ex_mov 21#5 3#5 (by decide) (by decide)) ?_
  rw [A4]
  -- 7: lsl x24, x8, #3
  refine go hP hrun hC3 sl_S 7 _ (by rfl) (ex_bitfield .UBFM 24#5 8#5 (by decide) (by decide) 61 60) ?_
  rw [A4, lsl3']
  -- 8: stp x20, x19, [sp, #64]
  obtain ⟨w1, w2, n3⟩ := stp_sat (x := r 20#5) (y := r 19#5)
    (Satisfies.of_eq n2 (by ac_rfl) : M3 ⊨ ((S + 64#64) ↦₆₄ c0) ∗ ((S + 64#64 + 8#64) ↦₆₄ c1) ∗
      (((S + 48#64) ↦₆₄ r 22#5) ∗ ((S + 48#64 + 8#64) ↦₆₄ r 21#5) ∗
        ((S + 32#64) ↦₆₄ r 24#5) ∗ ((S + 32#64 + 8#64) ↦₆₄ r 23#5) ∗
        ((S + 16#64) ↦₆₄ d0) ∗ ((S + 16#64 + 8#64) ↦₆₄ d1) ∗ memRegion S 16 ∗ F))
  refine goC hP hrun hC3 sl_S 8 _ (by rfl)
    (ex_stp64_sp 20#5 19#5 (by decide) (by decide) 64#64 hal' w1 w2) (fun hC4 => ?_)
  simp only [upd_apply, BitVec.reduceEq, if_false] at hC4 ⊢
  rw [A4]
  generalize (M3.write64 (S + 64#64) (r 20#5)).write64 (S + 64#64 + 8#64) (r 19#5) = M4 at n3 hC4 ⊢
  -- 9, 10: mov x20, x5; mov x19, x4
  refine go hP hrun hC4 sl_S 9 _ (by rfl) (ex_mov 20#5 5#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC4 sl_S 10 _ (by rfl) (ex_mov 19#5 4#5 (by decide) (by decide)) ?_
  rw [A4]
  -- 11: stp x29, x30, [sp, #16]
  obtain ⟨w1, w2, n4⟩ := stp_sat (x := r 29#5) (y := r 30#5)
    (Satisfies.of_eq n3 (by ac_rfl) : M4 ⊨ ((S + 16#64) ↦₆₄ d0) ∗ ((S + 16#64 + 8#64) ↦₆₄ d1) ∗
      (((S + 64#64) ↦₆₄ r 20#5) ∗ ((S + 64#64 + 8#64) ↦₆₄ r 19#5) ∗
        ((S + 48#64) ↦₆₄ r 22#5) ∗ ((S + 48#64 + 8#64) ↦₆₄ r 21#5) ∗
        ((S + 32#64) ↦₆₄ r 24#5) ∗ ((S + 32#64 + 8#64) ↦₆₄ r 23#5) ∗ memRegion S 16 ∗ F))
  refine goC hP hrun hC4 sl_S 11 _ (by rfl)
    (ex_stp64_sp 29#5 30#5 (by decide) (by decide) 16#64 hal' w1 w2) (fun hC5 => ?_)
  simp only [upd_apply, BitVec.reduceEq, if_false] at hC5 ⊢
  rw [A4]
  generalize (M4.write64 (S + 16#64) (r 29#5)).write64 (S + 16#64 + 8#64) (r 30#5) = M5 at n4 hC5 ⊢
  -- 12: add x29, sp, #16
  refine go hP hrun hC5 sl_S 12 _ (by rfl) (ex_add_gpr_sp 29#5 (by decide) 0x010#12) ?_
  rw [A4]
  refine hk M5 _ hC5 (by unfold Saved; exact Satisfies.of_eq n4 (by ac_rfl)) ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, ↓reduceIte]
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, ↓reduceIte]
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, ↓reduceIte]
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, ↓reduceIte, shift64]
    exact ofNat24 _
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, ↓reduceIte]
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, ↓reduceIte]
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, ↓reduceIte]; rfl
  · refine KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide)
      (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide)
      (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.refl _ _))))))))

theorem pop2 {m : Memory} {a v w : BitVec 64} {F : SepProp}
    (hm : m ⊨ (a ↦₆₄ v) ∗ ((a + 8#64) ↦₆₄ w) ∗ F) :
    m.read64 a = v ∧ m.canRead a 8 = true ∧ m.read64 (a + 8#64) = w ∧
      m.canRead (a + 8#64) 8 = true := by
  have h' : m ⊨ ((a + 8#64) ↦₆₄ w) ∗ ((a ↦₆₄ v) ∗ F) := Satisfies.of_eq hm (by ac_rfl)
  exact ⟨(sat64_read hm).1, (sat64_read hm).2.1, (sat64_read h').1, (sat64_read h').2.1⟩

/-- The epilogue, indices 82–87: the saved registers back, `sp` up, `ret`. -/
theorem epilogue (hP : bsslAeadLib.Placeable pl) {s1 : State} (hrun : s1.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {r r0 : BitVec 5 → BitVec 64} {S : BitVec 64}
    {ps : PState} {v : BitVec 5 → BitVec 128} {F : SepProp} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (hm : m ⊨ Saved S r0 ∗ F)
    (h25 : ∀ k : BitVec 5, 25 ≤ k.toNat → k.toNat < 29 → r k = r0 k)
    (hQ : ∀ r' : BitVec 5 → BitVec 64, r' 0#5 = r 0#5 →
      (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 31 → r' k = r0 k) →
      Q (mkS s1 (r0 30#5) r' (S + 80#64) ps m v)) :
    Reach cpu (P pl ex) (St pl s1 7076 r S ps m v) Q := by
  unfold Saved at hm
  obtain ⟨x20, c20, x19, c19⟩ := pop2 (Satisfies.of_eq hm (by ac_rfl) : m ⊨ ((S + 64#64) ↦₆₄ r0 20#5) ∗
    ((S + 64#64 + 8#64) ↦₆₄ r0 19#5) ∗ (((S + 16#64) ↦₆₄ r0 29#5) ∗ ((S + 16#64 + 8#64) ↦₆₄ r0 30#5) ∗
    ((S + 32#64) ↦₆₄ r0 24#5) ∗ ((S + 32#64 + 8#64) ↦₆₄ r0 23#5) ∗
    ((S + 48#64) ↦₆₄ r0 22#5) ∗ ((S + 48#64 + 8#64) ↦₆₄ r0 21#5) ∗ F))
  obtain ⟨x22, c22, x21, c21⟩ := pop2 (Satisfies.of_eq hm (by ac_rfl) : m ⊨ ((S + 48#64) ↦₆₄ r0 22#5) ∗
    ((S + 48#64 + 8#64) ↦₆₄ r0 21#5) ∗ (((S + 16#64) ↦₆₄ r0 29#5) ∗ ((S + 16#64 + 8#64) ↦₆₄ r0 30#5) ∗
    ((S + 32#64) ↦₆₄ r0 24#5) ∗ ((S + 32#64 + 8#64) ↦₆₄ r0 23#5) ∗
    ((S + 64#64) ↦₆₄ r0 20#5) ∗ ((S + 64#64 + 8#64) ↦₆₄ r0 19#5) ∗ F))
  obtain ⟨x24, c24, x23, c23⟩ := pop2 (Satisfies.of_eq hm (by ac_rfl) : m ⊨ ((S + 32#64) ↦₆₄ r0 24#5) ∗
    ((S + 32#64 + 8#64) ↦₆₄ r0 23#5) ∗ (((S + 16#64) ↦₆₄ r0 29#5) ∗ ((S + 16#64 + 8#64) ↦₆₄ r0 30#5) ∗
    ((S + 48#64) ↦₆₄ r0 22#5) ∗ ((S + 48#64 + 8#64) ↦₆₄ r0 21#5) ∗
    ((S + 64#64) ↦₆₄ r0 20#5) ∗ ((S + 64#64 + 8#64) ↦₆₄ r0 19#5) ∗ F))
  obtain ⟨x29, c29, x30, c30⟩ := pop2 (Satisfies.of_eq hm (by ac_rfl) : m ⊨ ((S + 16#64) ↦₆₄ r0 29#5) ∗
    ((S + 16#64 + 8#64) ↦₆₄ r0 30#5) ∗ (((S + 32#64) ↦₆₄ r0 24#5) ∗ ((S + 32#64 + 8#64) ↦₆₄ r0 23#5) ∗
    ((S + 48#64) ↦₆₄ r0 22#5) ∗ ((S + 48#64 + 8#64) ↦₆₄ r0 21#5) ∗
    ((S + 64#64) ↦₆₄ r0 20#5) ∗ ((S + 64#64 + 8#64) ↦₆₄ r0 19#5) ∗ F))
  refine go hP hrun hC sl_S 82 _ (by rfl)
    (ex_ldp64_sp 20#5 19#5 (by decide) (by decide) 64#64 hal c20 c19) ?_
  rw [A4, x20, x19]
  refine go hP hrun hC sl_S 83 _ (by rfl)
    (ex_ldp64_sp 22#5 21#5 (by decide) (by decide) 48#64 hal c22 c21) ?_
  rw [A4, x22, x21]
  refine go hP hrun hC sl_S 84 _ (by rfl)
    (ex_ldp64_sp 24#5 23#5 (by decide) (by decide) 32#64 hal c24 c23) ?_
  rw [A4, x24, x23]
  refine go hP hrun hC sl_S 85 _ (by rfl)
    (ex_ldp64_sp 29#5 30#5 (by decide) (by decide) 16#64 hal c29 c30) ?_
  rw [A4, x29, x30]
  refine go hP hrun hC sl_S 86 _ (by rfl) (ex_add_sp 0x050#12) ?_
  rw [A4, show (0x050#12 : BitVec 12).zeroExtend 64 = 80#64 from rfl]
  refine go hP hrun hC sl_S 87 _ (by rfl) ex_ret ?_
  rw [upd_same]
  refine Reach.done (hQ _ (by simp [upd]) ?_)
  intro k h1 h2
  have hk : k = BitVec.ofNat 5 k.toNat := by simp
  generalize hj : k.toNat = j at hk h1 h2
  subst hk
  interval_cases j <;> first | (simp [upd]; done) | (simp [upd]; exact h25 _ (by decide) (by decide))

end AeadNoLeaksSeal.Seal.PartA
end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartA
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
/-! # Part A: the zeroing path of `EVP_AEAD_CTX_sealv` (indices 63–81)

For each iovec with a nonzero length, `memset(out, 0, len)`; then `memset(out_tag, 0,
max_out_tag_len)` if that is nonzero; `w0 := 0`; `*out_tag_len := 0`. The outputs are given as the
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

/-- Registers `19`–`29` other than `22`, `24` as in `r0`. -/
def KR (r r0 : BitVec 5 → BitVec 64) : Prop :=
  ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → k ≠ 22#5 → k ≠ 24#5 → r k = r0 k

theorem KR.refl (r : BitVec 5 → BitVec 64) : KR r r := fun _ _ _ _ _ => rfl

theorem KR.trans {r1 r2 r3 : BitVec 5 → BitVec 64} (h1 : KR r1 r2) (h2 : KR r2 r3) : KR r1 r3 :=
  fun k a b c d => (h1 k a b c d).trans (h2 k a b c d)

theorem KR.upd_low {r r0 : BitVec 5 → BitVec 64} {i : BitVec 5} (x : BitVec 64) (hi : i.toNat < 19)
    (h : KR r r0) : KR (upd r i x) r0 := by
  intro k a b c d
  have : k ≠ i := by rintro rfl; omega
  rw [upd_ne _ _ this]; exact h k a b c d

theorem KR.upd_22 {r r0 : BitVec 5 → BitVec 64} (x : BitVec 64) (h : KR r r0) : KR (upd r 22#5 x) r0 := by
  intro k a b c d
  rw [upd_ne _ _ c]; exact h k a b c d

theorem KR.upd_24 {r r0 : BitVec 5 → BitVec 64} (x : BitVec 64) (h : KR r r0) : KR (upd r 24#5 x) r0 := by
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

/-- The end of the zeroing path: `w0 := 0`, `*out_tag_len := 0`. -/
theorem zero_end {env : LibEnv} (hP : bsslAeadLib.Placeable env.pl) {s1 : State}
    (hrun : s1.status = .Running) {m : Memory} (hC : (P env.pl ex).CodeLoaded m)
    {r : BitVec 5 → BitVec 64} {S : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {lp : BitVec 64} {G : SepProp} {Q : State → Prop}
    (h19 : r 19#5 = lp) (hm : m ⊨ memRegion lp 8 ∗ G)
    (hk : ∀ m' : Memory, (P env.pl ex).CodeLoaded m' → (m' ⊨ (lp ↦ₛ zeros 8) ∗ G) →
      Reach cpu (P env.pl ex) (St env.pl s1 7076 (upd r 0#5 0#64) S ps m' v) Q) :
    Reach cpu (P env.pl ex) (St env.pl s1 7068 r S ps m v) Q := by
  refine go hP hrun hC sl_S 80 _ (by rfl) (ex_mov_wzr 0#5 (by decide)) ?_
  rw [A4]
  obtain ⟨u, hu⟩ := sat_cell hm
  have hw := (sat64_read hu).2.2
  have e : upd r 0#5 0#64 19#5 + 0#64 = lp := by
    rw [upd_ne _ _ (by decide), h19, BitVec.add_zero]
  refine goC hP hrun hC sl_S 81 _ (by rfl) (ex_str64_xzr 19#5 (by decide) 0#64 (by rw [e]; exact hw))
    (fun hC2 => ?_)
  rw [A4]
  rw [e] at hC2 ⊢
  have := sat64_write hu 0#64
  rw [pointsTo64_eq_bytes, unpack64_zero] at this
  exact hk _ hC2 this

/-- From index 75: `memset(out_tag, 0, max_out_tag_len)` if nonzero, then `zero_end`. -/
theorem zero_tag {env : LibEnv} (hE : EnvOk cpu env ex) {s1 : State}
    (hrun : s1.status = .Running) {m : Memory} (hC : (P env.pl ex).CodeLoaded m)
    {r : BitVec 5 → BitVec 64} {S : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {tag lp : BitVec 64} {tl : Nat} {G : SepProp} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (htl : tl < 2 ^ 64)
    (h19 : r 19#5 = lp) (h20 : r 20#5 = BitVec.ofNat 64 tl) (h21 : r 21#5 = tag)
    (hm : m ⊨ memRegion tag tl ∗ memRegion lp 8 ∗ memRegion (S - 4096#64) 4096 ∗ G)
    (hk : ∀ (s2 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
      (v' : BitVec 5 → BitVec 128), s2.status = .Running → (P env.pl ex).CodeLoaded m' →
      (m' ⊨ (tag ↦ₛ zeros tl) ∗ (lp ↦ₛ zeros 8) ∗ memRegion (S - 4096#64) 4096 ∗ G) →
      r' 0#5 = 0#64 → KR r' r → r' 22#5 = r 22#5 → r' 24#5 = r 24#5 → VK v' v → s2.trace = s1.trace →
      Reach cpu (P env.pl ex) (St env.pl s2 7076 r' S ps' m' v') Q) :
    Reach cpu (P env.pl ex) (St env.pl s1 7048 r S ps m v) Q := by
  have hP := placeable hE
  refine go hP hrun hC sl_S 75 _ (by rfl) (ex_cbz 20#5 (by decide) 0x14#64) ?_
  by_cases h0 : tl = 0
  · subst h0
    rw [if_pos (by simp [h20]), Abr env.pl 7048 7068 _ (by decide)]
    have hm' := region0 hm
    refine zero_end hP hrun hC h19 (G := (tag ↦ₛ zeros 0) ∗ memRegion (S - 4096#64) 4096 ∗ G)
      (Satisfies.of_eq hm' (by ac_rfl)) (fun m' hC' hm2 => ?_)
    refine hk _ _ _ _ _ hrun hC' (Satisfies.of_eq hm2 (by ac_rfl)) (by simp [upd])
      (KR.upd_low _ (by decide) (KR.refl _)) (by simp [upd]) (by simp [upd]) (VK.refl _) rfl
  rw [if_neg (by
    rw [h20]; intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htl] at this
    exact h0 (by simpa using this)), A4]
  refine go hP hrun hC sl_S 76 _ (by rfl) (ex_mov 0#5 21#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_S 77 _ (by rfl) (ex_mov_wzr 1#5 (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_S 78 _ (by rfl) (ex_mov 2#5 20#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go_hook hP hrun hC sl_S 79 7064 "memset" (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  refine call_memset hE tag tl (memRegion lp 8 ∗ G) hrun hal hC (by simp [upd, h21])
    (by simp [upd]) (by simp [upd, h20]; exact htl)
    (Satisfies.of_eq hm (by ac_rfl)) (fun sf hret htr hpost => ?_)
  refine Reach.congr (mkS_of_ret hret (pc := A env.pl 7068) (by simp [upd])) ?_
  have kr := KR.of_ret hret
  have e19 : sf.regs.regs 19#5 = lp := by
    rw [hret.kept 19#5 (by decide) (by decide)]; simp [upd, h19]
  refine zero_end hP hret.running hret.code e19
    (G := (tag ↦ₛ zeros tl) ∗ memRegion (S - 4096#64) 4096 ∗ G)
    (Satisfies.of_eq hpost (by ac_rfl)) (fun m' hC' hm2 => ?_)
  refine hk _ _ _ _ _ hret.running hC' (Satisfies.of_eq hm2 (by ac_rfl)) (by simp [upd])
    (KR.upd_low _ (by decide) (KR.trans kr (KR.upd_30 _ (KR.upd_low _ (by decide)
      (KR.upd_low _ (by decide) (KR.upd_low _ (by decide) (KR.refl _)))))))
    ?_ ?_ (VK.of_ret hret) htr
  · rw [upd_ne _ _ (by decide), hret.kept 22#5 (by decide) (by decide)]; simp [upd]
  · rw [upd_ne _ _ (by decide), hret.kept 24#5 (by decide) (by decide)]; simp [upd]

/-- What the iovec array gives at every memory satisfying the frame `F`. -/
def ZReads (F : SepProp) (iv : BitVec 64) (zs : List (BitVec 64 × Nat)) : Prop :=
  ∀ (M : Memory) (X : SepProp), (M ⊨ X ∗ F) → ∀ i (hi : i < zs.length),
    M.canRead (iv + BitVec.ofNat 64 (24 * i)) 8 = true ∧
    M.read64 (iv + BitVec.ofNat 64 (24 * i)) = zs[i].1 ∧
    M.canRead (iv + BitVec.ofNat 64 (24 * i + 16)) 8 = true ∧
    M.read64 (iv + BitVec.ofNat 64 (24 * i + 16)) = BitVec.ofNat 64 zs[i].2

/-- The rest owned beside the iovec outputs: the tag buffer, the `out_tag_len` cell, `memset`'s stack. -/
abbrev ZT (S tag lp : BitVec 64) (tl : Nat) : SepProp :=
  memRegion tag tl ∗ memRegion lp 8 ∗ memRegion (S - 4096#64) 4096

/-- The goal after the zeroing path, before the epilogue. -/
abbrev ZK (env : LibEnv) (S tag lp : BitVec 64) (tl : Nat) (zs : List (BitVec 64 × Nat))
    (F : SepProp) (r0 : BitVec 5 → BitVec 64) (v0 : BitVec 5 → BitVec 128) (Q : State → Prop)
    (T : List TraceEvent) : Prop :=
  ∀ (s2 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
    (v' : BitVec 5 → BitVec 128), s2.status = .Running → (P env.pl ex).CodeLoaded m' →
    (m' ⊨ ZPost zs ∗ (tag ↦ₛ zeros tl) ∗ (lp ↦ₛ zeros 8) ∗ memRegion (S - 4096#64) 4096 ∗ F) →
    r' 0#5 = 0#64 → KR r' r0 → VK v' v0 → s2.trace = T → Reach cpu (P env.pl ex) (St env.pl s2 7076 r' S ps' m' v') Q

/-- The iteration owed from the next iovec. -/
abbrev ZNext (env : LibEnv) (S tag lp iv : BitVec 64) (tl : Nat) (zs : List (BitVec 64 × Nat))
    (F : SepProp) (r0 : BitVec 5 → BitVec 64) (v0 : BitVec 5 → BitVec 128) (Q : State → Prop)
    (j i : Nat) (T : List TraceEvent) : Prop :=
  ∀ j', j = j' + 1 → ∀ (s1 : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128), s1.status = .Running → (P env.pl ex).CodeLoaded m →
    r 22#5 = iv + BitVec.ofNat 64 (24 * (i + 1) + 16) → r 24#5 = BitVec.ofNat 64 (24 * (j' + 1)) →
    KR r r0 → VK v v0 →
    (m ⊨ ZPost (zs.take (i + 1)) ∗ ZPre (zs.drop (i + 1)) ∗ ZT S tag lp tl ∗ F) →
    s1.trace = T → Reach cpu (P env.pl ex) (St env.pl s1 7024 r S ps m v) Q

theorem zero_next {env : LibEnv} (hE : EnvOk cpu env ex) {S tag lp iv : BitVec 64} {tl : Nat}
    {zs : List (BitVec 64 × Nat)} {F : SepProp} {r0 : BitVec 5 → BitVec 64}
    {v0 : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (htl : tl < 2 ^ 64) (hL : 24 * zs.length < 2 ^ 64)
    (g19 : r0 19#5 = lp) (g20 : r0 20#5 = BitVec.ofNat 64 tl) (g21 : r0 21#5 = tag)
    {T : List TraceEvent} (hk : ZK (ex := ex) (cpu := cpu) env S tag lp tl zs F r0 v0 Q T)
    (j i : Nat) {s1 : State} (hrun : s1.status = .Running) {m : Memory}
    (hC : (P env.pl ex).CodeLoaded m) {r : BitVec 5 → BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} (hij : i + (j + 1) = zs.length)
    (h22 : r 22#5 = iv + BitVec.ofNat 64 (24 * i + 16)) (h24 : r 24#5 = BitVec.ofNat 64 (24 * (j + 1)))
    (kr : KR r r0) (vk : VK v v0)
    (hm : m ⊨ ZPost (zs.take (i + 1)) ∗ ZPre (zs.drop (i + 1)) ∗ ZT S tag lp tl ∗ F)
    (next : ZNext (ex := ex) (cpu := cpu) env S tag lp iv tl zs F r0 v0 Q j i T) (ht : s1.trace = T) :
    Reach cpu (P env.pl ex) (St env.pl s1 7012 r S ps m v) Q := by
  have hP := placeable hE
  refine go hP hrun hC sl_S 66 _ (by rfl) (ex_subs_imm 24#5 24#5 (by decide) (by decide) 0x018#12) ?_
  rw [A4]
  refine go hP hrun hC sl_S 67 _ (by rfl) (ex_add_imm 22#5 22#5 (by decide) (by decide) 0x018#12) ?_
  rw [A4]
  refine go hP hrun hC sl_S 68 _ (by rfl) (ex_bcond .EQ _) ?_
  rw [eq_sub, h24]
  cases j with
  | zero =>
    rw [if_pos (by decide), Abr env.pl 7020 7048 _ (by decide)]
    have e1 : zs.take (i + 1) = zs := List.take_of_length_le (by omega)
    have e2 : zs.drop (i + 1) = [] := List.drop_of_length_le (by omega)
    rw [e1, e2] at hm
    have hm' : m ⊨ memRegion tag tl ∗ memRegion lp 8 ∗ memRegion (S - 4096#64) 4096 ∗
        (ZPost zs ∗ F) := by
      unfold ZPre at hm
      simp only [List.map_nil, sepAll] at hm
      rw [emp_sepConj] at hm
      exact Satisfies.of_eq hm (by ac_rfl)
    refine zero_tag hE hrun hC hal htl (by rw [upd_ne _ _ (by decide), upd_ne _ _ (by decide),
      kr 19#5 (by decide) (by decide) (by decide) (by decide), g19])
      (by rw [upd_ne _ _ (by decide), upd_ne _ _ (by decide),
        kr 20#5 (by decide) (by decide) (by decide) (by decide), g20])
      (by rw [upd_ne _ _ (by decide), upd_ne _ _ (by decide),
        kr 21#5 (by decide) (by decide) (by decide) (by decide), g21]) hm' ?_
    intro s2 r' ps' m' v' hr2 hC2 hm2 h0 kr2 _ _ vk2 ht2
    exact hk s2 r' ps' m' v' hr2 hC2 (Satisfies.of_eq hm2 (by ac_rfl)) h0
      (KR.trans kr2 (KR.upd_22 _ (KR.upd_24 _ kr))) (VK.trans vk2 vk) (ht2.trans ht)
  | succ j' =>
    rw [if_neg (by
      simp only [decide_eq_true_eq]
      exact (ofNat_ne_k (j' + 1) 24 (by omega) (by decide) (by decide)).2 (by omega)), A4]
    refine next j' rfl s1 _ _ _ v hrun hC ?_ ?_ (KR.upd_22 _ (KR.upd_24 _ kr)) vk hm ht
    · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]
      rw [h22, BitVec.add_assoc, show (BitVec.zeroExtend 64 0x018#12 : BitVec 64) = BitVec.ofNat 64 24
        from rfl, ← BitVec.ofNat_add]
      congr 2
    · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]
      rw [ofNat_mul_sub (j' + 1) 24 (by omega) (by decide)]

theorem zero_step {env : LibEnv} (hE : EnvOk cpu env ex) {S tag lp iv : BitVec 64} {tl : Nat}
    {zs : List (BitVec 64 × Nat)} {F : SepProp} {r0 : BitVec 5 → BitVec 64}
    {v0 : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (htl : tl < 2 ^ 64) (hL : 24 * zs.length < 2 ^ 64)
    (hlen : ∀ i (hi : i < zs.length), zs[i].2 < 2 ^ 64) (hrd : ZReads F iv zs)
    (g19 : r0 19#5 = lp) (g20 : r0 20#5 = BitVec.ofNat 64 tl) (g21 : r0 21#5 = tag)
    {T : List TraceEvent} (hk : ZK (ex := ex) (cpu := cpu) env S tag lp tl zs F r0 v0 Q T)
    (j i : Nat) {s1 : State} (hrun : s1.status = .Running) {m : Memory}
    (hC : (P env.pl ex).CodeLoaded m) {r : BitVec 5 → BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} (hij : i + (j + 1) = zs.length)
    (h22 : r 22#5 = iv + BitVec.ofNat 64 (24 * i + 16)) (h24 : r 24#5 = BitVec.ofNat 64 (24 * (j + 1)))
    (kr : KR r r0) (vk : VK v v0)
    (hm : m ⊨ ZPost (zs.take i) ∗ ZPre (zs.drop i) ∗ ZT S tag lp tl ∗ F)
    (next : ZNext (ex := ex) (cpu := cpu) env S tag lp iv tl zs F r0 v0 Q j i T) (ht : s1.trace = T) :
    Reach cpu (P env.pl ex) (St env.pl s1 7024 r S ps m v) Q := by
  have hP := placeable hE
  have hi : i < zs.length := by omega
  rw [zpre_drop zs i hi] at hm
  obtain ⟨c0, x0, c2, x2⟩ := hrd m _ (Satisfies.of_eq hm (by ac_rfl)) i hi
  refine go hP hrun hC sl_S 69 _ (by rfl)
    (ex_ldr64_gpr 2#5 22#5 (by decide) (by decide) 0#64 (by rw [BitVec.add_zero, h22]; exact c2)) ?_
  rw [A4, BitVec.add_zero, h22, x2]
  refine go hP hrun hC sl_S 70 _ (by rfl) (ex_cbz 2#5 (by decide) 0xfffffffffffffff0#64) ?_
  have hl := hlen i hi
  by_cases h0 : zs[i].2 = 0
  · rw [if_pos (by simp [upd, h0]), Abr env.pl 7028 7012 _ (by decide)]
    have hm1 : m ⊨ memRegion zs[i].1 0 ∗ (ZPost (zs.take i) ∗ ZPre (zs.drop (i + 1)) ∗
        ZT S tag lp tl ∗ F) := by
      rw [← h0]; exact Satisfies.of_eq hm (by ac_rfl)
    have hm2 := region0 hm1
    rw [← h0] at hm2
    refine zero_next hE hal htl hL g19 g20 g21 hk j i (iv := iv) hrun hC hij ?_ ?_
      (KR.upd_low _ (by decide) kr) vk ?_ next ht
    · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]; exact h22
    · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]; exact h24
    · rw [zpost_take zs i hi]; exact Satisfies.of_eq hm2 (by ac_rfl)
  rw [if_neg (by
    simp only [upd_apply, ↓reduceIte]; intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl] at this
    exact h0 (by simpa using this)), A4]
  have a0 : r 22#5 + 0xfffffffffffffff0#64 = iv + BitVec.ofNat 64 (24 * i) := by
    rw [h22]; exact addr_m16 iv _
  refine go hP hrun hC sl_S 71 _ (by rfl)
    (ex_ldur64 0#5 22#5 (by decide) (by decide) 0xfffffffffffffff0#64
      (by simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]; rw [a0]; exact c0)) ?_
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]
  rw [a0, x0]
  refine go hP hrun hC sl_S 72 _ (by rfl) (ex_mov_wzr 1#5 (by decide)) ?_
  rw [A4]
  refine go_hook hP hrun hC sl_S 73 7040 "memset" (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  refine call_memset hE zs[i].1 zs[i].2 (ZPost (zs.take i) ∗ ZPre (zs.drop (i + 1)) ∗
      memRegion tag tl ∗ memRegion lp 8 ∗ F) hrun hal hC (by simp [upd])
    (by simp [upd]) (by simp [upd]; exact hl)
    (Satisfies.of_eq hm (by simp only [ZT]; ac_rfl)) (fun sf hret htr hpost => ?_)
  refine Reach.congr (mkS_of_ret hret (pc := A env.pl 7044) (by simp [upd])) ?_
  have hrun2 := hret.running
  have hC2 := hret.code
  refine go hP hrun2 hC2 sl_S 74 _ (by rfl) (ex_b _) ?_
  rw [Abr env.pl 7044 7012 _ (by decide)]
  refine zero_next hE hal htl hL g19 g20 g21 hk j i (iv := iv) hrun2 hC2 hij ?_ ?_ ?_
    (VK.trans (VK.of_ret hret) vk) ?_ next (htr.trans ht)
  · rw [hret.kept 22#5 (by decide) (by decide)]; simp [upd, h22]
  · rw [hret.kept 24#5 (by decide) (by decide)]; simp [upd, h24]
  · exact KR.trans (KR.of_ret hret) (KR.upd_30 _ (KR.upd_low _ (by decide) (KR.upd_low _ (by decide)
      (KR.upd_low _ (by decide) kr))))
  · rw [zpost_take zs i hi]; exact Satisfies.of_eq hpost (by simp only [ZT]; ac_rfl)

theorem zero_loop {env : LibEnv} (hE : EnvOk cpu env ex) {S tag lp iv : BitVec 64} {tl : Nat}
    {zs : List (BitVec 64 × Nat)} {F : SepProp} {r0 : BitVec 5 → BitVec 64}
    {v0 : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (htl : tl < 2 ^ 64) (hL : 24 * zs.length < 2 ^ 64)
    (hlen : ∀ i (hi : i < zs.length), zs[i].2 < 2 ^ 64) (hrd : ZReads F iv zs)
    (g19 : r0 19#5 = lp) (g20 : r0 20#5 = BitVec.ofNat 64 tl) (g21 : r0 21#5 = tag)
    {T : List TraceEvent} (hk : ZK (ex := ex) (cpu := cpu) env S tag lp tl zs F r0 v0 Q T) :
    ∀ (j i : Nat) (s1 : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
      (v : BitVec 5 → BitVec 128), s1.status = .Running → (P env.pl ex).CodeLoaded m →
      i + (j + 1) = zs.length →
      r 22#5 = iv + BitVec.ofNat 64 (24 * i + 16) → r 24#5 = BitVec.ofNat 64 (24 * (j + 1)) →
      KR r r0 → VK v v0 → (m ⊨ ZPost (zs.take i) ∗ ZPre (zs.drop i) ∗ ZT S tag lp tl ∗ F) →
      s1.trace = T → Reach cpu (P env.pl ex) (St env.pl s1 7024 r S ps m v) Q := by
  intro j
  induction j with
  | zero =>
    intro i s1 r ps m v hrun hC hij h22 h24 kr vk hm ht
    exact zero_step hE hal htl hL hlen hrd g19 g20 g21 hk 0 i hrun hC hij h22 h24 kr vk hm
      (fun j' e => absurd e (by omega)) ht
  | succ j ih =>
    intro i s1 r ps m v hrun hC hij h22 h24 kr vk hm ht
    refine zero_step hE hal htl hL hlen hrd g19 g20 g21 hk (j + 1) i hrun hC hij h22 h24 kr vk hm ?_ ht
    intro j' e s2 r2 ps2 m2 v2 hr2 hC2 h22' h24' kr2 vk2 hm2 ht2
    have : j' = j := by omega
    subst this
    exact ih (i + 1) s2 r2 ps2 m2 v2 hr2 hC2 (by omega) h22' h24' kr2 vk2 hm2 ht2

/-- The zeroing path from index 63, `x22` the iovec count, `x23` the array, `x24` 24 times the count. -/
theorem zero_all {env : LibEnv} (hE : EnvOk cpu env ex) {S tag lp iv : BitVec 64} {tl : Nat}
    {zs : List (BitVec 64 × Nat)} {F : SepProp} {r0 : BitVec 5 → BitVec 64}
    {v0 : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (htl : tl < 2 ^ 64) (hL : 24 * zs.length < 2 ^ 64)
    (hlen : ∀ i (hi : i < zs.length), zs[i].2 < 2 ^ 64) (hrd : ZReads F iv zs)
    (g19 : r0 19#5 = lp) (g20 : r0 20#5 = BitVec.ofNat 64 tl) (g21 : r0 21#5 = tag)
    {T : List TraceEvent} (hk : ZK (ex := ex) (cpu := cpu) env S tag lp tl zs F r0 v0 Q T)
    {s1 : State} (ht : s1.trace = T) (hrun : s1.status = .Running) {m : Memory}
    (hC : (P env.pl ex).CodeLoaded m) {r : BitVec 5 → BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128}
    (h22 : r 22#5 = BitVec.ofNat 64 zs.length) (h23 : r 23#5 = iv)
    (h24 : r 24#5 = BitVec.ofNat 64 (24 * zs.length))
    (kr : KR r r0) (vk : VK v v0) (hm : m ⊨ ZPre zs ∗ ZT S tag lp tl ∗ F) :
    Reach cpu (P env.pl ex) (St env.pl s1 7000 r S ps m v) Q := by
  have hP := placeable hE
  refine go hP hrun hC sl_S 63 _ (by rfl) (ex_cbz 22#5 (by decide) 0x30#64) ?_
  by_cases h0 : zs.length = 0
  · rw [if_pos (by simp [h22, h0]), Abr env.pl 7000 7048 _ (by decide)]
    have : zs = [] := List.eq_nil_of_length_eq_zero h0
    subst this
    have hm' : m ⊨ memRegion tag tl ∗ memRegion lp 8 ∗ memRegion (S - 4096#64) 4096 ∗
        (ZPost [] ∗ F) := by
      unfold ZPre at hm; unfold ZPost
      simp only [List.map_nil, sepAll] at hm ⊢
      rw [emp_sepConj] at hm; rw [emp_sepConj]
      exact Satisfies.of_eq hm (by ac_rfl)
    refine zero_tag hE hrun hC hal htl
      (by rw [kr 19#5 (by decide) (by decide) (by decide) (by decide), g19])
      (by rw [kr 20#5 (by decide) (by decide) (by decide) (by decide), g20])
      (by rw [kr 21#5 (by decide) (by decide) (by decide) (by decide), g21]) hm' ?_
    intro s2 r' ps' m' v' hr2 hC2 hm2 e0 kr2 _ _ vk2 ht2
    exact hk s2 r' ps' m' v' hr2 hC2 (Satisfies.of_eq hm2 (by ac_rfl)) e0 (KR.trans kr2 kr)
      (VK.trans vk2 vk) (ht2.trans ht)
  rw [if_neg (by
    rw [h22]; intro he
    have := congrArg BitVec.toNat he
    rw [ofNat_toNat_lt _ (by omega)] at this
    exact h0 (by simpa using this)), A4]
  refine go hP hrun hC sl_S 64 _ (by rfl) (ex_add_imm 22#5 23#5 (by decide) (by decide) 0x010#12) ?_
  rw [A4]
  refine go hP hrun hC sl_S 65 _ (by rfl) (ex_b _) ?_
  rw [Abr env.pl 7008 7024 _ (by decide)]
  refine zero_loop hE hal htl hL hlen hrd g19 g20 g21 hk (zs.length - 1) 0 s1 _ ps m v hrun hC
    (by omega) ?_ ?_ (KR.upd_22 _ kr) vk ?_ ?_
  · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte, h23]; rfl
  · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte, h24]
    congr 2; omega
  · unfold ZPost
    simp only [List.take_zero, List.drop_zero, List.map_nil, sepAll]
    rw [emp_sepConj]; exact hm
  · exact ht

/-! # Part A: the error exits of `EVP_AEAD_CTX_sealv`'s checks (indices 49–62)

`OUTPUT_ALIASES_INPUT` (index 49) and `TOO_LARGE` (index 56) set up `ERR_put_error(30, 0, reason,
file, line)` and call it at index 62; the zeroing path follows at index 63. -/
/-- What follows `ERR_put_error`'s return. -/
abbrev PutK (env : LibEnv) (o : TlBlocks) (s1 : State) (S : BitVec 64) (G : SepProp)
    (r : BitVec 5 → BitVec 64) (v : BitVec 5 → BitVec 128) (Q : State → Prop) : Prop :=
  ∀ (s2 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
    (v' : BitVec 5 → BitVec 128), s2.status = .Running → (P env.pl ex).CodeLoaded m' →
    (m' ⊨ libAfter repC env .create o [] [] s1 s2 ∗ memRegion (S - 4256#64) 4256 ∗ Lent env.pl ∗ G) →
    KR r' r → r' 22#5 = r 22#5 → r' 24#5 = r 24#5 → VK v' v →
    Reach cpu (P env.pl ex) (St env.pl s2 7000 r' S ps' m' v') Q

/-- The call at index 62. -/
theorem err_put {env : LibEnv} (hE : EnvOk cpu env ex) (o : TlBlocks) {s1 : State}
    (hrun : s1.status = .Running) {m : Memory} (hC : (P env.pl ex).CodeLoaded m)
    {r : BitVec 5 → BitVec 64} {S : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {G : SepProp} {Q : State → Prop} (hal : S &&& 0b1111#64 = 0#64)
    (hm : m ⊨ libState repC env o (allocLog s1.trace) ∗ memRegion (S - 4256#64) 4256 ∗ Lent env.pl ∗ G)
    (hk : PutK (ex := ex) (cpu := cpu) env o s1 S G r v Q)
    (hoom : NoRoom env s1 o.missing → ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ G) → Q sf) :
    Reach cpu (P env.pl ex) (St env.pl s1 6996 r S ps m v) Q := by
  have hP := placeable hE
  refine go_call hP hrun hC sl_S 62 6996 0x14bc "ERR_put_error" (by decide +kernel)
    (by decide +kernel) (by unfold bsslAeadText; decide +kernel) ?_
  refine call_put hE o G hrun hal hC hm ?_ hoom
  intro sf hret hpost
  refine Reach.congr (mkS_of_ret hret (pc := A env.pl 7000) (by simp [upd])) ?_
  refine hk sf _ _ _ _ hret.running hret.code hpost
    (KR.trans (KR.of_ret hret) (KR.upd_30 _ (KR.refl _))) ?_ ?_ (VK.of_ret hret)
  · rw [hret.kept 22#5 (by decide) (by decide)]; simp [upd]
  · rw [hret.kept 24#5 (by decide) (by decide)]; simp [upd]

/-- `CIPHER_R_OUTPUT_ALIASES_INPUT`, from index 49. -/
theorem err_alias {env : LibEnv} (hE : EnvOk cpu env ex) (o : TlBlocks) {s1 : State}
    (hrun : s1.status = .Running) {m : Memory} (hC : (P env.pl ex).CodeLoaded m)
    {r : BitVec 5 → BitVec 64} {S : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {G : SepProp} {Q : State → Prop} (hal : S &&& 0b1111#64 = 0#64)
    (hm : m ⊨ libState repC env o (allocLog s1.trace) ∗ memRegion (S - 4256#64) 4256 ∗ Lent env.pl ∗ G)
    (hk : PutK (ex := ex) (cpu := cpu) env o s1 S G r v Q)
    (hoom : NoRoom env s1 o.missing → ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ G) → Q sf) :
    Reach cpu (P env.pl ex) (St env.pl s1 6944 r S ps m v) Q := by
  have hP := placeable hE
  refine go_adrp hP hrun hC sl_S 49 6944 3#5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) fun t => ?_
  refine go hP hrun hC sl_S 51 _ (by rfl) (ex_movz32 0#5 (by decide) 0x1e#16) ?_
  rw [A4]
  refine go hP hrun hC sl_S 52 _ (by rfl) (ex_mov_wzr 1#5 (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_S 53 _ (by rfl) (ex_movz32 2#5 (by decide) 0x73#16) ?_
  rw [A4]
  refine go hP hrun hC sl_S 54 _ (by rfl) (ex_movz32 4#5 (by decide) 0x159#16) ?_
  rw [A4]
  refine go hP hrun hC sl_S 55 _ (by rfl) (ex_b _) ?_
  rw [Abr env.pl 6968 6996 _ (by decide)]
  refine err_put hE o hrun hC hal hm
    ?_ hoom
  intro s2 r' ps' m' v' hr2 hC2 hm2 kr e22 e24 vk
  refine hk s2 r' ps' m' v' hr2 hC2 hm2 ?_ ?_ ?_ vk
  · exact KR.trans kr (KR.upd_low _ (by decide) (KR.upd_low _ (by decide) (KR.upd_low _ (by decide)
      (KR.upd_low _ (by decide) (KR.upd_low _ (by decide) (KR.refl _))))))
  · rw [e22]; simp [upd]
  · rw [e24]; simp [upd]

/-- `CIPHER_R_TOO_LARGE`, from index 56. -/
theorem err_large {env : LibEnv} (hE : EnvOk cpu env ex) (o : TlBlocks) {s1 : State}
    (hrun : s1.status = .Running) {m : Memory} (hC : (P env.pl ex).CodeLoaded m)
    {r : BitVec 5 → BitVec 64} {S : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {G : SepProp} {Q : State → Prop} (hal : S &&& 0b1111#64 = 0#64)
    (hm : m ⊨ libState repC env o (allocLog s1.trace) ∗ memRegion (S - 4256#64) 4256 ∗ Lent env.pl ∗ G)
    (hk : PutK (ex := ex) (cpu := cpu) env o s1 S G r v Q)
    (hoom : NoRoom env s1 o.missing → ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ G) → Q sf) :
    Reach cpu (P env.pl ex) (St env.pl s1 6972 r S ps m v) Q := by
  have hP := placeable hE
  refine go_adrp hP hrun hC sl_S 56 6972 3#5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) fun t => ?_
  refine go hP hrun hC sl_S 58 _ (by rfl) (ex_movz32 0#5 (by decide) 0x1e#16) ?_
  rw [A4]
  refine go hP hrun hC sl_S 59 _ (by rfl) (ex_mov_wzr 1#5 (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_S 60 _ (by rfl) (ex_movz32 2#5 (by decide) 0x75#16) ?_
  rw [A4]
  refine go hP hrun hC sl_S 61 _ (by rfl) (ex_movz32 4#5 (by decide) 0x150#16) ?_
  rw [A4]
  refine err_put hE o hrun hC hal hm ?_ hoom
  intro s2 r' ps' m' v' hr2 hC2 hm2 kr e22 e24 vk
  refine hk s2 r' ps' m' v' hr2 hC2 hm2 ?_ ?_ ?_ vk
  · exact KR.trans kr (KR.upd_low _ (by decide) (KR.upd_low _ (by decide) (KR.upd_low _ (by decide)
      (KR.upd_low _ (by decide) (KR.upd_low _ (by decide) (KR.refl _))))))
  · rw [e22]; simp [upd]
  · rw [e24]; simp [upd]

end AeadNoLeaksSeal.Seal.PartA
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartA
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
/-! # Part A: facts for `sealvOverlapSpec`

Reading the iovec, the AAD chunk and the two stack words; the code's alias test on the overlapping
iovec; cutting the owned buffer into the output region, the tag buffer and the rest, and joining it
back zeroed. -/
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

theorem iovec_len (g : OvG) : g.iovec.length = 24 := by simp [OvG.iovec, leN_length]

theorem ivec_len (g : OvG) : g.ivec.length = 16 := by simp [OvG.ivec, leN_length]

/-- The three words of the iovec. -/
theorem ov_reads {M : Memory} {g : OvG} {iv : BitVec 64} (h : Readable M iv g.iovec) :
    M.canRead (iv + BitVec.ofNat 64 0) 8 = true ∧ M.read64 (iv + BitVec.ofNat 64 0) = g.out ∧
    M.canRead (iv + BitVec.ofNat 64 8) 8 = true ∧ M.read64 (iv + BitVec.ofNat 64 8) = g.inp ∧
    M.canRead (iv + BitVec.ofNat 64 16) 8 = true ∧
    M.read64 (iv + BitVec.ofNat 64 16) = BitVec.ofNat 64 g.n := by
  have hl := iovec_len g
  refine ⟨canRead_at h 0 8 (by omega), read64_leN h 0 (by omega) _ ?_,
    canRead_at h 8 8 (by omega), read64_leN h 8 (by omega) _ ?_,
    canRead_at h 16 8 (by omega), read64_leN h 16 (by omega) _ ?_⟩
  · unfold OvG.iovec
    rw [List.append_assoc]; exact take8_0 _ _ (leN_length _ _)
  · unfold OvG.iovec; exact take8_8 _ _ _ (leN_length _ _) (leN_length _ _)
  · unfold OvG.iovec
    rw [leN8_ofNat]; exact take8_16 _ _ _ (leN_length _ _) (leN_length _ _) (leN_length _ _)

/-- The length word of the AAD chunk. -/
theorem ov_aread {M : Memory} {g : OvG} {av : BitVec 64} (h : Readable M av g.ivec) :
    M.canRead (av + BitVec.ofNat 64 8) 8 = true ∧
    M.read64 (av + BitVec.ofNat 64 8) = BitVec.ofNat 64 (g.adLen % 2 ^ 64) := by
  have hl := ivec_len g
  refine ⟨canRead_at h 8 8 (by omega), read64_leN h 8 (by omega) _ ?_⟩
  unfold OvG.ivec
  rw [leN8_ofNat, ← leN8_mod]; exact take8_8' _ _ (leN_length _ _) (leN_length _ _)

/-- The two stack words. -/
theorem ov_sread {M : Memory} {sp av : BitVec 64} (h : Readable M sp ([av, 1#64].flatMap
    fun v => leN 8 v.toNat)) :
    M.canRead (sp + BitVec.ofNat 64 0) 8 = true ∧ M.read64 (sp + BitVec.ofNat 64 0) = av ∧
    M.canRead (sp + BitVec.ofNat 64 8) 8 = true ∧ M.read64 (sp + BitVec.ofNat 64 8) = 1#64 := by
  have e : [av, 1#64].flatMap (fun v => leN 8 v.toNat) = leN 8 av.toNat ++ leN 8 (1#64).toNat := by
    simp
  rw [e] at h
  have hl : (leN 8 av.toNat ++ leN 8 (1#64).toNat).length = 16 := by simp [leN_length]
  exact ⟨canRead_at h 0 8 (by omega), read64_leN h 0 (by omega) _ (take8_0 _ _ (leN_length _ _)),
    canRead_at h 8 8 (by omega),
    read64_leN h 8 (by omega) _ (take8_8' _ _ (leN_length _ _) (leN_length _ _))⟩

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

/-- The owned buffer cut at the output region (`n` bytes) and the tag buffer (`m - n` bytes). -/
theorem buf_cut (base out : BitVec 64) (buf : List (BitVec 8)) (n m : Nat)
    (h1 : base.toNat ≤ out.toNat) (h2 : out.toNat + m ≤ base.toNat + buf.length) (hnm : n ≤ m)
    (_hlt : base.toNat + buf.length < 2 ^ 64) :
    (base ↦ₛ buf) = (base ↦ₛ buf.take (out.toNat - base.toNat)) ∗
      ((out ↦ₛ (buf.drop (out.toNat - base.toNat)).take n) ∗
      (((out + BitVec.ofNat 64 n) ↦ₛ ((buf.drop (out.toNat - base.toNat)).drop n).take (m - n)) ∗
      ((out + BitVec.ofNat 64 n + BitVec.ofNat 64 (m - n)) ↦ₛ
        ((buf.drop (out.toNat - base.toNat)).drop n).drop (m - n)))) := by
  rw [pointsToBytes_split base buf (out.toNat - base.toNat) (by omega),
    addr_ofNat base out _ (by omega),
    pointsToBytes_split out _ n (by simp; omega),
    pointsToBytes_split (out + BitVec.ofNat 64 n) _ (m - n) (by simp; omega)]

/-- And joined back with zeros. -/
theorem buf_join (base out : BitVec 64) (buf : List (BitVec 8)) (n m : Nat)
    (h1 : base.toNat ≤ out.toNat) (h2 : out.toNat + m ≤ base.toNat + buf.length) (hnm : n ≤ m)
    (_hlt : base.toNat + buf.length < 2 ^ 64) :
    (base ↦ₛ buf.take (out.toNat - base.toNat)) ∗ ((out ↦ₛ zeros n) ∗
      (((out + BitVec.ofNat 64 n) ↦ₛ zeros (m - n)) ∗
      ((out + BitVec.ofNat 64 n + BitVec.ofNat 64 (m - n)) ↦ₛ
        ((buf.drop (out.toNat - base.toNat)).drop n).drop (m - n)))) =
    (base ↦ₛ (buf.take (out.toNat - base.toNat) ++ zeros m ++ buf.drop (out.toNat - base.toNat + m))) := by
  have hj : (buf.take (out.toNat - base.toNat)).length = out.toNat - base.toNat := by simp; omega
  rw [List.append_assoc, pointsToBytes_append, hj, addr_ofNat base out _ (by omega),
    show zeros m = zeros n ++ zeros (m - n) by
      unfold zeros; rw [List.replicate_append_replicate]; congr 1; omega,
    List.append_assoc, pointsToBytes_append, pointsToBytes_append]
  simp only [zeros, List.length_replicate, List.drop_drop]
  rw [show out.toNat - base.toNat + n + (m - n) = out.toNat - base.toNat + m by omega]

/-! # Part A: the iovec outputs cut out for the zeroing loop

`CutL X zs Y`: the clause `X` owns the regions `zs` (as `ZPre zs`) beside a rest `R`, and the rest
with the regions zeroed (`ZPost zs`) gives `Y`. For the iovecs before the call
(`iovecsPreAt`, overlapping ones included) and after a failed method call (`iovecsPostAt` of the
unchanged outputs), with `Y` the iovecs with zeroed outputs. -/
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

theorem cut_iovecsPre (vs : List IoBuf) :
    CutL (iovecsPre vs) (outRegions vs) (iovecsPost vs (zerosLike vs)) := by
  unfold iovecsPre iovecsPost zerosLike outRegions
  rw [zip_map_self]
  exact cutL_map _ _ _ vs (fun v _ => io_cut_pre v)

theorem cut_pre (g : VecG) (s0 : State) :
    CutL (g.iovecsPreAt s0) (outRegions g.vs) (g.iovecsPostAt (zerosLike g.vs)) := by
  unfold VecG.iovecsPreAt VecG.iovecsPostAt
  rcases hvs : g.vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, rest⟩⟩⟩
  · exact cut_iovecsPre _
  · exact cut_iovecsPre _
  · simp only [zerosLike, List.map_cons, List.map_nil]
    split
    · refine CutL.sep (zs1 := [(v0.out, v0.o.length)]) ?_ (CutL.pure fun _ =>
        CutL.one (mem_region_of_bytes _ _) (Entails.of_eq (emp_sepConj _)))
      have := io_cut_pre v0
      simpa [iovecsPre, sepAll] using this
    · exact cut_iovecsPre [v0, v1]
  · exact cut_iovecsPre _

/-! # Part A: what the precondition of `sealvCoreSpec` gives

* reading the iovec array, the AAD array and the two stack words;
* `WImp X p`: every heap of `X` below `2^48` gives `p` — the lengths, the ranges, and the code's
  alias test on each iovec (`AliasB`), which fails exactly on the overlapping iovecs;
* `Det` (copied from the XChaCha20 wrapper proofs): bytes owned read-write by a clause, read the
  same in two memories satisfying it (the transport of `ReadInside`). -/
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

/-! ## Determined bytes (from the XChaCha20 wrapper proofs) -/
/-- Every heap of `X` owns `y` read-write, with the same byte. -/
def Det (X : SepProp) (y : BitVec 64) : Prop :=
  ∃ b : BitVec 8, ∀ h : Heap, X.holds h → h.phys y = some (.rw b)

theorem add_sub_toNat (a y : BitVec 64) : a + BitVec.ofNat 64 (y - a).toNat = y := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega

theorem det_bytes {a y : BitVec 64} {bs : List (BitVec 8)} (hy : InRegion a bs.length y) :
    Det (a ↦ₛ bs) y := by
  refine ⟨bs[(y - a).toNat]'hy, fun h hh => ?_⟩
  have := bytes_phys hh _ hy
  rwa [add_sub_toNat] at this

theorem det_sepL {P Q : SepProp} {y : BitVec 64} (h : Det P y) : Det (P ∗ Q) y := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b, fun x hx => ?_⟩
  obtain ⟨h₁, h₂, _, rfl, hp, _⟩ := SepProp.holds_sepConj_iff.mp hx
  simp only [Heap.union, hb h₁ hp]

theorem det_sepR {P Q : SepProp} {y : BitVec 64} (h : Det Q y) : Det (P ∗ Q) y := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b, fun x hx => ?_⟩
  obtain ⟨h₁, h₂, hd, rfl, _, hq⟩ := SepProp.holds_sepConj_iff.mp hx
  have e2 := hb h₂ hq
  have e1 : h₁.phys y = none := by
    rcases hd.1 y with h1 | h2 | ⟨c, _, h2⟩
    · exact h1
    · rw [e2] at h2; cases h2
    · rw [e2] at h2; cases h2
  simp only [Heap.union, e1, e2]

theorem det_read {X F : SepProp} {m : Memory} {y : BitVec 64} {b : BitVec 8}
    (hb : ∀ h : Heap, X.holds h → h.phys y = some (.rw b)) (hm : m ⊨ X ∗ F) : m.read8 y = b := by
  obtain ⟨h, hh, hmt⟩ := hm
  obtain ⟨h₁, h₂, _, rfl, hx, _⟩ := SepProp.holds_sepConj_iff.mp hh
  have e : (h₁.union h₂).phys y = some (.rw b) := by simp only [Heap.union, hb h₁ hx]
  exact (hmt.1 y _ e).1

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

theorem iovecsPreAt_tr {s0 s1 : State} (g : VecG)
    (hs : ∀ v0 v1, g.vs = [v0, v1] → SameOn s0.mem s1.mem (outRegions [v0])) :
    g.iovecsPreAt s0 ⊢ g.iovecsPreAt s1 := by
  unfold VecG.iovecsPreAt
  split
  · rename_i v0 v1 he
    split
    · refine sepConj_mono (Entails.refl _) (sepConj_mono (pure_mono ?_) (Entails.refl _))
      rintro ⟨a, b, c, d⟩
      exact ⟨a, b, c, readInside_tr (hs v0 v1 he) d⟩
    · exact Entails.refl _
  · exact Entails.refl _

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

theorem det_iovecsPreAt (g : VecG) (s0 : State) (hv : ∀ v ∈ g.vs, v.NoAlias) {v : IoBuf}
    (hm : v ∈ g.vs) {y : BitVec 64} (hy : InRegion v.out v.o.length y) :
    Det (g.iovecsPreAt s0) y := by
  unfold VecG.iovecsPreAt
  split
  · rename_i v0 v1 hvs
    have hv' := hv
    have hm' := hm
    rw [hvs] at hv' hm'
    split
    · rcases List.mem_cons.mp hm' with rfl | hm'
      · exact det_sepL (det_iovecsPre [v] (fun u hu => hv' u (by simp at hu; simp [hu]))
          (by simp) hy)
      · simp at hm'; subst hm'
        exact det_sepR (det_sepR (det_bytes hy))
    · exact det_iovecsPre _ hv hm hy
  · exact det_iovecsPre _ hv hm hy

theorem mem_outRegions {vs : List IoBuf} {r : BitVec 64 × Nat} (h : r ∈ outRegions vs) :
    ∃ v ∈ vs, r = (v.out, v.o.length) := by
  unfold outRegions at h
  obtain ⟨v, hv, e⟩ := List.mem_map.mp h
  exact ⟨v, hv, e.symm⟩

/-- The regions of the second edition's `sealRegions`: `t`, an output region, or (one iovec, `out_tag`
directly after its output) the output extended over `out_tag`. -/
theorem mem_sealRegions {g : VecG} {t : BitVec 64 × Nat} {r : BitVec 64 × Nat}
    (h : r ∈ g.sealRegions t) : r = t ∨ (∃ v ∈ g.vs, r = (v.out, v.o.length)) ∨
      (∃ v ∈ g.vs, t.1 = v.out + BitVec.ofNat 64 v.o.length ∧ r = (v.out, v.o.length + t.2)) := by
  unfold VecG.sealRegions at h
  split at h
  next v hvs =>
    split at h
    next ht =>
      simp only [List.mem_singleton] at h
      exact Or.inr (Or.inr ⟨v, by simp [hvs], ht, h⟩)
    next =>
      simp only [List.mem_singleton] at h
      exact Or.inr (Or.inl ⟨v, by simp [hvs], h⟩)
  next =>
    obtain ⟨v, hv, e⟩ := mem_outRegions h
    exact Or.inr (Or.inl ⟨v, List.mem_of_mem_take hv, e⟩)

theorem inRegion_split {b t1 y : BitVec 64} {len t2 : Nat} (ht : t1 = b + BitVec.ofNat 64 len)
    (h : InRegion b (len + t2) y) : InRegion b len y ∨ InRegion t1 t2 y := by
  unfold InRegion at *
  by_cases hl : (y - b).toNat < len
  · exact Or.inl hl
  · right
    subst ht
    have hlt : len < 2 ^ 64 := by have := (y - b).isLt; omega
    have e : y - (b + BitVec.ofNat 64 len) = (y - b) - BitVec.ofNat 64 len := by
      exact (BitVec.sub_sub y b _).symm
    rw [e, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    omega

theorem inRegion_merge_left {b y : BitVec 64} {len L : Nat} (h : InRegion b len y) :
    InRegion b (len + L) y := by
  unfold InRegion at *; omega

theorem inRegion_merge_right {b y : BitVec 64} {len L : Nat} (h : InRegion (b + BitVec.ofNat 64 len) L y) :
    InRegion b (len + L) y := by
  unfold InRegion at *
  by_cases hlt : len < 2 ^ 64
  · by_cases hle : len ≤ (y - b).toNat
    · have e : y - (b + BitVec.ofNat 64 len) = (y - b) - BitVec.ofNat 64 len := by
        exact (BitVec.sub_sub y b _).symm
      rw [e, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h
      omega
    · omega
  · have := (y - b).isLt; omega

theorem range_merge {b t1 : BitVec 64} {len t2 : Nat} (ht : t1 = b + BitVec.ofNat 64 len)
    (h1 : 0 < len → UserSpace.Range b len) (h2 : 0 < t2 → UserSpace.Range t1 t2) (h0 : 0 < len + t2) :
    UserSpace.Range b (len + t2) := by
  subst ht
  rcases Nat.eq_zero_or_pos len with hl | hl
  · subst hl
    have := h2 (by omega)
    unfold UserSpace.Range at *
    simpa using this
  · have hb := h1 hl
    unfold UserSpace.Range at *
    rcases Nat.eq_zero_or_pos t2 with ht2 | ht2
    · omega
    · have h2' := h2 ht2
      have hlt : len < 2 ^ 64 := by omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)] at h2'
      omega

theorem readInside_mono {s : State} {a : BitVec 64} {bs : List (BitVec 8)} {rs rs' : List (BitVec 64 × Nat)}
    (h : ReadInside s a bs rs)
    (hc : ∀ r ∈ rs, ∀ y, InRegion r.1 r.2 y → ∃ r' ∈ rs', InRegion r'.1 r'.2 y) :
    ReadInside s a bs rs' := by
  refine ⟨h.1, fun i hi => ?_⟩
  obtain ⟨r, hr, hx⟩ := h.2 i hi
  exact hc r hr _ hx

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
  exact hw h₁ hx (AeadNoLeaksSeal.Arm.heapOk_union.mp hok).1

theorem WImp.sepR {X Y : SepProp} {p : Prop} (hw : WImp Y p) : WImp (X ∗ Y) p := by
  intro h hh hok
  obtain ⟨h₁, h₂, _, rfl, _, hy⟩ := SepProp.holds_sepConj_iff.mp hh
  exact hw h₂ hy (AeadNoLeaksSeal.Arm.heapOk_union.mp hok).2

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

/-- Owned read-write bytes are in no other clause. -/
theorem WImp.disj {X Y : SepProp} :
    WImp (X ∗ Y) (∀ y, Det X y → (∀ h, Y.holds h → (h.phys y).isSome = true) → False) := by
  intro h hh _ y ⟨b, hb⟩ hy
  obtain ⟨h₁, h₂, hd, rfl, hx, hy'⟩ := SepProp.holds_sepConj_iff.mp hh
  have e1 := hb h₁ hx
  have e2 := hy h₂ hy'
  rcases hd.1 y with h1 | h2 | ⟨c, h1, _⟩
  · rw [e1] at h1; cases h1
  · rw [h2] at e2; cases e2
  · rw [e1] at h1; cases h1

theorem WImp.disj' {X Y : SepProp} :
    WImp (X ∗ Y) (∀ y, (∀ h, X.holds h → (h.phys y).isSome = true) → Det Y y → False) := by
  refine WImp.ent (Entails.of_eq (sepConj_comm X Y)) (WImp.mono WImp.disj ?_)
  intro h y h1 h2
  exact h y h2 h1

/-! # Part A: the code's alias test on the iovecs of `sealvCoreSpec`

The test `AliasB (out, in, len)` of the loop at index 32 holds exactly for the overlapping iovecs:
in place `in = out`; separate, the two owned (or read-only and owned) ranges are disjoint below
`2^48`; the second input of `in2Inside` lies in the first output, disjoint from the second
output; overlapping, both lie in the owned buffer below `2^48` and meet. Also the lengths and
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
    refine hd y (fun h hh => ?_) (det_bytes (by unfold InRegion; omega))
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

theorem iovecsPre_one (v : IoBuf) :
    iovecsPre [v] = (⌜v.o.length = v.x.length ∧ v.chk = v.x.length⌝ ∗ v.pre) := by
  simp [iovecsPre, sepAll]

theorem io_facts1 (v : IoBuf) :
    WImp (iovecsPre [v]) (VF v ∧ AliasB (ev v) = decide (v.mode = .overlap)) := by
  rw [iovecsPre_one]; exact io_facts v

/-- The second iovec of `in2Inside`: its input inside the first output. -/
theorem in2_facts (v0 v1 : IoBuf) (s0 : State) :
    WImp (iovecsPre [v0] ∗ ⌜v1.o.length = v1.x.length ∧ v1.chk = v1.x.length ∧
        (∃ ro, v1.mode = .separate ro) ∧ ReadInside s0 v1.inp v1.x (outRegions [v0])⌝ ∗
        (v1.out ↦ₛ v1.o))
      (VF v1 ∧ v1.mode ≠ .overlap ∧ (v0.mode ≠ .overlap → AliasB (ev v1) = false)) := by
  refine WImp.ent (Entails.of_eq (by ac_rfl :
    (iovecsPre [v0] ∗ ⌜v1.o.length = v1.x.length ∧ v1.chk = v1.x.length ∧
        (∃ ro, v1.mode = .separate ro) ∧ ReadInside s0 v1.inp v1.x (outRegions [v0])⌝ ∗
        (v1.out ↦ₛ v1.o)) =
    (⌜v1.o.length = v1.x.length ∧ v1.chk = v1.x.length ∧
        (∃ ro, v1.mode = .separate ro) ∧ ReadInside s0 v1.inp v1.x (outRegions [v0])⌝ ∗
        (iovecsPre [v0] ∗ (v1.out ↦ₛ v1.o))))) ?_
  refine WImp.pure_l fun ⟨hl, _, ⟨ro, hro⟩, hri⟩ => ?_
  refine WImp.mono (WImp.and (WImp.and (WImp.sepR (WImp.bytes v1.out v1.o))
    (WImp.sepL (io_facts1 v0))) WImp.disj)
    fun ⟨⟨r1, ⟨⟨_, r0⟩, _⟩⟩, hd⟩ => ⟨⟨hl, r1⟩, by rw [hro]; simp, fun hno => ?_⟩
  unfold ev
  refine aliasB_false_of ?_
  by_cases h0 : v1.x.length = 0
  · exact Or.inl h0
  right
  have q1 := r1 (by omega)
  unfold UserSpace.Range at q1
  rw [hl] at q1
  -- every input byte lies in the first output
  have hin : ∀ i < v1.x.length, (v1.inp + BitVec.ofNat 64 i - v0.out).toNat < v0.o.length := by
    intro i hi
    obtain ⟨r, hr, hy⟩ := hri.2 i hi
    simp only [outRegions, List.map_cons, List.map_nil, List.mem_singleton] at hr
    subst hr
    exact hy
  have i0 := hin 0 (by omega)
  have q0 := r0 (by omega)
  unfold UserSpace.Range at q0
  rw [BitVec.add_zero, BitVec.toNat_sub] at i0
  have := v1.inp.isLt; have := v0.out.isLt
  have g0 : v0.out.toNat ≤ v1.inp.toNat := by
    by_contra hc
    rw [show 2 ^ 64 - v0.out.toNat + v1.inp.toNat = (2 ^ 64 - v0.out.toNat + v1.inp.toNat) from rfl,
      Nat.mod_eq_of_lt (by omega)] at i0
    omega
  rw [show 2 ^ 64 - v0.out.toNat + v1.inp.toNat = 2 ^ 64 + (v1.inp.toNat - v0.out.toNat) by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at i0
  have iN := hin (v1.x.length - 1) (by omega)
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show v1.x.length - 1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show v1.inp.toNat + (v1.x.length - 1) < 2 ^ 64 by omega),
    show 2 ^ 64 - v0.out.toNat + (v1.inp.toNat + (v1.x.length - 1)) =
      2 ^ 64 + (v1.inp.toNat + (v1.x.length - 1) - v0.out.toNat) by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at iN
  have qi : v1.inp.toNat + v1.x.length ≤ 2 ^ 48 := by omega
  refine ⟨?_, by omega, by omega⟩
  by_contra hmeet
  obtain ⟨y, hy1, hy2⟩ := meet_point qi q1 hmeet
  have hy0 := hin _ hy1
  rw [add_sub_toNat] at hy0
  refine hd y (det_iovecsPre [v0] (fun u hu => by simp at hu; subst hu; exact hno) (by simp) hy0)
    (fun h hh => ?_)
  have := B.bytes_phys v1.o v1.out h hh _ (by rw [hl]; exact hy2)
  rwa [add_sub_toNat] at this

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

/-- The facts of the iovecs of `sealvCoreSpec`. -/
theorem pre_facts (g : VecG) (s0 : State) :
    WImp (g.iovecsPreAt s0) ((∀ v ∈ g.vs, VF v) ∧
      (g.vs.map ev).any AliasB = g.vs.any (fun v => decide (v.mode = .overlap))) := by
  unfold VecG.iovecsPreAt
  rcases hvs : g.vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, rest⟩⟩⟩
  · exact iovecsPre_facts _
  · exact iovecsPre_facts _
  · simp only
    split
    · refine WImp.mono (WImp.and (WImp.sepL (io_facts1 v0))
        (in2_facts v0 v1 s0)) fun ⟨⟨f0, a0⟩, ⟨f1, n1, a1⟩⟩ => ⟨?_, ?_⟩
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact f0
        · exact f1
      · simp only [List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false]
        by_cases h0 : v0.mode = .overlap
        · rw [a0, h0]; simp
        · rw [a0, a1 h0]
          simp only [h0, n1, decide_false, Bool.false_or]
    · exact iovecsPre_facts _
  · exact iovecsPre_facts _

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

end AeadNoLeaksSeal.Seal.PartA
end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartA
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
/-! # Part A: the method call of `EVP_AEAD_CTX_sealv` for XChaCha20-Poly1305

`blr x10` lands on `aead_xchacha20_poly1305_sealv` itself, whose contract `xSealvSpec` (Open,
imported) takes the context bytes, the iovecs, the AAD, the tag buffer, `out_tag_len`, the nonce and
the two words `[av, na]` sealv stored at its `sp`. The bytes read inside written memory
(`ReadInside`) are transported from sealv's entry memory (`Det`). -/
/-- `UserSpace.within`. -/
abbrev W (X : SepProp) : SepProp := UserSpace.within X

theorem bytes_entails_memRegion' (a : BitVec 64) (n : Nat) {bs : List (BitVec 8)} (h : bs.length = n) :
    (a ↦ₛ bs) ⊢ memRegion a n := h ▸ bytes_entails_memRegion a bs

/-- `libAfter` depends only on the traces. -/
theorem libAfter_tr {env : LibEnv} {gr : Growth} {o : TlBlocks} {l g' : Blocks} {s0 s0' sf sf' : State}
    (h0 : s0.trace = s0'.trace) (h1 : sf.trace = sf'.trace) :
    libAfter repC env gr o l g' s0 sf = libAfter repC env gr o l g' s0' sf' := by
  unfold libAfter LogsNet; rw [h0, h1]

theorem noRoom_tr {env : LibEnv} {s s' : State} {ns : List Nat} (h : s.trace = s'.trace) :
    NoRoom env s ns → NoRoom env s' ns := by
  unfold NoRoom; rw [h]; exact id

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

/-- The resources the method call takes from sealv's frame. -/
abbrev MPre (env : LibEnv) (x : CtxG) (g : VecG) (o : TlBlocks) (s0 : State) (ctx iv av tag lp np : BitVec 64) :
    SepProp :=
  W (bytesIn x.ro ctx x.c) ∗ W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (g.iovecsPreAt s0) ∗
  W (aadPre s0 (g.sealRegions (tag, g.tagBuf.length)) g.as) ∗ W (tag ↦ₛ g.tagBuf) ∗
  W (lp ↦ₛ g.lenCell) ∗ W (argPre g.nonceAt s0 (g.sealRegions (tag, g.tagBuf.length)) np g.nonce) ∗
  W (libState repC env o (allocLog s0.trace))

/-- The outcome part of what the method gives back. -/
abbrev MRes (env : LibEnv) (g : VecG) (o : TlBlocks) (tag lp : BitVec 64) (s0 sf : State) :
    SepProp :=
  iovecsAnyAt g ∗ memRegion tag g.tagBuf.length ∗ memRegion lp 8 ∗ libAfter repC env .grow o [] [] s0 sf

/-- What the method gives back. -/
abbrev MPost (env : LibEnv) (x : CtxG) (g : VecG) (o : TlBlocks) (ctx iv av tag lp np : BitVec 64)
    (s0 sf : State) : SepProp :=
  bytesIn x.ro ctx x.c ∗ arraysPre g.roI g.roA iv av g.vs g.as ∗ aadPost g.as ∗
  argPost g.nonceAt np g.nonce ∗ MRes env g o tag lp s0 sf

/-- The bytes read inside written memory read the same at the call. -/
theorem sameOn_call {g : VecG} {s0 : State} {tag : BitVec 64} {m : Memory} {F0 F1 : SepProp}
    (hnoal : ∀ v ∈ g.vs, v.NoAlias)
    (h0 : s0.mem ⊨ (g.iovecsPreAt s0 ∗ (tag ↦ₛ g.tagBuf)) ∗ F0)
    (h1 : m ⊨ (g.iovecsPreAt s0 ∗ (tag ↦ₛ g.tagBuf)) ∗ F1) :
    SameOn s0.mem m (g.sealRegions (tag, g.tagBuf.length)) := by
  intro r hr y hy
  refine same_read ?_ h0 h1
  rcases mem_sealRegions hr with e | ⟨v, hv, e⟩ | ⟨v, hv, ht, e⟩
  · subst e; exact det_sepR (det_bytes hy)
  · subst e; exact det_sepL (det_iovecsPreAt g s0 hnoal hv hy)
  · subst e
    rcases inRegion_split ht hy with hy | hy
    · exact det_sepL (det_iovecsPreAt g s0 hnoal hv hy)
    · exact det_sepR (det_bytes hy)

/-- The three clauses of sealv's entry state, at the callee's entry state `s1`. -/
theorem tr3 {g : VecG} {s0 s1 : State} {tag np : BitVec 64}
    (hs : SameOn s0.mem s1.mem (g.sealRegions (tag, g.tagBuf.length))) :
    W (g.iovecsPreAt s0) ∗ W (aadPre s0 (g.sealRegions (tag, g.tagBuf.length)) g.as) ∗
      W (argPre g.nonceAt s0 (g.sealRegions (tag, g.tagBuf.length)) np g.nonce) ⊢
    W (g.iovecsPreAt s1) ∗ W (aadPre s1 (g.sealRegions (tag, g.tagBuf.length)) g.as) ∗
      W (argPre g.nonceAt s1 (g.sealRegions (tag, g.tagBuf.length)) np g.nonce) := by
  refine sepConj_mono (Arm.within_mono (iovecsPreAt_tr g fun v0 v1 he => ?_))
    (sepConj_mono (Arm.within_mono (aadPre_tr hs _)) (Arm.within_mono (argPre_tr hs _ _ _)))
  intro r hr
  refine hs r ?_
  unfold VecG.sealRegions
  rw [he]
  simpa [outRegions] using hr

theorem pre_pack {C Ar T L Lib Wd Fr Le G I A N I' A' N' Ex : SepProp} {m : Memory}
    (h : m ⊨ (W I ∗ W A ∗ W N) ∗ (W C ∗ W Ar ∗ W T ∗ W L ∗ W Lib ∗ Wd ∗ Fr ∗ Le ∗ G))
    (htr : W I ∗ W A ∗ W N ⊢ W I' ∗ W A' ∗ W N')
    (bw : B.Bnd Wd) (bf : B.Bnd Fr) (bl : B.Bnd Le) (hE : W Wd ∗ W Ar ⊢ W Ex) :
    m ⊨ W ((C ∗ Ex ∗ I' ∗ A' ∗ T ∗ L ∗ N' ∗ Lib ∗ Fr) ∗ Le) ∗ G := by
  have h2 := sat_sep_mono h htr
  have h3 : m ⊨ (Wd ∗ Fr ∗ Le) ∗ ((W I' ∗ W A' ∗ W N') ∗ (W C ∗ W Ar ∗ W T ∗ W L ∗ W Lib ∗ G)) :=
    Satisfies.of_eq h2 (by ac_rfl)
  have h4 := sat_sep_mono h3 (sepConj_mono (wbnd bw) (sepConj_mono (wbnd bf) (wbnd bl)))
  have h5 : m ⊨ ((W C ∗ (W Wd ∗ W Ar) ∗ W I' ∗ W A' ∗ W T ∗ W L ∗ W N' ∗ W Lib ∗ W Fr) ∗ W Le) ∗ G :=
    Satisfies.of_eq h4 (by ac_rfl)
  refine sat_sep_mono h5 (Entails.trans (sepConj_mono (wcons (Entails.trans (sepConj_mono hE
    (wcons (wcons (wcons (wcons (wcons (Arm.within_merge _ _))))))) (Arm.within_merge _ _)))
    (Entails.refl _)) (Arm.within_merge _ _))

/-- The call to `aead_xchacha20_poly1305_sealv`. -/
theorem meth_x {env : LibEnv} (hE : EnvOk cpu env ex) (x : CtxG) (g : VecG) (o : TlBlocks) (s0 : State)
    {s1 : State} (ht : s1.trace = s0.trace) (hrun : s1.status = .Running) {m : Memory} (hC : (P env.pl ex).CodeLoaded m)
    {r : BitVec 5 → BitVec 64} {S : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {ctx iv av tag lp np : BitVec 64} {G : SepProp} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (hrng : (S - 5440#64).toNat + 5456 ≤ 2 ^ 48)
    (hbl : B.Bnd (Lent env.pl))
    (hctx : CtxOk env.pl .xchacha x.key x.tl x.c) (hnoal : ∀ v ∈ g.vs, v.NoAlias)
    (hsh : g.SealInsideShape) (hsz : g.Sized) (hlc : g.lenCell.length = 8)
    (r0 : r 0#5 = ctx) (r1 : r 1#5 = iv) (r2 : (r 2#5).toNat = g.vs.length) (r3 : r 3#5 = tag)
    (r4 : (r 4#5).toNat = g.tagBuf.length) (r5 : r 5#5 = lp) (r6 : r 6#5 = np)
    (r7 : (r 7#5).toNat = g.nonce.length)
    (hd0 : ∃ F0 : SepProp, s0.mem ⊨ (g.iovecsPreAt s0 ∗ (tag ↦ₛ g.tagBuf)) ∗ F0)
    (hm : m ⊨ MPre env x g o s0 ctx iv av tag lp np ∗ wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗
      memRegion (S - 5440#64) 5440 ∗ Lent env.pl ∗ G)
    (hk : ∀ sf : State, Ret (P env.pl ex) r S v sf →
      (sf.mem ⊨ MPost env x g o ctx iv av tag lp np s0 sf ∗
        wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (S - 5440#64) 5440 ∗ Lent env.pl ∗ G) →
      Reach cpu (P env.pl ex) sf Q)
    (hoom : NoRoom env s0 o.missing →
      ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ G) → Q sf) :
    Reach cpu (P env.pl ex) (mkS s1 (bsslAeadLib.fnAddr env.pl xSealvSym) r S ps m v) Q := by
  have hX := AeadNoLeaksBoringssl.internalOk_aead_xchacha20_poly1305_sealv
  have hfr : fr "aead_xchacha20_poly1305_sealv" = 5440 := rfl
  rw [hfr] at hX
  have q0 : (mkS s1 (lib.fnAddr env.pl xSealvSym) r S ps m v).readReg64 .x0 = ctx := r0
  have q1 : (mkS s1 (lib.fnAddr env.pl xSealvSym) r S ps m v).readReg64 .x1 = iv := r1
  have q2 : (mkS s1 (lib.fnAddr env.pl xSealvSym) r S ps m v).readReg64 .x2 = r 2#5 := rfl
  have q3 : (mkS s1 (lib.fnAddr env.pl xSealvSym) r S ps m v).readReg64 .x3 = tag := r3
  have q4 : (mkS s1 (lib.fnAddr env.pl xSealvSym) r S ps m v).readReg64 .x4 = r 4#5 := rfl
  have q5 : (mkS s1 (lib.fnAddr env.pl xSealvSym) r S ps m v).readReg64 .x5 = lp := r5
  have q6 : (mkS s1 (lib.fnAddr env.pl xSealvSym) r S ps m v).readReg64 .x6 = np := r6
  have q7 : (mkS s1 (lib.fnAddr env.pl xSealvSym) r S ps m v).readReg64 .x7 = r 7#5 := rfl
  -- the transport
  obtain ⟨F0, hd0⟩ := hd0
  have hsame : SameOn s0.mem m (g.sealRegions (tag, g.tagBuf.length)) := by
    refine sameOn_call hnoal hd0 (F1 := W (bytesIn x.ro ctx x.c) ∗
      W (arraysPre g.roI g.roA iv av g.vs g.as) ∗
      W (aadPre s0 (g.sealRegions (tag, g.tagBuf.length)) g.as) ∗
      W (lp ↦ₛ g.lenCell) ∗ W (argPre g.nonceAt s0 (g.sealRegions (tag, g.tagBuf.length)) np g.nonce) ∗
      W (libState repC env o (allocLog s0.trace)) ∗ wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗
      memRegion (S - 5440#64) 5440 ∗ Lent env.pl ∗ G) ?_
    have := Satisfies.of_eq hm (by simp only [MPre]; ac_rfl : (MPre env x g o s0 ctx iv av tag lp np ∗
      wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (S - 5440#64) 5440 ∗ Lent env.pl ∗ G) =
      (W (g.iovecsPreAt s0) ∗ (W (tag ↦ₛ g.tagBuf) ∗ (W (bytesIn x.ro ctx x.c) ∗
      W (arraysPre g.roI g.roA iv av g.vs g.as) ∗
      W (aadPre s0 (g.sealRegions (tag, g.tagBuf.length)) g.as) ∗
      W (lp ↦ₛ g.lenCell) ∗ W (argPre g.nonceAt s0 (g.sealRegions (tag, g.tagBuf.length)) np g.nonce) ∗
      W (libState repC env o (allocLog s0.trace)) ∗ wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗
      memRegion (S - 5440#64) 5440 ∗ Lent env.pl ∗ G))))
    have := B.unwithin this
    have := Satisfies.of_eq this (by ac_rfl : (g.iovecsPreAt s0 ∗ (W (tag ↦ₛ g.tagBuf) ∗ (W (bytesIn x.ro ctx x.c) ∗
      W (arraysPre g.roI g.roA iv av g.vs g.as) ∗
      W (aadPre s0 (g.sealRegions (tag, g.tagBuf.length)) g.as) ∗
      W (lp ↦ₛ g.lenCell) ∗ W (argPre g.nonceAt s0 (g.sealRegions (tag, g.tagBuf.length)) np g.nonce) ∗
      W (libState repC env o (allocLog s0.trace)) ∗ wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗
      memRegion (S - 5440#64) 5440 ∗ Lent env.pl ∗ G))) =
      (W (tag ↦ₛ g.tagBuf) ∗ (g.iovecsPreAt s0 ∗ (W (bytesIn x.ro ctx x.c) ∗
      W (arraysPre g.roI g.roA iv av g.vs g.as) ∗
      W (aadPre s0 (g.sealRegions (tag, g.tagBuf.length)) g.as) ∗
      W (lp ↦ₛ g.lenCell) ∗ W (argPre g.nonceAt s0 (g.sealRegions (tag, g.tagBuf.length)) np g.nonce) ∗
      W (libState repC env o (allocLog s0.trace)) ∗ wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗
      memRegion (S - 5440#64) 5440 ∗ Lent env.pl ∗ G))))
    have := B.unwithin this
    exact Satisfies.of_eq this (by ac_rfl)
  -- `av` read back
  have hav : m.read64 S = av := by
    have := words2_read (readable_of_rw (Satisfies.of_eq hm (by simp only [MPre]; ac_rfl :
      (MPre env x g o s0 ctx iv av tag lp np ∗ wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗
        memRegion (S - 5440#64) 5440 ∗ Lent env.pl ∗ G) =
      (wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ (MPre env x g o s0 ctx iv av tag lp np ∗
        memRegion (S - 5440#64) 5440 ∗ Lent env.pl ∗ G)))))
    have e := this.2.1
    rwa [BitVec.add_zero] at e
  -- the bounds of the new pieces
  have bw : B.Bnd (wordsAt S [av, BitVec.ofNat 64 g.as.length]) := by
    unfold wordsAt
    refine B.Bnd_bytes _ _ ?_
    rw [wordsAt_len]; unfold UserSpace.Range; simp only [List.length_cons, List.length_nil]
    bv_omega
  have bf : B.Bnd (memRegion (S - 5440#64) 5440) := by
    refine B.Bnd_memRegion _ _ ?_
    unfold UserSpace.Range; omega
  refine call_codeOk_gen (spec := xSealvLeafSpec 5440 repC) (x.c, x.key, x.tl, x.ro, g, o) hX.2 hE rfl G
    hrun hal hC ?_ ?_ ?_
  · simp only [xSealvLeafSpec, Spec.allowOomWhen, q0, q1, q2, q3, q4, q5, q6, q7, frame, stackFrame,
      mkS_sp]
    rw [show allocLog (mkS s1 (lib.fnAddr env.pl xSealvSym) r S ps m v).trace = allocLog s0.trace from
      congrArg allocLog ht]
    rw [pure_sepConj_eq _ ⟨hctx, hnoal, hsh, hsz, r2, r4, hlc, r7⟩]
    simp only [MPre] at hm
    exact pre_pack (Satisfies.of_eq hm (by ac_rfl)) (tr3 (s1 := mkS s1 (lib.fnAddr env.pl xSealvSym) r S ps m v) hsame)
      bw bf hbl (Entails.trans (Arm.within_merge _ _) (within_exists_intro (fun a =>
        wordsAt S [a, BitVec.ofNat 64 g.as.length] ∗ arraysPre g.roI g.roA iv a g.vs g.as) av))
  · intro sf hR hpost
    simp only [xSealvLeafSpec, Spec.allowOomWhen, q0, q1, q3, q5, q6, frame, stackFrame, mkS_sp, mkS_mem,
      hav] at hpost
    rw [libAfter_tr (s0 := mkS s1 (lib.fnAddr env.pl xSealvSym) r S ps m v) (s0' := s0) (sf := sf) (sf' := sf) ht rfl] at hpost
    refine hk sf hR (Satisfies.of_eq hpost (by simp only [MPost, MRes]; ac_rfl))
  · intro sf ho hs
    rcases ho with ⟨⟨_, _, h⟩, _⟩ | ⟨_, hp⟩ | ⟨_, _, hx⟩ | ⟨hoom', hm'⟩
    · exact absurd h hs
    · exact (sat_false hp).elim
    · exact (sat_false hx).elim
    · simp only [UserSpace.Spec.within, withData, xSealvLeafSpec, Spec.allowOomWhen] at hm'
      obtain ⟨hq, h⟩ := sat_pure_sep.mp hm'
      exact hoom (noRoom_tr (s := mkS s1 (lib.fnAddr env.pl xSealvSym) r S ps m v) ht hq) sf hoom' h

end AeadNoLeaksSeal.Seal.PartA
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartA
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
/-! # Part A: the method call of `EVP_AEAD_CTX_sealv` for ChaCha20-Poly1305

`blr x10` lands on the 12-instruction wrapper `aead_chacha20_poly1305_sealv` at `0x88`: it saves
`x29, x30` at `sp - 16`, reads the tag length (byte 568 of the context), the two words `[av, na]`
sealv stored at its `sp`, passes the key (`ctx + 8`) and the three words `[av, na, tl]` to the glue
`chacha20_poly1305_sealv` (contract `gSealvSpec`, Open, imported), restores `x29, x30` and returns.
Its 48 bytes and the glue's 5264-byte frame lie in the 5440 bytes below sealv's `sp`. -/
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

end AeadNoLeaksSeal.Seal.PartA
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartA
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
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

/-- The 5440 bytes below sealv's `sp` (`T = sp - 48`): 128 unused, the glue's 5264, then six cells. -/
theorem fr_split {m : Memory} {T : BitVec 64} {F : SepProp} (hm : m ⊨ memRegion (T - 5392#64) 5440 ∗ F) :
    ∃ c0 c1 c2 c3 c4 c5 : BitVec 64, m ⊨ (T ↦₆₄ c0) ∗ ((T + 8#64) ↦₆₄ c1) ∗ ((T + 8#64 + 8#64) ↦₆₄ c2) ∗
      ((T + 32#64) ↦₆₄ c4) ∗ ((T + 32#64 + 8#64) ↦₆₄ c5) ∗
      (memRegion (T - 5392#64) 128 ∗ memRegion (T - 5264#64) 5264 ∗ ((T + 24#64) ↦₆₄ c3)) ∗ F := by
  have e1 : T - 5392#64 + BitVec.ofNat 64 128 = T - 5264#64 := by bv_omega
  have e2 : T - 5264#64 + BitVec.ofNat 64 5264 = T := by bv_omega
  have e3 : T + BitVec.ofNat 64 8 + BitVec.ofNat 64 16 = T + 24#64 := by bv_omega
  have e4 : T + 24#64 + BitVec.ofNat 64 8 = T + 32#64 := by bv_omega
  have h1 := sat_split 128 5312 (by omega) hm
  rw [e1] at h1
  have h2 := sat_split 5264 48 (by omega) (Satisfies.of_eq h1 (by ac_rfl) :
    m ⊨ memRegion (T - 5264#64) 5312 ∗ (memRegion (T - 5392#64) 128 ∗ F))
  rw [e2] at h2
  have h3 := sat_split 8 40 (by omega) (Satisfies.of_eq h2 (by ac_rfl) :
    m ⊨ memRegion T 48 ∗ (memRegion (T - 5264#64) 5264 ∗ memRegion (T - 5392#64) 128 ∗ F))
  obtain ⟨c0, h4⟩ := sat_cell h3
  have h5 := sat_split 16 24 (by omega) (Satisfies.of_eq h4 (by ac_rfl) :
    m ⊨ memRegion (T + BitVec.ofNat 64 8) 40 ∗ ((T ↦₆₄ c0) ∗ memRegion (T - 5264#64) 5264 ∗
      memRegion (T - 5392#64) 128 ∗ F))
  rw [e3] at h5
  obtain ⟨c1, c2, h6⟩ := sat_cells2 h5
  have h7 := sat_split 8 16 (by omega) (Satisfies.of_eq h6 (by ac_rfl) :
    m ⊨ memRegion (T + 24#64) 24 ∗ (((T + BitVec.ofNat 64 8) ↦₆₄ c1) ∗
      ((T + BitVec.ofNat 64 8 + 8#64) ↦₆₄ c2) ∗ (T ↦₆₄ c0) ∗ memRegion (T - 5264#64) 5264 ∗
      memRegion (T - 5392#64) 128 ∗ F))
  obtain ⟨c3, h8⟩ := sat_cell h7
  rw [e4] at h8
  obtain ⟨c4, c5, h9⟩ := sat_cells2 (Satisfies.of_eq h8 (by ac_rfl) :
    m ⊨ memRegion (T + 32#64) 16 ∗ (((T + 24#64) ↦₆₄ c3) ∗ ((T + BitVec.ofNat 64 8) ↦₆₄ c1) ∗
      ((T + BitVec.ofNat 64 8 + 8#64) ↦₆₄ c2) ∗ (T ↦₆₄ c0) ∗ memRegion (T - 5264#64) 5264 ∗
      memRegion (T - 5392#64) 128 ∗ F))
  exact ⟨c0, c1, c2, c3, c4, c5, Satisfies.of_eq h9 (by ac_rfl)⟩

theorem fr_merge {m : Memory} {T a b c c3 c4 c5 : BitVec 64} {F : SepProp}
    (hm : m ⊨ (memRegion (T - 5392#64) 128 ∗ memRegion (T - 5264#64) 5264 ∗ wordsAt T [a, b, c] ∗
      ((T + 24#64) ↦₆₄ c3) ∗ ((T + 32#64) ↦₆₄ c4) ∗ ((T + 32#64 + 8#64) ↦₆₄ c5)) ∗ F) :
    m ⊨ memRegion (T - 5392#64) 5440 ∗ F := by
  have h1 := sat_cells2_region (Satisfies.of_eq hm (by ac_rfl) :
    m ⊨ ((T + 32#64) ↦₆₄ c4) ∗ ((T + 32#64 + 8#64) ↦₆₄ c5) ∗ (wordsAt T [a, b, c] ∗
      ((T + 24#64) ↦₆₄ c3) ∗ memRegion (T - 5392#64) 128 ∗ memRegion (T - 5264#64) 5264 ∗ F))
  have h2 := sat_cell_region (Satisfies.of_eq h1 (by ac_rfl) :
    m ⊨ ((T + 24#64) ↦₆₄ c3) ∗ (memRegion (T + 32#64) 16 ∗ wordsAt T [a, b, c] ∗
      memRegion (T - 5392#64) 128 ∗ memRegion (T - 5264#64) 5264 ∗ F))
  have h3 := sat_merge (n := 8) (k := 16) (by bv_omega) (by omega) (by omega) h2
  have h4 := sat_sep_mono (Satisfies.of_eq h3 (by ac_rfl) :
    m ⊨ wordsAt T [a, b, c] ∗ (memRegion (T + 24#64) (8 + 16) ∗
      memRegion (T - 5392#64) 128 ∗ memRegion (T - 5264#64) 5264 ∗ F)) (words_region' T [a, b, c])
  have h5 := sat_merge (n := 24) (k := 24) (b := T + 24#64) (by bv_omega) (by omega) (by omega) h4
  have h6 := sat_merge (n := 5264) (k := 48) (a := T - 5264#64) (b := T) (by bv_omega) (by omega)
    (by omega) (Satisfies.of_eq h5 (by ac_rfl) : m ⊨ memRegion (T - 5264#64) 5264 ∗
      (memRegion T (24 + 24) ∗ memRegion (T - 5392#64) 128 ∗ F))
  exact sat_merge (n := 128) (k := 5312) (a := T - 5392#64) (b := T - 5264#64) (by bv_omega)
    (by omega) (by omega) (Satisfies.of_eq h6 (by ac_rfl) : m ⊨ memRegion (T - 5392#64) 128 ∗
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

/-! ## Reads from sealv's frame -/
theorem rd_ctx {env : LibEnv} {x : CtxG} {g : VecG} {o : TlBlocks} {s0 : State} {ctx iv av tag lp np : BitVec 64}
    {M : Memory} {X Y : SepProp} {S : BitVec 64} {ws : List (BitVec 64)}
    (h : M ⊨ X ∗ (wordsAt S ws ∗ MPre env x g o s0 ctx iv av tag lp np ∗ Y)) : Readable M ctx x.c := by
  refine readable_of_bytesIn (B.unwithin (Satisfies.of_eq h (by simp only [MPre, W]; ac_rfl) :
    M ⊨ W (bytesIn x.ro ctx x.c) ∗ (X ∗ wordsAt S ws ∗ (W (arraysPre g.roI g.roA iv av g.vs g.as) ∗
      W (g.iovecsPreAt s0) ∗ W (aadPre s0 (g.sealRegions (tag, g.tagBuf.length)) g.as) ∗
      W (tag ↦ₛ g.tagBuf) ∗ W (lp ↦ₛ g.lenCell) ∗
      W (argPre g.nonceAt s0 (g.sealRegions (tag, g.tagBuf.length)) np g.nonce) ∗
      W (libState repC env o (allocLog s0.trace))) ∗ Y)))

theorem rd_words {M : Memory} {X Y : SepProp} {S a b : BitVec 64}
    (h : M ⊨ X ∗ (wordsAt S [a, b] ∗ Y)) :
    M.canRead S 8 = true ∧ M.read64 S = a ∧ M.canRead (S + 8#64) 8 = true ∧ M.read64 (S + 8#64) = b := by
  have := words2_read (readable_of_rw (Satisfies.of_eq h (by ac_rfl) : M ⊨ wordsAt S [a, b] ∗ (X ∗ Y)))
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  exact this

theorem same_of_sat {g : VecG} {s0 : State} {tag : BitVec 64} {M : Memory} {F0 X : SepProp}
    (hnoal : ∀ v ∈ g.vs, v.NoAlias)
    (hd0 : s0.mem ⊨ (g.iovecsPreAt s0 ∗ (tag ↦ₛ g.tagBuf)) ∗ F0)
    (h : M ⊨ W (g.iovecsPreAt s0) ∗ W (tag ↦ₛ g.tagBuf) ∗ X) :
    SameOn s0.mem M (g.sealRegions (tag, g.tagBuf.length)) := by
  have h1 := B.unwithin h
  have h2 := B.unwithin (Satisfies.of_eq h1 (by ac_rfl) :
    M ⊨ W (tag ↦ₛ g.tagBuf) ∗ (g.iovecsPreAt s0 ∗ X))
  exact sameOn_call hnoal hd0 (Satisfies.of_eq h2 (by ac_rfl) :
    M ⊨ (g.iovecsPreAt s0 ∗ (tag ↦ₛ g.tagBuf)) ∗ X)

/-! ## The glue call -/
/-- What the glue takes: as `MPre`, with the key at `ka` for the context. -/
abbrev GPre (env : LibEnv) (x : CtxG) (g : VecG) (o : TlBlocks) (s0 : State) (ka iv av tag lp np : BitVec 64) :
    SepProp :=
  W (bytesIn x.ro ka x.key) ∗ W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (g.iovecsPreAt s0) ∗
  W (aadPre s0 (g.sealRegions (tag, g.tagBuf.length)) g.as) ∗ W (tag ↦ₛ g.tagBuf) ∗
  W (lp ↦ₛ g.lenCell) ∗ W (argPre g.nonceAt s0 (g.sealRegions (tag, g.tagBuf.length)) np g.nonce) ∗
  W (libState repC env o (allocLog s0.trace))

/-- What the glue gives back. -/
abbrev GPost (env : LibEnv) (x : CtxG) (g : VecG) (o : TlBlocks) (ka iv av tag lp np : BitVec 64) (s0 sf : State) :
    SepProp :=
  bytesIn x.ro ka x.key ∗ arraysPre g.roI g.roA iv av g.vs g.as ∗ aadPost g.as ∗
  argPost g.nonceAt np g.nonce ∗ MRes env g o tag lp s0 sf

/-- The call to `chacha20_poly1305_sealv` (at `0xe8`). -/
theorem glue_call {env : LibEnv} (hE : EnvOk cpu env ex) (x : CtxG) (g : VecG) (o : TlBlocks) (s0 : State)
    {s1 : State} (ht : s1.trace = s0.trace) (hrun : s1.status = .Running) {M : Memory} (hC : (P env.pl ex).CodeLoaded M)
    {RR : BitVec 5 → BitVec 64} {T : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {ka iv av tag lp np : BitVec 64} {Fc : SepProp} {Q : State → Prop}
    (hal : T &&& 0b1111#64 = 0#64)
    (bw : B.Bnd (wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl]))
    (bf : B.Bnd (memRegion (T - 5264#64) 5264)) (hbl : B.Bnd (Lent env.pl))
    (hkl : x.key.length = 32) (htl1 : 1 ≤ x.tl) (htl16 : x.tl ≤ 16)
    (hnoal : ∀ v ∈ g.vs, v.NoAlias) (hsh : g.SealInsideShape) (hsz : g.Sized)
    (hlc : g.lenCell.length = 8)
    (q0 : RR 0#5 = ka) (q1 : RR 1#5 = iv) (q2 : (RR 2#5).toNat = g.vs.length) (q3 : RR 3#5 = tag)
    (q4 : (RR 4#5).toNat = g.tagBuf.length) (q5 : RR 5#5 = lp) (q6 : RR 6#5 = np)
    (q7 : (RR 7#5).toNat = g.nonce.length)
    (hd0 : ∃ F0 : SepProp, s0.mem ⊨ (g.iovecsPreAt s0 ∗ (tag ↦ₛ g.tagBuf)) ∗ F0)
    (hm : M ⊨ GPre env x g o s0 ka iv av tag lp np ∗
      wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗
      memRegion (T - 5264#64) 5264 ∗ Lent env.pl ∗ Fc)
    (hk : ∀ sf : State, Ret (P env.pl ex) RR T v sf →
      (sf.mem ⊨ GPost env x g o ka iv av tag lp np s0 sf ∗
        wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗
        memRegion (T - 5264#64) 5264 ∗ Lent env.pl ∗ Fc) → Reach cpu (P env.pl ex) sf Q)
    (hoom : NoRoom env s0 o.missing →
      ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ Fc) → Q sf) :
    Reach cpu (P env.pl ex) (mkS s1 (A env.pl 232) RR T ps M v) Q := by
  have hG := AeadNoLeaksBoringssl.internalOk_chacha20_poly1305_sealv
  have hfr : fr "chacha20_poly1305_sealv" = 5264 := rfl
  rw [hfr] at hG
  have hfn : lib.fnAddr env.pl glueSealvSym = A env.pl 232 :=
    fnAddr_of (by unfold glueSealvSym bsslAeadText; decide +kernel)
  have p0 : (mkS s1 (A env.pl 232) RR T ps M v).readReg64 .x0 = ka := q0
  have p1 : (mkS s1 (A env.pl 232) RR T ps M v).readReg64 .x1 = iv := q1
  have p3 : (mkS s1 (A env.pl 232) RR T ps M v).readReg64 .x3 = tag := q3
  have p5 : (mkS s1 (A env.pl 232) RR T ps M v).readReg64 .x5 = lp := q5
  have p6 : (mkS s1 (A env.pl 232) RR T ps M v).readReg64 .x6 = np := q6
  obtain ⟨F0, hd0⟩ := hd0
  have hsame : SameOn s0.mem M (g.sealRegions (tag, g.tagBuf.length)) :=
    same_of_sat hnoal hd0 (Satisfies.of_eq hm (by simp only [GPre, W]; ac_rfl) :
      M ⊨ W (g.iovecsPreAt s0) ∗ W (tag ↦ₛ g.tagBuf) ∗ (W (bytesIn x.ro ka x.key) ∗
        W (arraysPre g.roI g.roA iv av g.vs g.as) ∗
        W (aadPre s0 (g.sealRegions (tag, g.tagBuf.length)) g.as) ∗ W (lp ↦ₛ g.lenCell) ∗
        W (argPre g.nonceAt s0 (g.sealRegions (tag, g.tagBuf.length)) np g.nonce) ∗
        W (libState repC env o (allocLog s0.trace)) ∗
        wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗
        memRegion (T - 5264#64) 5264 ∗ Lent env.pl ∗ Fc))
  have hav : M.read64 T = av := words_read0 (readable_of_rw (Satisfies.of_eq hm (by ac_rfl) :
    M ⊨ wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗
      (GPre env x g o s0 ka iv av tag lp np ∗ memRegion (T - 5264#64) 5264 ∗ Lent env.pl ∗ Fc)))
  refine call_codeOk_gen (spec := glueSealvSpec 5264 repC) (x.key, x.ro, x.tl, g, o) hG.2 hE hfn.symm Fc
    hrun hal hC ?_ ?_ ?_
  · simp only [glueSealvSpec, Spec.allowOomWhen, p0, p1, p3, p5, p6, frame, stackFrame, mkS_sp]
    rw [show allocLog (mkS s1 (A env.pl 232) RR T ps M v).trace = allocLog s0.trace from
      congrArg allocLog ht]
    rw [pure_sepConj_eq _ ⟨hkl, htl1, htl16, hnoal, hsh, hsz, q2, q4, hlc, q7⟩]
    exact pre_pack (Satisfies.of_eq hm (by simp only [GPre, W]; ac_rfl))
      (tr3 (s1 := mkS s1 (A env.pl 232) RR T ps M v) hsame) bw bf hbl
      (Entails.trans (Arm.within_merge _ _) (within_exists_intro (fun a =>
        wordsAt T [a, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗
          arraysPre g.roI g.roA iv a g.vs g.as) av))
  · intro sf hR hpost
    simp only [glueSealvSpec, Spec.allowOomWhen, p0, p1, p3, p5, p6, frame, stackFrame, mkS_sp, mkS_mem,
      hav] at hpost
    rw [libAfter_tr (s0 := mkS s1 (A env.pl 232) RR T ps M v) (s0' := s0) (sf := sf) (sf' := sf) ht rfl] at hpost
    exact hk sf hR (Satisfies.of_eq hpost (by simp only [GPost, MRes]; ac_rfl))
  · intro sf ho hs
    rcases ho with ⟨⟨_, _, h⟩, _⟩ | ⟨_, hp⟩ | ⟨_, _, hx⟩ | ⟨hoom', hm'⟩
    · exact absurd h hs
    · exact (sat_false hp).elim
    · exact (sat_false hx).elim
    · simp only [UserSpace.Spec.within, withData, glueSealvSpec, Spec.allowOomWhen] at hm'
      obtain ⟨hq, h⟩ := sat_pure_sep.mp hm'
      exact hoom (noRoom_tr (s := mkS s1 (A env.pl 232) RR T ps M v) ht hq) sf hoom' h

/-- The call to `aead_chacha20_poly1305_sealv` (the wrapper at `0x88`). -/
theorem meth_c {env : LibEnv} (hE : EnvOk cpu env ex) (x : CtxG) (g : VecG) (o : TlBlocks) (s0 : State)
    {s1 : State} (ht : s1.trace = s0.trace) (hrun : s1.status = .Running) {m : Memory} (hC : (P env.pl ex).CodeLoaded m)
    {r : BitVec 5 → BitVec 64} {S : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {ctx iv av tag lp np : BitVec 64} {G : SepProp} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (hrng : (S - 5440#64).toNat + 5456 ≤ 2 ^ 48)
    (hbl : B.Bnd (Lent env.pl))
    (hctx : CtxOk env.pl .chacha x.key x.tl x.c) (hnoal : ∀ v ∈ g.vs, v.NoAlias)
    (hsh : g.SealInsideShape) (hsz : g.Sized) (hlc : g.lenCell.length = 8)
    (r0 : r 0#5 = ctx) (r1 : r 1#5 = iv) (r2 : (r 2#5).toNat = g.vs.length) (r3 : r 3#5 = tag)
    (r4 : (r 4#5).toNat = g.tagBuf.length) (r5 : r 5#5 = lp) (r6 : r 6#5 = np)
    (r7 : (r 7#5).toNat = g.nonce.length)
    (hd0 : ∃ F0 : SepProp, s0.mem ⊨ (g.iovecsPreAt s0 ∗ (tag ↦ₛ g.tagBuf)) ∗ F0)
    (hm : m ⊨ MPre env x g o s0 ctx iv av tag lp np ∗ wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗
      memRegion (S - 5440#64) 5440 ∗ Lent env.pl ∗ G)
    (hk : ∀ sf : State, Ret (P env.pl ex) r S v sf →
      (sf.mem ⊨ MPost env x g o ctx iv av tag lp np s0 sf ∗
        wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (S - 5440#64) 5440 ∗ Lent env.pl ∗ G) →
      Reach cpu (P env.pl ex) sf Q)
    (hoom : NoRoom env s0 o.missing →
      ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ G) → Q sf) :
    Reach cpu (P env.pl ex) (St env.pl s1 0x88 r S ps m v) Q := by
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
  have hS48 : S - 5440#64 = S - 48#64 - 5392#64 := by bv_omega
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
    m ⊨ memRegion (T - 5392#64) 5440 ∗ (wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗
      MPre env x g o s0 ctx iv av tag lp np ∗ Lent env.pl ∗ G))
  -- 0: sub sp, sp, #48
  refine go hP hrun hC sl_W 0 _ (by rfl) (ex_sub_sp 0x030#12) ?_
  rw [A4, show (0x030#12 : BitVec 12).zeroExtend 64 = 48#64 from rfl, hT]
  -- 1: stp x29, x30, [sp, #32]
  obtain ⟨w1, w2, n1⟩ := stp_sat (x := r 29#5) (y := r 30#5) (Satisfies.of_eq hm1 (by ac_rfl) :
    m ⊨ ((T + 32#64) ↦₆₄ c4) ∗ ((T + 32#64 + 8#64) ↦₆₄ c5) ∗
      (((T ↦₆₄ c0) ∗ ((T + 8#64) ↦₆₄ c1) ∗ ((T + 8#64 + 8#64) ↦₆₄ c2)) ∗
      (wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ MPre env x g o s0 ctx iv av tag lp np ∗
        (memRegion (T - 5392#64) 128 ∗ memRegion (T - 5264#64) 5264 ∗ ((T + 24#64) ↦₆₄ c3)) ∗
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
      (wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ MPre env x g o s0 ctx iv av tag lp np ∗
        ((memRegion (T - 5392#64) 128 ∗ memRegion (T - 5264#64) 5264 ∗ ((T + 24#64) ↦₆₄ c3)) ∗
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
    (by decide) 16#64 (base := T + 32#64) (x := av) (y := BitVec.ofNat 64 g.as.length) (by simp [upd]) (by rw [eA]; exact hw.1)
    (by rw [eA]; exact hw.2.2.1) (by rw [eA]; exact hw.2.1) (by rw [eA]; exact hw.2.2.2)) ?_
  rw [A4]
  -- 5: add x0, x0, #8
  refine go hP hrun hC1 sl_W 5 _ (by rfl) (ex_add_imm_v 0#5 0#5 (by decide) (by decide) 0x008#12
    (x := ctx + 8#64) (by simp [upd, r0])) ?_
  rw [A4]
  -- 6: stp x9, x10, [sp, #8]
  obtain ⟨w3, w4, n2⟩ := stp_sat (x := BitVec.ofNat 64 g.as.length) (y := BitVec.ofNat 64 x.tl)
    (Satisfies.of_eq n1 (by ac_rfl) : M1 ⊨ ((T + 8#64) ↦₆₄ c1) ∗ ((T + 8#64 + 8#64) ↦₆₄ c2) ∗
      (((T + 32#64) ↦₆₄ r 29#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r 30#5) ∗ (T ↦₆₄ c0) ∗
      (wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ MPre env x g o s0 ctx iv av tag lp np ∗
        (memRegion (T - 5392#64) 128 ∗ memRegion (T - 5264#64) 5264 ∗ ((T + 24#64) ↦₆₄ c3)) ∗
        Lent env.pl ∗ G)))
  refine goC hP hrun hC1 sl_W 6 _ (by rfl) (ex_stp_sp_v 9#5 10#5 (by decide) (by decide) 8#64 halT
    (x := BitVec.ofNat 64 g.as.length) (y := BitVec.ofNat 64 x.tl) (by simp [upd]) (by simp [upd]) w3 w4) (fun hC2 => ?_)
  rw [A4]
  generalize (M1.write64 (T + 8#64) (BitVec.ofNat 64 g.as.length)).write64 (T + 8#64 + 8#64)
    (BitVec.ofNat 64 x.tl) = M2 at n2 hC2 ⊢
  -- 7: str x8, [sp]
  have n2' : M2 ⊨ (T ↦₆₄ c0) ∗ ((((T + 8#64) ↦₆₄ BitVec.ofNat 64 g.as.length) ∗
      ((T + 8#64 + 8#64) ↦₆₄ BitVec.ofNat 64 x.tl)) ∗
      ((T + 32#64) ↦₆₄ r 29#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r 30#5) ∗
      (wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ MPre env x g o s0 ctx iv av tag lp np ∗
        (memRegion (T - 5392#64) 128 ∗ memRegion (T - 5264#64) 5264 ∗ ((T + 24#64) ↦₆₄ c3)) ∗
        Lent env.pl ∗ G)) := Satisfies.of_eq n2 (by ac_rfl)
  have hw5 := (sat64_read n2').2.2
  have n3 := sat64_write n2' av
  refine goC hP hrun hC2 sl_W 7 _ (by rfl) (ex_str_sp_v 8#5 (by decide) 0#64 halT (x := av)
    (by simp [upd]) (by rw [BitVec.add_zero]; exact hw5)) (fun hC3 => ?_)
  rw [A4, BitVec.add_zero]
  rw [BitVec.add_zero] at hC3
  generalize M2.write64 T av = M3 at n3 hC3 ⊢
  -- 8: bl chacha20_poly1305_sealv
  refine go_call hP hrun hC3 sl_W 8 168 232 glueSealvSym (by decide +kernel) (by decide +kernel)
    (by unfold glueSealvSym bsslAeadText; decide +kernel) ?_
  refine reach_gen_regs (fun RR hRR => ?_)
  have hne : ∀ k i : BitVec 5, 19 ≤ k.toNat → k.toNat < 29 → (i.toNat < 19 ∨ 29 ≤ i.toNat) → k ≠ i :=
    fun k i h1 h2 hi e => by subst e; omega
  have hcR : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 29 → RR k = r k := by
    intro k h1 h2
    subst hRR
    simp [upd, hne k 30#5 h1 h2 (by decide), hne k 0#5 h1 h2 (by decide),
      hne k 9#5 h1 h2 (by decide), hne k 8#5 h1 h2 (by decide), hne k 10#5 h1 h2 (by decide),
      hne k 29#5 h1 h2 (by decide)]
  have q30 : RR 30#5 = A env.pl 172 := by subst hRR; simp [upd]
  have n4 : M3 ⊨ ((T ↦₆₄ av) ∗ ((T + 8#64) ↦₆₄ BitVec.ofNat 64 g.as.length) ∗
      ((T + 8#64 + 8#64) ↦₆₄ BitVec.ofNat 64 x.tl)) ∗ (W (bytesIn x.ro ctx x.c) ∗
      ((W (arraysPre g.roI g.roA iv av g.vs g.as) ∗
      W (g.iovecsPreAt s0) ∗ W (aadPre s0 (g.sealRegions (tag, g.tagBuf.length)) g.as) ∗
      W (tag ↦ₛ g.tagBuf) ∗ W (lp ↦ₛ g.lenCell) ∗
      W (argPre g.nonceAt s0 (g.sealRegions (tag, g.tagBuf.length)) np g.nonce) ∗
      W (libState repC env o (allocLog s0.trace))) ∗
      ((T + 32#64) ↦₆₄ r 29#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r 30#5) ∗
      wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗
      (memRegion (T - 5392#64) 128 ∗ memRegion (T - 5264#64) 5264 ∗ ((T + 24#64) ↦₆₄ c3)) ∗
      Lent env.pl ∗ G)) := Satisfies.of_eq n3 (by simp only [MPre, W]; ac_rfl)
  have n5 := Satisfies.mono (sepConj_mono (words3' T _ _ _) (sepConj_mono
    (Entails.trans (Arm.within_mono (Entails.of_eq hsplit)) (Entails.trans (Arm.within_split _ _)
      (sepConj_mono (Entails.refl _) (Arm.within_split _ _)))) (Entails.refl _))) n4
  refine glue_call hE x g o s0 ht hrun hC3 (ka := ctx + 8#64) (iv := iv) (av := av) (tag := tag)
    (lp := lp) (np := np)
    (Fc := ((T + 32#64) ↦₆₄ r 29#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r 30#5) ∗
      (W (bytesIn x.ro ctx (x.c.take 8)) ∗ W (bytesIn x.ro (ctx + 8#64 + 32#64) ((x.c.drop 8).drop 32))) ∗
      wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗
      (memRegion (T - 5392#64) 128 ∗ ((T + 24#64) ↦₆₄ c3)) ∗ G)
    halT bw bf hbl hkl htl1 htl16 hnoal hsh hsz hlc
    (by subst hRR; simp [upd]) (by subst hRR; simp [upd, r1]) (by subst hRR; simp [upd, r2])
    (by subst hRR; simp [upd, r3]) (by subst hRR; simp [upd, r4]) (by subst hRR; simp [upd, r5])
    (by subst hRR; simp [upd, r6]) (by subst hRR; simp [upd, r7]) hd0
    (Satisfies.of_eq n5 (by simp only [GPre, W]; ac_rfl)) ?_ ?_
  · intro sf hret hpost
    refine Reach.congr (mkS_of_ret hret (pc := A env.pl 172) q30) ?_
    obtain ⟨x29, c29, x30, c30⟩ := pop2 (Satisfies.of_eq hpost (by ac_rfl) :
      sf.mem ⊨ ((T + 32#64) ↦₆₄ r 29#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r 30#5) ∗
        (GPost env x g o (ctx + 8#64) iv av tag lp np s0 sf ∗
        wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗
        memRegion (T - 5264#64) 5264 ∗ Lent env.pl ∗
        (W (bytesIn x.ro ctx (x.c.take 8)) ∗ W (bytesIn x.ro (ctx + 8#64 + 32#64) ((x.c.drop 8).drop 32))) ∗
        wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗
        (memRegion (T - 5392#64) 128 ∗ ((T + 24#64) ↦₆₄ c3)) ∗ G))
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
    have hp2 : sf.mem ⊨ (memRegion (T - 5392#64) 128 ∗ memRegion (T - 5264#64) 5264 ∗
        wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗ ((T + 24#64) ↦₆₄ c3) ∗
        ((T + 32#64) ↦₆₄ r 29#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r 30#5)) ∗
        ((W (bytesIn x.ro ctx (x.c.take 8)) ∗ bytesIn x.ro (ctx + 8#64) x.key ∗
          W (bytesIn x.ro (ctx + 8#64 + 32#64) ((x.c.drop 8).drop 32))) ∗
        (arraysPre g.roI g.roA iv av g.vs g.as ∗ aadPost g.as ∗ argPost g.nonceAt np g.nonce ∗
          MRes env g o tag lp s0 sf) ∗
        wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ Lent env.pl ∗ G) :=
      Satisfies.of_eq hpost (by simp only [GPost, W]; ac_rfl)
    have hp3 := fr_merge hp2
    have hp4 := Satisfies.mono (sepConj_mono (Entails.refl _) (sepConj_mono
      (Entails.trans (sepConj_mono (Arm.within_elim _) (sepConj_mono (Entails.refl _)
        (Arm.within_elim _))) (Entails.of_eq hsplit.symm)) (Entails.refl _))) hp3
    refine Satisfies.of_eq hp4 ?_
    simp only [MPost, MRes, mkS_mem, W]
    rw [libAfter_tr (s0 := s0) (s0' := s0) (sf := mkS sf (upd (upd sf.regs.regs 29#5 (r 29#5)) 30#5 (r 30#5) 30#5)
        (upd (upd sf.regs.regs 29#5 (r 29#5)) 30#5 (r 30#5)) S sf.pstate sf.mem sf.vregs.regs) (sf' := sf) rfl rfl]
    ac_rfl
  · intro hq sf hst hF
    exact hoom hq sf hst (sat_right (sat_right (sat_right (sat_right (sat_right hF)))))

/-! # Part A: the method dispatch of `EVP_AEAD_CTX_sealv` (indices 88–97)

`ldr x10, [x0]` (the context's `aead` pointer, `k`'s method table), `ldr x10, [x10, #0x28]` (the
table's `sealv` slot, relocated to the method), `cbz x10` (never taken), the five argument moves,
`stp x8, x9, [sp]` (the AAD array and its length for the method's stack arguments), `blr x10`.
The table facts are copied from `ChachaPolyApi.Common` (read-only), with slot 40 named. -/
/-! ## The method tables (after `ChachaPolyApi.Common`) -/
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

/-- The `sealv` method of `k`. -/
def methSym : Kind → String
  | .chacha => "_ZL28aead_chacha20_poly1305_sealvPK15evp_aead_ctx_stN4bssl4SpanIK15crypto_iovec_stLm18446744073709551615EEENS3_IhLm18446744073709551615EEEPmNS3_IKhLm18446744073709551615EEENS3_IK14crypto_ivec_stLm18446744073709551615EEE [crypto_cipher_e_chacha20poly1305_cc]"
  | .xchacha => xSealvSym

/-- Its text offset. -/
def methOff : Kind → Nat
  | .chacha => 0x88
  | .xchacha => 0xdfc

theorem look_meth (k : Kind) : lookup (methSym k) bsslAeadText.symbols = some (methOff k) := by
  cases k
  · unfold methSym methOff bsslAeadText; decide +kernel
  · unfold methSym methOff xSealvSym bsslAeadText; decide +kernel

theorem resolve_meth (k : Kind) (pl : Placement) :
    bsslAeadLib.text.resolve pl (methSym k) = A pl (methOff k) := by
  rw [lib_text]; unfold CodeBlock.resolve; rw [look_meth]; rfl

theorem fnAddr_x (pl : Placement) : bsslAeadLib.fnAddr pl xSealvSym = A pl 0xdfc :=
  fnAddr_of (by unfold xSealvSym bsslAeadText; decide +kernel)

theorem slot40 (h a z1 b z2 c d tl : List (BitVec 8)) (lh : h.length = 8) (la : a.length = 8)
    (l1 : z1.length = 8) (lb : b.length = 8) (l2 : z2.length = 8) (lc : c.length = 8) :
    ((h ++ (a ++ (z1 ++ (b ++ (z2 ++ (c ++ (d ++ tl))))))).drop 40).take 8 = c := by
  have e : h ++ (a ++ (z1 ++ (b ++ (z2 ++ (c ++ (d ++ tl)))))) =
      (h ++ a ++ z1 ++ b ++ z2) ++ (c ++ (d ++ tl)) := by simp only [List.append_assoc]
  rw [e, List.drop_left' (by simp only [List.length_append, lh, la, l1, lb, l2]),
    List.take_append_of_le_length (by rw [lc]), List.take_of_length_le (by rw [lc])]

theorem len72 (h a z1 b z2 c d tl : List (BitVec 8)) (lh : h.length = 8) (la : a.length = 8)
    (l1 : z1.length = 8) (lb : b.length = 8) (l2 : z2.length = 8) (lc : c.length = 8)
    (ld : d.length = 8) (lt : tl.length = 16) :
    (h ++ (a ++ (z1 ++ (b ++ (z2 ++ (c ++ (d ++ tl))))))).length = 72 := by
  simp only [List.length_append, lh, la, l1, lb, l2, lc, ld, lt]

theorem bytesLE_len (v : BitVec 64) : (bytesLE 8 v).length = 8 := by simp [bytesLE]

/-- Slot 40 of `k`'s table holds the method. -/
theorem tbytes_slot (k : Kind) (pl : Placement) :
    (tbytes' k pl).length = 72 ∧ ((tbytes' k pl).drop 40).take 8 = leN 8 (A pl (methOff k)).toNat := by
  unfold tbytes'
  cases k
  · rw [patched4' pl _ _ _ (methSym .chacha) _ [_, _, _, _, 0#8, 0#8, 0#8, 0#8] (zeros 8) (zeros 8)
      (zeros 8) (zeros 8) (zeros 8) (zeros 8) (zeros 16) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
    refine ⟨len72 _ _ _ _ _ _ _ _ rfl (bytesLE_len _) rfl (bytesLE_len _) rfl (bytesLE_len _)
      (bytesLE_len _) rfl, ?_⟩
    rw [slot40 _ _ _ _ _ _ _ _ rfl (bytesLE_len _) rfl (bytesLE_len _) rfl (bytesLE_len _),
      resolve_meth, bytesLE8_leN]
  · rw [patched4' pl _ _ _ (methSym .xchacha) _ [_, _, _, _, 0#8, 0#8, 0#8, 0#8] (zeros 8) (zeros 8)
      (zeros 8) (zeros 8) (zeros 8) (zeros 8) (zeros 16) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
    refine ⟨len72 _ _ _ _ _ _ _ _ rfl (bytesLE_len _) rfl (bytesLE_len _) rfl (bytesLE_len _)
      (bytesLE_len _) rfl, ?_⟩
    rw [slot40 _ _ _ _ _ _ _ _ rfl (bytesLE_len _) rfl (bytesLE_len _) rfl (bytesLE_len _),
      resolve_meth, bytesLE8_leN]

theorem A_ne_zero' {pl : Placement} (hP : bsslAeadLib.Placeable pl) (off : Nat) (h0 : 0 < off)
    (h : off < 28888) : A pl off ≠ 0#64 := by
  have := base_nowrap hP
  intro e
  have := congrArg BitVec.toNat e
  simp only [A, BitVec.toNat_add, BitVec.toNat_ofNat] at this
  omega

end AeadNoLeaksSeal.Seal.PartA
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartA
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
theorem ex_ldr_gpr_v (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    {b x : BitVec 64} (hb : r n = b) (hr : m.canRead (b + off) 8 = true) (hx : m.read64 (b + off) = x) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr a) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r a x) sp ps m v := by
  subst hb; rw [ex_ldr64_gpr a n ha hn off hr, hx]

end AeadNoLeaksSeal.Seal.PartA
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartA
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
theorem reach_gen_pc_regs {p : Program} {Q : State → Prop} {s : State} {pc' : BitVec 64}
    {r' : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (h : ∀ (pc : BitVec 64) (RR : BitVec 5 → BitVec 64), pc = pc' → RR = r' →
      Reach cpu p (mkS s pc RR sp ps m v) Q) :
    Reach cpu p (mkS s pc' r' sp ps m v) Q := h _ _ rfl rfl

theorem rd_ctx2 {env : LibEnv} {x : CtxG} {g : VecG} {o : TlBlocks} {s0 : State} {ctx iv av tag lp np : BitVec 64}
    {M : Memory} {Y : SepProp} (h : M ⊨ MPre env x g o s0 ctx iv av tag lp np ∗ Y) :
    Readable M ctx x.c :=
  readable_of_bytesIn (B.unwithin (Satisfies.of_eq h (by simp only [MPre, W]; ac_rfl) :
    M ⊨ W (bytesIn x.ro ctx x.c) ∗ ((W (arraysPre g.roI g.roA iv av g.vs g.as) ∗
      W (g.iovecsPreAt s0) ∗ W (aadPre s0 (g.sealRegions (tag, g.tagBuf.length)) g.as) ∗
      W (tag ↦ₛ g.tagBuf) ∗ W (lp ↦ₛ g.lenCell) ∗
      W (argPre g.nonceAt s0 (g.sealRegions (tag, g.tagBuf.length)) np g.nonce) ∗
      W (libState repC env o (allocLog s0.trace))) ∗ Y)))

theorem words2' (a x y : BitVec 64) : (a ↦₆₄ x) ∗ ((a + 8#64) ↦₆₄ y) ⊢ wordsAt a [x, y] := by
  rw [wordsAt_cons', wordsAt_cons', show wordsAt (a + 8#64 + 8#64) [] = emp from rfl, sepConj_emp]
  exact Entails.refl _

/-- Indices 88–97 and the method call. -/
theorem dispatch {env : LibEnv} (hE : EnvOk cpu env ex) (k : Kind) (x : CtxG) (g : VecG) (o : TlBlocks) (s0 : State)
    {s1 : State} (ht : s1.trace = s0.trace) (hrun : s1.status = .Running) {m : Memory} (hC : (P env.pl ex).CodeLoaded m)
    {r : BitVec 5 → BitVec 64} {S : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {ctx iv av tag lp np : BitVec 64} {G : SepProp} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (hrng : (S - 5440#64).toNat + 5456 ≤ 2 ^ 48)
    (hbl : B.Bnd (Lent env.pl))
    (hctx : CtxOk env.pl k x.key x.tl x.c) (hnoal : ∀ v ∈ g.vs, v.NoAlias)
    (hsh : g.SealInsideShape) (hsz : g.Sized) (hlc : g.lenCell.length = 8)
    (e0 : r 0#5 = ctx) (e23 : r 23#5 = iv) (e22 : (r 22#5).toNat = g.vs.length) (e21 : r 21#5 = tag)
    (e20 : (r 20#5).toNat = g.tagBuf.length) (e19 : r 19#5 = lp) (e6 : r 6#5 = np)
    (e7 : (r 7#5).toNat = g.nonce.length) (e8 : r 8#5 = av)
    (e9 : r 9#5 = BitVec.ofNat 64 g.as.length)
    (hd0 : ∃ F0 : SepProp, s0.mem ⊨ (g.iovecsPreAt s0 ∗ (tag ↦ₛ g.tagBuf)) ∗ F0)
    (hm : m ⊨ MPre env x g o s0 ctx iv av tag lp np ∗ memRegion S 16 ∗
      memRegion (S - 5440#64) 5440 ∗ Lent env.pl ∗ G)
    (hk : ∀ RR : BitVec 5 → BitVec 64, (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → RR j = r j) →
      RR 30#5 = A env.pl 7140 → ∀ sf : State, Ret (P env.pl ex) RR S v sf →
      (sf.mem ⊨ MPost env x g o ctx iv av tag lp np s0 sf ∗
        wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (S - 5440#64) 5440 ∗ Lent env.pl ∗ G) →
      Reach cpu (P env.pl ex) sf Q)
    (hoom : NoRoom env s0 o.missing →
      ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ G) → Q sf) :
    Reach cpu (P env.pl ex) (St env.pl s1 7100 r S ps m v) Q := by
  have hP := placeable hE
  have hctx' := hctx
  obtain ⟨hlen0, htab, -⟩ := hctx'
  have hlen : x.c.length = 576 := hlen0
  have hrc : Readable m ctx x.c := rd_ctx2 hm
  have hr0 := read64_leN hrc 0 (by omega) (k.table env.pl) (by rw [List.drop_zero]; exact htab)
  have hc0 := canRead_at hrc 0 8 (by omega)
  have hrt := table_readable' k (Satisfies.of_eq hm (by ac_rfl) : m ⊨ Lent env.pl ∗
    (MPre env x g o s0 ctx iv av tag lp np ∗ memRegion S 16 ∗ memRegion (S - 5440#64) 5440 ∗ G))
  obtain ⟨tl72, tslot⟩ := tbytes_slot k env.pl
  have hr1 := read64_leN hrt 40 (by omega) (A env.pl (methOff k)) tslot
  have hc1 := canRead_at hrt 40 8 (by omega)
  -- 88: ldr x10, [x0]
  refine go hP hrun hC sl_S 88 _ (by rfl) (ex_ldr_gpr_v 10#5 0#5 (by decide) (by decide) 0#64
    (b := ctx) e0 hc0 hr0) ?_
  rw [A4]
  -- 89: ldr x10, [x10, #0x28]
  refine go hP hrun hC sl_S 89 _ (by rfl) (ex_ldr_gpr_v 10#5 10#5 (by decide) (by decide) 0x28#64
    (b := k.table env.pl) (by simp [upd]) hc1 hr1) ?_
  rw [A4]
  -- 90: cbz x10
  refine go hP hrun hC sl_S 90 _ (by rfl) (ex_cbz 10#5 (by decide) _) ?_
  rw [if_neg (by
    simp only [upd_same]
    exact A_ne_zero' hP _ (by cases k <;> decide) (by cases k <;> decide)), A4]
  -- 91-95: the arguments
  refine go hP hrun hC sl_S 91 _ (by rfl) (ex_mov 1#5 23#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_S 92 _ (by rfl) (ex_mov 2#5 22#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_S 93 _ (by rfl) (ex_mov 3#5 21#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_S 94 _ (by rfl) (ex_mov 4#5 20#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_S 95 _ (by rfl) (ex_mov 5#5 19#5 (by decide) (by decide)) ?_
  rw [A4]
  -- 96: stp x8, x9, [sp]
  obtain ⟨d0, d1, hm2⟩ := sat_cells2 (Satisfies.of_eq hm (by ac_rfl) : m ⊨ memRegion S 16 ∗
    (MPre env x g o s0 ctx iv av tag lp np ∗ memRegion (S - 5440#64) 5440 ∗ Lent env.pl ∗ G))
  obtain ⟨w1, w2, hm3⟩ := stp_sat (x := av) (y := BitVec.ofNat 64 g.as.length) hm2
  refine goC hP hrun hC sl_S 96 _ (by rfl) (ex_stp_sp_v 8#5 9#5 (by decide) (by decide) 0#64 hal
    (x := av) (y := BitVec.ofNat 64 g.as.length) (by simp [upd, e8]) (by simp [upd, e9])
    (by rw [BitVec.add_zero]; exact w1) (by rw [BitVec.add_zero]; exact w2)) (fun hC2 => ?_)
  rw [A4, BitVec.add_zero]
  rw [BitVec.add_zero] at hC2
  generalize (m.write64 S av).write64 (S + 8#64) (BitVec.ofNat 64 g.as.length) = M at hm3 hC2 ⊢
  -- 97: blr x10
  refine go hP hrun hC2 sl_S 97 _ (by rfl) (ex_blr _ _ _ _ _ _ _ _ 10#5 (by decide)) ?_
  refine reach_gen_pc_regs (fun pc RR hpc hRR => ?_)
  have hpc' : pc = A env.pl (methOff k) := by subst hpc; simp [upd]
  subst hpc'
  have hne : ∀ j i : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → (i.toNat < 19 ∨ 30 ≤ i.toNat) → j ≠ i :=
    fun j i h1 h2 hi e => by subst e; omega
  have hkeep : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → RR j = r j := by
    intro j h1 h2
    subst hRR
    simp [upd, hne j 30#5 h1 h2 (by decide), hne j 10#5 h1 h2 (by decide),
      hne j 1#5 h1 h2 (by decide), hne j 2#5 h1 h2 (by decide), hne j 3#5 h1 h2 (by decide),
      hne j 4#5 h1 h2 (by decide), hne j 5#5 h1 h2 (by decide)]
  have h30 : RR 30#5 = A env.pl 7140 := by
    subst hRR; simp only [upd_same]; rw [A4]
  have f0 : RR 0#5 = ctx := by subst hRR; simp [upd, e0]
  have f1 : RR 1#5 = iv := by subst hRR; simp [upd, e23]
  have f2 : (RR 2#5).toNat = g.vs.length := by subst hRR; simp [upd, e22]
  have f3 : RR 3#5 = tag := by subst hRR; simp [upd, e21]
  have f4 : (RR 4#5).toNat = g.tagBuf.length := by subst hRR; simp [upd, e20]
  have f5 : RR 5#5 = lp := by subst hRR; simp [upd, e19]
  have f6 : RR 6#5 = np := by subst hRR; simp [upd, e6]
  have f7 : (RR 7#5).toNat = g.nonce.length := by subst hRR; simp [upd, e7]
  have hmM : M ⊨ MPre env x g o s0 ctx iv av tag lp np ∗ wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗
      memRegion (S - 5440#64) 5440 ∗ Lent env.pl ∗ G := by
    have := sat_sep_mono (Satisfies.of_eq hm3 (by ac_rfl) : M ⊨ ((S ↦₆₄ av) ∗
      ((S + 8#64) ↦₆₄ BitVec.ofNat 64 g.as.length)) ∗ (MPre env x g o s0 ctx iv av tag lp np ∗
      memRegion (S - 5440#64) 5440 ∗ Lent env.pl ∗ G)) (words2' S _ _)
    exact Satisfies.of_eq this (by ac_rfl)
  cases k
  · exact meth_c hE x g o s0 ht hrun hC2 hal hrng hbl hctx hnoal hsh hsz hlc f0 f1 f2 f3 f4 f5 f6 f7 hd0
      hmM (fun sf hR hpost => hk RR hkeep h30 sf hR hpost) hoom
  · rw [show A env.pl (methOff .xchacha) = bsslAeadLib.fnAddr env.pl xSealvSym from (fnAddr_x env.pl).symm]
    exact meth_x hE x g o s0 ht hrun hC2 hal hrng hbl hctx hnoal hsh hsz hlc f0 f1 f2 f3 f4 f5 f6 f7 hd0
      hmM (fun sf hR hpost => hk RR hkeep h30 sf hR hpost) hoom

/-! # Part A: the tails of `EVP_AEAD_CTX_sealv`

`tail_err`: from index 63 (offset 7000), the zeroing path, the epilogue, the return with 0.
`tail_ok`: from index 98 (offset 7140) after the method returned nonzero, `mov w0, #1`, the
epilogue. `post_err` / `post_ok` / `oom_out`: the outcomes of `sealvCoreSpec`. -/
/-- Index 98–100 when the method returned nonzero, then the epilogue. -/
theorem tail_ok {env : LibEnv} (hP : bsslAeadLib.Placeable env.pl) {s0 s1 : State}
    (hrun : s1.status = .Running) {m : Memory} (hC : (P env.pl ex).CodeLoaded m)
    {r : BitVec 5 → BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128} {S : BitVec 64}
    {F : SepProp} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (h0 : (r 0#5).truncate 32 ≠ 0#32)
    (hm : m ⊨ Saved S s0.regs.regs ∗ F)
    (h25 : ∀ k : BitVec 5, 25 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hQ : ∀ r7 : BitVec 5 → BitVec 64, r7 0#5 = 1#64 →
      (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r7 k = s0.regs.regs k) →
      Q (mkS s1 (s0.regs.regs 30#5) r7 (S + 80#64) ps m v)) :
    Reach cpu (P env.pl ex) (St env.pl s1 7140 r S ps m v) Q := by
  refine go hP hrun hC sl_S 98 _ (by rfl) (ex_cbz32 0#5 (by decide) _) ?_
  rw [if_neg h0, A4]
  refine go hP hrun hC sl_S 99 _ (by rfl) (ex_movz32 0#5 (by decide) 1#16) ?_
  rw [A4]
  refine go hP hrun hC sl_S 100 _ (by rfl) (ex_b _) ?_
  rw [Abr env.pl 7148 7076 _ (by decide)]
  refine epilogue hP hrun hC hal hm ?_ ?_
  · intro k a b
    rw [upd_ne _ _ (by rintro rfl; simp at a)]
    exact h25 k a b
  · intro r7 e0 e
    exact hQ r7 (by rw [e0]; rfl) (fun k a b => e k a (by omega))

/-- Index 98 when the method returned 0. -/
theorem tail_cbz {env : LibEnv} (hP : bsslAeadLib.Placeable env.pl) {s1 : State}
    (hrun : s1.status = .Running) {m : Memory} (hC : (P env.pl ex).CodeLoaded m)
    {r : BitVec 5 → BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128} {S : BitVec 64}
    {Q : State → Prop} (h0 : (r 0#5).truncate 32 = 0#32)
    (hk : Reach cpu (P env.pl ex) (St env.pl s1 7000 r S ps m v) Q) :
    Reach cpu (P env.pl ex) (St env.pl s1 7140 r S ps m v) Q := by
  refine go hP hrun hC sl_S 98 _ (by rfl) (ex_cbz32 0#5 (by decide) _) ?_
  rw [if_pos h0, Abr env.pl 7140 7000 _ (by decide)]
  exact hk

/-- From index 63: zero the outputs, the tag buffer and `*out_tag_len`, return 0. -/
theorem tail_err {env : LibEnv} (hE : EnvOk cpu env ex) {s0 : State} {S tag lp iv : BitVec 64}
    {tl : Nat} {zs : List (BitVec 64 × Nat)} {F : SepProp} {r0 : BitVec 5 → BitVec 64}
    {v0 : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hS : S + 80#64 = s0.sp) (hal : S &&& 0b1111#64 = 0#64)
    (htl : tl < 2 ^ 64) (hL : 24 * zs.length < 2 ^ 64)
    (hlen : ∀ i (hi : i < zs.length), zs[i].2 < 2 ^ 64) (hrd : ZReads F iv zs)
    (g19 : r0 19#5 = lp) (g20 : r0 20#5 = BitVec.ofNat 64 tl) (g21 : r0 21#5 = tag)
    (g25 : ∀ k : BitVec 5, 25 ≤ k.toNat → k.toNat < 29 → r0 k = s0.regs.regs k)
    {s1 : State} (hrun : s1.status = .Running) {m : Memory}
    (hC : (P env.pl ex).CodeLoaded m) {r : BitVec 5 → BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128}
    (h22 : r 22#5 = BitVec.ofNat 64 zs.length) (h23 : r 23#5 = iv)
    (h24 : r 24#5 = BitVec.ofNat 64 (24 * zs.length))
    (kr : KR r r0) (vk : VK v v0)
    (hm : m ⊨ ZPre zs ∗ ZT S tag lp tl ∗ Saved S s0.regs.regs ∗ memRegion S 16 ∗
      memRegion (S - 5440#64) 1344 ∗ F)
    (hQ : ∀ (s3 : State) (r7 : BitVec 5 → BitVec 64) (ps' : PState) (m3 : Memory)
      (v' : BitVec 5 → BitVec 128), s3.status = .Running → r7 0#5 = 0#64 →
      (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r7 k = s0.regs.regs k) → VK v' v0 →
      s3.trace = s1.trace → (m3 ⊨ ZPost zs ∗ (tag ↦ₛ zeros tl) ∗ (lp ↦ₛ zeros 8) ∗ memRegion (S - 5440#64) 5520 ∗ F) →
      Q (mkS s3 (s0.regs.regs 30#5) r7 s0.sp ps' m3 v')) :
    Reach cpu (P env.pl ex) (St env.pl s1 7000 r S ps m v) Q := by
  refine zero_all hE (F := Saved S s0.regs.regs ∗ memRegion S 16 ∗ memRegion (S - 5440#64) 1344 ∗ F)
    hal htl hL hlen ?_ g19 g20 g21 (T := s1.trace) ?_ rfl hrun hC h22 h23 h24 kr vk hm
  · intro M X h i hi
    exact hrd M (X ∗ Saved S s0.regs.regs ∗ memRegion S 16 ∗ memRegion (S - 5440#64) 1344)
      (Satisfies.of_eq h (by ac_rfl)) i hi
  intro s3 r6 ps6 m3 v6 hr3 hC3 hm10 e0 kr6 vk6 ht6
  refine epilogue (placeable hE) hr3 hC3 hal (r0 := s0.regs.regs)
    (F := ZPost zs ∗ (tag ↦ₛ zeros tl) ∗ (lp ↦ₛ zeros 8) ∗ memRegion (S - 4096#64) 4096 ∗
      memRegion S 16 ∗ memRegion (S - 5440#64) 1344 ∗ F)
    (Satisfies.of_eq hm10 (by ac_rfl)) ?_ ?_
  · intro k a b
    have n22 : k ≠ 22#5 := by rintro rfl; simp at a
    have n24 : k ≠ 24#5 := by rintro rfl; simp at a
    rw [kr6 k (by omega) (by omega) n22 n24, g25 k a b]
  intro r7 e7 k7
  rw [hS]
  refine hQ s3 r7 ps6 m3 v6 hr3 (by rw [e7, e0]) (fun k a b => k7 k a (by omega))
    vk6 ht6 ?_
  have hA := saved_region (Satisfies.of_eq hm10 (by ac_rfl) : m3 ⊨ Saved S s0.regs.regs ∗
    memRegion S 16 ∗ (ZPost zs ∗ (tag ↦ₛ zeros tl) ∗ (lp ↦ₛ zeros 8) ∗
      memRegion (S - 4096#64) 4096 ∗ memRegion (S - 5440#64) 1344 ∗ F))
  have hB := sat_merge (a := S - 5440#64) (b := S - 4096#64) (n := 1344) (k := 4096) (by bv_omega)
    (by omega) (by omega) (Satisfies.of_eq hA (by ac_rfl) : m3 ⊨ memRegion (S - 5440#64) 1344 ∗
      memRegion (S - 4096#64) 4096 ∗ (memRegion S 80 ∗ ZPost zs ∗ (tag ↦ₛ zeros tl) ∗
        (lp ↦ₛ zeros 8) ∗ F))
  have hD := sat_merge (a := S - 5440#64) (b := S) (n := 1344 + 4096) (k := 80) (by bv_omega)
    (by omega) (by omega) (Satisfies.of_eq hB (by ac_rfl) : m3 ⊨ memRegion (S - 5440#64) (1344 + 4096) ∗
      memRegion S 80 ∗ (ZPost zs ∗ (tag ↦ₛ zeros tl) ∗ (lp ↦ₛ zeros 8) ∗ F))
  rw [show 1344 + 4096 + 80 = 5520 from rfl] at hD
  exact Satisfies.of_eq hD (by ac_rfl)

theorem libAfter_grow {env : LibEnv} {o : TlBlocks} {l g' : Blocks} {s0 sf : State} :
    libAfter repC env .create o l g' s0 sf ⊢ libAfter repC env .grow o l g' s0 sf := by
  intro h hh
  unfold libAfter at hh ⊢
  obtain ⟨o', hh⟩ := SepProp.holds_sepExists_iff.mp hh
  obtain ⟨⟨a, b⟩, hh'⟩ := pure_sepConj_holds.mp hh
  exact SepProp.holds_sepExists_iff.mpr ⟨o', pure_sepConj_holds.mpr ⟨⟨a.1, b⟩, hh'⟩⟩

/-- The outcome `OutOfMemory`. -/
theorem oom_out {k : Kind} {env : LibEnv} {x : CtxG} {g : VecG} {o : TlBlocks} {s0 sf : State}
    {R : SepProp} (hq : NoRoom env s0 o.missing) (hs : sf.status = .OutOfMemory)
    (h : sf.mem ⊨ R) : Outcome env.pl (sealvCoreSpec k cpu env) (x, g, o) R s0 sf := by
  refine Or.inr (Or.inr (Or.inr ⟨hs, ?_⟩))
  simp only [withData, sealvCoreSpec, Spec.allowOomWhen]
  rw [sat_pure_sep]
  exact ⟨hq, h⟩

/-- The end of a return. -/
theorem done_any {k : Kind} {env : LibEnv} {x : CtxG} {g : VecG} {o : TlBlocks} {s0 sm : State}
    {R F : SepProp} {S ctx iv av tag lp np : BitVec 64} {v0 : BitVec 5 → BitVec 128}
    (hS : S + 80#64 = s0.sp)
    (e0 : s0.readReg64 .x0 = ctx) (e1 : s0.readReg64 .x1 = iv) (e3 : s0.readReg64 .x3 = tag)
    (e4 : s0.readReg64 .x4 = lp) (e6 : s0.readReg64 .x6 = np) (hav : s0.mem.read64 s0.sp = av)
    (hv0 : VK v0 s0.vregs.regs)
    (hF : F ⊢ bytesIn x.ro ctx x.c ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
      arraysPre g.roI g.roA iv av g.vs g.as ∗ aadPost g.as ∗ argPost g.nonceAt np g.nonce ∗
      iovecsAnyAt g ∗ memRegion tag g.tagBuf.length ∗ memRegion lp 8 ∗
      libAfter repC env .grow o [] [] s0 sm ∗ Lent env.pl ∗ R)
    (s3 : State) (r7 : BitVec 5 → BitVec 64) (ps' : PState) (m3 : Memory)
    (v' : BitVec 5 → BitVec 128) (hr : s3.status = .Running) (ht : s3.trace = sm.trace)
    (k7 : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r7 k = s0.regs.regs k) (vk : VK v' v0)
    (hm : m3 ⊨ F ∗ memRegion (s0.sp - 5520#64) 5520) :
    Outcome env.pl (sealvCoreSpec k cpu env) (x, g, o) R s0
      (mkS s3 (s0.regs.regs 30#5) r7 s0.sp ps' m3 v') := by
  refine outcome_of_done (done_of_mkS hr rfl rfl k7 (fun k a b => (vk k a b).trans (hv0 k a b)) ?_)
  have h2 := sat_sep_mono hm hF
  have hfr : fr "EVP_AEAD_CTX_sealv" = 5520 := rfl
  simp only [sealvCoreSpec, Spec.allowOomWhen, hfr, frame, stackFrame, e0, e1, e3, e4, e6, hav]
  rw [libAfter_tr (s0 := s0) (s0' := s0) (sf := mkS s3 (s0.regs.regs 30#5) r7 s0.sp ps' m3 v')
    (sf' := sm) rfl ht]
  exact Satisfies.of_eq h2 (by ac_rfl)

theorem wsplit_back {P Q F : SepProp} {m : Memory} (h : m ⊨ W (P ∗ Q) ∗ F) :
    m ⊨ W Q ∗ (W P ∗ F) := Satisfies.of_eq (B.within_split' h) (by ac_rfl)

/-- The pieces of the precondition, each with its `within`. -/
theorem unpack {p : Prop} {Cx Io Ad Tg Lc Nc Lib Fr Le R : SepProp} {Wd Ar : BitVec 64 → SepProp}
    {m : Memory}
    (h : m ⊨ W ((⌜p⌝ ∗ Cx ∗ (∃∗ a, Wd a ∗ Ar a) ∗ Io ∗ Ad ∗ Tg ∗ Lc ∗ Nc ∗ Lib ∗ Fr) ∗ Le) ∗ R) :
    p ∧ ∃ a, m ⊨ W Cx ∗ W (Wd a) ∗ W (Ar a) ∗ W Io ∗ W Ad ∗ W Tg ∗ W Lc ∗ W Nc ∗ W Lib ∗ W Fr ∗
      W Le ∗ R := by
  have h1 := wsplit_back (Satisfies.of_eq h (by ac_rfl) : m ⊨ W (Le ∗ (⌜p⌝ ∗ Cx ∗ (∃∗ a, Wd a ∗ Ar a) ∗
    Io ∗ Ad ∗ Tg ∗ Lc ∗ Nc ∗ Lib ∗ Fr)) ∗ R)
  have h2 := B.within_split' h1
  obtain ⟨hp, h3⟩ := B.within_pure h2
  refine ⟨hp, ?_⟩
  have h4 := wsplit_back h3
  have h5 := wsplit_back (Satisfies.of_eq h4 (by ac_rfl) : m ⊨ W ((∃∗ a, Wd a ∗ Ar a) ∗ (Io ∗ Ad ∗
    Tg ∗ Lc ∗ Nc ∗ Lib ∗ Fr)) ∗ (W Cx ∗ W Le ∗ R))
  have h6 := wsplit_back (Satisfies.of_eq h5 (by ac_rfl) : m ⊨ W (Io ∗ (Ad ∗ Tg ∗ Lc ∗ Nc ∗ Lib ∗ Fr)) ∗
    (W (∃∗ a, Wd a ∗ Ar a) ∗ W Cx ∗ W Le ∗ R))
  have h7 := wsplit_back h6
  have h8 := wsplit_back h7
  have h9 := wsplit_back h8
  have h10 := wsplit_back h9
  have h11 := wsplit_back h10
  have h12 := (Satisfies.of_eq h11 (by ac_rfl) : m ⊨ W (∃∗ a, Wd a ∗ Ar a) ∗ (W Fr ∗ W Lib ∗ W Nc ∗
    W Lc ∗ W Tg ∗ W Ad ∗ W Io ∗ W Cx ∗ W Le ∗ R))
  obtain ⟨a, h13⟩ := B.within_exists h12
  refine ⟨a, ?_⟩
  have h14 := B.within_split' h13
  exact Satisfies.of_eq h14 (by ac_rfl)

theorem zeros_any (g : VecG) : g.iovecsPostAt (zerosLike g.vs) ⊢ iovecsAnyAt g := by
  have one : ∀ v : IoBuf, v.post (zeros v.o.length) ⊢ ioAny v := fun v h hh =>
    SepProp.holds_sepExists_iff.mpr ⟨zeros v.o.length, pure_sepConj_holds.mpr ⟨by simp [zeros], hh⟩⟩
  have all : ∀ vs : List IoBuf, iovecsPost vs (zerosLike vs) ⊢ iovecsAny vs := by
    intro vs
    unfold iovecsPost zerosLike iovecsAny
    rw [zip_map_self]
    induction vs with
    | nil => exact Entails.refl _
    | cons v l ih =>
      simp only [List.map_cons, sepAll_cons2]
      exact sepConj_mono (one v) ih
  unfold VecG.iovecsPostAt iovecsAnyAt
  rcases hvs : g.vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, rest⟩⟩⟩
  · exact all _
  · exact all _
  · simp only [zerosLike, List.map_cons, List.map_nil]
    split
    · exact sepConj_mono (one v0) (bytes_entails_memRegion' v1.out v1.o.length (by simp [zeros]))
    · exact all [v0, v1]
  · exact all _

/-- One iovec after a method call, outputs unspecified. -/
theorem io_cut_any (v : IoBuf) (hv : v.NoAlias) : CutL (ioAny v) [(v.out, v.o.length)] (ioAny v) := by
  have mk : ∀ (y : List (BitVec 8)), y.length = v.o.length → v.post y ⊢ ioAny v := fun y hy h hh =>
    SepProp.holds_sepExists_iff.mpr ⟨y, pure_sepConj_holds.mpr ⟨hy, hh⟩⟩
  have split : ∀ R : SepProp, (∀ y : List (BitVec 8), v.post y ⊢ (v.out ↦ₛ y) ∗ R) →
      ioAny v ⊢ memRegion v.out v.o.length ∗ R := by
    intro R hR h hh
    unfold ioAny at hh
    obtain ⟨y, hh⟩ := SepProp.holds_sepExists_iff.mp hh
    obtain ⟨hy, hh⟩ := pure_sepConj_holds.mp hh
    have := sepConj_mono (bytes_entails_memRegion v.out y) (Entails.refl R)
    rw [hy] at this
    exact SepProp.entails_iff.mp (Entails.trans (hR y) this) h hh
  rcases hm : v.mode with _ | ro | _
  · refine CutL.one (R := emp) (split emp fun y => ?_) ?_
    · unfold IoBuf.post; simp only [hm]; exact Entails.of_eq (sepConj_emp _).symm
    · rw [emp_sepConj]
      refine Entails.trans ?_ (mk (zeros v.o.length) (by simp [zeros]))
      unfold IoBuf.post; simp only [hm]; exact Entails.refl _
  · refine CutL.one (R := bytesIn ro v.inp v.x) (split _ fun y => ?_) ?_
    · unfold IoBuf.post; simp only [hm]; exact Entails.of_eq (sepConj_comm _ _)
    · refine Entails.trans ?_ (mk (zeros v.o.length) (by simp [zeros]))
      unfold IoBuf.post; simp only [hm]; exact Entails.refl _
  · exact absurd hm hv

theorem cut_any (g : VecG) (hv : ∀ v ∈ g.vs, v.NoAlias) :
    CutL (iovecsAnyAt g) (outRegions g.vs) (iovecsAnyAt g) := by
  have all : ∀ vs : List IoBuf, (∀ v ∈ vs, v.NoAlias) → CutL (iovecsAny vs) (outRegions vs) (iovecsAny vs) := by
    intro vs h
    unfold iovecsAny outRegions
    exact cutL_map _ _ _ vs (fun v hm => io_cut_any v (h v hm))
  unfold iovecsAnyAt
  rcases hvs : g.vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, rest⟩⟩⟩
  · exact all _ (by simp)
  · rw [hvs] at hv; exact all _ hv
  · rw [hvs] at hv
    dsimp only
    split
    · refine CutL.sep (zs1 := [(v0.out, v0.o.length)]) (io_cut_any v0 (hv v0 (by simp)))
        (CutL.one (R := emp) (Entails.of_eq (sepConj_emp _).symm) ?_)
      rw [emp_sepConj]
      refine Entails.trans (bytes_entails_memRegion _ _) (Entails.of_eq (by simp [zeros]))
    · exact all _ hv
  · rw [hvs] at hv; exact all _ hv

/-! # Part A: the failure and success paths of `EVP_AEAD_CTX_sealv`

`put_path`: after `ERR_put_error` (a failed `IsValid` or the alias check), zero and return 0.
`meth_ret`: after the method returned, zero and return 0 on a failure, else return 1. -/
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

theorem outRegions_length (vs : List IoBuf) : (outRegions vs).length = vs.length := by
  simp [outRegions]

/-- The memory after `ERR_put_error`, cut for the zeroing path. -/
theorem put_mem {m : Memory} {S tag lp : BitVec 64} {tl : Nat} {zs : List (BitVec 64 × Nat)}
    {Lp Le Sv Cx Wd Ar Io Ad Nc R Rc : SepProp} {tb lc : List (BitVec 8)}
    (hc : Io ⊢ ZPre zs ∗ Rc) (htb : tb.length = tl) (hlc : lc.length = 8)
    (h : m ⊨ Lp ∗ memRegion (S - 4256#64) 4256 ∗ Le ∗ (Sv ∗ memRegion S 16 ∗
      memRegion (S - 5440#64) 1184 ∗ Cx ∗ Wd ∗ Ar ∗ W Io ∗ Ad ∗ W (tag ↦ₛ tb) ∗ W (lp ↦ₛ lc) ∗
      Nc ∗ R)) :
    m ⊨ ZPre zs ∗ ZT S tag lp tl ∗ Sv ∗ memRegion S 16 ∗ memRegion (S - 5440#64) 1344 ∗
      (Rc ∗ Lp ∗ Le ∗ Cx ∗ Wd ∗ Ar ∗ Ad ∗ Nc ∗ R) := by
  have h1 := B.unwithin (Satisfies.of_eq h (by ac_rfl) : m ⊨ W Io ∗ (Lp ∗
    memRegion (S - 4256#64) 4256 ∗ Le ∗ Sv ∗ memRegion S 16 ∗ memRegion (S - 5440#64) 1184 ∗ Cx ∗
    Wd ∗ Ar ∗ Ad ∗ W (tag ↦ₛ tb) ∗ W (lp ↦ₛ lc) ∗ Nc ∗ R))
  have h2 := sat_sep_mono h1 hc
  have h3 := B.unwithin (Satisfies.of_eq h2 (by ac_rfl) : m ⊨ W (tag ↦ₛ tb) ∗ (ZPre zs ∗ Rc ∗ Lp ∗
    memRegion (S - 4256#64) 4256 ∗ Le ∗ Sv ∗ memRegion S 16 ∗ memRegion (S - 5440#64) 1184 ∗ Cx ∗
    Wd ∗ Ar ∗ Ad ∗ W (lp ↦ₛ lc) ∗ Nc ∗ R))
  have h4 := sat_bytes_region tl htb h3
  have h5 := B.unwithin (Satisfies.of_eq h4 (by ac_rfl) : m ⊨ W (lp ↦ₛ lc) ∗ (memRegion tag tl ∗
    ZPre zs ∗ Rc ∗ Lp ∗ memRegion (S - 4256#64) 4256 ∗ Le ∗ Sv ∗ memRegion S 16 ∗
    memRegion (S - 5440#64) 1184 ∗ Cx ∗ Wd ∗ Ar ∗ Ad ∗ Nc ∗ R))
  have h6 := sat_bytes_region 8 hlc h5
  have h7 := sat_split (a := S - 4256#64) 160 4096 (by omega)
    (Satisfies.of_eq h6 (by ac_rfl) : m ⊨ memRegion (S - 4256#64) (160 + 4096) ∗ (memRegion lp 8 ∗
      memRegion tag tl ∗ ZPre zs ∗ Rc ∗ Lp ∗ Le ∗ Sv ∗ memRegion S 16 ∗
      memRegion (S - 5440#64) 1184 ∗ Cx ∗ Wd ∗ Ar ∗ Ad ∗ Nc ∗ R))
  rw [show S - 4256#64 + BitVec.ofNat 64 160 = S - 4096#64 by bv_omega] at h7
  have h8 := sat_merge (a := S - 5440#64) (b := S - 4256#64) (n := 1184) (k := 160) (by bv_omega)
    (by omega) (by omega) (Satisfies.of_eq h7 (by ac_rfl) : m ⊨ memRegion (S - 5440#64) 1184 ∗
      memRegion (S - 4256#64) 160 ∗ (memRegion (S - 4096#64) 4096 ∗ memRegion lp 8 ∗
      memRegion tag tl ∗ ZPre zs ∗ Rc ∗ Lp ∗ Le ∗ Sv ∗ memRegion S 16 ∗ Cx ∗ Wd ∗ Ar ∗ Ad ∗ Nc ∗ R))
  rw [show 1184 + 160 = 1344 from rfl] at h8
  unfold ZT
  exact Satisfies.of_eq h8 (by ac_rfl)

theorem put_ent {zs : List (BitVec 64 × Nat)} {Rc Lp Le Cx Wd Ar Ad Nc R Io' Ad' Nc' : SepProp}
    (hc : Rc ∗ ZPost zs ⊢ Io') (ha : Ad ⊢ Ad') (hn : Nc ⊢ Nc') :
    ZPost zs ∗ (Rc ∗ Lp ∗ Le ∗ W Cx ∗ W Wd ∗ W Ar ∗ W Ad ∗ W Nc ∗ R) ⊢
      Cx ∗ Wd ∗ Ar ∗ Ad' ∗ Nc' ∗ Io' ∗ Lp ∗ Le ∗ R := by
  refine Entails.trans (Entails.of_eq (by ac_rfl : ZPost zs ∗ (Rc ∗ Lp ∗ Le ∗ W Cx ∗ W Wd ∗ W Ar ∗
    W Ad ∗ W Nc ∗ R) = (Rc ∗ ZPost zs) ∗ W Cx ∗ W Wd ∗ W Ar ∗ W Ad ∗ W Nc ∗ Lp ∗ Le ∗ R)) ?_
  refine Entails.trans (sepConj_mono hc (sepConj_mono (Arm.within_elim Cx) (sepConj_mono
    (Arm.within_elim Wd) (sepConj_mono (Arm.within_elim Ar) (sepConj_mono
    (Entails.trans (Arm.within_elim Ad) ha) (sepConj_mono (Entails.trans (Arm.within_elim Nc) hn)
    (Entails.refl (Lp ∗ Le ∗ R)))))))) (Entails.of_eq (by ac_rfl))

/-- After `ERR_put_error`. -/
theorem put_path {env : LibEnv} (hE : EnvOk cpu env ex) {k : Kind} {x : CtxG} {g : VecG} {o : TlBlocks}
    {s0 s1 : State} (ht : s1.trace = s0.trace) {R : SepProp} {S ctx iv av tag lp np : BitVec 64}
    {r : BitVec 5 → BitVec 64} {v : BitVec 5 → BitVec 128}
    (hS : S + 80#64 = s0.sp) (hal : S &&& 0b1111#64 = 0#64)
    (e0 : s0.readReg64 .x0 = ctx) (e1 : s0.readReg64 .x1 = iv) (e3 : s0.readReg64 .x3 = tag)
    (e4 : s0.readReg64 .x4 = lp) (e6 : s0.readReg64 .x6 = np) (hav : s0.mem.read64 s0.sp = av)
    (hv0 : VK v s0.vregs.regs) (hvf : ∀ w ∈ g.vs, VF w) (hn24 : 24 * g.vs.length < 2 ^ 64)
    (htl : g.tagBuf.length < 2 ^ 64) (hlc : g.lenCell.length = 8)
    (r22 : r 22#5 = BitVec.ofNat 64 g.vs.length) (r23 : r 23#5 = iv)
    (r24 : r 24#5 = BitVec.ofNat 64 (24 * g.vs.length))
    (r19 : r 19#5 = lp) (r20 : r 20#5 = BitVec.ofNat 64 g.tagBuf.length) (r21 : r 21#5 = tag)
    (r25 : ∀ k : BitVec 5, 25 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k) :
    PutK (ex := ex) (cpu := cpu) env o s1 S (Saved S s0.regs.regs ∗ memRegion S 16 ∗
      memRegion (S - 5440#64) 1184 ∗ W (bytesIn x.ro ctx x.c) ∗
      W (wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length]) ∗
      W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (g.iovecsPreAt s0) ∗
      W (aadPre s0 (g.sealRegions (tag, g.tagBuf.length)) g.as) ∗ W (tag ↦ₛ g.tagBuf) ∗
      W (lp ↦ₛ g.lenCell) ∗ W (argPre g.nonceAt s0 (g.sealRegions (tag, g.tagBuf.length)) np g.nonce) ∗
      R) r v (Outcome env.pl (sealvCoreSpec k cpu env) (x, g, o) R s0) := by
  intro s2 r' ps' m' v' hr2 hC2 hm kr e22 e24 vk
  obtain ⟨Rc, hc1, hc2⟩ := cut_pre g s0
  have hm2 := put_mem hc1 rfl hlc hm
  have hzl := outRegions_length g.vs
  refine tail_err hE hS hal htl (by rw [hzl]; omega) (zlen_of hvf) ?_ r19 r20 r21 r25 hr2 hC2
    (by rw [e22, r22, hzl]) (by rw [kr 23#5 (by decide) (by decide) (by decide) (by decide), r23])
    (by rw [e24, r24, hzl]) kr vk hm2 ?_
  · refine zreads_of hvf fun M X h => (ar_read (B.unwithin (Satisfies.of_eq h (by simp only [W]; ac_rfl) :
      M ⊨ W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ (X ∗ Rc ∗ libAfter repC env .create o [] [] s1 s2 ∗
        Lent env.pl ∗ W (bytesIn x.ro ctx x.c) ∗ W (wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length]) ∗
        W (aadPre s0 (g.sealRegions (tag, g.tagBuf.length)) g.as) ∗
        W (argPre g.nonceAt s0 (g.sealRegions (tag, g.tagBuf.length)) np g.nonce) ∗ R)))).1
  intro s3 r7 ps7 m3 v7 hr3 e7 k7 vk7 ht3 hm3
  have hS' : S - 5440#64 = s0.sp - 5520#64 := by rw [← hS]; bv_omega
  rw [hS'] at hm3
  refine done_any (sm := s2) hS e0 e1 e3 e4 e6 hav hv0 (Entails.refl _) s3 r7 ps7 m3 v7 hr3 ht3 k7 vk7 ?_
  have h1 := Satisfies.mono (sepConj_mono (put_ent hc2 (aadPre_post _ _ _) (argPre_post _ _ _ _ _))
      (sepConj_mono (bytes_entails_memRegion' tag g.tagBuf.length (by simp [zeros]))
        (sepConj_mono (bytes_entails_memRegion' lp 8 (by simp [zeros])) (Entails.refl _)))) (Satisfies.of_eq hm3 (by ac_rfl) : m3 ⊨
    (ZPost (outRegions g.vs) ∗ (Rc ∗ libAfter repC env .create o [] [] s1 s2 ∗ Lent env.pl ∗
      W (bytesIn x.ro ctx x.c) ∗ W (wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length]) ∗
      W (arraysPre g.roI g.roA iv av g.vs g.as) ∗
      W (aadPre s0 (g.sealRegions (tag, g.tagBuf.length)) g.as) ∗
      W (argPre g.nonceAt s0 (g.sealRegions (tag, g.tagBuf.length)) np g.nonce) ∗ R)) ∗
    (tag ↦ₛ zeros g.tagBuf.length) ∗ (lp ↦ₛ zeros 8) ∗ memRegion (s0.sp - 5520#64) 5520)
  have h2 := sat_sep_mono (Satisfies.of_eq h1 (by ac_rfl) : m3 ⊨
    (libAfter repC env .create o [] [] s1 s2 ∗ g.iovecsPostAt (zerosLike g.vs)) ∗
    (bytesIn x.ro ctx x.c ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
      arraysPre g.roI g.roA iv av g.vs g.as ∗ aadPost g.as ∗ argPost g.nonceAt np g.nonce ∗
      memRegion tag g.tagBuf.length ∗ memRegion lp 8 ∗ Lent env.pl ∗ R ∗ memRegion (s0.sp - 5520#64) 5520))
    (sepConj_mono libAfter_grow (zeros_any g))
  rw [libAfter_tr (s0 := s1) (s0' := s0) (sf := s2) (sf' := s2) ht rfl] at h2
  exact Satisfies.of_eq h2 (by ac_rfl)

/-- The memory after a failed method call, cut for the zeroing path. -/
theorem meth_mem {m : Memory} {S tag lp : BitVec 64} {tl : Nat} {zs : List (BitVec 64 × Nat)}
    {Cx Ar Ap Np Io Lp Le Sv Wd R Rc : SepProp} {ws : List (BitVec 64)}
    (hc : Io ⊢ ZPre zs ∗ Rc) (hws : ws.length = 2)
    (h : m ⊨ (Cx ∗ Ar ∗ Ap ∗ Np ∗ (Io ∗ memRegion tag tl ∗ memRegion lp 8 ∗ Lp)) ∗ wordsAt S ws ∗
      memRegion (S - 5440#64) 5440 ∗ Le ∗ (Sv ∗ Wd ∗ R)) :
    m ⊨ ZPre zs ∗ ZT S tag lp tl ∗ Sv ∗ memRegion S 16 ∗ memRegion (S - 5440#64) 1344 ∗
      (Rc ∗ Lp ∗ Le ∗ Cx ∗ Ar ∗ Ap ∗ Np ∗ Wd ∗ R) := by
  have h1 := sat_sep_mono (Satisfies.of_eq h (by ac_rfl) : m ⊨ Io ∗ (memRegion tag tl ∗ memRegion lp 8 ∗
    Cx ∗ Ar ∗ Ap ∗ Np ∗ Lp ∗ wordsAt S ws ∗ memRegion (S - 5440#64) 5440 ∗ Le ∗ Sv ∗ Wd ∗ R)) hc
  have h4 := sat_sep_mono (Satisfies.of_eq h1 (by ac_rfl) : m ⊨ wordsAt S ws ∗ (memRegion lp 8 ∗
    memRegion tag tl ∗ ZPre zs ∗ Rc ∗ Cx ∗ Ar ∗ Ap ∗ Np ∗ Lp ∗
      memRegion (S - 5440#64) 5440 ∗ Le ∗ Sv ∗ Wd ∗ R)) (words_region' S ws)
  rw [hws] at h4
  have h5 := sat_split (a := S - 5440#64) 1344 4096 (by omega)
    (Satisfies.of_eq h4 (by ac_rfl) : m ⊨ memRegion (S - 5440#64) (1344 + 4096) ∗
      (memRegion S (8 * 2) ∗ memRegion lp 8 ∗ memRegion tag tl ∗ ZPre zs ∗ Rc ∗ Cx ∗ Ar ∗ Ap ∗ Np ∗
        Lp ∗ Le ∗ Sv ∗ Wd ∗ R))
  rw [show S - 5440#64 + BitVec.ofNat 64 1344 = S - 4096#64 by bv_omega] at h5
  unfold ZT
  exact Satisfies.of_eq h5 (by ac_rfl)

theorem meth_ent {zs : List (BitVec 64 × Nat)} {Rc Lp Le Cx Ar Ap Np Wd R Io' : SepProp}
    (hc : Rc ∗ ZPost zs ⊢ Io') :
    ZPost zs ∗ (Rc ∗ Lp ∗ Le ∗ Cx ∗ Ar ∗ Ap ∗ Np ∗ Wd ∗ R) ⊢
      Cx ∗ Wd ∗ Ar ∗ Ap ∗ Np ∗ Io' ∗ Lp ∗ Le ∗ R := by
  refine Entails.trans (Entails.of_eq (by ac_rfl : ZPost zs ∗ (Rc ∗ Lp ∗ Le ∗ Cx ∗ Ar ∗ Ap ∗ Np ∗
    Wd ∗ R) = (Rc ∗ ZPost zs) ∗ (Cx ∗ Wd ∗ Ar ∗ Ap ∗ Np ∗ Lp ∗ Le ∗ R))) ?_
  exact Entails.trans (sepConj_mono hc (Entails.refl _)) (Entails.of_eq (by ac_rfl))

/-- The memory after a successful method call. -/
theorem meth_mem_ok {m : Memory} {S : BitVec 64} {Cx Ar Ap Np IoP TgP LpP Lib Le Sv Wd R : SepProp}
    {ws : List (BitVec 64)} (hws : ws.length = 2)
    (h : m ⊨ (Cx ∗ Ar ∗ Ap ∗ Np ∗ (IoP ∗ TgP ∗ LpP ∗ Lib)) ∗ wordsAt S ws ∗
      memRegion (S - 5440#64) 5440 ∗ Le ∗ (Sv ∗ Wd ∗ R)) :
    m ⊨ Sv ∗ memRegion S 16 ∗ memRegion (S - 5440#64) 5440 ∗
      (Cx ∗ Ar ∗ Ap ∗ Np ∗ IoP ∗ TgP ∗ LpP ∗ Lib ∗ Le ∗ Wd ∗ R) := by
  have h4 := sat_sep_mono (Satisfies.of_eq h (by ac_rfl) : m ⊨ wordsAt S ws ∗ (Cx ∗ Ar ∗ Ap ∗ Np ∗
    IoP ∗ TgP ∗ LpP ∗ Lib ∗ memRegion (S - 5440#64) 5440 ∗ Le ∗ Sv ∗ Wd ∗ R)) (words_region' S ws)
  rw [hws] at h4
  exact Satisfies.of_eq h4 (by ac_rfl)

/-- After the method returned (index 98 on). -/
theorem meth_ret {env : LibEnv} (hE : EnvOk cpu env ex) {k : Kind} {x : CtxG} {g : VecG} {o : TlBlocks}
    {s0 : State} {R : SepProp} {S ctx iv av tag lp np : BitVec 64}
    {r : BitVec 5 → BitVec 64} {v : BitVec 5 → BitVec 128}
    (hnoal : ∀ w ∈ g.vs, w.NoAlias)
    (hS : S + 80#64 = s0.sp) (hal : S &&& 0b1111#64 = 0#64)
    (e0 : s0.readReg64 .x0 = ctx) (e1 : s0.readReg64 .x1 = iv) (e3 : s0.readReg64 .x3 = tag)
    (e4 : s0.readReg64 .x4 = lp) (e6 : s0.readReg64 .x6 = np) (hav : s0.mem.read64 s0.sp = av)
    (hv0 : VK v s0.vregs.regs) (hvf : ∀ w ∈ g.vs, VF w) (hn24 : 24 * g.vs.length < 2 ^ 64)
    (htl : g.tagBuf.length < 2 ^ 64)
    (r22 : r 22#5 = BitVec.ofNat 64 g.vs.length) (r23 : r 23#5 = iv)
    (r24 : r 24#5 = BitVec.ofNat 64 (24 * g.vs.length))
    (r19 : r 19#5 = lp) (r20 : r 20#5 = BitVec.ofNat 64 g.tagBuf.length) (r21 : r 21#5 = tag)
    (r25 : ∀ k : BitVec 5, 25 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (RR : BitVec 5 → BitVec 64) (hkeep : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → RR j = r j)
    (h30 : RR 30#5 = A env.pl 7140) (sf : State) (hret : Ret (P env.pl ex) RR S v sf)
    (hpost : sf.mem ⊨ MPost env x g o ctx iv av tag lp np s0 sf ∗
      wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (S - 5440#64) 5440 ∗ Lent env.pl ∗
      (Saved S s0.regs.regs ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ R)) :
    Reach cpu (P env.pl ex) sf (Outcome env.pl (sealvCoreSpec k cpu env) (x, g, o) R s0) := by
  have hP := placeable hE
  refine Reach.congr (mkS_of_ret hret h30) ?_
  have kk : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → sf.regs.regs j = r j :=
    fun j a b => (hret.kept j a b).trans (hkeep j a b)
  have hvk : VK sf.vregs.regs s0.vregs.regs := VK.trans (VK.of_ret hret) hv0
  simp only [MPost, MRes] at hpost
  have hS' : S - 5440#64 = s0.sp - 5520#64 := by rw [← hS]; bv_omega
  by_cases h0 : (sf.regs.regs 0#5).truncate 32 = 0#32
  · obtain ⟨Rc, hc1, hc2⟩ := cut_any g hnoal
    have hm2 := meth_mem (ws := [av, BitVec.ofNat 64 g.as.length]) hc1 rfl hpost
    have hzl := outRegions_length g.vs
    refine tail_cbz hP hret.running hret.code h0 ?_
    refine tail_err hE (r0 := sf.regs.regs) (v0 := sf.vregs.regs) hS hal htl (by rw [hzl]; omega)
      (zlen_of hvf) ?_ (by rw [kk _ (by decide) (by decide), r19])
      (by rw [kk _ (by decide) (by decide), r20]) (by rw [kk _ (by decide) (by decide), r21])
      (fun j a b => (kk j (by omega) (by omega)).trans (r25 j a b)) hret.running hret.code
      (by rw [kk _ (by decide) (by decide), r22, hzl]) (by rw [kk _ (by decide) (by decide), r23])
      (by rw [kk _ (by decide) (by decide), r24, hzl]) (KR.refl _) (VK.refl _) hm2 ?_
    · exact zreads_of hvf fun M X h => (ar_read (Satisfies.of_eq h (by ac_rfl) :
        M ⊨ arraysPre g.roI g.roA iv av g.vs g.as ∗ (X ∗ Rc ∗ libAfter repC env .grow o [] [] s0 sf ∗
          Lent env.pl ∗ bytesIn x.ro ctx x.c ∗ aadPost g.as ∗ argPost g.nonceAt np g.nonce ∗
          wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ R))).1
    · intro s3 r7 ps7 m3 v7 hr3 e7 k7 vk7 ht3 hm3
      rw [hS'] at hm3
      refine done_any (sm := sf) hS e0 e1 e3 e4 e6 hav hvk (Entails.refl _) s3 r7 ps7 m3 v7 hr3 ht3 k7 vk7 ?_
      have h1 := Satisfies.mono (sepConj_mono (meth_ent hc2)
          (sepConj_mono (bytes_entails_memRegion' tag g.tagBuf.length (by simp [zeros]))
            (sepConj_mono (bytes_entails_memRegion' lp 8 (by simp [zeros])) (Entails.refl _)))) (Satisfies.of_eq hm3 (by ac_rfl) : m3 ⊨
        (ZPost (outRegions g.vs) ∗ (Rc ∗ libAfter repC env .grow o [] [] s0 sf ∗ Lent env.pl ∗
          bytesIn x.ro ctx x.c ∗ arraysPre g.roI g.roA iv av g.vs g.as ∗ aadPost g.as ∗
          argPost g.nonceAt np g.nonce ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ R)) ∗
        (tag ↦ₛ zeros g.tagBuf.length) ∗ (lp ↦ₛ zeros 8) ∗ memRegion (s0.sp - 5520#64) 5520)
      exact Satisfies.of_eq h1 (by ac_rfl)
  · have hmok := meth_mem_ok (S := S) (ws := [av, BitVec.ofNat 64 g.as.length])
      (Cx := bytesIn x.ro ctx x.c) (Ar := arraysPre g.roI g.roA iv av g.vs g.as) (Ap := aadPost g.as)
      (Np := argPost g.nonceAt np g.nonce) (IoP := iovecsAnyAt g) (TgP := memRegion tag g.tagBuf.length)
      (LpP := memRegion lp 8) (Lib := libAfter repC env .grow o [] [] s0 sf) (Le := Lent env.pl)
      (Sv := Saved S s0.regs.regs) (Wd := wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length]) (R := R)
      rfl hpost
    refine tail_ok hP hret.running hret.code hal h0 hmok ?_ ?_
    · intro j a b
      rw [kk j (by omega) (by omega)]
      exact r25 j a b
    · intro r7 e7 k7
      rw [hS]
      have hA := saved_region hmok
      have hB := sat_merge (a := S - 5440#64) (b := S) (n := 5440) (k := 80) (by bv_omega)
        (by omega) (by omega) (Satisfies.of_eq hA (by ac_rfl) : sf.mem ⊨ memRegion (S - 5440#64) 5440 ∗
          memRegion S 80 ∗ (bytesIn x.ro ctx x.c ∗ arraysPre g.roI g.roA iv av g.vs g.as ∗ aadPost g.as ∗
            argPost g.nonceAt np g.nonce ∗ iovecsAnyAt g ∗ memRegion tag g.tagBuf.length ∗
            memRegion lp 8 ∗ libAfter repC env .grow o [] [] s0 sf ∗ Lent env.pl ∗
            wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ R))
      rw [hS', show 5440 + 80 = 5520 from rfl] at hB
      exact done_any (sm := sf) hS e0 e1 e3 e4 e6 hav hvk (Entails.refl _) sf r7 sf.pstate sf.mem sf.vregs.regs
        hret.running rfl k7 (VK.refl _) (Satisfies.of_eq hB (by ac_rfl))

/-! # Part A: `sealvCoreSpec`

The prologue, the two `IsValid` loops (`CIPHER_R_TOO_LARGE` on overflow), the alias loop
(`CIPHER_R_OUTPUT_ALIASES_INPUT`), the method dispatch, then the paths of `PartA_Paths`. -/
theorem nm_mid (k : BitVec 5) (L : List (BitVec 5)) (h : ∀ x ∈ L, 8 ≤ x.toNat ∧ x.toNat < 16)
    (hk : k.toNat < 8 ∨ 16 ≤ k.toNat) : k ∉ L := by
  intro hm
  have := h k hm
  omega

theorem nm_of (k : BitVec 5) (L : List (BitVec 5)) (P : Nat → Prop)
    (h : ∀ x ∈ L, ¬ P x.toNat) (hk : P k.toNat) : k ∉ L := fun hm => h k hm hk

theorem core_reads {m : Memory} {Sv M16 Fr Cx Io Ad Tg Lc Nc Lib Le R : SepProp} {roI roA : Bool}
    {iv av sp : BitVec 64} {ws : List (BitVec 64)} {vs : List IoBuf} {as : List AadChunk}
    (h : m ⊨ Sv ∗ M16 ∗ Fr ∗ W Cx ∗ W (wordsAt sp ws) ∗ W (arraysPre roI roA iv av vs as) ∗ W Io ∗
      W Ad ∗ W Tg ∗ W Lc ∗ W Nc ∗ W Lib ∗ Le ∗ R) :
    Readable m sp (ws.flatMap fun v => leN 8 v.toNat) ∧ Readable m iv (vs.flatMap (·.iovecBytes)) ∧
      Readable m av (as.flatMap (·.ivecBytes)) := by
  have h1 := B.unwithin (Satisfies.of_eq h (by ac_rfl) : m ⊨ W (wordsAt sp ws) ∗ (Sv ∗ M16 ∗ Fr ∗
    W Cx ∗ W (arraysPre roI roA iv av vs as) ∗ W Io ∗ W Ad ∗ W Tg ∗ W Lc ∗ W Nc ∗ W Lib ∗ Le ∗ R))
  have h2 := B.unwithin (Satisfies.of_eq h (by ac_rfl) : m ⊨ W (arraysPre roI roA iv av vs as) ∗
    (Sv ∗ M16 ∗ Fr ∗ W Cx ∗ W (wordsAt sp ws) ∗ W Io ∗ W Ad ∗ W Tg ∗ W Lc ∗ W Nc ∗ W Lib ∗ Le ∗ R))
  exact ⟨readable_of_rw h1, ar_read h2⟩

theorem core_err_mem {m : Memory} {S : BitVec 64} {Sv Cx Wd Ar Io Ad Tg Lc Nc Lib Le R : SepProp}
    (h : m ⊨ Sv ∗ memRegion S 16 ∗ memRegion (S - 5440#64) 5440 ∗ W Cx ∗ W Wd ∗ W Ar ∗ W Io ∗
      W Ad ∗ W Tg ∗ W Lc ∗ W Nc ∗ W Lib ∗ Le ∗ R) :
    m ⊨ Lib ∗ memRegion (S - 4256#64) 4256 ∗ Le ∗ (Sv ∗ memRegion S 16 ∗
      memRegion (S - 5440#64) 1184 ∗ W Cx ∗ W Wd ∗ W Ar ∗ W Io ∗ W Ad ∗ W Tg ∗ W Lc ∗ W Nc ∗ R) := by
  have h1 := B.unwithin (Satisfies.of_eq h (by ac_rfl) : m ⊨ W Lib ∗ (Sv ∗ memRegion S 16 ∗
    memRegion (S - 5440#64) 5440 ∗ W Cx ∗ W Wd ∗ W Ar ∗ W Io ∗ W Ad ∗ W Tg ∗ W Lc ∗ W Nc ∗ Le ∗ R))
  have h2 := sat_split (a := S - 5440#64) 1184 4256 (by omega)
    (Satisfies.of_eq h1 (by ac_rfl) : m ⊨ memRegion (S - 5440#64) (1184 + 4256) ∗ (Lib ∗ Sv ∗
      memRegion S 16 ∗ W Cx ∗ W Wd ∗ W Ar ∗ W Io ∗ W Ad ∗ W Tg ∗ W Lc ∗ W Nc ∗ Le ∗ R))
  rw [show S - 5440#64 + BitVec.ofNat 64 1184 = S - 4256#64 by bv_omega] at h2
  exact Satisfies.of_eq h2 (by ac_rfl)

theorem core_meth_mem {m : Memory} {S : BitVec 64} {Sv Cx Wd Ar Io Ad Tg Lc Nc Lib Le R : SepProp}
    (h : m ⊨ Sv ∗ memRegion S 16 ∗ memRegion (S - 5440#64) 5440 ∗ W Cx ∗ W Wd ∗ W Ar ∗ W Io ∗
      W Ad ∗ W Tg ∗ W Lc ∗ W Nc ∗ W Lib ∗ Le ∗ R) :
    m ⊨ (W Cx ∗ W Ar ∗ W Io ∗ W Ad ∗ W Tg ∗ W Lc ∗ W Nc ∗ W Lib) ∗ memRegion S 16 ∗
      memRegion (S - 5440#64) 5440 ∗ Le ∗ (Sv ∗ Wd ∗ R) := by
  have h1 := B.unwithin (Satisfies.of_eq h (by ac_rfl) : m ⊨ W Wd ∗ (Sv ∗ memRegion S 16 ∗
    memRegion (S - 5440#64) 5440 ∗ W Cx ∗ W Ar ∗ W Io ∗ W Ad ∗ W Tg ∗ W Lc ∗ W Nc ∗ W Lib ∗ Le ∗ R))
  exact Satisfies.of_eq h1 (by simp only [W]; ac_rfl)

theorem sat_R11 {m : Memory} {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 R : SepProp}
    (h : m ⊨ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ R) : m ⊨ R :=
  sat_right (sat_right (sat_right (sat_right (sat_right (sat_right (sat_right (sat_right
    (sat_right (sat_right (sat_right h))))))))))

/-- From index 13 (offset 6800), after the prologue. -/
theorem core_run {env : LibEnv} (hE : EnvOk cpu env ex) (k : Kind) (x : CtxG) (g : VecG) (o : TlBlocks)
    (s0 : State) (R : SepProp) {S ctx iv av tag lp np : BitVec 64} {s1 : State} (ht : s1.trace = s0.trace)
    (hrun : s1.status = .Running) {m : Memory} (hC : (P env.pl ex).CodeLoaded m)
    {r : BitVec 5 → BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    (hS : S + 80#64 = s0.sp) (hal : S &&& 0b1111#64 = 0#64)
    (hrng : (S - 5440#64).toNat + 5456 ≤ 2 ^ 48) (hbl : B.Bnd (Lent env.pl))
    (e0 : s0.readReg64 .x0 = ctx) (e1 : s0.readReg64 .x1 = iv) (e3 : s0.readReg64 .x3 = tag)
    (e4 : s0.readReg64 .x4 = lp) (e6 : s0.readReg64 .x6 = np) (hav : s0.mem.read64 s0.sp = av)
    (hv0 : VK v s0.vregs.regs)
    (hctx : CtxOk env.pl k x.key x.tl x.c) (hsh : g.SealInsideShape) (hlc : g.lenCell.length = 8)
    (hvf : ∀ w ∈ g.vs, VF w)
    (hal2 : (g.vs.map ev).any AliasB = g.vs.any (fun w => decide (w.mode = .overlap)))
    (haad : ∀ a ∈ g.as, a.bytes.length < 2 ^ 64)
    (hn24 : 24 * g.vs.length < 2 ^ 64) (hn16 : 16 * g.as.length < 2 ^ 64)
    (htl : g.tagBuf.length < 2 ^ 64)
    (hd0 : ∃ F0 : SepProp, s0.mem ⊨ (g.iovecsPreAt s0 ∗ (tag ↦ₛ g.tagBuf)) ∗ F0)
    (p0 : r 0#5 = ctx) (p2 : r 2#5 = BitVec.ofNat 64 g.vs.length) (p6 : r 6#5 = np) (p7 : (r 7#5).toNat = g.nonce.length)
    (p19 : r 19#5 = lp) (p20 : r 20#5 = BitVec.ofNat 64 g.tagBuf.length) (p21 : r 21#5 = tag)
    (p22 : r 22#5 = BitVec.ofNat 64 g.vs.length) (p23 : r 23#5 = iv)
    (p24 : r 24#5 = BitVec.ofNat 64 (24 * g.vs.length)) (p29 : r 29#5 = S + 16#64)
    (p25 : ∀ k : BitVec 5, 25 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hm : m ⊨ Saved S s0.regs.regs ∗ memRegion S 16 ∗ memRegion (S - 5440#64) 5440 ∗
      W (bytesIn x.ro ctx x.c) ∗ W (wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length]) ∗
      W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (g.iovecsPreAt s0) ∗
      W (aadPre s0 (g.sealRegions (tag, g.tagBuf.length)) g.as) ∗ W (tag ↦ₛ g.tagBuf) ∗
      W (lp ↦ₛ g.lenCell) ∗
      W (argPre g.nonceAt s0 (g.sealRegions (tag, g.tagBuf.length)) np g.nonce) ∗
      W (libState repC env o (allocLog s0.trace)) ∗ Lent env.pl ∗ R) :
    Reach cpu (P env.pl ex) (St env.pl s1 6800 r S ps m v)
      (Outcome env.pl (sealvCoreSpec k cpu env) (x, g, o) R s0) := by
  have hP := placeable hE
  obtain ⟨hWr, hIr, hAr⟩ := core_reads hm
  have hw2 := words2_read hWr
  have hmE := core_err_mem hm
  -- the failures before the method
  have hput : ∀ (r' : BitVec 5 → BitVec 64),
      (∀ j : BitVec 5, (j.toNat < 8 ∨ 16 ≤ j.toNat) → r' j = r j) →
      PutK (ex := ex) (cpu := cpu) env o s1 S _ r' v
        (Outcome env.pl (sealvCoreSpec k cpu env) (x, g, o) R s0) :=
    fun r' E => put_path hE ht hS hal e0 e1 e3 e4 e6 hav hv0 hvf hn24 htl hlc
      (by rw [E 22#5 (by decide), p22]) (by rw [E 23#5 (by decide), p23])
      (by rw [E 24#5 (by decide), p24]) (by rw [E 19#5 (by decide), p19])
      (by rw [E 20#5 (by decide), p20]) (by rw [E 21#5 (by decide), p21])
      (fun j a b => (E j (Or.inr (by omega))).trans (p25 j a b))
  have hoomE : NoRoom env s1 o.missing → ∀ sf : State,
      sf.status = .OutOfMemory → (sf.mem ⊨ Saved S s0.regs.regs ∗ memRegion S 16 ∗
        memRegion (S - 5440#64) 1184 ∗ W (bytesIn x.ro ctx x.c) ∗
        W (wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length]) ∗
        W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (g.iovecsPreAt s0) ∗
        W (aadPre s0 (g.sealRegions (tag, g.tagBuf.length)) g.as) ∗ W (tag ↦ₛ g.tagBuf) ∗
        W (lp ↦ₛ g.lenCell) ∗
        W (argPre g.nonceAt s0 (g.sealRegions (tag, g.tagBuf.length)) np g.nonce) ∗ R) →
      Outcome env.pl (sealvCoreSpec k cpu env) (x, g, o) R s0 sf :=
    fun hq sf hs hG => oom_out (noRoom_tr ht hq) hs (sat_R11 hG)
  have hmE' : m ⊨ libState repC env o (allocLog s1.trace) ∗ memRegion (S - 4256#64) 4256 ∗ Lent env.pl ∗
      (Saved S s0.regs.regs ∗ memRegion S 16 ∗ memRegion (S - 5440#64) 1184 ∗ W (bytesIn x.ro ctx x.c) ∗
        W (wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length]) ∗
        W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (g.iovecsPreAt s0) ∗
        W (aadPre s0 (g.sealRegions (tag, g.tagBuf.length)) g.as) ∗ W (tag ↦ₛ g.tagBuf) ∗
        W (lp ↦ₛ g.lenCell) ∗
        W (argPre g.nonceAt s0 (g.sealRegions (tag, g.tagBuf.length)) np g.nonce) ∗ R) := by
    rw [ht]; exact hmE
  -- `IsValid(iovecs)`
  have hlen1 : (g.vs.map (·.x.length)).length = g.vs.length := List.length_map _
  refine Reach.trans (valid1 hP hrun hC iv (g.vs.map (·.x.length)) ?_ ?_ (by rw [hlen1]; omega)
    (by rw [p2, hlen1]) p23 (by rw [p24, hlen1])) ?_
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
    exact err_large hE o hrun hC hal hmE' (hput r2 E2) hoomE
  rw [if_pos hs1]
  -- `IsValid(aadvecs)`
  have a29 : r2 29#5 + 0x40#64 = s0.sp + BitVec.ofNat 64 0 := by
    rw [E2 29#5 (by decide), p29, ← hS]; bv_omega
  have a29' : r2 29#5 + 0x40#64 + 8#64 = s0.sp + BitVec.ofNat 64 8 := by
    rw [a29, BitVec.add_assoc]; rfl
  have hlen2 : (g.as.map (·.bytes.length)).length = g.as.length := List.length_map _
  refine Reach.trans (valid2 hP hrun hC av (g.as.map (·.bytes.length)) ?_ ?_ (by rw [hlen2]; omega)
    (by rw [a29]; exact hw2.1) (by rw [a29']; exact hw2.2.2.1) (by rw [a29]; exact hw2.2.1)
    (by rw [a29', hlen2]; exact hw2.2.2.2)) ?_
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
    rw [k3 j (nm_mid j _ (by decide) hj), upd_ne _ _ (by rintro rfl; simp at hj),
      upd_ne _ _ (by rintro rfl; simp at hj), E2 j hj]
  have r38 : r3 8#5 = av := by rw [k3 8#5 (by decide)]; simp [upd]
  have r39 : r3 9#5 = BitVec.ofNat 64 g.as.length := by
    rw [k3 9#5 (by decide)]; simp [upd]
  by_cases hs2 : (g.as.map (·.bytes.length)).sum < 2 ^ 64
  swap
  · rw [if_neg hs2]
    exact err_large hE o hrun hC hal hmE' (hput r3 E3) hoomE
  rw [if_pos hs2]
  have hsz : g.Sized := ⟨by rw [inputs_length]; exact hs1, by rw [aadOf_length]; exact hs2⟩
  -- the alias loop
  have hlen3 : (g.vs.map ev).length = g.vs.length := List.length_map _
  refine Reach.trans (aliasChk hP hrun hC iv (g.vs.map ev) ?_ (by rw [hlen3]; omega)
    (by rw [E3 22#5 (by decide), p22, hlen3]) (by rw [E3 23#5 (by decide), p23])) ?_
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
    exact err_alias hE o hrun hC hal hmE' (hput r4 E4) hoomE
  rw [if_neg ho]
  have hno : g.vs.any (fun w => decide (w.mode = .overlap)) = false := by simpa using ho
  have hnoal : ∀ w ∈ g.vs, w.NoAlias := by
    intro w hw h
    have := List.any_eq_false.mp hno w hw
    simp [h] at this
  -- the method
  refine dispatch hE k x g o s0 ht hrun hC hal hrng hbl hctx hnoal hsh hsz hlc
    (by rw [E4 0#5 (by decide), p0]) (by rw [E4 23#5 (by decide), p23])
    (by rw [E4 22#5 (by decide), p22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    (by rw [E4 21#5 (by decide), p21])
    (by rw [E4 20#5 (by decide), p20, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htl])
    (by rw [E4 19#5 (by decide), p19]) (by rw [E4 6#5 (by decide), p6])
    (by rw [E4 7#5 (by decide), p7]) (by rw [k4 8#5 (by decide), r38])
    (by rw [k4 9#5 (by decide), r39]) hd0 (core_meth_mem hm) ?_ ?_
  · intro RR hkeep h30 sf hret hpost
    exact meth_ret hE hnoal hS hal e0 e1 e3 e4 e6 hav hv0 hvf hn24 htl
      (by rw [E4 22#5 (by decide), p22]) (by rw [E4 23#5 (by decide), p23])
      (by rw [E4 24#5 (by decide), p24]) (by rw [E4 19#5 (by decide), p19])
      (by rw [E4 20#5 (by decide), p20]) (by rw [E4 21#5 (by decide), p21])
      (fun j a b => (E4 j (Or.inr (by omega))).trans (p25 j a b)) RR hkeep h30 sf hret hpost
  · intro hq sf hs hG
    exact oom_out hq hs (sat_right (sat_right hG))

theorem sat_swap {m : Memory} {A B C : SepProp} (h : m ⊨ A ∗ B ∗ C) : m ⊨ B ∗ A ∗ C :=
  Satisfies.of_eq h (by ac_rfl)

theorem picks {m : Memory} {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 R : SepProp}
    (h : m ⊨ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ R) :
    (∃ F, m ⊨ A2 ∗ F) ∧ (∃ F, m ⊨ A3 ∗ F) ∧ (∃ F, m ⊨ A4 ∗ F) ∧ (∃ F, m ⊨ A5 ∗ F) ∧
      (∃ F, m ⊨ A6 ∗ F) ∧ (∃ F, m ⊨ A10 ∗ F) ∧ (∃ F, m ⊨ A11 ∗ F) ∧ (∃ F, m ⊨ (A4 ∗ A6) ∗ F) :=
  ⟨⟨_, Satisfies.of_eq h (by ac_rfl : _ = A2 ∗ (A1 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ R))⟩,
   ⟨_, Satisfies.of_eq h (by ac_rfl : _ = A3 ∗ (A1 ∗ A2 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ R))⟩,
   ⟨_, Satisfies.of_eq h (by ac_rfl : _ = A4 ∗ (A1 ∗ A2 ∗ A3 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ R))⟩,
   ⟨_, Satisfies.of_eq h (by ac_rfl : _ = A5 ∗ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ R))⟩,
   ⟨_, Satisfies.of_eq h (by ac_rfl : _ = A6 ∗ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ R))⟩,
   ⟨_, Satisfies.of_eq h (by ac_rfl : _ = A10 ∗ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A11 ∗ R))⟩,
   ⟨_, Satisfies.of_eq h (by ac_rfl : _ = A11 ∗ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ R))⟩,
   ⟨_, Satisfies.of_eq h (by ac_rfl : _ = (A4 ∗ A6) ∗ (A1 ∗ A2 ∗ A3 ∗ A5 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ R))⟩⟩

theorem front_mem {m : Memory} {A1 A2 A3 A4 A5 A6 A7 A8 A9 Fr Le R : SepProp}
    (h : m ⊨ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ W Fr ∗ W Le ∗ R) :
    m ⊨ Fr ∗ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ Le ∗ R := by
  have h1 := B.unwithin (Satisfies.of_eq h (by ac_rfl) : m ⊨ W Fr ∗ (W Le ∗ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗
    A6 ∗ A7 ∗ A8 ∗ A9 ∗ R))
  have h2 := B.unwithin (Satisfies.of_eq h1 (by ac_rfl) : m ⊨ W Le ∗ (Fr ∗ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗
    A6 ∗ A7 ∗ A8 ∗ A9 ∗ R))
  exact Satisfies.of_eq h2 (by ac_rfl)

theorem sealvCore_ok' (k : Kind) : internalOk "EVP_AEAD_CTX_sealv" (sealvCoreSpec k) := by
  refine internalOk_of 0x1a5c look_sealv mem_sealv (codeOk_of' fun cpu env ex xg R s0 hE hw => ?_)
  obtain ⟨x, g, o⟩ := xg
  obtain ⟨hEnv, hpc, hrun, -, hal, hCL⟩ := hE
  have hP := placeable hEnv
  refine Reach.congr (start hpc).symm ?_
  have hfr : fr "EVP_AEAD_CTX_sealv" = 5520 := rfl
  simp only [sealvCoreSpec, Spec.allowOomWhen, hfr, frame, stackFrame] at hw
  obtain ⟨⟨hctx, hx2, hx5, hlc, hx7, hsh⟩, av, hm0⟩ := unpack hw
  generalize e0 : s0.readReg64 .x0 = ctx at hm0
  generalize e1 : s0.readReg64 .x1 = iv at hm0
  generalize e3 : s0.readReg64 .x3 = tag at hm0
  generalize e4 : s0.readReg64 .x4 = lp at hm0
  generalize e6 : s0.readReg64 .x6 = np at hm0
  obtain ⟨⟨F1, hWd⟩, ⟨F2, hAr⟩, ⟨F3, hIo⟩, ⟨F4, hAd⟩, ⟨F5, hTg⟩, ⟨F6, hFr⟩, ⟨F7, hLe⟩, ⟨F8, hIT⟩⟩ :=
    picks hm0
  obtain ⟨hvf, hal2⟩ := WImp.sat (pre_facts g s0) hIo
  have htr : 0 < g.tagBuf.length → UserSpace.Range tag g.tagBuf.length := fun h => B.rng_bytes hTg h
  have hrs : ∀ q ∈ g.sealRegions (tag, g.tagBuf.length), 0 < q.2 → UserSpace.Range q.1 q.2 := by
    intro q hq h0
    rcases mem_sealRegions hq with rfl | ⟨w, hw', rfl⟩ | ⟨w, hw', ht, rfl⟩
    · exact htr h0
    · exact (hvf w hw').2 h0
    · exact range_merge ht (hvf w hw').2 htr h0
  have haad := WImp.sat (aad_len s0 _ hrs g.as) hAd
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
  have hav : s0.mem.read64 s0.sp = av := by
    have := (words2_read (readable_of_rw (B.unwithin hWd))).2.1
    rwa [BitVec.add_zero] at this
  have hd0 : ∃ F0 : SepProp, s0.mem ⊨ (g.iovecsPreAt s0 ∗ (tag ↦ₛ g.tagBuf)) ∗ F0 :=
    ⟨_, B.unwithin (sat_sep_mono hIT (Arm.within_merge _ _))⟩
  have hx2r : s0.readReg64 .x2 = s0.regs.regs 2#5 := rfl
  have hx5r : s0.readReg64 .x5 = s0.regs.regs 5#5 := rfl
  have hx7r : s0.readReg64 .x7 = s0.regs.regs 7#5 := rfl
  rw [hx2r] at hx2
  rw [hx5r] at hx5
  rw [hx7r] at hx7
  have htl : g.tagBuf.length < 2 ^ 64 := by rw [← hx5]; exact BitVec.isLt _
  have hx2' : s0.regs.regs 2#5 = BitVec.ofNat 64 g.vs.length := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hx2
  have hx5' : s0.regs.regs 5#5 = BitVec.ofNat 64 g.tagBuf.length := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htl]; exact hx5
  -- the frame
  have hm1 := front_mem hm0
  have hm2 := sat_split (a := s0.sp - 5520#64) 5440 80 (by omega)
    (hm1 : s0.mem ⊨ memRegion (s0.sp - 5520#64) (5440 + 80) ∗ _)
  rw [show s0.sp - 5520#64 + BitVec.ofNat 64 5440 = s0.sp - 80#64 by bv_omega] at hm2
  refine prologue hP hrun hCL hal (sat_swap hm2) (fun m1 r1 hC1 hm6 pr => ?_)
  obtain ⟨p23, p22, p21, p24, p20, p19, p29, pk⟩ := pr
  have halS := align_sub s0.sp 80 (by decide) (by decide) hal
  have hS : s0.sp - 80#64 + 80#64 = s0.sp := by bv_omega
  have hF' : s0.sp - 5520#64 = s0.sp - 80#64 - 5440#64 := by bv_omega
  have hrng : (s0.sp - 80#64 - 5440#64).toNat + 5456 ≤ 2 ^ 48 := by rw [← hF']; omega
  rw [hF'] at hm6
  generalize hSg : s0.sp - 80#64 = S at hm6 hS halS p29 hrng ⊢
  exact core_run hEnv k x g o s0 R rfl hrun hC1 hS halS hrng hbl e0 e1 e3 e4 e6 hav (VK.refl _) hctx hsh
    hlc hvf hal2 haad hn24 hn16 htl hd0 (by rw [pk 0#5 (by decide), ← e0]; rfl)
    (by rw [pk 2#5 (by decide), hx2']) (by rw [pk 6#5 (by decide), ← e6]; rfl)
    (by rw [pk 7#5 (by decide)]; exact hx7) (by rw [p19, ← e4]; rfl) (by rw [p20, hx5'])
    (by rw [p21, ← e3]; rfl) (by rw [p22, hx2']) (by rw [p23, ← e1]; rfl)
    (by rw [p24, hx2]) p29
    (fun j a b => pk j (nm_of j _ (fun t => 25 ≤ t ∧ t < 29) (by decide) ⟨a, b⟩)) hm6

end AeadNoLeaksSeal.Seal.PartA
end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartA
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
/-! # Part A: `sealvOverlapSpec`

`EVP_AEAD_CTX_sealv` on one iovec whose input and output overlap: the two `IsValid` checks pass,
the alias check fails, `ERR_put_error(CIPHER_R_OUTPUT_ALIASES_INPUT)`, then the output region and
the tag buffer (both inside the owned buffer) are zeroed and `*out_tag_len := 0`. -/
/-- `UserSpace.within` of the owned buffer, from the entry's `within`. -/
theorem rng_buf {m : Memory} {φ : Prop} {E T L R : SepProp} {a : BitVec 64} {bs : List (BitVec 8)}
    (h : m ⊨ UserSpace.within ((⌜φ⌝ ∗ E ∗ (a ↦ₛ bs) ∗ T) ∗ L) ∗ R) (hn : 0 < bs.length) :
    UserSpace.Range a bs.length := by
  have h1 := B.within_split' h
  have h2 := B.within_split' h1
  have h3 := B.within_split' (Satisfies.of_eq h2 (by ac_rfl) : m ⊨ UserSpace.within (E ∗ (a ↦ₛ bs) ∗ T) ∗
    (UserSpace.within ⌜φ⌝ ∗ UserSpace.within L ∗ R))
  have h4 := B.within_split' (Satisfies.of_eq h3 (by ac_rfl) : m ⊨ UserSpace.within ((a ↦ₛ bs) ∗ T) ∗
    (UserSpace.within E ∗ UserSpace.within ⌜φ⌝ ∗ UserSpace.within L ∗ R))
  exact B.rng_bytes h4 hn

theorem not_mem_mid (k : BitVec 5) (L : List (BitVec 5)) (h : ∀ x ∈ L, 8 ≤ x.toNat ∧ x.toNat < 16)
    (hk : k.toNat < 8 ∨ 16 ≤ k.toNat) : k ∉ L := by
  intro hm
  have := h k hm
  omega

theorem not_mem_of (k : BitVec 5) (L : List (BitVec 5)) (P : Nat → Prop)
    (h : ∀ x ∈ L, ¬ P x.toNat) (hk : P k.toNat) : k ∉ L := fun hm => h k hm hk

theorem sealvOverlap_ok' : internalOk "EVP_AEAD_CTX_sealv" sealvOverlapSpec := by
  refine internalOk_of 0x1a5c look_sealv mem_sealv (codeOk_of' fun cpu env ex g R s0 hE hw => ?_)
  obtain ⟨hEnv, hpc, hrun, hpre, hal, hCL⟩ := hE
  have hP := placeable hEnv
  refine Reach.congr (start hpc).symm ?_
  have hfr : fr "EVP_AEAD_CTX_sealv" = 5520 := rfl
  simp only [sealvOverlapSpec, Spec.allowOomWhen, hfr, frame, stackFrame] at hpre hw
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨⟨hx2, hx3, hx5, hnm, hlc, hne, hmeet, hb1, hb2, hb3, hb4⟩, hm⟩ := hpre
  have hn0 : 0 < g.n := by unfold RangesMeet at hmeet; omega
  have hrng := rng_buf hw (by omega)
  unfold UserSpace.Range at hrng
  have hbase := g.base.isLt
  simp only [sepConj_assoc] at hm
  rw [sepExists_sepConj, sat_sepExists] at hm
  obtain ⟨av, hm⟩ := hm
  simp only [sepConj_assoc] at hm
  have hx1 : s0.readReg64 .x1 = s0.regs.regs 1#5 := rfl
  have hx4 : s0.readReg64 .x4 = s0.regs.regs 4#5 := rfl
  have hx2' : s0.readReg64 .x2 = s0.regs.regs 2#5 := rfl
  have hx3' : s0.readReg64 .x3 = s0.regs.regs 3#5 := rfl
  have hx5' : s0.readReg64 .x5 = s0.regs.regs 5#5 := rfl
  rw [hx1, hx4] at hm
  rw [hx2'] at hx2
  rw [hx3'] at hx3
  rw [hx5'] at hx5
  generalize hiv : s0.regs.regs 1#5 = iv at hm
  generalize hlp : s0.regs.regs 4#5 = lp at hm
  -- readers
  have hWr : ∀ (M : Memory) (X : SepProp), (M ⊨ wordsAt s0.sp [av, 1#64] ∗ X) →
      Readable M s0.sp ([av, 1#64].flatMap fun v => leN 8 v.toNat) := fun M X h => readable_of_rw h
  have hIr : ∀ (M : Memory) (X : SepProp), (M ⊨ bytesIn g.roI iv g.iovec ∗ X) →
      Readable M iv g.iovec := fun M X h => readable_of_bytesIn h
  have hVr : ∀ (M : Memory) (X : SepProp), (M ⊨ bytesIn g.roA av g.ivec ∗ X) →
      Readable M av g.ivec := fun M X h => readable_of_bytesIn h
  have hav : s0.mem.read64 s0.sp = av := by
    have := (ov_sread (hWr s0.mem _ hm)).2.1
    rwa [BitVec.add_zero] at this
  -- the buffer cut
  rw [buf_cut g.base g.out g.buf g.n g.m hb2 hb4 hnm (by omega)] at hm
  generalize hT0 : (g.base ↦ₛ g.buf.take (g.out.toNat - g.base.toNat)) = T0 at hm
  generalize hT3 : (((g.out + BitVec.ofNat 64 g.n + BitVec.ofNat 64 (g.m - g.n)) ↦ₛ
    ((g.buf.drop (g.out.toNat - g.base.toNat)).drop g.n).drop (g.m - g.n))) = T3 at hm
  have hm1 := sat_bytes_region (a := g.out) g.n (by simp; omega)
    (Satisfies.of_eq hm (by ac_rfl) : s0.mem ⊨ (g.out ↦ₛ (g.buf.drop (g.out.toNat - g.base.toNat)).take g.n) ∗
      (wordsAt s0.sp [av, 1#64] ∗ bytesIn g.roI iv g.iovec ∗ bytesIn g.roA av g.ivec ∗ T0 ∗
        ((g.out + BitVec.ofNat 64 g.n) ↦ₛ ((g.buf.drop (g.out.toNat - g.base.toNat)).drop g.n).take (g.m - g.n)) ∗
        T3 ∗ (lp ↦ₛ g.lenCell) ∗ libState repC env g.o (allocLog s0.trace) ∗ memRegion (s0.sp - 5520#64) 5520 ∗
        Lent env.pl ∗ R))
  have hm2 := sat_bytes_region (a := g.out + BitVec.ofNat 64 g.n) (g.m - g.n) (by simp; omega)
    (Satisfies.of_eq hm1 (by ac_rfl) : s0.mem ⊨ ((g.out + BitVec.ofNat 64 g.n) ↦ₛ
      ((g.buf.drop (g.out.toNat - g.base.toNat)).drop g.n).take (g.m - g.n)) ∗
      (memRegion g.out g.n ∗ wordsAt s0.sp [av, 1#64] ∗ bytesIn g.roI iv g.iovec ∗
        bytesIn g.roA av g.ivec ∗ T0 ∗ T3 ∗ (lp ↦ₛ g.lenCell) ∗ libState repC env g.o (allocLog s0.trace) ∗
        memRegion (s0.sp - 5520#64) 5520 ∗ Lent env.pl ∗ R))
  have hm3 := sat_bytes_region (a := lp) 8 hlc
    (Satisfies.of_eq hm2 (by ac_rfl) : s0.mem ⊨ (lp ↦ₛ g.lenCell) ∗
      (memRegion (g.out + BitVec.ofNat 64 g.n) (g.m - g.n) ∗ memRegion g.out g.n ∗
        wordsAt s0.sp [av, 1#64] ∗ bytesIn g.roI iv g.iovec ∗
        bytesIn g.roA av g.ivec ∗ T0 ∗ T3 ∗ libState repC env g.o (allocLog s0.trace) ∗
        memRegion (s0.sp - 5520#64) 5520 ∗ Lent env.pl ∗ R))
  -- the frame: 1184 + 4256 + 80 bytes
  have hm4 := sat_split (a := s0.sp - 5520#64) 1184 4336 (by omega)
    (Satisfies.of_eq hm3 (by ac_rfl) : s0.mem ⊨ memRegion (s0.sp - 5520#64) (1184 + 4336) ∗
      (memRegion lp 8 ∗ memRegion (g.out + BitVec.ofNat 64 g.n) (g.m - g.n) ∗ memRegion g.out g.n ∗
        wordsAt s0.sp [av, 1#64] ∗ bytesIn g.roI iv g.iovec ∗
        bytesIn g.roA av g.ivec ∗ T0 ∗ T3 ∗ libState repC env g.o (allocLog s0.trace) ∗ Lent env.pl ∗ R))
  rw [show s0.sp - 5520#64 + BitVec.ofNat 64 1184 = s0.sp - 80#64 - 4256#64 by bv_omega] at hm4
  have hm5 := sat_split (a := s0.sp - 80#64 - 4256#64) 4256 80 (by omega)
    (Satisfies.of_eq hm4 (by ac_rfl) : s0.mem ⊨ memRegion (s0.sp - 80#64 - 4256#64) (4256 + 80) ∗
      (memRegion (s0.sp - 5520#64) 1184 ∗
        memRegion lp 8 ∗ memRegion (g.out + BitVec.ofNat 64 g.n) (g.m - g.n) ∗ memRegion g.out g.n ∗
        wordsAt s0.sp [av, 1#64] ∗ bytesIn g.roI iv g.iovec ∗
        bytesIn g.roA av g.ivec ∗ T0 ∗ T3 ∗ libState repC env g.o (allocLog s0.trace) ∗ Lent env.pl ∗ R))
  rw [show s0.sp - 80#64 - 4256#64 + BitVec.ofNat 64 4256 = s0.sp - 80#64 by bv_omega] at hm5
  generalize hW : wordsAt s0.sp [av, 1#64] = W at hm5 hWr
  generalize hV : bytesIn g.roA av g.ivec = V at hm5 hVr
  generalize hI : bytesIn g.roI iv g.iovec = I at hm5 hIr
  generalize hF1 : memRegion (s0.sp - 5520#64) 1184 = F1 at hm5
  have halS : (s0.sp - 80#64) &&& 0b1111#64 = 0#64 := align_sub s0.sp 80 (by decide) (by decide) hal
  refine prologue hP hrun hCL hal (F := memRegion (s0.sp - 80#64 - 4256#64) 4256 ∗ F1 ∗
      memRegion lp 8 ∗ memRegion (g.out + BitVec.ofNat 64 g.n) (g.m - g.n) ∗ memRegion g.out g.n ∗
      W ∗ I ∗ V ∗ T0 ∗ T3 ∗ libState repC env g.o (allocLog s0.trace) ∗ Lent env.pl ∗ R)
    (Satisfies.of_eq hm5 (by ac_rfl)) (fun m1 r1 hC1 hm6 pr => ?_)
  obtain ⟨p23, p22, p21, p24, p20, p19, p29, pk⟩ := pr
  generalize hS : s0.sp - 80#64 = S at hm6 p29 halS ⊢
  have hS' : S + 80#64 = s0.sp := by rw [← hS]; bv_omega
  generalize hSV : Saved S s0.regs.regs = SV at hm6
  generalize hM16 : memRegion S 16 = M16 at hm6
  have hm7 : m1 ⊨ I ∗ (W ∗ V ∗ SV ∗ M16 ∗ memRegion (S - 4256#64) 4256 ∗ F1 ∗ memRegion lp 8 ∗
      memRegion (g.out + BitVec.ofNat 64 g.n) (g.m - g.n) ∗ memRegion g.out g.n ∗ T0 ∗ T3 ∗
      libState repC env g.o (allocLog s0.trace) ∗ Lent env.pl ∗ R) := Satisfies.of_eq hm6 (by ac_rfl)
  have h2 : s0.regs.regs 2#5 = 1#64 := by
    apply BitVec.eq_of_toNat_eq; rw [hx2]; rfl
  -- the iovec length check
  refine Reach.trans (valid1 hP hrun hC1 iv [g.n] (by intro i hi; simp at hi; subst hi; simp; omega)
    ?_ (by simp) (by rw [pk 2#5 (by decide), h2]; rfl) (by rw [p23, hiv]) (by rw [p24, h2]; rfl)) ?_
  · intro i hi
    simp at hi; subst hi
    have := ov_reads (hIr m1 _ hm7)
    exact ⟨this.2.2.2.2.1, this.2.2.2.2.2⟩
  rintro _ ⟨r2, ps2, rfl, k2⟩
  rw [if_pos (by simp; omega)]
  -- the AAD length check
  have hsr := ov_sread (hWr m1 _ (Satisfies.of_eq hm7 (by ac_rfl) : m1 ⊨ W ∗ (I ∗ V ∗ SV ∗ M16 ∗
      memRegion (S - 4256#64) 4256 ∗ F1 ∗ memRegion lp 8 ∗
      memRegion (g.out + BitVec.ofNat 64 g.n) (g.m - g.n) ∗ memRegion g.out g.n ∗ T0 ∗ T3 ∗
      libState repC env g.o (allocLog s0.trace) ∗ Lent env.pl ∗ R)))
  have har := ov_aread (hVr m1 _ (Satisfies.of_eq hm7 (by ac_rfl) : m1 ⊨ V ∗ (I ∗ W ∗ SV ∗ M16 ∗
      memRegion (S - 4256#64) 4256 ∗ F1 ∗ memRegion lp 8 ∗
      memRegion (g.out + BitVec.ofNat 64 g.n) (g.m - g.n) ∗ memRegion g.out g.n ∗ T0 ∗ T3 ∗
      libState repC env g.o (allocLog s0.trace) ∗ Lent env.pl ∗ R)))
  have a29 : r2 29#5 + 0x40#64 = s0.sp + BitVec.ofNat 64 0 := by
    rw [k2 29#5 (by decide), p29, ← hS]; bv_omega
  have a29' : r2 29#5 + 0x40#64 + 8#64 = s0.sp + BitVec.ofNat 64 8 := by
    rw [a29, BitVec.add_assoc]; rfl
  refine Reach.trans (valid2 hP hrun hC1 av [g.adLen % 2 ^ 64]
    (by intro i hi; simp at hi; subst hi; simp; omega)
    (by intro i hi; simp at hi; subst hi; exact har) (by simp)
    (by rw [a29]; exact hsr.1) (by rw [a29']; exact hsr.2.2.1) (by rw [a29]; exact hsr.2.1)
    (by rw [a29']; exact hsr.2.2.2)) ?_
  rintro _ ⟨r3, ps3, rfl, k3⟩
  rw [if_pos (by simp; omega)]
  -- the alias check
  have hov := ov_reads (hIr m1 _ hm7)
  have e3 : ∀ k : BitVec 5, (k.toNat < 8 ∨ 16 ≤ k.toNat) → r3 k = r1 k := by
    intro k hk
    rw [k3 k (not_mem_mid k _ (by decide) hk), upd_ne _ _ (by rintro rfl; simp at hk),
      upd_ne _ _ (by rintro rfl; simp at hk), k2 k (not_mem_mid k _ (by decide) hk)]
  refine Reach.trans (aliasChk hP hrun hC1 iv [(g.out, g.inp, BitVec.ofNat 64 g.n)] ?_ (by simp)
    (by rw [e3 22#5 (by decide), p22, h2]; rfl) (by rw [e3 23#5 (by decide), p23, hiv])) ?_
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
  -- `ERR_put_error`
  refine err_alias hEnv g.o hrun hC1 halS (G := SV ∗ M16 ∗ F1 ∗ memRegion lp 8 ∗
      memRegion (g.out + BitVec.ofNat 64 g.n) (g.m - g.n) ∗ memRegion g.out g.n ∗ W ∗ I ∗ V ∗ T0 ∗
      T3 ∗ R) (Satisfies.of_eq hm7 (by ac_rfl)) ?_ ?_
  rotate_left
  · intro hq sf hs hG
    refine Or.inr (Or.inr (Or.inr ⟨hs, ?_⟩))
    show sf.mem ⊨ ⌜NoRoom env s0 g.o.missing⌝ ∗ R
    rw [sat_pure_sep]
    exact ⟨hq, sat_left (Satisfies.of_eq hG (by ac_rfl) : sf.mem ⊨ R ∗ (SV ∗ M16 ∗ F1 ∗ memRegion lp 8 ∗
      memRegion (g.out + BitVec.ofNat 64 g.n) (g.m - g.n) ∗ memRegion g.out g.n ∗ W ∗ I ∗ V ∗ T0 ∗
      T3))⟩
  intro s2 r5 ps5 m2 v5 hr2 hC2 hm8 kr e22 e24 vk
  -- the zeroing path
  have hm9 := sat_split (a := S - 4256#64) 160 4096 (by omega)
    (Satisfies.of_eq hm8 (by ac_rfl) : m2 ⊨ memRegion (S - 4256#64) (160 + 4096) ∗
      (libAfter repC env .create g.o [] [] s0 s2 ∗ Lent env.pl ∗ SV ∗ M16 ∗ F1 ∗ memRegion lp 8 ∗
      memRegion (g.out + BitVec.ofNat 64 g.n) (g.m - g.n) ∗ memRegion g.out g.n ∗ W ∗ I ∗ V ∗ T0 ∗
      T3 ∗ R))
  rw [show S - 4256#64 + BitVec.ofNat 64 160 = S - 4096#64 by bv_omega] at hm9
  have r19 : r5 19#5 = lp := by
    rw [kr 19#5 (by decide) (by decide) (by decide) (by decide), e4 19#5 (by decide), p19, hlp]
  have r20 : r5 20#5 = BitVec.ofNat 64 (g.m - g.n) := by
    rw [kr 20#5 (by decide) (by decide) (by decide) (by decide), e4 20#5 (by decide), p20]
    apply BitVec.eq_of_toNat_eq; rw [hx5, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have r21 : r5 21#5 = g.out + BitVec.ofNat 64 g.n := by
    rw [kr 21#5 (by decide) (by decide) (by decide) (by decide), e4 21#5 (by decide), p21, hx3]
  refine zero_all hEnv (S := S) (tag := g.out + BitVec.ofNat 64 g.n) (lp := lp) (iv := iv)
    (tl := g.m - g.n) (zs := [(g.out, g.n)])
    (F := libAfter repC env .create g.o [] [] s0 s2 ∗ memRegion (S - 4256#64) 160 ∗ Lent env.pl ∗
      SV ∗ M16 ∗ F1 ∗ W ∗ I ∗ V ∗ T0 ∗ T3 ∗ R) (r0 := r5) (v0 := v5)
    halS (by omega) (by simp) (by intro i hi; simp at hi; subst hi; simp; omega) ?_ r19 r20 r21 ?_
    rfl hr2 hC2 ?_ ?_ ?_ (KR.refl _) (VK.refl _) ?_
  · intro M X h i hi
    simp at hi; subst hi
    have := ov_reads (hIr M _ (Satisfies.of_eq h (by ac_rfl) : M ⊨ I ∗ (X ∗
      libAfter repC env .create g.o [] [] s0 s2 ∗ memRegion (S - 4256#64) 160 ∗ Lent env.pl ∗
      SV ∗ M16 ∗ F1 ∗ W ∗ V ∗ T0 ∗ T3 ∗ R)))
    exact ⟨this.1, this.2.1, this.2.2.2.2.1, this.2.2.2.2.2⟩
  rotate_left 1
  · rw [e22, e4 22#5 (by decide), p22, h2]; rfl
  · rw [kr 23#5 (by decide) (by decide) (by decide) (by decide), e4 23#5 (by decide), p23, hiv]
  · rw [e24, e4 24#5 (by decide), p24, h2]; rfl
  · unfold ZPre ZT
    simp only [List.map_cons, List.map_nil, sepAll]
    exact Satisfies.of_eq hm9 (by ac_rfl)
  intro s3 r6 ps6 m3 v6 hr3 hC3 hm10 e0 kr6 vk6 ht6
  subst hSV
  refine epilogue hP hr3 hC3 halS (r0 := s0.regs.regs)
    (F := ZPost [(g.out, g.n)] ∗ ((g.out + BitVec.ofNat 64 g.n) ↦ₛ zeros (g.m - g.n)) ∗
      (lp ↦ₛ zeros 8) ∗ memRegion (S - 4096#64) 4096 ∗ libAfter repC env .create g.o [] [] s0 s2 ∗
      memRegion (S - 4256#64) 160 ∗ Lent env.pl ∗ M16 ∗ F1 ∗ W ∗ I ∗ V ∗ T0 ∗ T3 ∗ R)
    (Satisfies.of_eq hm10 (by ac_rfl)) ?_ ?_
  · intro k a b
    have n22 : k ≠ 22#5 := by rintro rfl; simp at a
    have n24 : k ≠ 24#5 := by rintro rfl; simp at a
    rw [kr6 k (by omega) (by omega) n22 n24, kr k (by omega) (by omega) n22 n24, e4 k (by omega),
      pk k (not_mem_of k _ (fun t => 25 ≤ t ∧ t < 29) (by decide) ⟨a, b⟩)]
  intro r7 e7 k7
  refine outcome_of_done (done_of_mkS hr3 rfl hS' (fun k a b => k7 k a (by omega))
    (fun k a b => (vk6 k a b).trans (vk k a b)) ?_)
  have h0' : (mkS s3 (s0.regs.regs 30#5) r7 (S + 80#64) ps6 m3 v6).readReg32 .x0 = 0#32 := by
    show (r7 0#5).truncate 32 = 0#32
    rw [e7, e0]; rfl
  simp only [sealvOverlapSpec, Spec.allowOomWhen, hfr, frame, stackFrame]
  rw [hav, hx1, hx4, hiv, hlp]
  subst hM16 hW hV hI hT0 hT3 hF1
  unfold ZPost at hm10
  simp only [List.map_cons, List.map_nil, sepAll] at hm10
  have hA := saved_region (Satisfies.of_eq hm10 (by ac_rfl) : m3 ⊨ Saved S s0.regs.regs ∗ memRegion S 16 ∗
    ((g.out ↦ₛ zeros g.n) ∗ ((g.out + BitVec.ofNat 64 g.n) ↦ₛ zeros (g.m - g.n)) ∗
      (lp ↦ₛ zeros 8) ∗ memRegion (S - 4096#64) 4096 ∗ libAfter repC env .create g.o [] [] s0 s2 ∗
      memRegion (S - 4256#64) 160 ∗ Lent env.pl ∗ memRegion (s0.sp - 5520#64) 1184 ∗
      wordsAt s0.sp [av, 1#64] ∗ bytesIn g.roI iv g.iovec ∗ bytesIn g.roA av g.ivec ∗
      (g.base ↦ₛ g.buf.take (g.out.toNat - g.base.toNat)) ∗
      ((g.out + BitVec.ofNat 64 g.n + BitVec.ofNat 64 (g.m - g.n)) ↦ₛ
        ((g.buf.drop (g.out.toNat - g.base.toNat)).drop g.n).drop (g.m - g.n)) ∗ R))
  have hB := sat_merge (a := S - 4256#64) (b := S - 4096#64) (n := 160) (k := 4096) (by bv_omega)
    (by omega) (by omega) (Satisfies.of_eq hA (by ac_rfl) : m3 ⊨ memRegion (S - 4256#64) 160 ∗
      memRegion (S - 4096#64) 4096 ∗ (memRegion S 80 ∗
      (g.out ↦ₛ zeros g.n) ∗ ((g.out + BitVec.ofNat 64 g.n) ↦ₛ zeros (g.m - g.n)) ∗
      (lp ↦ₛ zeros 8) ∗ libAfter repC env .create g.o [] [] s0 s2 ∗
      Lent env.pl ∗ memRegion (s0.sp - 5520#64) 1184 ∗
      wordsAt s0.sp [av, 1#64] ∗ bytesIn g.roI iv g.iovec ∗ bytesIn g.roA av g.ivec ∗
      (g.base ↦ₛ g.buf.take (g.out.toNat - g.base.toNat)) ∗
      ((g.out + BitVec.ofNat 64 g.n + BitVec.ofNat 64 (g.m - g.n)) ↦ₛ
        ((g.buf.drop (g.out.toNat - g.base.toNat)).drop g.n).drop (g.m - g.n)) ∗ R))
  have hC := sat_merge (a := s0.sp - 5520#64) (b := S - 4256#64) (n := 1184) (k := 160 + 4096)
    (by rw [← hS]; bv_omega) (by omega) (by omega)
    (Satisfies.of_eq hB (by ac_rfl) : m3 ⊨ memRegion (s0.sp - 5520#64) 1184 ∗
      memRegion (S - 4256#64) (160 + 4096) ∗ (memRegion S 80 ∗
      (g.out ↦ₛ zeros g.n) ∗ ((g.out + BitVec.ofNat 64 g.n) ↦ₛ zeros (g.m - g.n)) ∗
      (lp ↦ₛ zeros 8) ∗ libAfter repC env .create g.o [] [] s0 s2 ∗ Lent env.pl ∗
      wordsAt s0.sp [av, 1#64] ∗ bytesIn g.roI iv g.iovec ∗ bytesIn g.roA av g.ivec ∗
      (g.base ↦ₛ g.buf.take (g.out.toNat - g.base.toNat)) ∗
      ((g.out + BitVec.ofNat 64 g.n + BitVec.ofNat 64 (g.m - g.n)) ↦ₛ
        ((g.buf.drop (g.out.toNat - g.base.toNat)).drop g.n).drop (g.m - g.n)) ∗ R))
  have hD := sat_merge (a := s0.sp - 5520#64) (b := S) (n := 1184 + (160 + 4096)) (k := 80)
    (by rw [← hS]; bv_omega) (by omega) (by omega)
    (Satisfies.of_eq hC (by ac_rfl) : m3 ⊨ memRegion (s0.sp - 5520#64) (1184 + (160 + 4096)) ∗
      memRegion S 80 ∗ (
      (g.out ↦ₛ zeros g.n) ∗ ((g.out + BitVec.ofNat 64 g.n) ↦ₛ zeros (g.m - g.n)) ∗
      (lp ↦ₛ zeros 8) ∗ libAfter repC env .create g.o [] [] s0 s2 ∗ Lent env.pl ∗
      wordsAt s0.sp [av, 1#64] ∗ bytesIn g.roI iv g.iovec ∗ bytesIn g.roA av g.ivec ∗
      (g.base ↦ₛ g.buf.take (g.out.toNat - g.base.toNat)) ∗
      ((g.out + BitVec.ofNat 64 g.n + BitVec.ofNat 64 (g.m - g.n)) ↦ₛ
        ((g.buf.drop (g.out.toNat - g.base.toNat)).drop g.n).drop (g.m - g.n)) ∗ R))
  have hj : (g.out - g.base).toNat = g.out.toNat - g.base.toNat := by
    rw [BitVec.toNat_sub]; have := g.out.isLt; omega
  unfold OvG.zeroed
  simp only [hj]
  rw [← buf_join g.base g.out g.buf g.n g.m hb2 hb4 hnm (by omega)]
  rw [sepConj_assoc, sat_pure_sep]
  have hD' := Satisfies.mono (sepConj_mono (libAfter_grow (env := env) (o := g.o) (l := []) (g' := [])
    (s0 := s0) (sf := s2)) (Entails.refl _)) (Satisfies.of_eq hD (by ac_rfl) : m3 ⊨
    libAfter repC env .create g.o [] [] s0 s2 ∗ (memRegion (s0.sp - 5520#64) (1184 + (160 + 4096) + 80) ∗
      (g.out ↦ₛ zeros g.n) ∗ ((g.out + BitVec.ofNat 64 g.n) ↦ₛ zeros (g.m - g.n)) ∗
      (lp ↦ₛ zeros 8) ∗ Lent env.pl ∗
      wordsAt s0.sp [av, 1#64] ∗ bytesIn g.roI iv g.iovec ∗ bytesIn g.roA av g.ivec ∗
      (g.base ↦ₛ g.buf.take (g.out.toNat - g.base.toNat)) ∗
      ((g.out + BitVec.ofNat 64 g.n + BitVec.ofNat 64 (g.m - g.n)) ↦ₛ
        ((g.buf.drop (g.out.toNat - g.base.toNat)).drop g.n).drop (g.m - g.n)) ∗ R))
  rw [libAfter_tr (s0 := s0) (s0' := s0) (sf := s2)
    (sf' := mkS s3 (s0.regs.regs 30#5) r7 (S + 80#64) ps6 m3 v6) rfl ht6.symm] at hD'
  exact ⟨h0', Satisfies.of_eq hD' (by ac_rfl)⟩

/-! # Part A: the two internal contracts of `EVP_AEAD_CTX_sealv`

The stubs of `SealBP.lean`, restated verbatim: `sealvCore_ok` (proved in `PartA_Core`) and
`sealvOverlap_ok` (proved in `PartA_Ov`). -/
/-- Part A. -/
theorem sealvCore_ok (k : Kind) : internalOk "EVP_AEAD_CTX_sealv" (sealvCoreSpec k) :=
  sealvCore_ok' k

end AeadNoLeaksSeal.Seal.PartA
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
/-! ## Stubs -/
alias sealvCore_ok := AeadNoLeaksSeal.Seal.PartA.sealvCore_ok

end AeadNoLeaksSeal.Seal
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartA
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
/-- Part A. -/
theorem sealvOverlap_ok : internalOk "EVP_AEAD_CTX_sealv" sealvOverlapSpec :=
  sealvOverlap_ok'

end AeadNoLeaksSeal.Seal.PartA
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
alias sealvOverlap_ok := AeadNoLeaksSeal.Seal.PartA.sealvOverlap_ok

end AeadNoLeaksSeal.Seal
end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartB
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
/-! # Part B: `EVP_AEAD_CTX_sealv` meets its public contract

The public contract `ctxSealvSpec` is a consequence of the internal contract `sealvCoreSpec`: with
`rs = []` an argument `inside` written memory must be empty, so it may as well be `own false`
(`normG`); without any argument inside, `SealInsideShape` holds and `iovecsPreAt` /
`iovecsPostAt` are `iovecsPre` / `iovecsPost`. -/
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

/-- The ghost with every argument `normAt` and no `in2Inside`. -/
def normG (g : VecG) : VecG :=
  { g with as := g.as.map normChunk, nonceAt := normAt g.nonceAt, in2Inside := false }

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

theorem ivec_norm (as : List AadChunk) :
    (as.map normChunk).flatMap (·.ivecBytes) = as.flatMap (·.ivecBytes) := by
  simp [normChunk, AadChunk.ivecBytes, List.flatMap_map]

theorem iovecsPreAt_norm (g : VecG) (s0 : State) : (normG g).iovecsPreAt s0 = iovecsPre g.vs := by
  unfold VecG.iovecsPreAt
  simp only [normG]
  split <;> simp

theorem shape_norm (g : VecG) : (normG g).SealInsideShape := by
  refine ⟨fun h => ?_, fun h => by simp [normG] at h⟩
  exfalso
  rcases h with (h | ⟨a, ha, h⟩) | h
  · exact normAt_ne _ h
  · simp only [normG, List.mem_map] at ha
    obtain ⟨c, _, rfl⟩ := ha
    exact normAt_ne _ h
  · simp [normG] at h

theorem exports_sealv : "EVP_AEAD_CTX_sealv" ∈ lib.exports := by decide

theorem pre_norm (k : Kind) (cpu : V2.Cpu) (env : LibEnv) (x : CtxG) (g : VecG) (o : TlBlocks) (s0 : State)
    (hh : Heap) (h : ((ctxSealvSpec (fr "EVP_AEAD_CTX_sealv") repC k cpu env).pre (x, g, o) s0).holds hh) :
    ((sealvCoreSpec k cpu env).pre (x, normG g, o) s0).holds hh ∧ EmptyInside g := by
  have hG : EmptyInside g := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ha, _, _, _, hA,
      _, _, _, _, _, _, _, _, _, _, hn, _, _, _, hN, _⟩ := h
    exact ⟨fun e => (argPre_norm _ s0 [] _ _ hn hN).2 e, (aadPre_norm s0 [] g.as ha hA).2⟩
  refine ⟨?_, hG⟩
  simp only [sealvCoreSpec, Spec.allowOomWhen, iovecsPreAt_norm]
  simp only [ctxSealvSpec, Spec.allowOomWhen] at h
  have hpure : ∀ hh : Heap, (⌜CtxOk env.pl k x.key x.tl x.c ∧ (s0.readReg64 .x2).toNat = g.vs.length ∧
        (s0.readReg64 .x5).toNat = g.tagBuf.length ∧ g.lenCell.length = 8 ∧
        (s0.readReg64 .x7).toNat = g.nonce.length⌝ : SepProp).holds hh →
      (⌜CtxOk env.pl k x.key x.tl x.c ∧ (s0.readReg64 .x2).toNat = (normG g).vs.length ∧
        (s0.readReg64 .x5).toNat = (normG g).tagBuf.length ∧ (normG g).lenCell.length = 8 ∧
        (s0.readReg64 .x7).toNat = (normG g).nonce.length ∧ (normG g).SealInsideShape⌝ : SepProp).holds hh := by
    rintro hh ⟨he, a1, a2, a3, a4, a5⟩
    exact ⟨he, a1, a2, a3, a4, a5, shape_norm g⟩
  have hex : (∃∗ av : BitVec 64, wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
        arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) =
      (∃∗ av : BitVec 64, wordsAt s0.sp [av, BitVec.ofNat 64 (normG g).as.length] ∗
        arraysPre (normG g).roI (normG g).roA (s0.readReg64 .x1) av (normG g).vs (normG g).as) := by
    simp only [normG, arraysPre, ivec_norm, List.length_map]
  rw [hex] at h
  exact sepConj_mono hpure (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _) (sepConj_mono (fun hh hp => (aadPre_norm s0 _ g.as hh hp).1)
    (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (fun hh hp => (argPre_norm _ s0 _ _ _ hh hp).1) (Entails.refl _)))))))) hh h

theorem iovecsAnyAt_norm (g : VecG) : iovecsAnyAt (normG g) = iovecsAny g.vs := by
  unfold iovecsAnyAt
  simp only [normG]
  split <;> simp

theorem post_norm (k : Kind) (cpu : V2.Cpu) (env : LibEnv) (x : CtxG) (g : VecG) (o : TlBlocks) (s0 sf : State)
    (hG : EmptyInside g) :
    (sealvCoreSpec k cpu env).post (x, normG g, o) s0 sf ⊢
      (ctxSealvSpec (fr "EVP_AEAD_CTX_sealv") repC k cpu env).post (x, g, o) s0 sf := by
  simp only [sealvCoreSpec, ctxSealvSpec, Spec.allowOomWhen, iovecsAnyAt_norm]
  have e2 : arraysPre (normG g).roI (normG g).roA (s0.readReg64 .x1) (s0.mem.read64 s0.sp) (normG g).vs
      (normG g).as = arraysPre g.roI g.roA (s0.readReg64 .x1) (s0.mem.read64 s0.sp) g.vs g.as := by
    simp only [normG, arraysPre, ivec_norm]
  have e3 : (normG g).as.length = g.as.length := by simp [normG]
  rw [e2, e3]
  simp only [normG]
  exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (aadPost_norm g.as hG.2) (sepConj_mono (argPost_norm g.nonceAt _ g.nonce hG.1)
      (Entails.refl _))))

/-- Part B. -/
theorem sealv_pub (k : Kind) :
    publicOk "EVP_AEAD_CTX_sealv" (ctxSealvSpec (fr "EVP_AEAD_CTX_sealv") repC k) := by
  refine ⟨exports_sealv, (sealvCore_ok k).1, ?_⟩
  refine codeOk_weaken (fun y => (y.1, normG y.2.1, y.2.2)) (fun y _ => EmptyInside y.2.1) (sealvCore_ok k).2
    (fun cpu env y s0 hh h => pre_norm k cpu env y.1 y.2.1 y.2.2 s0 hh h)
    (fun cpu env y s0 sf hG => post_norm k cpu env y.1 y.2.1 y.2.2 s0 sf hG)
    (fun _ _ _ _ _ _ => Entails.refl _) (fun _ _ _ _ _ _ _ => Entails.refl _) ?_
  intro cpu env y s0 sf _
  exact Entails.refl _

end AeadNoLeaksSeal.Seal.PartB
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
alias sealv_pub := AeadNoLeaksSeal.Seal.PartB.sealv_pub

end AeadNoLeaksSeal.Seal
end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartC
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
/-! # Tools for Parts C and D: walking the code, instructions, calls

Adapted from `Solutions/ChachaPolyApi/Common.lean` (the queries and life-cycle proofs of this
library): the per-instruction steps `go`, `goC`, the relocated calls `go_call`, `go_hook`,
`go_adrp`, and the call of `ERR_put_error`; plus the instruction shapes of
`EVP_AEAD_CTX_seal` / `_seal_scatter` the shared framework lacks, the general call rule for a
`codeOk` callee that may end the process, and the call of the `memset` hook. -/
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

end AeadNoLeaksSeal.Seal.PartC
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartC
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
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

end AeadNoLeaksSeal.Seal.PartC
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartC
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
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

theorem ex_stur64 (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr a) (.UnscaledOffset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (r n + off) (r a)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ha, hn,
    Memory.writeSized, AddrMode.baseReg]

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

end AeadNoLeaksSeal.Seal.PartC
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartC
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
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
    hrun hal hCL (fun sf h => AeadNoLeaksSeal.steps_cl h hCL)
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

/-- A call of `ERR_put_error` (at `0x14bc`). -/
theorem call_put {env : LibEnv} (hE : EnvOk cpu env ex) (o : TlBlocks)
    {sb : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hC : (P env.pl ex).CodeLoaded m)
    (hm : m ⊨ libState repC env o (Libc.AllocLog.allocLog sb.trace) ∗ memRegion (sp - 4256#64) 4256 ∗ Lent env.pl ∗ F)
    (hcont : ∀ sf : State, Ret (P env.pl ex) r sp v sf →
      (sf.mem ⊨ libAfter repC env .create o [] [] sb sf ∗ memRegion (sp - 4256#64) 4256 ∗ Lent env.pl ∗ F) →
      Reach cpu (P env.pl ex) sf Q)
    (hoom : NoRoom env sb o.missing → ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ F) → Q sf) :
    Reach cpu (P env.pl ex) (mkS sb (A env.pl 0x14bc) r sp ps m v) Q := by
  have hok := AeadNoLeaksBoringssl.internalOkAll_ERR_put_error.2 cpu env ex hE
  have hfn : lib.fnAddr env.pl "ERR_put_error" = A env.pl 0x14bc := by
    exact fnAddr_of (by unfold bsslAeadText; decide +kernel)
  replace hok : V2.subroutine_ok V2.isa cpu (P env.pl ex) (A env.pl 0x14bc)
      (withData env.pl (putErrorSpec (fr "ERR_put_error") repC cpu env)) := by
    rw [← hfn]; exact hok
  have hfr : fr "ERR_put_error" = 4256 := rfl
  refine call_entry_gen (withData env.pl (putErrorSpec (fr "ERR_put_error") repC cpu env)) o hok
    (SepProp.emp ∗ F) hrun hal hC
    (fun sf h => AeadNoLeaksQu.Frozen.steps_cl h _ hC) ?_ ?_ ?_
  · refine Satisfies.of_eq hm ?_
    simp only [withData, putErrorSpec, Spec.allowOomWhen, hfr, frame, stackFrame, mkS_sp, Lent,
      sepConj_assoc, emp_sepConj]
    rfl
  · intro sf hret hpost
    refine hcont sf hret (Satisfies.of_eq hpost ?_)
    simp only [withData, putErrorSpec, Spec.allowOomWhen, hfr, frame, stackFrame, mkS_sp, Lent,
      sepConj_assoc, emp_sepConj]
    rfl
  · intro sf hout hst
    rcases hout with ⟨⟨_, _, hr⟩, _⟩ | ⟨hs, _⟩ | ⟨c, hs, _⟩ | ⟨hs, ho⟩
    · exact absurd hr hst
    · rename_i h
      exact (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ (SepProp.emp ∗ F) from h)).1.elim
    · rename_i h
      exact (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ (SepProp.emp ∗ F) from h)).1.elim
    · have ho' : sf.mem ⊨ ⌜NoRoom env (mkS sb (A env.pl 0x14bc) r sp ps m v) o.missing⌝ ∗ (SepProp.emp ∗ F) := ho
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
    (hcont : ∀ sf : State, Ret (P env.pl ex) r sp v sf → sf.trace = sb.trace →
      (sf.mem ⊨ (p ↦ₛ zeros n) ∗ memRegion (sp - 4096#64) 4096 ∗ F) →
      Reach cpu (P env.pl ex) sf Q) :
    Reach cpu (P env.pl ex) (mkS sb (env.pl.ρ "memset") r sp ps m v) Q := by
  refine hook_entry (linkOk hE) extern_memset cryptoMemsetSpec.keepsTrace (p, 0#8, n)
    (memset_hook (hooksOk hE)) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl F
    hrun hal hC ?_ ?_
  · simp only [Spec.keepsTrace, cryptoMemsetSpec, cExtern, ProofLib.stackAt, externStack, mkS_sp]
    rw [sepConj_assoc, sat_pure_sep]
    refine ⟨⟨?_, ?_, ?_⟩, Satisfies.of_eq hm (by simp only [sepConj_assoc])⟩
    · show r 0#5 = p; exact h0
    · show ((r 1#5).truncate 32).truncate 8 = 0#8; rw [h1]; rfl
    · show (r 2#5).toNat = n; exact h2
  · intro sf hret hpost
    simp only [Spec.keepsTrace, cryptoMemsetSpec, cExtern, ProofLib.stackAt, externStack, mkS_sp] at hpost
    rw [sepConj_assoc, sat_pure_sep] at hpost
    obtain ⟨htr, hpost⟩ := hpost
    refine hcont sf hret htr ?_
    have h' : sf.mem ⊨ ⌜sf.readReg64 .x0 = p⌝ ∗ ((p ↦ₛ List.replicate n 0#8) ∗
        memRegion (sp - 4096#64) 4096 ∗ F) := Satisfies.of_eq hpost (by simp only [sepConj_assoc])
    rw [sat_pure_sep] at h'
    exact h'.2

end AeadNoLeaksSeal.Seal.PartC
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartC
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
/-! # Part C: the code of `EVP_AEAD_CTX_seal` (text offset `0x198c`), its epilogue and zeroing tail -/
/-- The 52 words of `EVP_AEAD_CTX_seal`. -/
def wSeal : List (BitVec 32) :=
  [0xd101c3ff#32, 0xa90557f6#32, 0xaa0703f6#32, 0xaa0503e7#32, 0xa9064ff4#32, 0xaa0303f4#32,
   0xaa0203f3#32, 0xaa0103f5#32, 0xeb160065#32, 0xa9047bfd#32, 0x910103fd#32, 0x54000122#32,
   0x90000003#32, 0x91000063#32, 0x528003c0#32, 0x2a1f03e1#32, 0x52800ce2#32, 0x528011c4#32,
   0x94000000#32, 0x14000015#32, 0xa9432ba9#32, 0xaa0403e8#32, 0xa93e9bb5#32, 0xd10063a1#32,
   0x8b1602a3#32, 0x52800022#32, 0xaa1303e4#32, 0xaa0803e6#32, 0xa901abe9#32, 0x52800029#32,
   0x910063ea#32, 0xf81f83b6#32, 0xa90027ea#32, 0x94000000#32, 0x340000c0#32, 0xf9400268#32,
   0x52800020#32, 0x8b160108#32, 0xf9000268#32, 0x14000008#32, 0xb40000b4#32, 0xaa1503e0#32,
   0x2a1f03e1#32, 0xaa1403e2#32, 0x94000000#32, 0x2a1f03e0#32, 0xf900027f#32, 0xa9464ff4#32,
   0xa94557f6#32, 0xa9447bfd#32, 0x9101c3ff#32, 0xd65f03c0#32]

theorem sl_seal : Slice 0x198c wSeal := by unfold Slice wSeal; decide +kernel

/-- The six callee-saved registers `EVP_AEAD_CTX_seal` keeps in the top 48 bytes of its frame. -/
def Sv (s0 : State) : SepProp :=
  let b := s0.sp - 112#64
  let r := s0.regs.regs
  ((b + 0x40#64) ↦₆₄ r 29#5) ∗ ((b + 0x40#64 + 8#64) ↦₆₄ r 30#5) ∗
  ((b + 0x50#64) ↦₆₄ r 22#5) ∗ ((b + 0x50#64 + 8#64) ↦₆₄ r 21#5) ∗
  ((b + 0x60#64) ↦₆₄ r 20#5) ∗ ((b + 0x60#64 + 8#64) ↦₆₄ r 19#5)

end AeadNoLeaksSeal.Seal.PartC
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartC
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
theorem Sv_region {s0 : State} {m : Memory} {G : SepProp} (h : m ⊨ Sv s0 ∗ G) :
    m ⊨ memRegion (s0.sp - 48#64) 48 ∗ G := by
  unfold Sv at h
  simp only [sepConj_assoc] at h
  have h1 := AeadNoLeaksSeal.sat_cells2_region h
  have h2 : m ⊨ ((s0.sp - 112#64 + 0x50#64) ↦₆₄ s0.regs.regs 22#5) ∗
      ((s0.sp - 112#64 + 0x50#64 + 8#64) ↦₆₄ s0.regs.regs 21#5) ∗
      ((s0.sp - 112#64 + 0x60#64) ↦₆₄ s0.regs.regs 20#5) ∗
      ((s0.sp - 112#64 + 0x60#64 + 8#64) ↦₆₄ s0.regs.regs 19#5) ∗
      memRegion (s0.sp - 112#64 + 0x40#64) 16 ∗ G := Satisfies.of_eq h1 (by ac_rfl)
  have h3 := AeadNoLeaksSeal.sat_cells2_region h2
  have h4 : m ⊨ ((s0.sp - 112#64 + 0x60#64) ↦₆₄ s0.regs.regs 20#5) ∗
      ((s0.sp - 112#64 + 0x60#64 + 8#64) ↦₆₄ s0.regs.regs 19#5) ∗
      memRegion (s0.sp - 112#64 + 0x40#64) 16 ∗ memRegion (s0.sp - 112#64 + 0x50#64) 16 ∗ G :=
    Satisfies.of_eq h3 (by ac_rfl)
  have h5 := AeadNoLeaksSeal.sat_cells2_region h4
  have h6 : m ⊨ memRegion (s0.sp - 112#64 + 0x40#64) 16 ∗ memRegion (s0.sp - 112#64 + 0x50#64) 16 ∗
      memRegion (s0.sp - 112#64 + 0x60#64) 16 ∗ G := Satisfies.of_eq h5 (by ac_rfl)
  have h7 := AeadNoLeaksSeal.sat_merge (by bv_omega) (by omega) (by omega) h6
  have h8 := AeadNoLeaksSeal.sat_merge (n := 16 + 16) (k := 16) (by bv_omega) (by omega) (by omega) h7
  rw [show s0.sp - 112#64 + 0x40#64 = s0.sp - 48#64 by bv_omega] at h8
  exact h8

/-- Callee-saved registers `x19`..`x29` restored from the six saved cells and `r`. -/
theorem kept_epi {s0 : State} {r : BitVec 5 → BitVec 64}
    (hr : ∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k) :
    ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 →
      upd (upd (upd (upd (upd (upd r 20#5 (s0.regs.regs 20#5)) 19#5 (s0.regs.regs 19#5)) 22#5
        (s0.regs.regs 22#5)) 21#5 (s0.regs.regs 21#5)) 29#5 (s0.regs.regs 29#5)) 30#5
        (s0.regs.regs 30#5) k = s0.regs.regs k := by
  intro k h1 h2
  have hk : k = BitVec.ofNat 5 k.toNat := by simp
  generalize hj : k.toNat = j at hk h1 h2
  subst hk
  interval_cases j <;> simp [upd] <;> exact hr _ (by decide) (by decide)

/-- The epilogue (from index 47): restore the six registers, free the frame, return. -/
theorem epi {α : Type} (spec : Spec α) (x : α) (R G : SepProp) (hP : bsslAeadLib.Placeable pl)
    {s0 sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hC : (P pl ex).CodeLoaded m)
    (hal : s0.sp &&& 0b1111#64 = 0#64) (hm : m ⊨ Sv s0 ∗ G)
    (hr : ∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hpost : ∀ sf : State, sf.readReg32 .x0 = (r 0#5).truncate 32 → sf.trace = sb.trace →
      (sf.mem ⊨ memRegion (s0.sp - 48#64) 48 ∗ G) → sf.mem ⊨ spec.post x s0 sf ∗ Lent pl ∗ R) :
    Reach cpu (P pl ex) (St pl sb 6728 r (s0.sp - 112#64) ps m v) (Done pl spec x R s0) := by
  have S := sl_seal
  have hal1 : (s0.sp - 112#64) &&& 0b1111#64 = 0#64 := align_sub _ 112 (by decide) (by decide) hal
  unfold Sv at hm
  simp only [sepConj_assoc] at hm
  set b := s0.sp - 112#64 with hb
  set r0 := s0.regs.regs with hr0
  obtain ⟨e29, c29, -⟩ := sat64_read hm
  obtain ⟨e30, c30, -⟩ := sat64_read (Satisfies.of_eq hm (Q := ((b + 0x40#64 + 8#64) ↦₆₄ r0 30#5) ∗
    ((b + 0x40#64) ↦₆₄ r0 29#5) ∗ ((b + 0x50#64) ↦₆₄ r0 22#5) ∗ ((b + 0x50#64 + 8#64) ↦₆₄ r0 21#5) ∗
    ((b + 0x60#64) ↦₆₄ r0 20#5) ∗ ((b + 0x60#64 + 8#64) ↦₆₄ r0 19#5) ∗ G) (by ac_rfl))
  obtain ⟨e22, c22, -⟩ := sat64_read (Satisfies.of_eq hm (Q := ((b + 0x50#64) ↦₆₄ r0 22#5) ∗
    ((b + 0x40#64) ↦₆₄ r0 29#5) ∗ ((b + 0x40#64 + 8#64) ↦₆₄ r0 30#5) ∗ ((b + 0x50#64 + 8#64) ↦₆₄ r0 21#5) ∗
    ((b + 0x60#64) ↦₆₄ r0 20#5) ∗ ((b + 0x60#64 + 8#64) ↦₆₄ r0 19#5) ∗ G) (by ac_rfl))
  obtain ⟨e21, c21, -⟩ := sat64_read (Satisfies.of_eq hm (Q := ((b + 0x50#64 + 8#64) ↦₆₄ r0 21#5) ∗
    ((b + 0x40#64) ↦₆₄ r0 29#5) ∗ ((b + 0x40#64 + 8#64) ↦₆₄ r0 30#5) ∗ ((b + 0x50#64) ↦₆₄ r0 22#5) ∗
    ((b + 0x60#64) ↦₆₄ r0 20#5) ∗ ((b + 0x60#64 + 8#64) ↦₆₄ r0 19#5) ∗ G) (by ac_rfl))
  obtain ⟨e20, c20, -⟩ := sat64_read (Satisfies.of_eq hm (Q := ((b + 0x60#64) ↦₆₄ r0 20#5) ∗
    ((b + 0x40#64) ↦₆₄ r0 29#5) ∗ ((b + 0x40#64 + 8#64) ↦₆₄ r0 30#5) ∗ ((b + 0x50#64) ↦₆₄ r0 22#5) ∗
    ((b + 0x50#64 + 8#64) ↦₆₄ r0 21#5) ∗ ((b + 0x60#64 + 8#64) ↦₆₄ r0 19#5) ∗ G) (by ac_rfl))
  obtain ⟨e19, c19, -⟩ := sat64_read (Satisfies.of_eq hm (Q := ((b + 0x60#64 + 8#64) ↦₆₄ r0 19#5) ∗
    ((b + 0x40#64) ↦₆₄ r0 29#5) ∗ ((b + 0x40#64 + 8#64) ↦₆₄ r0 30#5) ∗ ((b + 0x50#64) ↦₆₄ r0 22#5) ∗
    ((b + 0x50#64 + 8#64) ↦₆₄ r0 21#5) ∗ ((b + 0x60#64) ↦₆₄ r0 20#5) ∗ G) (by ac_rfl))
  refine go hP hrun hC S 47 _ (by rfl) (ex_ldp64_sp 20#5 19#5 (by decide) (by decide) 0x60#64 hal1 c20 c19) ?_
  rw [A4, e20, e19]
  refine go hP hrun hC S 48 _ (by rfl) (ex_ldp64_sp 22#5 21#5 (by decide) (by decide) 0x50#64 hal1 c22 c21) ?_
  rw [A4, e22, e21]
  refine go hP hrun hC S 49 _ (by rfl) (ex_ldp64_sp 29#5 30#5 (by decide) (by decide) 0x40#64 hal1 c29 c30) ?_
  rw [A4, e29, e30]
  refine go hP hrun hC S 50 _ (by rfl) (ex_add_sp 0x070#12) ?_
  rw [A4]
  refine go hP hrun hC S 51 _ (by rfl) ex_ret ?_
  have hsp : b + (0x070#12).zeroExtend 64 = s0.sp := by rw [hb]; bv_omega
  rw [hsp]
  refine Reach.done (done_of_mkS hrun (by simp only [upd_same]; rfl) rfl (kept_epi hr) hv ?_)
  refine hpost _ (by simp [State.readReg32, upd]) rfl ?_
  have hm' : m ⊨ Sv s0 ∗ G := by
    unfold Sv; simp only [sepConj_assoc]; exact hm
  exact Sv_region hm'

/-- From index 45: `w0 := 0`, `*out_len := 0`, the epilogue. -/
theorem fin0 {α : Type} (spec : Spec α) (x : α) (R G : SepProp) (hP : bsslAeadLib.Placeable pl)
    {s0 sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hC : (P pl ex).CodeLoaded m)
    (hal : s0.sp &&& 0b1111#64 = 0#64) (lenp : BitVec 64) (h19 : r 19#5 = lenp)
    (hm : m ⊨ memRegion lenp 8 ∗ Sv s0 ∗ G)
    (hr : ∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hpost : ∀ sf : State, sf.readReg32 .x0 = 0#32 → sf.trace = sb.trace →
      (sf.mem ⊨ memRegion (s0.sp - 48#64) 48 ∗ (lenp ↦ₛ zeros 8) ∗ G) →
      sf.mem ⊨ spec.post x s0 sf ∗ Lent pl ∗ R) :
    Reach cpu (P pl ex) (St pl sb 6720 r (s0.sp - 112#64) ps m v) (Done pl spec x R s0) := by
  have S := sl_seal
  refine go hP hrun hC S 45 _ (by rfl) (ex_mov_wzr 0#5 (by decide)) ?_
  rw [A4]
  obtain ⟨c, hc⟩ := AeadNoLeaksSeal.sat_cell hm
  obtain ⟨-, -, cw⟩ := sat64_read hc
  have e19 : upd r 0#5 0#64 19#5 + 0#64 = lenp := by simp [upd, h19]
  refine goC hP hrun hC S 46 _ (by rfl)
    (ex_str64_xzr 19#5 (by decide) 0#64 (by rw [e19]; exact cw)) (fun hC' => ?_)
  rw [A4, e19]
  rw [e19] at hC'
  have hw := sat64_write hc 0#64
  refine epi spec x R ((lenp ↦₆₄ 0#64) ∗ G) hP hrun hC' hal
    (Satisfies.of_eq hw (by ac_rfl)) (fun k h1 h2 => ?_) hv (fun sf h0 htr hs => hpost sf (by simpa [upd] using h0) htr ?_)
  · have : k ≠ 0#5 := by rintro rfl; simp at h1
    rw [upd_ne _ _ this]; exact hr k h1 h2
  · rw [pointsTo64_eq_bytes, show unpack64 0#64 = zeros 8 by decide] at hs
    exact hs

/-- The zeroing tail (from index 40): `memset(out, 0, max_out_len)` when `max_out_len ≠ 0`, then
`fin0`. -/
theorem tail {α : Type} (spec : Spec α) (x : α) (R G : SepProp) {env : LibEnv}
    (hE : EnvOk cpu env ex)
    {s0 sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hC : (P env.pl ex).CodeLoaded m)
    (hal : s0.sp &&& 0b1111#64 = 0#64) (out lenp : BitVec 64) (M : Nat)
    (h20 : (r 20#5).toNat = M) (h21 : r 21#5 = out) (h19 : r 19#5 = lenp)
    (hm : m ⊨ memRegion out M ∗ memRegion lenp 8 ∗ Sv s0 ∗ memRegion (s0.sp - 5632#64) 5520 ∗ G)
    (hr : ∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hpost : ∀ sf : State, sf.readReg32 .x0 = 0#32 → sf.trace = sb.trace →
      (sf.mem ⊨ memRegion (s0.sp - 48#64) 48 ∗ (lenp ↦ₛ zeros 8) ∗ (out ↦ₛ zeros M) ∗
        memRegion (s0.sp - 5632#64) 5520 ∗ G) →
      sf.mem ⊨ spec.post x s0 sf ∗ Lent env.pl ∗ R) :
    Reach cpu (P env.pl ex) (St env.pl sb 6700 r (s0.sp - 112#64) ps m v) (Done env.pl spec x R s0) := by
  have S := sl_seal
  have hP := placeable hE
  have hal1 : (s0.sp - 112#64) &&& 0b1111#64 = 0#64 := align_sub _ 112 (by decide) (by decide) hal
  refine go hP hrun hC S 40 _ (by rfl) (ex_cbz 20#5 (by decide) 0x14#64) ?_
  by_cases hz : r 20#5 = 0#64
  · rw [if_pos hz, Abr env.pl 6700 6720 0x14#64 (by decide)]
    have hM : M = 0 := by rw [← h20, hz]; rfl
    subst hM
    have hm' : m ⊨ memRegion lenp 8 ∗ Sv s0 ∗ ((out ↦ₛ zeros 0) ∗ memRegion (s0.sp - 5632#64) 5520 ∗ G) := by
      obtain ⟨bs, hl, hb⟩ := AeadNoLeaksSeal.sat_region_bytes (by omega) hm
      rw [List.length_eq_zero_iff.mp hl] at hb
      exact Satisfies.of_eq hb (by simp only [zeros, List.replicate_zero]; ac_rfl)
    exact fin0 spec x R _ hP hrun hC hal lenp h19 hm' hr hv
      (fun sf h0 htr hs => hpost sf h0 htr (Satisfies.of_eq hs (by ac_rfl)))
  · rw [if_neg hz, A4]
    refine go hP hrun hC S 41 _ (by rfl) (ex_mov 0#5 21#5 (by decide) (by decide)) ?_
    rw [A4]
    refine go hP hrun hC S 42 _ (by rfl) (ex_mov_wzr 1#5 (by decide)) ?_
    rw [A4]
    refine go hP hrun hC S 43 _ (by rfl) (ex_mov 2#5 20#5 (by decide) (by decide)) ?_
    rw [A4]
    refine go_hook hP hrun hC S 44 6716 "memset" (by decide +kernel) (by decide +kernel)
      (by decide +kernel) ?_
    have hm2 : m ⊨ memRegion out M ∗ memRegion (s0.sp - 112#64 - 4096#64) 4096 ∗
        (memRegion (s0.sp - 5632#64) 1424 ∗ memRegion lenp 8 ∗ Sv s0 ∗ G) := by
      have h1 : m ⊨ memRegion (s0.sp - 5632#64) (1424 + 4096) ∗ (memRegion out M ∗ memRegion lenp 8 ∗
          Sv s0 ∗ G) := Satisfies.of_eq hm (by ac_rfl)
      have h2 := AeadNoLeaksSeal.sat_split 1424 4096 (by omega) h1
      rw [show s0.sp - 5632#64 + BitVec.ofNat 64 1424 = s0.sp - 112#64 - 4096#64 by bv_omega] at h2
      exact Satisfies.of_eq h2 (by ac_rfl)
    refine call_memset hE out M _ hrun hal1 hC (by simp [upd, h21]) (by simp [upd])
      (by simp [upd, h20]) hm2 fun sf hret htrm hpost' => ?_
    have hs : sf = mkS sf (A env.pl (6716 + 4)) sf.regs.regs (s0.sp - 112#64) sf.pstate sf.mem
        sf.vregs.regs := by
      conv => lhs; rw [← mkS_self sf]
      rw [hret.pc, hret.sp, upd_same]
    refine Reach.congr hs.symm ?_
    have hm3 : sf.mem ⊨ memRegion (s0.sp - 5632#64) 1424 ∗ memRegion (s0.sp - 5632#64 +
        BitVec.ofNat 64 1424) 4096 ∗ (memRegion lenp 8 ∗ Sv s0 ∗ ((out ↦ₛ zeros M) ∗ G)) := by
      rw [show s0.sp - 5632#64 + BitVec.ofNat 64 1424 = s0.sp - 112#64 - 4096#64 by bv_omega]
      exact Satisfies.of_eq hpost' (by ac_rfl)
    have hm4 := AeadNoLeaksSeal.sat_merge rfl (by omega) (by omega) hm3
    have hk : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → sf.regs.regs k = r k := by
      intro k h1 h2
      rw [hret.kept k h1 h2]
      have n30 : k ≠ 30#5 := by rintro rfl; simp at h2
      have n0 : k ≠ 0#5 := by rintro rfl; simp at h1
      have n1 : k ≠ 1#5 := by rintro rfl; simp at h1
      have n2 : k ≠ 2#5 := by rintro rfl; simp at h1
      rw [upd_ne _ _ n30, upd_ne _ _ n2, upd_ne _ _ n1, upd_ne _ _ n0]
    refine fin0 spec x R ((out ↦ₛ zeros M) ∗ memRegion (s0.sp - 5632#64) 5520 ∗ G) hP hret.running
      hret.code hal lenp (by rw [hk 19#5 (by decide) (by decide), h19])
      (Satisfies.of_eq hm4 (by ac_rfl))
      (fun k h1 h2 => by rw [hk k (by omega) (by omega), hr k h1 h2])
      (fun k h1 h2 => by rw [hret.vkept k h1 h2, hv k h1 h2])
      (fun sf h0 htr hs => hpost sf h0 (htr.trans htrm) (Satisfies.of_eq hs (by ac_rfl)))

/-- The registers after the prologue (index 11), from the entry registers of `s0`. -/
structure ProRegs (s0 : State) (r : BitVec 5 → BitVec 64) : Prop where
  x0 : r 0#5 = s0.regs.regs 0#5
  x1 : r 1#5 = s0.regs.regs 1#5
  x4 : r 4#5 = s0.regs.regs 4#5
  x5 : r 5#5 = s0.regs.regs 3#5 - s0.regs.regs 7#5
  x6 : r 6#5 = s0.regs.regs 6#5
  x7 : r 7#5 = s0.regs.regs 5#5
  x19 : r 19#5 = s0.regs.regs 2#5
  x20 : r 20#5 = s0.regs.regs 3#5
  x21 : r 21#5 = s0.regs.regs 1#5
  x22 : r 22#5 = s0.regs.regs 7#5
  x29 : r 29#5 = s0.sp - 112#64 + 0x40#64
  kept : ∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k

/-- The prologue (indices 0 to 10): the frame of 112 bytes, the six registers saved (`Sv`). -/
theorem pro (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    (hC : (P pl ex).CodeLoaded s0.mem) (hal : s0.sp &&& 0b1111#64 = 0#64) (F : SepProp)
    (hm : s0.mem ⊨ memRegion (s0.sp - 112#64) 112 ∗ F) {Q : State → Prop}
    (hk : ∀ (r : BitVec 5 → BitVec 64) (m : Memory), ProRegs s0 r → (P pl ex).CodeLoaded m →
      (m ⊨ memRegion (s0.sp - 112#64) 64 ∗ Sv s0 ∗ F) →
      Reach cpu (P pl ex) (St pl s0 6584 r (s0.sp - 112#64)
        (AddWithCarry64 (s0.regs.regs 3#5) (~~~(s0.regs.regs 7#5)) true).2 m s0.vregs.regs) Q) :
    Reach cpu (P pl ex) (St pl s0 6540 s0.regs.regs s0.sp s0.pstate s0.mem s0.vregs.regs) Q := by
  have S := sl_seal
  set b := s0.sp - 112#64 with hb
  have hal1 : b &&& 0b1111#64 = 0#64 := align_sub _ 112 (by decide) (by decide) hal
  -- the frame as a local region and three pairs of cells
  have h1 := AeadNoLeaksSeal.sat_split 64 48 (by omega) hm
  have h2 : s0.mem ⊨ memRegion (b + BitVec.ofNat 64 64) (16 + 32) ∗ (memRegion b 64 ∗ F) :=
    Satisfies.of_eq h1 (by ac_rfl)
  have h3 := AeadNoLeaksSeal.sat_split 16 32 (by omega) h2
  have h4 : s0.mem ⊨ memRegion (b + BitVec.ofNat 64 64 + BitVec.ofNat 64 16) (16 + 16) ∗
      (memRegion (b + BitVec.ofNat 64 64) 16 ∗ memRegion b 64 ∗ F) := Satisfies.of_eq h3 (by ac_rfl)
  have h5 := AeadNoLeaksSeal.sat_split 16 16 (by omega) h4
  rw [show b + BitVec.ofNat 64 64 + BitVec.ofNat 64 16 = b + 0x50#64 by bv_omega,
    show b + 0x50#64 + BitVec.ofNat 64 16 = b + 0x60#64 by bv_omega,
    show b + BitVec.ofNat 64 64 = b + 0x40#64 by bv_omega] at h5
  obtain ⟨u0, u1, h6⟩ := AeadNoLeaksSeal.sat_cells2 h5
  have h7 : s0.mem ⊨ memRegion (b + 0x60#64) 16 ∗ ((b + 0x50#64) ↦₆₄ u0) ∗
      ((b + 0x50#64 + 8#64) ↦₆₄ u1) ∗ (memRegion (b + 0x40#64) 16 ∗ memRegion b 64 ∗ F) :=
    Satisfies.of_eq h6 (by ac_rfl)
  obtain ⟨u2, u3, h8⟩ := AeadNoLeaksSeal.sat_cells2 h7
  have h9 : s0.mem ⊨ memRegion (b + 0x40#64) 16 ∗ ((b + 0x60#64) ↦₆₄ u2) ∗
      ((b + 0x60#64 + 8#64) ↦₆₄ u3) ∗ ((b + 0x50#64) ↦₆₄ u0) ∗
      ((b + 0x50#64 + 8#64) ↦₆₄ u1) ∗ (memRegion b 64 ∗ F) := Satisfies.of_eq h8 (by ac_rfl)
  obtain ⟨u4, u5, h10⟩ := AeadNoLeaksSeal.sat_cells2 h9
  -- idx 0: sub sp, sp, #0x70
  refine go hP hrun hC S 0 _ (by rfl) (ex_sub_sp 0x070#12) ?_
  rw [A4, show s0.sp - (0x070#12).zeroExtend 64 = b by rw [hb]; rfl]
  -- idx 1: stp x22, x21, [sp, #0x50]
  have q1 : s0.mem ⊨ ((b + 0x50#64) ↦₆₄ u0) ∗ ((b + 0x50#64 + 8#64) ↦₆₄ u1) ∗
      ((b + 0x40#64) ↦₆₄ u4) ∗ ((b + 0x40#64 + 8#64) ↦₆₄ u5) ∗ ((b + 0x60#64) ↦₆₄ u2) ∗
      ((b + 0x60#64 + 8#64) ↦₆₄ u3) ∗ memRegion b 64 ∗ F := Satisfies.of_eq h10 (by ac_rfl)
  obtain ⟨-, -, w1⟩ := sat64_read q1
  obtain ⟨-, -, w2⟩ := sat64_read (Satisfies.of_eq q1 (Q := ((b + 0x50#64 + 8#64) ↦₆₄ u1) ∗
    ((b + 0x50#64) ↦₆₄ u0) ∗ ((b + 0x40#64) ↦₆₄ u4) ∗ ((b + 0x40#64 + 8#64) ↦₆₄ u5) ∗
    ((b + 0x60#64) ↦₆₄ u2) ∗ ((b + 0x60#64 + 8#64) ↦₆₄ u3) ∗ memRegion b 64 ∗ F) (by ac_rfl))
  refine goC hP hrun hC S 1 _ (by rfl)
    (ex_stp64_sp 22#5 21#5 (by decide) (by decide) 0x50#64 hal1 w1 w2) (fun hC1 => ?_)
  rw [A4]
  have q2 := sat64_write q1 (s0.regs.regs 22#5)
  have q3 := sat64_write (Satisfies.of_eq q2 (Q := ((b + 0x50#64 + 8#64) ↦₆₄ u1) ∗
    ((b + 0x50#64) ↦₆₄ s0.regs.regs 22#5) ∗ ((b + 0x40#64) ↦₆₄ u4) ∗ ((b + 0x40#64 + 8#64) ↦₆₄ u5) ∗
    ((b + 0x60#64) ↦₆₄ u2) ∗ ((b + 0x60#64 + 8#64) ↦₆₄ u3) ∗ memRegion b 64 ∗ F) (by ac_rfl)) (s0.regs.regs 21#5)
  generalize hM1 : (s0.mem.write64 (b + 0x50#64) (s0.regs.regs 22#5)).write64 (b + 0x50#64 + 8#64) (s0.regs.regs 21#5) = M1
    at q3 hC1
  -- idx 2, 3: mov x22, x7; mov x7, x5
  refine go hP hrun hC1 S 2 _ (by rfl) (ex_mov 22#5 7#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC1 S 3 _ (by rfl) (ex_mov 7#5 5#5 (by decide) (by decide)) ?_
  rw [A4]
  -- idx 4: stp x20, x19, [sp, #0x60]
  have q4 : M1 ⊨ ((b + 0x60#64) ↦₆₄ u2) ∗ ((b + 0x60#64 + 8#64) ↦₆₄ u3) ∗
      ((b + 0x50#64 + 8#64) ↦₆₄ s0.regs.regs 21#5) ∗ ((b + 0x50#64) ↦₆₄ s0.regs.regs 22#5) ∗
      ((b + 0x40#64) ↦₆₄ u4) ∗ ((b + 0x40#64 + 8#64) ↦₆₄ u5) ∗ memRegion b 64 ∗ F :=
    Satisfies.of_eq q3 (by ac_rfl)
  obtain ⟨-, -, w3⟩ := sat64_read q4
  obtain ⟨-, -, w4⟩ := sat64_read (Satisfies.of_eq q4 (Q := ((b + 0x60#64 + 8#64) ↦₆₄ u3) ∗
    ((b + 0x60#64) ↦₆₄ u2) ∗ ((b + 0x50#64 + 8#64) ↦₆₄ s0.regs.regs 21#5) ∗ ((b + 0x50#64) ↦₆₄ s0.regs.regs 22#5) ∗
    ((b + 0x40#64) ↦₆₄ u4) ∗ ((b + 0x40#64 + 8#64) ↦₆₄ u5) ∗ memRegion b 64 ∗ F) (by ac_rfl))
  refine goC hP hrun hC1 S 4 _ (by rfl)
    (ex_stp64_sp 20#5 19#5 (by decide) (by decide) 0x60#64 hal1 w3 w4) (fun hC2 => ?_)
  rw [A4]
  have q5 := sat64_write q4 (s0.regs.regs 20#5)
  have q6 := sat64_write (Satisfies.of_eq q5 (Q := ((b + 0x60#64 + 8#64) ↦₆₄ u3) ∗
    ((b + 0x60#64) ↦₆₄ s0.regs.regs 20#5) ∗ ((b + 0x50#64 + 8#64) ↦₆₄ s0.regs.regs 21#5) ∗ ((b + 0x50#64) ↦₆₄ s0.regs.regs 22#5) ∗
    ((b + 0x40#64) ↦₆₄ u4) ∗ ((b + 0x40#64 + 8#64) ↦₆₄ u5) ∗ memRegion b 64 ∗ F) (by ac_rfl)) (s0.regs.regs 19#5)
  simp only [upd_apply, show (20#5 : BitVec 5) ≠ 7#5 by decide, show (20#5 : BitVec 5) ≠ 22#5 by decide,
    show (19#5 : BitVec 5) ≠ 7#5 by decide, show (19#5 : BitVec 5) ≠ 22#5 by decide, if_false] at hC2 ⊢
  generalize hM2 : (M1.write64 (b + 0x60#64) (s0.regs.regs 20#5)).write64 (b + 0x60#64 + 8#64) (s0.regs.regs 19#5) = M2
    at q6 hC2
  -- idx 5..8
  refine go hP hrun hC2 S 5 _ (by rfl) (ex_mov 20#5 3#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC2 S 6 _ (by rfl) (ex_mov 19#5 2#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC2 S 7 _ (by rfl) (ex_mov 21#5 1#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC2 S 8 _ (by rfl) (ex_subs_shift0 5#5 3#5 22#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  -- idx 9: stp x29, x30, [sp, #0x40]
  have q7 : M2 ⊨ ((b + 0x40#64) ↦₆₄ u4) ∗ ((b + 0x40#64 + 8#64) ↦₆₄ u5) ∗
      ((b + 0x60#64 + 8#64) ↦₆₄ s0.regs.regs 19#5) ∗ ((b + 0x60#64) ↦₆₄ s0.regs.regs 20#5) ∗
      ((b + 0x50#64 + 8#64) ↦₆₄ s0.regs.regs 21#5) ∗ ((b + 0x50#64) ↦₆₄ s0.regs.regs 22#5) ∗ memRegion b 64 ∗ F :=
    Satisfies.of_eq q6 (by ac_rfl)
  obtain ⟨-, -, w5⟩ := sat64_read q7
  obtain ⟨-, -, w6⟩ := sat64_read (Satisfies.of_eq q7 (Q := ((b + 0x40#64 + 8#64) ↦₆₄ u5) ∗
    ((b + 0x40#64) ↦₆₄ u4) ∗ ((b + 0x60#64 + 8#64) ↦₆₄ s0.regs.regs 19#5) ∗ ((b + 0x60#64) ↦₆₄ s0.regs.regs 20#5) ∗
    ((b + 0x50#64 + 8#64) ↦₆₄ s0.regs.regs 21#5) ∗ ((b + 0x50#64) ↦₆₄ s0.regs.regs 22#5) ∗ memRegion b 64 ∗ F) (by ac_rfl))
  refine goC hP hrun hC2 S 9 _ (by rfl)
    (ex_stp64_sp 29#5 30#5 (by decide) (by decide) 0x40#64 hal1 w5 w6) (fun hC3 => ?_)
  rw [A4]
  have q8 := sat64_write q7 (s0.regs.regs 29#5)
  have q9 := sat64_write (Satisfies.of_eq q8 (Q := ((b + 0x40#64 + 8#64) ↦₆₄ u5) ∗
    ((b + 0x40#64) ↦₆₄ s0.regs.regs 29#5) ∗ ((b + 0x60#64 + 8#64) ↦₆₄ s0.regs.regs 19#5) ∗ ((b + 0x60#64) ↦₆₄ s0.regs.regs 20#5) ∗
    ((b + 0x50#64 + 8#64) ↦₆₄ s0.regs.regs 21#5) ∗ ((b + 0x50#64) ↦₆₄ s0.regs.regs 22#5) ∗ memRegion b 64 ∗ F) (by ac_rfl))
    (s0.regs.regs 30#5)
  simp only [upd_apply, show (29#5 : BitVec 5) ≠ 5#5 by decide, show (29#5 : BitVec 5) ≠ 21#5 by decide,
    show (29#5 : BitVec 5) ≠ 19#5 by decide, show (29#5 : BitVec 5) ≠ 20#5 by decide,
    show (29#5 : BitVec 5) ≠ 7#5 by decide, show (29#5 : BitVec 5) ≠ 22#5 by decide,
    show (30#5 : BitVec 5) ≠ 5#5 by decide, show (30#5 : BitVec 5) ≠ 21#5 by decide,
    show (30#5 : BitVec 5) ≠ 19#5 by decide, show (30#5 : BitVec 5) ≠ 20#5 by decide,
    show (30#5 : BitVec 5) ≠ 7#5 by decide, show (30#5 : BitVec 5) ≠ 22#5 by decide, if_false] at hC3 ⊢
  generalize hM3 : (M2.write64 (b + 0x40#64) (s0.regs.regs 29#5)).write64 (b + 0x40#64 + 8#64) (s0.regs.regs 30#5) = M3
    at q9 hC3
  -- idx 10: add x29, sp, #0x40
  refine go hP hrun hC3 S 10 _ (by rfl) (ex_add_gpr_sp 29#5 (by decide) 0x040#12) ?_
  rw [A4]
  refine hk _ M3 ?_ hC3 ?_
  · constructor <;> first
      | (simp [upd]; done)
      | (simp [upd]; rfl)
      | (intro k h1 h2
         have n5 : k ≠ 5#5 := by rintro rfl; simp at h1
         have n7 : k ≠ 7#5 := by rintro rfl; simp at h1
         have n19 : k ≠ 19#5 := by rintro rfl; simp at h1
         have n20 : k ≠ 20#5 := by rintro rfl; simp at h1
         have n21 : k ≠ 21#5 := by rintro rfl; simp at h1
         have n22 : k ≠ 22#5 := by rintro rfl; simp at h1
         have n29 : k ≠ 29#5 := by rintro rfl; simp at h2
         simp [upd, n5, n7, n19, n20, n21, n22, n29])
  · unfold Sv
    simp only [← hb]
    exact Satisfies.of_eq q9 (by ac_rfl)

end AeadNoLeaksSeal.Seal.PartC
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartC
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
/-! # Part C: input and output buffers, read arguments, frames -/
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

/-- Non-overlapping buffers: the after-state of a concatenation. -/
theorem post_append (b : IoBuf) (hb : b.mode ≠ .overlap) (y z : List (BitVec 8)) :
    b.post (y ++ z) = b.post y ∗ ((b.out + BitVec.ofNat 64 y.length) ↦ₛ z) := by
  rcases hmode : b.mode with _ | ro | _
  · simp only [IoBuf.post, hmode]; rw [pointsToBytes_append]
  · simp only [IoBuf.post, hmode]; rw [pointsToBytes_append, sepConj_assoc]
  · exact absurd hmode hb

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

/-- A read argument inside the output region, read again from a later memory holding the region,
lies in the region split at `n`. -/
theorem readInside_transfer {s s' : State} {out a : BitVec 64} {o bs : List (BitVec 8)} {F F' : SepProp}
    (h : s.mem ⊨ (out ↦ₛ o) ∗ F) (h' : s'.mem ⊨ (out ↦ₛ o) ∗ F')
    (hr : ReadInside s a bs [(out, o.length)]) (n : Nat) (hn : n ≤ o.length) :
    ReadInside s' a bs [(out, n), (out + BitVec.ofNat 64 n, o.length - n)] := by
  obtain ⟨h1, h2⟩ := hr
  have hin : ∀ i, i < bs.length → InRegion out o.length (a + BitVec.ofNat 64 i) := by
    intro i hi
    obtain ⟨r, hr, hx⟩ := h2 i hi
    simp only [List.mem_singleton] at hr
    subst hr; exact hx
  refine ⟨?_, fun i hi => ?_⟩
  · rw [← readBytes_transfer h h' bs.length a hin]; exact h1
  · have hx := hin i hi
    unfold InRegion at hx
    by_cases hlt : (a + BitVec.ofNat 64 i - out).toNat < n
    · exact ⟨_, List.mem_cons_self, hlt⟩
    · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      unfold InRegion
      have hn64 : (BitVec.ofNat 64 n).toNat = n := by simp; omega
      have : (a + BitVec.ofNat 64 i - (out + BitVec.ofNat 64 n)).toNat =
          (a + BitVec.ofNat 64 i - out).toNat - n := by
        rw [show a + BitVec.ofNat 64 i - (out + BitVec.ofNat 64 n) =
          (a + BitVec.ofNat 64 i - out) - BitVec.ofNat 64 n by bv_omega]
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hn64]; omega), hn64]
      dsimp only
      rw [this]; omega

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

end AeadNoLeaksSeal.Seal.PartC
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartC
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
/-! # Part C: lengths, little-endian words, flags -/
/-! ## ChaCha20 lengths (as in `Solutions/ChachaPolyKseal/SealMath.lean`) -/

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

end AeadNoLeaksSeal.Seal.PartC
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartC
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
/-! # Part C: the entry, the frame, the outcomes, the `BUFFER_TOO_SMALL` path -/
/-- The spatial precondition of `EVP_AEAD_CTX_seal` without its frame, with the lent data. -/
def Y (env : LibEnv) (g : OneG) (o : TlBlocks) (s0 : State) : SepProp :=
  bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ ioSp g.io ∗ (s0.readReg64 .x2 ↦ₛ g.lenCell) ∗
    argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ∗
    wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗
    argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗ libState repC env o (allocLog s0.trace) ∗ Lent env.pl

/-- The pure precondition of `EVP_AEAD_CTX_seal`. -/
def Pure (k : Kind) (env : LibEnv) (g : OneG) (s0 : State) : Prop :=
  CtxOk env.pl k g.ctx.key g.ctx.tl g.ctx.c ∧ g.io.inp = s0.readReg64 .x6 ∧
    g.io.out = s0.readReg64 .x1 ∧ (s0.readReg64 .x7).toNat = g.io.x.length ∧ g.io.chk = g.io.x.length ∧
    g.io.o.length = outRegionLen g.io g.io.x.length (s0.readReg64 .x3).toNat ∧
    (s0.readReg64 .x5).toNat = g.nonce.length ∧ g.lenCell.length = 8

abbrev sealS (k : Kind) (cpu : V2.Cpu) (env : LibEnv) : Spec (OneG × TlBlocks) :=
  ctxSealSpec (fr "EVP_AEAD_CTX_seal") repC k cpu env

theorem rr (s : State) (i : BitVec 5) (h : i ≠ 31#5 := by decide) : s.readReg64 (.gpr i) = s.regs.regs i := by
  rw [readGpr_unfold, if_neg h]

theorem pre_eq (k : Kind) (cpu : V2.Cpu) (env : LibEnv) (g : OneG) (o : TlBlocks) (s0 : State) :
    (sealS k cpu env).pre (g, o) s0 ∗ Lent env.pl =
      ⌜Pure k env g s0⌝ ∗ ⌜g.io.Ok⌝ ∗ (Y env g o s0 ∗ frame s0 5632) := by
  simp only [sealS, ctxSealSpec, Spec.allowOomWhen, ioPre_eq, Y, Pure]
  have : fr "EVP_AEAD_CTX_seal" = 5632 := rfl
  rw [this]
  ac_rfl

theorem entry {k : Kind} {cpu : V2.Cpu} {env : LibEnv} {g : OneG} {o : TlBlocks} {s0 : State} {R : SepProp}
    (hW : s0.mem ⊨ UserSpace.within ((sealS k cpu env).pre (g, o) s0 ∗ Lent env.pl) ∗ R) :
    Pure k env g s0 ∧ g.io.Ok ∧ UserSpace.Range (s0.sp - 5632#64) 5632 ∧
      s0.mem ⊨ memRegion (s0.sp - 5632#64) 5632 ∗ UserSpace.within (Y env g o s0) ∗ R := by
  rw [pre_eq] at hW
  obtain ⟨h1, hW⟩ := AeadNoLeaksSeal.B.within_pure (AeadNoLeaksSeal.B.within_split' hW)
  obtain ⟨h2, hW⟩ := AeadNoLeaksSeal.B.within_pure (AeadNoLeaksSeal.B.within_split' hW)
  have hW := AeadNoLeaksSeal.B.within_split' hW
  have hW' : s0.mem ⊨ UserSpace.within (frame s0 5632) ∗ (UserSpace.within (Y env g o s0) ∗ R) :=
    Satisfies.of_eq hW (by ac_rfl)
  refine ⟨h1, h2, AeadNoLeaksSeal.B.rng_stack hW' (by omega), ?_⟩
  exact AeadNoLeaksSeal.B.unwithin hW'

end AeadNoLeaksSeal.Seal.PartC
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartC
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
/-- The frame of `EVP_AEAD_CTX_seal` from the callee frames, its locals and its saved registers. -/
theorem frame_merge {m : Memory} {s0 : State} {F : SepProp}
    (h : m ⊨ memRegion (s0.sp - 5632#64) 5520 ∗ memRegion (s0.sp - 112#64) 64 ∗
      memRegion (s0.sp - 48#64) 48 ∗ F) : m ⊨ frame s0 5632 ∗ F := by
  have h1 := AeadNoLeaksSeal.sat_merge (by bv_omega) (by omega) (by omega) h
  have h2 := AeadNoLeaksSeal.sat_merge (n := 5520 + 64) (k := 48) (by bv_omega) (by omega) (by omega) h1
  exact h2

/-- The outcome of a return. -/
theorem post_any {k : Kind} {env : LibEnv} {g : OneG} {o : TlBlocks} {s0 sm sf : State} {R : SepProp}
    {y lc : List (BitVec 8)} (hy : y.length = g.io.o.length) (hlc : lc.length = 8)
    (ht : sf.trace = sm.trace)
    (h : sf.mem ⊨ frame s0 5632 ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗ wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗
      argPost g.adAt g.adAddr g.ad ∗ g.io.post y ∗ (s0.readReg64 .x2 ↦ₛ lc) ∗
      libAfter repC env .grow o [] [] s0 sm ∗ Lent env.pl ∗ R) :
    sf.mem ⊨ (sealS k cpu env).post (g, o) s0 sf ∗ Lent env.pl ∗ R := by
  have e1 : fr "EVP_AEAD_CTX_seal" = 5632 := rfl
  have hio : g.io.post y ⊢ ioAny g.io := fun hh hp =>
    SepProp.holds_sepExists_iff.mpr ⟨y, pure_sepConj_holds.mpr ⟨hy, hp⟩⟩
  have hreg : (s0.readReg64 .x2 ↦ₛ lc) ⊢ memRegion (s0.readReg64 .x2) 8 :=
    PartA.bytes_entails_memRegion' _ _ hlc
  simp only [sealS, ctxSealSpec, Spec.allowOomWhen, e1]
  rw [PartA.libAfter_tr (s0 := s0) (s0' := s0) (sf := sf) (sf' := sm) rfl ht]
  have h' := Satisfies.mono (sepConj_mono hio (sepConj_mono hreg (Entails.refl _)))
    (Satisfies.of_eq h (by ac_rfl) : sf.mem ⊨ g.io.post y ∗ (s0.readReg64 .x2 ↦ₛ lc) ∗
      (frame s0 5632 ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗ wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗
      argPost g.adAt g.adAddr g.ad ∗ libAfter repC env .grow o [] [] s0 sm ∗ Lent env.pl ∗ R))
  exact Satisfies.of_eq h' (by ac_rfl)

/-- The out-of-memory outcome. -/
theorem oom_err {k : Kind} {env : LibEnv} {g : OneG} {o : TlBlocks} {s0 sf : State} {R : SepProp}
    (hq : NoRoom env s0 o.missing)
    (hs : sf.status = .OutOfMemory) (h : sf.mem ⊨ R) : Outcome env.pl (sealS k cpu env) (g, o) R s0 sf := by
  refine Or.inr (Or.inr (Or.inr ⟨hs, ?_⟩))
  show sf.mem ⊨ ⌜NoRoom env s0 o.missing⌝ ∗ R
  rw [sat_pure_sep]; exact ⟨hq, h⟩

/-! # Part C: the path `max_out_len < in_len` (`CIPHER_R_BUFFER_TOO_SMALL`) -/
theorem upd_hi {r : BitVec 5 → BitVec 64} {i j : BitVec 5} {x : BitVec 64} (h1 : 19 ≤ j.toNat)
    (h2 : j.toNat < 30) (hi : i.toNat < 19 ∨ i.toNat = 30 := by decide) : upd r i x j = r j :=
  upd_ne _ _ (by rintro rfl; omega)

theorem pathErr {k : Kind} {env : LibEnv} (hE : EnvOk cpu env ex) {g : OneG} {o : TlBlocks} {s0 : State}
    {R : SepProp} (hrun : s0.status = .Running) (hal : s0.sp &&& 0b1111#64 = 0#64)
    (hp : Pure k env g s0) (hok : g.io.Ok)
    (hlt : (s0.regs.regs 3#5).toNat < (s0.regs.regs 7#5).toNat)
    {r : BitVec 5 → BitVec 64} {m : Memory} (hr : ProRegs s0 r) (hC : (P env.pl ex).CodeLoaded m)
    (hm : m ⊨ memRegion (s0.sp - 112#64) 64 ∗ Sv s0 ∗
      (memRegion (s0.sp - 5632#64) 5520 ∗ UserSpace.within (Y env g o s0) ∗ R)) :
    Reach cpu (P env.pl ex) (St env.pl s0 6584 r (s0.sp - 112#64)
      (AddWithCarry64 (s0.regs.regs 3#5) (~~~(s0.regs.regs 7#5)) true).2 m s0.vregs.regs)
      (Outcome env.pl (sealS k cpu env) (g, o) R s0) := by
  have S := sl_seal
  have hP := placeable hE
  have hal1 : (s0.sp - 112#64) &&& 0b1111#64 = 0#64 := align_sub _ 112 (by decide) (by decide) hal
  obtain ⟨hctx, hinp, hout, hn, hchk, hol, hnl, hlc⟩ := hp
  rw [rr s0 7#5] at hn
  have e3 : s0.readReg64 .x3 = s0.regs.regs 3#5 := rr s0 3#5
  have hMo : (s0.regs.regs 3#5).toNat ≤ g.io.o.length := by
    rw [hol, e3]; unfold outRegionLen; split <;> omega
  -- idx 11: no branch
  refine go hP hrun hC S 11 _ (by rfl) (ex_bcond .CS 0x24#64) ?_
  have hc : ConditionHolds .CS (AddWithCarry64 (s0.regs.regs 3#5) (~~~(s0.regs.regs 7#5)) true).2 =
      false := by
    simp only [ConditionHolds, subs_carry, decide_eq_false_iff_not]; omega
  simp only [hc, Bool.false_eq_true, if_false]
  rw [A4]
  -- idx 12..17
  refine go_adrp hP hrun hC S 12 6588 3#5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun t => ?_)
  refine go hP hrun hC S 14 _ (by rfl) (ex_movz32 0#5 (by decide) 0x1e#16) ?_
  rw [A4]
  refine go hP hrun hC S 15 _ (by rfl) (ex_mov_wzr 1#5 (by decide)) ?_
  rw [A4]
  refine go hP hrun hC S 16 _ (by rfl) (ex_movz32 2#5 (by decide) 0x67#16) ?_
  rw [A4]
  refine go hP hrun hC S 17 _ (by rfl) (ex_movz32 4#5 (by decide) 0x8e#16) ?_
  rw [A4]
  refine go_call hP hrun hC S 18 6612 0x14bc "ERR_put_error" (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  -- the memory for the call
  have hm1 : m ⊨ UserSpace.within (Y env g o s0) ∗ (memRegion (s0.sp - 5632#64) (1264 + 4256) ∗
      memRegion (s0.sp - 112#64) 64 ∗ Sv s0 ∗ R) := Satisfies.of_eq hm (by ac_rfl)
  have hm2 := AeadNoLeaksSeal.B.unwithin hm1
  unfold Y at hm2
  have hm3 : m ⊨ memRegion (s0.sp - 5632#64) (1264 + 4256) ∗ (memRegion (s0.sp - 112#64) 64 ∗ Sv s0 ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ ioSp g.io ∗ (s0.readReg64 .x2 ↦ₛ g.lenCell) ∗
      argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ∗
      wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗
      argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗ libState repC env o (allocLog s0.trace) ∗ Lent env.pl ∗ R) :=
    Satisfies.of_eq hm2 (by ac_rfl)
  have hm4 := AeadNoLeaksSeal.sat_split 1264 4256 (by omega) hm3
  rw [show s0.sp - 5632#64 + BitVec.ofNat 64 1264 = s0.sp - 112#64 - 4256#64 by bv_omega] at hm4
  set F : SepProp := memRegion (s0.sp - 5632#64) 1264 ∗ memRegion (s0.sp - 112#64) 64 ∗ Sv s0 ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ ioSp g.io ∗ (s0.readReg64 .x2 ↦ₛ g.lenCell) ∗
      argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ∗
      wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗
      argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗ R with hF
  have hm5 : m ⊨ libState repC env o (allocLog s0.trace) ∗ memRegion (s0.sp - 112#64 - 4256#64) 4256 ∗ Lent env.pl ∗ F :=
    Satisfies.of_eq hm4 (by rw [hF]; ac_rfl)
  refine call_put hE o F hrun hal1 hC hm5 (fun sf hret hpost => ?_) (fun hq sf hs hsf => ?_)
  rotate_left
  · exact oom_err hq hs (by rw [hF] at hsf; simp only [← sepConj_assoc] at hsf; exact sat_right hsf)
  -- back from `ERR_put_error`
  have hs : sf = mkS sf (A env.pl (6612 + 4)) sf.regs.regs (s0.sp - 112#64) sf.pstate sf.mem
      sf.vregs.regs := by
    conv => lhs; rw [← mkS_self sf]
    rw [hret.pc, hret.sp, upd_same]
  refine Reach.congr hs.symm ?_
  refine go hP hret.running hret.code S 19 _ (by rfl) (ex_b 0x54#64) ?_
  rw [Abr env.pl (6612 + 4) 6700 0x54#64 (by decide)]
  have hk : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → sf.regs.regs j = r j := by
    intro j h1 h2; rw [hret.kept j h1 h2]; repeat rw [upd_hi h1 h2]
  set M := (s0.regs.regs 3#5).toNat with hM
  obtain ⟨Rest, hsp, hjoin⟩ := io_split g.io M hok hMo
  rw [hF] at hpost
  have q1 : sf.mem ⊨ ioSp g.io ∗ ((s0.readReg64 .x2 ↦ₛ g.lenCell) ∗ memRegion (s0.sp - 5632#64) 1264 ∗
      memRegion (s0.sp - 112#64 - 4256#64) 4256 ∗ Sv s0 ∗ memRegion (s0.sp - 112#64) 64 ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ∗
      wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗
      argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗ libAfter repC env .create o [] [] s0 sf ∗
      Lent env.pl ∗ R) := Satisfies.of_eq hpost (by ac_rfl)
  have q2 := sat_sep_mono q1 hsp
  rw [sepConj_assoc] at q2
  have q3 := AeadNoLeaksSeal.sat_bytes_region M (by simp; omega) q2
  have q4 : sf.mem ⊨ (s0.readReg64 .x2 ↦ₛ g.lenCell) ∗ (memRegion g.io.out M ∗ Rest ∗
      memRegion (s0.sp - 5632#64) 1264 ∗
      memRegion (s0.sp - 112#64 - 4256#64) 4256 ∗ Sv s0 ∗ memRegion (s0.sp - 112#64) 64 ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ∗
      wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗
      argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗ libAfter repC env .create o [] [] s0 sf ∗
      Lent env.pl ∗ R) := Satisfies.of_eq q3 (by ac_rfl)
  have q5 := AeadNoLeaksSeal.sat_bytes_region 8 hlc q4
  have q6 : sf.mem ⊨ memRegion (s0.sp - 5632#64) 1264 ∗ memRegion (s0.sp - 112#64 - 4256#64) 4256 ∗
      (memRegion g.io.out M ∗ memRegion (s0.readReg64 .x2) 8 ∗ Rest ∗ Sv s0 ∗
      memRegion (s0.sp - 112#64) 64 ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ∗
      wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗
      argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗ libAfter repC env .create o [] [] s0 sf ∗
      Lent env.pl ∗ R) := Satisfies.of_eq q5 (by ac_rfl)
  have q7 := AeadNoLeaksSeal.sat_merge (by bv_omega) (by omega) (by omega) q6
  set G : SepProp := memRegion (s0.sp - 112#64) 64 ∗ Rest ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ∗
      wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗
      argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗ libAfter repC env .create o [] [] s0 sf ∗
      Lent env.pl ∗ R with hG
  have q8 : sf.mem ⊨ memRegion g.io.out M ∗ memRegion (s0.readReg64 .x2) 8 ∗ Sv s0 ∗
      memRegion (s0.sp - 5632#64) 5520 ∗ G := Satisfies.of_eq q7 (by rw [hG]; ac_rfl)
  refine Reach.mono (tail (sealS k cpu env) (g, o) R G hE hret.running hret.code hal g.io.out
    (s0.readReg64 .x2) M (by rw [hk 20#5 (by decide) (by decide), hr.x20])
    (by rw [hk 21#5 (by decide) (by decide), hr.x21, hout, rr s0 1#5])
    (by rw [hk 19#5 (by decide) (by decide), hr.x19, rr s0 2#5]) q8
    (fun j h1 h2 => by rw [hk j (by omega) (by omega), hr.kept j h1 h2])
    (fun j h1 h2 => hret.vkept j h1 h2) (fun sf' hx0 htr hs' => ?_)) (fun _ hd => outcome_of_done hd)
  have hrsm : (g.io.post (zeros M ++ g.io.o.drop M)) = g.io.post (zeros M ++ g.io.o.drop M) := rfl
  rw [hG] at hs'
  have r1 : sf'.mem ⊨ ((g.io.out ↦ₛ zeros M) ∗ Rest) ∗ (memRegion (s0.sp - 48#64) 48 ∗
      (s0.readReg64 .x2 ↦ₛ zeros 8) ∗ memRegion (s0.sp - 5632#64) 5520 ∗
      memRegion (s0.sp - 112#64) 64 ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ∗
      wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗
      argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗ libAfter repC env .create o [] [] s0 sf ∗
      Lent env.pl ∗ R) := Satisfies.of_eq hs' (by ac_rfl)
  have r2 := sat_sep_mono r1 (hjoin (zeros M) (by simp [zeros]))
  have r3 : sf'.mem ⊨ argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ∗
      (argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗ g.io.post (zeros M ++ g.io.o.drop M) ∗
      memRegion (s0.sp - 48#64) 48 ∗
      (s0.readReg64 .x2 ↦ₛ zeros 8) ∗ memRegion (s0.sp - 5632#64) 5520 ∗
      memRegion (s0.sp - 112#64) 64 ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗
      libAfter repC env .create o [] [] s0 sf ∗ Lent env.pl ∗ R) := Satisfies.of_eq r2 (by ac_rfl)
  have r4 := sat_sep_mono r3 (argPre_post _ _ _ _ _)
  have r5 : sf'.mem ⊨ argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗
      (argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗ g.io.post (zeros M ++ g.io.o.drop M) ∗
      memRegion (s0.sp - 48#64) 48 ∗
      (s0.readReg64 .x2 ↦ₛ zeros 8) ∗ memRegion (s0.sp - 5632#64) 5520 ∗
      memRegion (s0.sp - 112#64) 64 ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗
      libAfter repC env .create o [] [] s0 sf ∗ Lent env.pl ∗ R) := Satisfies.of_eq r4 (by ac_rfl)
  have r6 := sat_sep_mono r5 (argPre_post _ _ _ _ _)
  have r7 : sf'.mem ⊨ memRegion (s0.sp - 5632#64) 5520 ∗ memRegion (s0.sp - 112#64) 64 ∗
      memRegion (s0.sp - 48#64) 48 ∗ (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗ wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗
      argPost g.adAt g.adAddr g.ad ∗ g.io.post (zeros M ++ g.io.o.drop M) ∗
      (s0.readReg64 .x2 ↦ₛ zeros 8) ∗ libAfter repC env .create o [] [] s0 sf ∗ Lent env.pl ∗ R) :=
    Satisfies.of_eq r6 (by ac_rfl)
  have r8 := frame_merge r7
  refine post_any (y := zeros M ++ g.io.o.drop M) (lc := zeros 8) (sm := sf) (by simp [zeros]; omega)
    (by simp [zeros]) htr (Satisfies.of_eq (Satisfies.mono (sepConj_mono (Entails.refl _) (sepConj_mono
      (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono
      (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono
      PartA.libAfter_grow (Entails.refl _))))))))) r8) (by ac_rfl))

end AeadNoLeaksSeal.Seal.PartC
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartC
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
/-! # Part C: the call setup of `EVP_AEAD_CTX_seal` (indices 20 to 32) -/
/-- The registers at the call of `EVP_AEAD_CTX_sealv` (index 33). -/
structure CallRegs (s0 : State) (r : BitVec 5 → BitVec 64) : Prop where
  x0 : r 0#5 = s0.regs.regs 0#5
  x1 : r 1#5 = s0.sp - 112#64 + 0x28#64
  x2 : r 2#5 = 1#64
  x3 : r 3#5 = s0.regs.regs 1#5 + s0.regs.regs 7#5
  x4 : r 4#5 = s0.regs.regs 2#5
  x5 : r 5#5 = s0.regs.regs 3#5 - s0.regs.regs 7#5
  x6 : r 6#5 = s0.regs.regs 4#5
  x7 : r 7#5 = s0.regs.regs 5#5
  x19 : r 19#5 = s0.regs.regs 2#5
  x20 : r 20#5 = s0.regs.regs 3#5
  x21 : r 21#5 = s0.regs.regs 1#5
  x22 : r 22#5 = s0.regs.regs 7#5
  x29 : r 29#5 = s0.sp - 112#64 + 0x40#64
  kept : ∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k

/-- The locals at the call: the AAD array `[sp + 0x18]` at `[sp]` with its length 1, the AAD chunk at
`sp + 0x18`, the iovec at `sp + 0x28`; 8 bytes unused at `sp + 0x10`. -/
def Loc (s0 : State) (adA adL : BitVec 64) : SepProp :=
  let b := s0.sp - 112#64
  (b ↦₆₄ (b + 0x18#64)) ∗ ((b + 0x08#64) ↦₆₄ 1#64) ∗ memRegion (b + 0x10#64) 8 ∗
    ((b + 0x18#64) ↦₆₄ adA) ∗ ((b + 0x20#64) ↦₆₄ adL) ∗
    ((b + 0x28#64) ↦₆₄ s0.regs.regs 1#5) ∗ ((b + 0x30#64) ↦₆₄ s0.regs.regs 6#5) ∗
    ((b + 0x38#64) ↦₆₄ s0.regs.regs 7#5)

theorem sat_rot {m : Memory} {A F : SepProp} (h : m ⊨ A ∗ F) : m ⊨ F ∗ A :=
  Satisfies.of_eq h (sepConj_comm _ _)

theorem sat_swap {m : Memory} {A B F : SepProp} (h : m ⊨ A ∗ B ∗ F) : m ⊨ B ∗ A ∗ F :=
  Satisfies.of_eq h (by ac_rfl)

theorem cw {m : Memory} {x y : BitVec 64} (hw : m.canWrite y 8 = true) (h : x = y) :
    m.canWrite x 8 = true := h ▸ hw

theorem sat_back2 {m : Memory} {A B F : SepProp} (h : m ⊨ A ∗ B ∗ F) : m ⊨ F ∗ (A ∗ B) :=
  Satisfies.of_eq h (by ac_rfl)

theorem setup (hP : bsslAeadLib.Placeable pl) {s0 sb : State} (hrun : sb.status = .Running)
    {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (hC : (P pl ex).CodeLoaded m) (hal : s0.sp &&& 0b1111#64 = 0#64) (hr : ProRegs s0 r)
    {adA adL : BitVec 64} {G : SepProp} {Q : State → Prop}
    (hm : m ⊨ memRegion (s0.sp - 112#64) 64 ∗ (s0.sp ↦₆₄ adA) ∗ ((s0.sp + 8#64) ↦₆₄ adL) ∗ G)
    (hk : ∀ (r' : BitVec 5 → BitVec 64) (M : Memory), CallRegs s0 r' → (P pl ex).CodeLoaded M →
      (M ⊨ Loc s0 adA adL ∗ (s0.sp ↦₆₄ adA) ∗ ((s0.sp + 8#64) ↦₆₄ adL) ∗ G) →
      Reach cpu (P pl ex) (St pl sb 6672 r' (s0.sp - 112#64) ps M v) Q) :
    Reach cpu (P pl ex) (St pl sb 6620 r (s0.sp - 112#64) ps m v) Q := by
  have S := sl_seal
  have hal1 : (s0.sp - 112#64) &&& 0b1111#64 = 0#64 := align_sub _ 112 (by decide) (by decide) hal
  -- the 64 bytes of locals as eight cells, in the order they are written
  have h1 := AeadNoLeaksSeal.sat_split 16 48 (by omega) hm
  have h2 := AeadNoLeaksSeal.sat_split 16 32 (by omega) (Satisfies.of_eq h1 (by ac_rfl) :
    m ⊨ memRegion (s0.sp - 112#64 + BitVec.ofNat 64 16) (16 + 32) ∗ (memRegion (s0.sp - 112#64) 16 ∗
      (s0.sp ↦₆₄ adA) ∗ ((s0.sp + 8#64) ↦₆₄ adL) ∗ G))
  have h3 := AeadNoLeaksSeal.sat_split 16 16 (by omega) (Satisfies.of_eq h2 (by ac_rfl) :
    m ⊨ memRegion (s0.sp - 112#64 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16) (16 + 16) ∗
      (memRegion (s0.sp - 112#64 + BitVec.ofNat 64 16) 16 ∗ memRegion (s0.sp - 112#64) 16 ∗
      (s0.sp ↦₆₄ adA) ∗ ((s0.sp + 8#64) ↦₆₄ adL) ∗ G))
  rw [show s0.sp - 112#64 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 =
      s0.sp - 112#64 + 0x30#64 by bv_omega,
    show s0.sp - 112#64 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 = s0.sp - 112#64 + 0x20#64 by bv_omega,
    show s0.sp - 112#64 + BitVec.ofNat 64 16 = s0.sp - 112#64 + 0x10#64 by bv_omega] at h3
  obtain ⟨u4, u5, h4⟩ := AeadNoLeaksSeal.sat_cells2 h3
  obtain ⟨u6, u7, h5⟩ := AeadNoLeaksSeal.sat_cells2 (Satisfies.of_eq h4 (by ac_rfl) :
    m ⊨ memRegion (s0.sp - 112#64 + 0x30#64) 16 ∗ ((s0.sp - 112#64 + 0x20#64) ↦₆₄ u4) ∗
      ((s0.sp - 112#64 + 0x20#64 + 8#64) ↦₆₄ u5) ∗
      (memRegion (s0.sp - 112#64 + 0x10#64) 16 ∗ memRegion (s0.sp - 112#64) 16 ∗
      (s0.sp ↦₆₄ adA) ∗ ((s0.sp + 8#64) ↦₆₄ adL) ∗ G))
  obtain ⟨u2, u3, h6⟩ := AeadNoLeaksSeal.sat_cells2 (Satisfies.of_eq h5 (by ac_rfl) :
    m ⊨ memRegion (s0.sp - 112#64 + 0x10#64) 16 ∗ ((s0.sp - 112#64 + 0x30#64) ↦₆₄ u6) ∗
      ((s0.sp - 112#64 + 0x30#64 + 8#64) ↦₆₄ u7) ∗ ((s0.sp - 112#64 + 0x20#64) ↦₆₄ u4) ∗
      ((s0.sp - 112#64 + 0x20#64 + 8#64) ↦₆₄ u5) ∗
      (memRegion (s0.sp - 112#64) 16 ∗ (s0.sp ↦₆₄ adA) ∗ ((s0.sp + 8#64) ↦₆₄ adL) ∗ G))
  obtain ⟨u0, u1, h7⟩ := AeadNoLeaksSeal.sat_cells2 (Satisfies.of_eq h6 (by ac_rfl) :
    m ⊨ memRegion (s0.sp - 112#64) 16 ∗ ((s0.sp - 112#64 + 0x10#64) ↦₆₄ u2) ∗
      ((s0.sp - 112#64 + 0x10#64 + 8#64) ↦₆₄ u3) ∗ ((s0.sp - 112#64 + 0x30#64) ↦₆₄ u6) ∗
      ((s0.sp - 112#64 + 0x30#64 + 8#64) ↦₆₄ u7) ∗ ((s0.sp - 112#64 + 0x20#64) ↦₆₄ u4) ∗
      ((s0.sp - 112#64 + 0x20#64 + 8#64) ↦₆₄ u5) ∗
      ((s0.sp ↦₆₄ adA) ∗ ((s0.sp + 8#64) ↦₆₄ adL) ∗ G))
  rw [show s0.sp - 112#64 + 0x10#64 + 8#64 = s0.sp - 112#64 + 0x18#64 by bv_omega,
    show s0.sp - 112#64 + 0x20#64 + 8#64 = s0.sp - 112#64 + 0x28#64 by bv_omega,
    show s0.sp - 112#64 + 0x30#64 + 8#64 = s0.sp - 112#64 + 0x38#64 by bv_omega] at h7
  -- the reads of idx 20
  obtain ⟨eA, cA, -⟩ := sat64_read (sat_right hm)
  obtain ⟨eB, cB, -⟩ := sat64_read (sat_right (sat_right hm))
  have a29 : r 29#5 + 0x30#64 = s0.sp := by rw [hr.x29]; bv_omega
  have a29' : s0.sp + 8#64 = r 29#5 + 0x30#64 + 8#64 := by rw [a29]
  refine go hP hrun hC S 20 _ (by rfl) (ex_ldp64_gpr 9#5 10#5 29#5 (by decide) (by decide) (by decide)
    0x30#64 (by rw [a29]; exact cA) (by rw [← a29']; exact cB)) ?_
  rw [A4, ← a29', a29, eA, eB]
  refine go hP hrun hC S 21 _ (by rfl) (ex_mov 8#5 4#5 (by decide) (by decide)) ?_
  rw [A4]
  -- idx 22: stp x21, x6, [x29, #-0x18]
  have p0 : m ⊨ ((s0.sp - 112#64 + 0x28#64) ↦₆₄ u5) ∗ ((s0.sp - 112#64 + 0x30#64) ↦₆₄ u6) ∗
      ((s0.sp - 112#64 + 0x18#64) ↦₆₄ u3) ∗ ((s0.sp - 112#64 + 0x20#64) ↦₆₄ u4) ∗
      ((s0.sp - 112#64 + 0x38#64) ↦₆₄ u7) ∗ ((s0.sp - 112#64) ↦₆₄ u0) ∗
      ((s0.sp - 112#64 + 8#64) ↦₆₄ u1) ∗ ((s0.sp - 112#64 + 0x10#64) ↦₆₄ u2) ∗
      ((s0.sp ↦₆₄ adA) ∗ ((s0.sp + 8#64) ↦₆₄ adL) ∗ G) := Satisfies.of_eq h7 (by ac_rfl)
  obtain ⟨-, -, w1⟩ := sat64_read p0
  obtain ⟨-, -, w2⟩ := sat64_read (sat_swap p0)
  refine goC hP hrun hC S 22 _ (by rfl) (ex_stp64_gpr 21#5 6#5 29#5 (by decide) (by decide) (by decide) 0xffffffffffffffe8#64
    (cw w1 (by simp only [upd_apply, reduceIte, BitVec.reduceEq, hr.x29]; bv_omega))
    (cw w2 (by simp only [upd_apply, reduceIte, BitVec.reduceEq, hr.x29]; bv_omega))) (fun hC1 => ?_)
  simp only [upd_apply, reduceIte, BitVec.reduceEq] at hC1 ⊢
  have a22 : s0.sp - 112#64 + 0x40#64 + 18446744073709551592#64 = s0.sp - 112#64 + 0x28#64 := by
    bv_omega
  have a22' : s0.sp - 112#64 + 0x28#64 + 8#64 = s0.sp - 112#64 + 0x30#64 := by bv_omega
  rw [hr.x29, hr.x21, hr.x6, a22, a22'] at hC1 ⊢
  rw [A4]
  have p1 := sat64_write (sat_swap (sat64_write p0 (s0.regs.regs 1#5))) (s0.regs.regs 6#5)
  generalize hM1 : (m.write64 (s0.sp - 112#64 + 0x28#64) (s0.regs.regs 1#5)).write64
    (s0.sp - 112#64 + 0x30#64) (s0.regs.regs 6#5) = M1 at hC1 p1 ⊢
  have p2 := sat_back2 p1
  simp only [sepConj_assoc] at p2
  -- idx 23..27
  refine go hP hrun hC1 S 23 _ (by rfl) (ex_sub_imm 1#5 29#5 (by decide) (by decide) 0x018#12) ?_
  rw [A4]
  refine go hP hrun hC1 S 24 _ (by rfl) (ex_add_shift0 3#5 21#5 22#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC1 S 25 _ (by rfl) (ex_movz32 2#5 (by decide) 1#16) ?_
  rw [A4]
  refine go hP hrun hC1 S 26 _ (by rfl) (ex_mov 4#5 19#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC1 S 27 _ (by rfl) (ex_mov 6#5 8#5 (by decide) (by decide)) ?_
  rw [A4]
  -- idx 28: stp x9, x10, [sp, #0x18]
  obtain ⟨-, -, w3⟩ := sat64_read p2
  obtain ⟨-, -, w4⟩ := sat64_read (sat_swap p2)
  have a28 : s0.sp - 112#64 + 0x18#64 + 8#64 = s0.sp - 112#64 + 0x20#64 := by bv_omega
  refine goC hP hrun hC1 S 28 _ (by rfl) (ex_stp64_sp 9#5 10#5 (by decide) (by decide) 0x18#64 hal1
    w3 (cw w4 a28)) (fun hC2 => ?_)
  simp only [upd_apply, reduceIte, BitVec.reduceEq] at hC2 ⊢
  rw [a28] at hC2 ⊢
  rw [A4]
  have p3 := sat64_write (sat_swap (sat64_write p2 adA)) adL
  generalize hM2 : (M1.write64 (s0.sp - 112#64 + 0x18#64) adA).write64
    (s0.sp - 112#64 + 0x20#64) adL = M2 at hC2 p3 ⊢
  have p4 := sat_back2 p3
  simp only [sepConj_assoc] at p4
  -- idx 29, 30
  refine go hP hrun hC2 S 29 _ (by rfl) (ex_movz32 9#5 (by decide) 1#16) ?_
  rw [A4]
  refine go hP hrun hC2 S 30 _ (by rfl) (ex_add_gpr_sp 10#5 (by decide) 0x018#12) ?_
  rw [A4]
  -- idx 31: stur x22, [x29, #-8]
  obtain ⟨-, -, w5⟩ := sat64_read p4
  refine goC hP hrun hC2 S 31 _ (by rfl) (ex_stur64 22#5 29#5 (by decide) (by decide)
    0xfffffffffffffff8#64
    (cw w5 (by simp only [upd_apply, reduceIte, BitVec.reduceEq, hr.x29]; bv_omega))) (fun hC3 => ?_)
  simp only [upd_apply, reduceIte, BitVec.reduceEq] at hC3 ⊢
  have a31 : s0.sp - 112#64 + 0x40#64 + 0xfffffffffffffff8#64 = s0.sp - 112#64 + 0x38#64 := by
    bv_omega
  rw [hr.x29, hr.x22, a31] at hC3 ⊢
  rw [A4]
  have p5 := sat64_write p4 (s0.regs.regs 7#5)
  generalize hM3 : M2.write64 (s0.sp - 112#64 + 0x38#64) (s0.regs.regs 7#5) = M3 at hC3 p5 ⊢
  have p6 := sat_rot p5
  simp only [sepConj_assoc] at p6
  -- idx 32: stp x10, x9, [sp]
  obtain ⟨-, -, w6⟩ := sat64_read p6
  obtain ⟨-, -, w7⟩ := sat64_read (sat_swap p6)
  refine goC hP hrun hC3 S 32 _ (by rfl) (ex_stp64_sp 10#5 9#5 (by decide) (by decide) 0#64 hal1
    (cw w6 (by bv_omega)) (cw w7 (by bv_omega))) (fun hC4 => ?_)
  simp only [upd_apply, reduceIte, BitVec.reduceEq] at hC4 ⊢
  have e0 : s0.sp - 112#64 + 0#64 = s0.sp - 112#64 := by bv_omega
  have z1 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (1#16))) = 1#64 := by decide
  have z2 : BitVec.zeroExtend 64 (24#12) = 0x18#64 := by decide
  rw [e0, z1, z2] at hC4 ⊢
  have p7 := sat64_write (sat_swap (sat64_write p6 (s0.sp - 112#64 + 0x18#64))) 1#64
  rw [A4]
  refine hk _ _ ?_ hC4 ?_
  · have hne : ∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 →
        k ≠ 9#5 ∧ k ≠ 10#5 ∧ k ≠ 8#5 ∧ k ≠ 1#5 ∧ k ≠ 3#5 ∧ k ≠ 2#5 ∧ k ≠ 4#5 ∧ k ≠ 6#5 := by
      intro k h1 h2
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; simp at h1)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [upd_apply, reduceIte, BitVec.reduceEq]
    · exact hr.x0
    · bv_omega
    · exact hr.x21 ▸ rfl
    · exact hr.x19
    · exact hr.x5
    · exact hr.x4
    · exact hr.x7
    · exact hr.x19
    · exact hr.x20
    · exact hr.x21
    · exact hr.x22
    · exact hr.x29
    · intro k h1 h2
      obtain ⟨n9, n10, n8, n1, n3, n2, n4, n6⟩ := hne k h1 h2
      simp only [n9, n10, n8, n1, n3, n2, n4, n6, if_false]
      exact hr.kept k h1 h2
  · have p8 := sat_back2 p7
    simp only [sepConj_assoc] at p8
    have p9 : _ ⊨ ((s0.sp - 112#64 + 0x10#64) ↦₆₄ u2) ∗ (((s0.sp - 112#64) ↦₆₄ (s0.sp - 112#64 + 0x18#64)) ∗
        ((s0.sp - 112#64 + 0x08#64) ↦₆₄ 1#64) ∗
        ((s0.sp - 112#64 + 0x18#64) ↦₆₄ adA) ∗ ((s0.sp - 112#64 + 0x20#64) ↦₆₄ adL) ∗
        ((s0.sp - 112#64 + 0x28#64) ↦₆₄ s0.regs.regs 1#5) ∗ ((s0.sp - 112#64 + 0x30#64) ↦₆₄ s0.regs.regs 6#5) ∗
        ((s0.sp - 112#64 + 0x38#64) ↦₆₄ s0.regs.regs 7#5) ∗ (s0.sp ↦₆₄ adA) ∗
        ((s0.sp + 8#64) ↦₆₄ adL) ∗ G) := Satisfies.of_eq p8 (by ac_rfl)
    have p10 := AeadNoLeaksSeal.sat_cell_region p9
    exact Satisfies.of_eq p10 (by simp only [Loc]; ac_rfl)

/-! # Part C: the arguments of the call of `EVP_AEAD_CTX_sealv`, the success tail -/
/-- The iovec `EVP_AEAD_CTX_seal` passes: the input and the first `in_len` bytes of the output. -/
def vOf (g : OneG) : IoBuf := { g.io with o := g.io.o.take g.io.x.length, chk := g.io.x.length }

/-- The AAD chunk `EVP_AEAD_CTX_seal` passes. -/
def chunkOf (g : OneG) : AadChunk := ⟨g.adAt, g.adAddr, g.ad⟩

/-- The ghost of the call of `EVP_AEAD_CTX_sealv` without overlap. -/
def vgOf (g : OneG) : VecG where
  roI := false
  roA := false
  vs := [vOf g]
  as := [chunkOf g]
  nonceAt := g.nonceAt
  nonce := g.nonce
  tagBuf := g.io.o.drop g.io.x.length
  roT := false
  lenCell := g.lenCell
  q := g.q

/-- The arrays on the stack of `EVP_AEAD_CTX_seal` at the call. -/
def CS (s0 : State) (av : BitVec 64) (g : OneG) : SepProp :=
  wordsAt (s0.sp - 112#64) [av, 1#64] ∗
    bytesIn false (s0.sp - 112#64 + 0x28#64) ((vOf g).iovecBytes) ∗ bytesIn false av ((chunkOf g).ivecBytes)

theorem bytes2 (a x y : BitVec 64) :
    (a ↦ₛ (leN 8 x.toNat ++ leN 8 y.toNat)) = (a ↦₆₄ x) ∗ ((a + 8#64) ↦₆₄ y) := by
  rw [pointsToBytes_append, leN_length, cell_bytes, cell_bytes]

theorem bytes3 (a x y z : BitVec 64) :
    (a ↦ₛ (leN 8 x.toNat ++ leN 8 y.toNat ++ leN 8 z.toNat)) =
      (a ↦₆₄ x) ∗ ((a + 8#64) ↦₆₄ y) ∗ ((a + 16#64) ↦₆₄ z) := by
  rw [cell_bytes, cell_bytes, cell_bytes, List.append_assoc, pointsToBytes_append, leN_length,
    pointsToBytes_append, leN_length, show a + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = a + 16#64 by bv_omega]

theorem loc_cs {s0 : State} {g : OneG} (ho : g.io.out = s0.regs.regs 1#5)
    (hi : g.io.inp = s0.regs.regs 6#5) (hn : (s0.regs.regs 7#5).toNat = g.io.x.length) :
    Loc s0 g.adAddr (BitVec.ofNat 64 g.ad.length) ⊢
      CS s0 (s0.sp - 112#64 + 0x18#64) g ∗ memRegion (s0.sp - 112#64 + 0x10#64) 8 := by
  have e1 : (vOf g).iovecBytes = leN 8 (s0.regs.regs 1#5).toNat ++ leN 8 (s0.regs.regs 6#5).toNat ++
      leN 8 (s0.regs.regs 7#5).toNat := by
    simp only [IoBuf.iovecBytes, vOf, ho, hi, hn]
  have e2 : (chunkOf g).ivecBytes = leN 8 g.adAddr.toNat ++ leN 8 (BitVec.ofNat 64 g.ad.length).toNat := by
    simp only [AadChunk.ivecBytes, chunkOf, leN8_ofNat]
  simp only [Loc, CS, e1, e2, bytesIn, if_false, Bool.false_eq_true, bytes2, bytes3, wordsAt2]
  rw [show s0.sp - 112#64 + 0x28#64 + 8#64 = s0.sp - 112#64 + 0x30#64 by bv_omega,
    show s0.sp - 112#64 + 0x28#64 + 16#64 = s0.sp - 112#64 + 0x38#64 by bv_omega,
    show s0.sp - 112#64 + 0x18#64 + 8#64 = s0.sp - 112#64 + 0x20#64 by bv_omega]
  exact Entails.of_eq (by ac_rfl)

/-- Back to the 64 bytes of locals. -/
theorem cs_region {m : Memory} {s0 : State} {g : OneG} {F : SepProp}
    (h : m ⊨ CS s0 (s0.sp - 112#64 + 0x18#64) g ∗ memRegion (s0.sp - 112#64 + 0x10#64) 8 ∗ F) :
    m ⊨ memRegion (s0.sp - 112#64) 64 ∗ F := by
  unfold CS bytesIn at h
  simp only [if_false, Bool.false_eq_true, sepConj_assoc] at h
  have l1 : ((vOf g).iovecBytes).length = 24 := by simp [IoBuf.iovecBytes, leN_length]
  have l2 : ((chunkOf g).ivecBytes).length = 16 := by simp [AadChunk.ivecBytes, leN_length]
  have l3 : ((([s0.sp - 112#64 + 0x18#64, 1#64] : List (BitVec 64)).flatMap
      fun v => leN 8 v.toNat)).length = 16 := by simp [leN_length]
  unfold wordsAt at h
  have h1 := AeadNoLeaksSeal.sat_bytes_region 16 l3 h
  have h2 := AeadNoLeaksSeal.sat_bytes_region 24 l1 (Satisfies.of_eq h1 (by ac_rfl) :
    m ⊨ ((s0.sp - 112#64 + 0x28#64) ↦ₛ (vOf g).iovecBytes) ∗ (memRegion (s0.sp - 112#64) 16 ∗
      ((s0.sp - 112#64 + 0x18#64) ↦ₛ (chunkOf g).ivecBytes) ∗ memRegion (s0.sp - 112#64 + 0x10#64) 8 ∗ F))
  have h3 := AeadNoLeaksSeal.sat_bytes_region 16 l2 (Satisfies.of_eq h2 (by ac_rfl) :
    m ⊨ ((s0.sp - 112#64 + 0x18#64) ↦ₛ (chunkOf g).ivecBytes) ∗ (memRegion (s0.sp - 112#64 + 0x28#64) 24 ∗
      memRegion (s0.sp - 112#64) 16 ∗ memRegion (s0.sp - 112#64 + 0x10#64) 8 ∗ F))
  have h4 := AeadNoLeaksSeal.sat_merge (n := 16) (k := 8) (by bv_omega) (by omega) (by omega)
    (Satisfies.of_eq h3 (by ac_rfl) : m ⊨ memRegion (s0.sp - 112#64) 16 ∗
      memRegion (s0.sp - 112#64 + 0x10#64) 8 ∗ (memRegion (s0.sp - 112#64 + 0x18#64) 16 ∗
      memRegion (s0.sp - 112#64 + 0x28#64) 24 ∗ F))
  have h5 := AeadNoLeaksSeal.sat_merge (n := 16 + 8) (k := 16) (by bv_omega) (by omega) (by omega) h4
  have h6 := AeadNoLeaksSeal.sat_merge (n := 16 + 8 + 16) (k := 24) (by bv_omega) (by omega) (by omega) h5
  exact h6

theorem Bnd_cell {a v : BitVec 64} (h : UserSpace.Range a 8) : AeadNoLeaksSeal.B.Bnd (a ↦₆₄ v) := by
  rw [pointsTo64_eq_bytes]; exact AeadNoLeaksSeal.B.Bnd_bytes _ a h

theorem Bnd_loc {s0 : State} {a l : BitVec 64} (h : UserSpace.Range (s0.sp - 112#64) 64) :
    AeadNoLeaksSeal.B.Bnd (Loc s0 a l) := by
  have r : ∀ o : Nat, o + 8 ≤ 64 → UserSpace.Range (s0.sp - 112#64 + BitVec.ofNat 64 o) 8 :=
    fun o ho => AeadNoLeaksSeal.B.Range_add_ofNat h ho
  have r0 : UserSpace.Range (s0.sp - 112#64) 8 := AeadNoLeaksSeal.B.Range_mono h (by omega)
  unfold Loc
  refine AeadNoLeaksSeal.B.Bnd_sep (Bnd_cell r0) (AeadNoLeaksSeal.B.Bnd_sep (Bnd_cell (r 8 (by omega)))
    (AeadNoLeaksSeal.B.Bnd_sep (AeadNoLeaksSeal.B.Bnd_memRegion _ _ (r 16 (by omega)))
    (AeadNoLeaksSeal.B.Bnd_sep (Bnd_cell (r 24 (by omega))) (AeadNoLeaksSeal.B.Bnd_sep
    (Bnd_cell (r 32 (by omega))) (AeadNoLeaksSeal.B.Bnd_sep (Bnd_cell (r 40 (by omega)))
    (AeadNoLeaksSeal.B.Bnd_sep (Bnd_cell (r 48 (by omega))) (Bnd_cell (r 56 (by omega)))))))))

/-! # Part C: the call of `EVP_AEAD_CTX_sealv` without overlap (`sealvCore_ok`) -/
theorem argPre_tr (at_ : ArgAt) (s s' : State) (rs rs' : List (BitVec 64 × Nat)) (a : BitVec 64)
    (bs : List (BitVec 8)) (h : at_ = .inside → ReadInside s a bs rs → ReadInside s' a bs rs') :
    argPre at_ s rs a bs ⊢ argPre at_ s' rs' a bs := by
  cases at_ with
  | own ro => exact Entails.refl _
  | inside => intro hh ⟨e, hr⟩; exact ⟨e, h rfl hr⟩

theorem ioSp_split_v (g : OneG) (hnov : g.io.mode ≠ .overlap) (hn : g.io.x.length ≤ g.io.o.length) :
    ioSp g.io = ioSp (vOf g) ∗ ((g.io.out + BitVec.ofNat 64 g.io.x.length) ↦ₛ g.io.o.drop g.io.x.length) := by
  rcases hmode : g.io.mode with _ | ro | _
  · have h2 : (vOf g).mode = .inPlace := hmode
    simp only [ioSp, hmode, h2]
    rw [pointsToBytes_split g.io.out g.io.o _ hn]; rfl
  · have h2 : (vOf g).mode = .separate ro := hmode
    simp only [ioSp, hmode, h2]
    rw [pointsToBytes_split g.io.out g.io.o _ hn, sepConj_assoc]; rfl
  · exact absurd hmode hnov

theorem vOf_ok (g : OneG) (hok : g.io.Ok) (hnov : g.io.mode ≠ .overlap) : (vOf g).Ok := by
  unfold IoBuf.Ok at hok ⊢
  have h1 : (vOf g).mode = g.io.mode := rfl
  rw [h1]
  rcases hmode : g.io.mode with _ | ro | _ <;> rw [hmode] at hok
  · obtain ⟨e1, e2, e3⟩ := hok
    refine ⟨e1, by simp [vOf]; omega, ?_⟩
    simp only [vOf, List.take_take, Nat.min_self]; exact e3
  · trivial
  · exact absurd hmode hnov

/-- `Y` without the AD words on the stack (which `EVP_AEAD_CTX_seal` reads before the call). -/
def W (env : LibEnv) (g : OneG) (o : TlBlocks) (s0 : State) : SepProp :=
  bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ ioSp g.io ∗ (s0.readReg64 .x2 ↦ₛ g.lenCell) ∗
    argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ∗
    argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗ libState repC env o (allocLog s0.trace) ∗ Lent env.pl

theorem Y_W (env : LibEnv) (g : OneG) (o : TlBlocks) (s0 : State) :
    Y env g o s0 = wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗ W env g o s0 := by
  unfold Y W; ac_rfl

theorem ent_ex {α : Type} {P : α → SepProp} (a : α) : P a ⊢ ∃∗ x, P x :=
  SepProp.entails_iff.mpr fun _ hh => ⟨a, hh⟩

@[simp] theorem vgOf_vs (g : OneG) : (vgOf g).vs = [vOf g] := rfl

@[simp] theorem vgOf_as (g : OneG) : (vgOf g).as = [chunkOf g] := rfl

@[simp] theorem vgOf_nonceAt (g : OneG) : (vgOf g).nonceAt = g.nonceAt := rfl

@[simp] theorem vgOf_nonce (g : OneG) : (vgOf g).nonce = g.nonce := rfl

@[simp] theorem vgOf_tagBuf (g : OneG) : (vgOf g).tagBuf = g.io.o.drop g.io.x.length := rfl

@[simp] theorem vgOf_lenCell (g : OneG) : (vgOf g).lenCell = g.lenCell := rfl

@[simp] theorem vgOf_q (g : OneG) : (vgOf g).q = g.q := rfl

@[simp] theorem vgOf_roI (g : OneG) : (vgOf g).roI = false := rfl

@[simp] theorem vgOf_roA (g : OneG) : (vgOf g).roA = false := rfl

@[simp] theorem vgOf_in2 (g : OneG) : (vgOf g).in2Inside = false := rfl

theorem vgOf_shape (g : OneG) : (vgOf g).SealInsideShape :=
  ⟨fun _ => ⟨rfl, Or.inl rfl⟩, fun h => by simp at h⟩

theorem ent_pure_r {φ : Prop} {P Q R : SepProp} (hφ : φ) (h : P ⊢ Q ∗ R) : P ⊢ (⌜φ⌝ ∗ Q) ∗ R := by
  rw [pure_sepConj_eq _ hφ]; exact h

theorem ent_core {k : Kind} {env : LibEnv} {g : OneG} {o : TlBlocks} {s0 s' : State} (ht : s'.trace = s0.trace)
    (hsp : s'.sp = s0.sp - 112#64)
    (h0 : s'.readReg64 .x0 = s0.readReg64 .x0) (h1 : s'.readReg64 .x1 = s0.sp - 112#64 + 0x28#64)
    (h2 : s'.readReg64 .x2 = 1#64)
    (h3 : s'.readReg64 .x3 = g.io.out + BitVec.ofNat 64 g.io.x.length)
    (h4 : s'.readReg64 .x4 = s0.readReg64 .x2)
    (h5 : (s'.readReg64 .x5).toNat = g.io.o.length - g.io.x.length)
    (h6 : s'.readReg64 .x6 = s0.readReg64 .x4)
    (h7 : (s'.readReg64 .x7).toNat = g.nonce.length)
    (hp : Pure k env g s0) (hok : g.io.Ok) (hnov : g.io.mode ≠ .overlap)
    (hle : g.io.x.length ≤ g.io.o.length)
    (hT : ∀ a bs, ReadInside s0 a bs g.outRegion →
      ReadInside s' a bs ((vgOf g).sealRegions (s'.readReg64 .x3, (vgOf g).tagBuf.length))) :
    W env g o s0 ∗ CS s0 (s0.sp - 112#64 + 0x18#64) g ∗ memRegion (s0.sp - 5632#64) 5520 ⊢
      (sealvCoreSpec k cpu env).pre (g.ctx, vgOf g, o) s' ∗ Lent env.pl := by
  have hψ : (vOf g).o.length = (vOf g).x.length ∧ (vOf g).chk = (vOf g).x.length := by
    refine ⟨?_, rfl⟩
    show (g.io.o.take g.io.x.length).length = g.io.x.length
    simp; omega
  have hfr : fr "EVP_AEAD_CTX_sealv" = 5520 := rfl
  set RS := (vgOf g).sealRegions (s'.readReg64 .x3, (vgOf g).tagBuf.length) with hRSd
  simp only [sealvCoreSpec, Spec.allowOomWhen, VecG.iovecsPreAt, vgOf_vs, vgOf_as, iovecsPre, aadPre,
    List.map, sepAll, arraysPre, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_singleton, ← hRSd]
  refine ent_pure_r ⟨hp.1, by rw [h2]; rfl, by rw [h5]; simp, hp.2.2.2.2.2.2.2, h7, vgOf_shape g⟩ ?_
  rw [ioPre_eq, pure_sepConj_eq _ hψ, pure_sepConj_eq _ (vOf_ok g hok hnov)]
  simp only [vgOf_roI, vgOf_roA, vgOf_tagBuf, vgOf_lenCell, vgOf_nonceAt, vgOf_nonce, vgOf_q, chunkOf,
    h0, h1, h3, h4, h6, hsp, hfr, frame, stackFrame]
  rw [show allocLog s'.trace = allocLog s0.trace from congrArg allocLog ht]
  rw [show s0.sp - 112#64 - BitVec.ofNat 64 5520 = s0.sp - 5632#64 by bv_omega]
  unfold W CS
  rw [ioSp_split_v g hnov hle]
  have hA : argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ⊢
      argPre g.nonceAt s' RS (s0.readReg64 .x4) g.nonce :=
    argPre_tr _ _ _ _ _ _ _ fun _ h => hT _ _ h
  have hB : argPre g.adAt s0 g.outRegion g.adAddr g.ad ⊢ argPre g.adAt s' RS g.adAddr g.ad :=
    argPre_tr _ _ _ _ _ _ _ fun _ h => hT _ _ h
  have hC : (wordsAt (s0.sp - 112#64) [s0.sp - 112#64 + 0x18#64, 1#64] ∗
      bytesIn false (s0.sp - 112#64 + 0x28#64) (vOf g).iovecBytes ∗
      bytesIn false (s0.sp - 112#64 + 0x18#64) (chunkOf g).ivecBytes) ⊢
      ∃∗ av, wordsAt (s0.sp - 112#64) [av, 1#64] ∗
        bytesIn false (s0.sp - 112#64 + 0x28#64) (vOf g).iovecBytes ∗ bytesIn false av (chunkOf g).ivecBytes :=
    ent_ex (P := fun av => wordsAt (s0.sp - 112#64) [av, 1#64] ∗
        bytesIn false (s0.sp - 112#64 + 0x28#64) (vOf g).iovecBytes ∗ bytesIn false av (chunkOf g).ivecBytes) _
  refine Entails.trans (Entails.of_eq (Q := (argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ∗
      argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗
      (wordsAt (s0.sp - 112#64) [s0.sp - 112#64 + 0x18#64, 1#64] ∗
      bytesIn false (s0.sp - 112#64 + 0x28#64) (vOf g).iovecBytes ∗
      bytesIn false (s0.sp - 112#64 + 0x18#64) (chunkOf g).ivecBytes)) ∗
      (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ ioSp (vOf g) ∗
      ((g.io.out + BitVec.ofNat 64 g.io.x.length) ↦ₛ g.io.o.drop g.io.x.length) ∗
      (s0.readReg64 .x2 ↦ₛ g.lenCell) ∗ libState repC env o (allocLog s0.trace) ∗ memRegion (s0.sp - 5632#64) 5520 ∗
      Lent env.pl)) (by ac_rfl))
    (Entails.trans (sepConj_mono (sepConj_mono hA (sepConj_mono hB hC)) (Entails.refl _))
      (Entails.of_eq (by ac_rfl)))

end AeadNoLeaksSeal.Seal.PartC
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartC
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
/-! # Part C: the path without overlap and with room for the input -/
theorem within_merge' {m : Memory} {P Q R : SepProp}
    (h : m ⊨ UserSpace.within P ∗ UserSpace.within Q ∗ R) : m ⊨ UserSpace.within (P ∗ Q) ∗ R := by
  rw [← sepConj_assoc] at h
  exact sat_sep_mono h (AeadNoLeaksSeal.Arm.within_merge P Q)

theorem within_mono' {m : Memory} {P Q R : SepProp} (h : m ⊨ UserSpace.within P ∗ R) (e : P ⊢ Q) :
    m ⊨ UserSpace.within Q ∗ R := sat_sep_mono h (AeadNoLeaksSeal.Arm.within_mono e)

/-- The callee's reading of the regions of `out`. -/
theorem sealRegions_vgOf (g : OneG) (L : Nat) (hle : g.io.x.length ≤ g.io.o.length) :
    (vgOf g).sealRegions (g.io.out + BitVec.ofNat 64 g.io.x.length, L) = [(g.io.out, g.io.x.length + L)] := by
  simp [VecG.sealRegions, vgOf, vOf, Nat.min_eq_left hle]

/-- The output and the tag right after it lie in the one region the callee reads them from. -/
theorem cover_vgOf (g : OneG) (L : Nat) (hle : g.io.x.length ≤ g.io.o.length) :
    ∀ r ∈ [(g.io.out, g.io.x.length), (g.io.out + BitVec.ofNat 64 g.io.x.length, L)], ∀ y,
      InRegion r.1 r.2 y → ∃ r' ∈ (vgOf g).sealRegions (g.io.out + BitVec.ofNat 64 g.io.x.length, L),
        InRegion r'.1 r'.2 y := by
  rw [sealRegions_vgOf g L hle]
  intro r hr y hy
  refine ⟨_, List.mem_singleton_self _, ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl
  · exact AeadNoLeaksSeal.Seal.PartA.inRegion_merge_left hy
  · exact AeadNoLeaksSeal.Seal.PartA.inRegion_merge_right hy

/-- The output region of non-overlapping buffers, as owned bytes. -/
theorem sat_out {m : Memory} {b : IoBuf} {F : SepProp} (hok : b.Ok) (h : m ⊨ ioSp b ∗ F) :
    ∃ F' : SepProp, m ⊨ (b.out ↦ₛ b.o) ∗ F' := by
  rw [ioSp_eq_post b hok] at h
  obtain ⟨Rest, hs, -⟩ := post_split b hok b.o rfl b.o.length (le_refl _)
  have := sat_sep_mono h hs
  rw [List.take_length, sepConj_assoc] at this
  exact ⟨_, this⟩

theorem readReg32_x0 (s : State) : s.readReg32 .x0 = (s.regs.regs 0#5).truncate 32 := by
  simp only [State.readReg32, rr s 0#5]

theorem pathCore {k : Kind} {env : LibEnv} (hE : EnvOk cpu env ex) {g : OneG} {o : TlBlocks} {s0 : State}
    {R : SepProp} (hrun : s0.status = .Running) (hal : s0.sp &&& 0b1111#64 = 0#64)
    (hp : Pure k env g s0) (hok : g.io.Ok) (hnov : g.io.mode ≠ .overlap)
    (hle : (s0.regs.regs 7#5).toNat ≤ (s0.regs.regs 3#5).toNat)
    (hRng : UserSpace.Range (s0.sp - 5632#64) 5632) (had : g.ad.length < 2 ^ 64)
    (hRI : ∀ (s' : State) (F' : SepProp), (s'.mem ⊨ (g.io.out ↦ₛ g.io.o) ∗ F') →
      ∀ a bs, ReadInside s0 a bs g.outRegion →
        ReadInside s' a bs [(g.io.out, g.io.x.length),
          (g.io.out + BitVec.ofNat 64 g.io.x.length, g.io.o.length - g.io.x.length)])
    {r : BitVec 5 → BitVec 64} {m : Memory} (hr : ProRegs s0 r) (hC : (P env.pl ex).CodeLoaded m)
    (hm : m ⊨ memRegion (s0.sp - 112#64) 64 ∗ Sv s0 ∗
      (memRegion (s0.sp - 5632#64) 5520 ∗ UserSpace.within (Y env g o s0) ∗ R)) :
    Reach cpu (P env.pl ex) (St env.pl s0 6584 r (s0.sp - 112#64)
      (AddWithCarry64 (s0.regs.regs 3#5) (~~~(s0.regs.regs 7#5)) true).2 m s0.vregs.regs)
      (Outcome env.pl (sealS k cpu env) (g, o) R s0) := by
  have S := sl_seal
  have hP := placeable hE
  have hal1 : (s0.sp - 112#64) &&& 0b1111#64 = 0#64 := align_sub _ 112 (by decide) (by decide) hal
  obtain ⟨hctx, hinp, hout, hn, hchk, hol, hnl, hlc⟩ := hp
  have hp : Pure k env g s0 := ⟨hctx, hinp, hout, hn, hchk, hol, hnl, hlc⟩
  rw [rr s0 7#5] at hn
  have e3 : s0.readReg64 .x3 = s0.regs.regs 3#5 := rr s0 3#5
  have hol' : g.io.o.length = (s0.regs.regs 3#5).toNat := by
    rw [hol, e3]; unfold outRegionLen; split <;> omega
  -- idx 11: the branch to index 20
  refine go hP hrun hC S 11 _ (by rfl) (ex_bcond .CS 0x24#64) ?_
  have hc : ConditionHolds .CS (AddWithCarry64 (s0.regs.regs 3#5) (~~~(s0.regs.regs 7#5)) true).2 =
      true := by
    simp only [ConditionHolds, subs_carry, decide_eq_true_eq]; omega
  simp only [hc, if_true]
  rw [Abr env.pl 6584 6620 0x24#64 (by decide)]
  -- the AD words, read by the setup
  rw [Y_W] at hm
  have hm1 : m ⊨ UserSpace.within (wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗ W env g o s0) ∗
      (memRegion (s0.sp - 112#64) 64 ∗ Sv s0 ∗ memRegion (s0.sp - 5632#64) 5520 ∗ R) :=
    Satisfies.of_eq hm (by ac_rfl)
  have hm2 := AeadNoLeaksSeal.B.unwithin (AeadNoLeaksSeal.B.within_split' hm1)
  rw [wordsAt2] at hm2
  have hm3 : m ⊨ memRegion (s0.sp - 112#64) 64 ∗ (s0.sp ↦₆₄ g.adAddr) ∗
      ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗
      (Sv s0 ∗ memRegion (s0.sp - 5632#64) 5520 ∗ UserSpace.within (W env g o s0) ∗ R) :=
    Satisfies.of_eq hm2 (by ac_rfl)
  refine setup hP hrun hC hal hr hm3 (fun r' M hcr hC' hM => ?_)
  refine go_call hP hrun hC' S 33 6672 0x1a5c "EVP_AEAD_CTX_sealv" (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  -- ranges
  have hRb : UserSpace.Range (s0.sp - 112#64) 64 := by
    have := AeadNoLeaksSeal.B.Range_add_ofNat (o := 5520) (k := 64) hRng (by omega)
    rwa [show s0.sp - 5632#64 + BitVec.ofNat 64 5520 = s0.sp - 112#64 by bv_omega] at this
  have hRf : UserSpace.Range (s0.sp - 5632#64) 5520 := AeadNoLeaksSeal.B.Range_mono hRng (by omega)
  -- facts about `M`
  obtain ⟨eAv, -, -⟩ := sat64_read (by unfold Loc at hM; simp only [sepConj_assoc] at hM; exact hM)
  have hW : M ⊨ UserSpace.within (W env g o s0) ∗ R :=
    sat_right (sat_right (sat_right (sat_right (sat_right hM))))
  have hW' := AeadNoLeaksSeal.B.unwithin hW
  unfold W at hW'
  obtain ⟨F', hOut⟩ := sat_out hok (Satisfies.of_eq hW' (by ac_rfl) : M ⊨ ioSp g.io ∗
    (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ (s0.readReg64 .x2 ↦ₛ g.lenCell) ∗
    argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ∗
    argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗ libState repC env o (allocLog s0.trace) ∗ Lent env.pl ∗ R))
  -- the precondition of the call
  have n1 : M ⊨ Loc s0 g.adAddr (BitVec.ofNat 64 g.ad.length) ∗ (memRegion (s0.sp - 5632#64) 5520 ∗
      (UserSpace.within (W env g o s0) ∗ ((s0.sp ↦₆₄ g.adAddr) ∗
      ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ Sv s0 ∗ R))) := Satisfies.of_eq hM (by ac_rfl)
  have n2 := AeadNoLeaksSeal.B.within_pre (Bnd_loc hRb) n1
  have n3 := AeadNoLeaksSeal.B.within_pre (AeadNoLeaksSeal.B.Bnd_memRegion _ _ hRf)
    (Satisfies.of_eq n2 (by ac_rfl) : M ⊨ memRegion (s0.sp - 5632#64) 5520 ∗
      (UserSpace.within (Loc s0 g.adAddr (BitVec.ofNat 64 g.ad.length)) ∗ (UserSpace.within (W env g o s0) ∗
      ((s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ Sv s0 ∗ R))))
  have hout1 : g.io.out = s0.regs.regs 1#5 := by rw [hout, rr s0 1#5]
  have hinp1 : g.io.inp = s0.regs.regs 6#5 := by rw [hinp, rr s0 6#5]
  have n4 := AeadNoLeaksSeal.B.within_split' (within_mono' (Satisfies.of_eq n3 (by ac_rfl) :
    M ⊨ UserSpace.within (Loc s0 g.adAddr (BitVec.ofNat 64 g.ad.length)) ∗
      (UserSpace.within (memRegion (s0.sp - 5632#64) 5520) ∗ UserSpace.within (W env g o s0) ∗
      ((s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ Sv s0 ∗ R)))
    (loc_cs hout1 hinp1 hn))
  have n5 := AeadNoLeaksSeal.B.unwithin (Satisfies.of_eq n4 (by ac_rfl) :
    M ⊨ UserSpace.within (memRegion (s0.sp - 112#64 + 0x10#64) 8) ∗
      (UserSpace.within (CS s0 (s0.sp - 112#64 + 0x18#64) g) ∗
      UserSpace.within (memRegion (s0.sp - 5632#64) 5520) ∗ UserSpace.within (W env g o s0) ∗
      ((s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ Sv s0 ∗ R)))
  have n6 := within_merge' (Satisfies.of_eq n5 (by ac_rfl) :
    M ⊨ UserSpace.within (CS s0 (s0.sp - 112#64 + 0x18#64) g) ∗
      UserSpace.within (memRegion (s0.sp - 5632#64) 5520) ∗ (UserSpace.within (W env g o s0) ∗
      (memRegion (s0.sp - 112#64 + 0x10#64) 8 ∗
      (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ Sv s0 ∗ R)))
  have n7 := within_merge' (Satisfies.of_eq n6 (by ac_rfl) :
    M ⊨ UserSpace.within (W env g o s0) ∗
      UserSpace.within (CS s0 (s0.sp - 112#64 + 0x18#64) g ∗ memRegion (s0.sp - 5632#64) 5520) ∗
      (memRegion (s0.sp - 112#64 + 0x10#64) 8 ∗
      (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ Sv s0 ∗ R))
  -- the registers of the call
  set s' := mkS s0 (A env.pl 6748) (upd r' 30#5 (A env.pl (6672 + 4))) (s0.sp - 112#64)
    (AddWithCarry64 (s0.regs.regs 3#5) (~~~(s0.regs.regs 7#5)) true).2 M s0.vregs.regs with hs'
  have g0 : s'.readReg64 .x0 = s0.readReg64 .x0 := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x0, rr s0 0#5]
  have g1 : s'.readReg64 .x1 = s0.sp - 112#64 + 0x28#64 := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x1]
  have g2 : s'.readReg64 .x2 = 1#64 := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x2]
  have hn7 : BitVec.ofNat 64 g.io.x.length = s0.regs.regs 7#5 := by
    rw [← hn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have g3 : s'.readReg64 .x3 = g.io.out + BitVec.ofNat 64 g.io.x.length := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x3, hout1, hn7]
  have g4 : s'.readReg64 .x4 = s0.readReg64 .x2 := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x4, rr s0 2#5]
  have g5 : (s'.readReg64 .x5).toNat = g.io.o.length - g.io.x.length := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]
    rw [hcr.x5, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hle), hol', hn]
  have g6 : s'.readReg64 .x6 = s0.readReg64 .x4 := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x6, rr s0 4#5]
  have g7 : (s'.readReg64 .x7).toNat = g.nonce.length := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x7, ← rr s0 5#5]
    exact hnl
  have hle' : g.io.x.length ≤ g.io.o.length := by omega
  have hT : ∀ a bs, ReadInside s0 a bs g.outRegion →
      ReadInside s' a bs ((vgOf g).sealRegions (s'.readReg64 .x3, (vgOf g).tagBuf.length)) := by
    intro a bs h
    rw [g3, vgOf_tagBuf, List.length_drop]
    exact AeadNoLeaksSeal.Seal.PartA.readInside_mono (hRI s' F' hOut a bs h) (cover_vgOf g _ hle')
  have n8 := within_mono' n7 (ent_core (k := k) (cpu := cpu) (o := o) (s' := s') rfl rfl g0 g1 g2 g3 g4 g5 g6 g7 hp hok hnov hle' hT)
  refine call_codeOk_gen (g.ctx, vgOf g, o) (sealvCore_ok k).2 hE (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fnAddr_of (by unfold bsslAeadText; decide +kernel)).symm _ hrun hal1 hC' n8
    (fun sf hret hpost => ?_) (fun sf hs hsf => ?_)
  rotate_left
  · have h' := hsf
    simp only [sealvCoreSpec, Spec.allowOomWhen] at h'
    rw [sat_pure_sep] at h'
    obtain ⟨hq, hF⟩ := h'
    exact oom_err hq hs (sat_right (sat_right (sat_right (sat_right hF))))
  have gsp : s'.sp = s0.sp - 112#64 := rfl
  have gm : s'.mem = M := rfl
  have hpost' : sf.mem ⊨ (sealvCoreSpec k cpu env).post (g.ctx, vgOf g, o) s' sf ∗ Lent env.pl ∗
      (memRegion (s0.sp - 112#64 + 0x10#64) 8 ∗
      (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ Sv s0 ∗ R) := hpost
  have hfr : fr "EVP_AEAD_CTX_sealv" = 5520 := rfl
  simp only [sealvCoreSpec, Spec.allowOomWhen, g0, g1, g3, g4, g6, gsp, gm, eAv, hfr, frame,
    stackFrame, vgOf_vs, vgOf_as, vgOf_roI, vgOf_roA, vgOf_nonceAt, vgOf_nonce, vgOf_tagBuf,
    List.length_singleton, aadPost, List.map, sepAll, arraysPre, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, chunkOf, iovecsAnyAt, vgOf_in2, iovecsAny] at hpost'
  rw [PartA.libAfter_tr (s0 := s') (s0' := s0) (sf := sf) (sf' := sf) rfl rfl] at hpost'
  have hs : sf = mkS sf (A env.pl 6676) sf.regs.regs (s0.sp - 112#64) sf.pstate sf.mem sf.vregs.regs := by
    conv => lhs; rw [← mkS_self sf]
    rw [hret.pc, hret.sp, upd_same]
  refine Reach.congr hs.symm ?_
  have hk : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → sf.regs.regs j = r' j := by
    intro j h1 h2; rw [hret.kept j h1 h2]; exact upd_hi h1 h2
  have hlen : (g.io.o.take g.io.x.length).length = g.io.x.length := by simp; omega
  set mlen := (s0.regs.regs 3#5).toNat with hmlen
  -- the outputs and the tag, as bytes
  have hml : mlen = g.io.o.length := hol'.symm
  have hlt : g.io.o.length < 2 ^ 64 := by rw [← hml]; exact (s0.regs.regs 3#5).isLt
  have hio : sf.mem ⊨ ioAny (vOf g) ∗ (memRegion (g.io.out + BitVec.ofNat 64 g.io.x.length) (g.io.o.drop g.io.x.length).length ∗
      memRegion (s0.readReg64 .x2) 8 ∗ libAfter repC env .grow o [] [] s0 sf ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      CS s0 (s0.sp - 112#64 + 0x18#64) g ∗ argPost g.adAt g.adAddr g.ad ∗
      argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗ memRegion (s0.sp - 112#64 - 5520#64) 5520 ∗ Lent env.pl ∗
      memRegion (s0.sp - 112#64 + 0x10#64) 8 ∗
      (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ Sv s0 ∗ R) :=
    Satisfies.of_eq hpost' (by simp only [CS, chunkOf]; ac_rfl)
  unfold ioAny at hio
  rw [sepExists_sepConj, sat_sepExists] at hio
  obtain ⟨y, hy⟩ := hio
  rw [sepConj_assoc, sat_pure_sep] at hy
  obtain ⟨hylen, hy⟩ := hy
  have hylen' : y.length = g.io.x.length := by
    rw [hylen]; exact hlen
  have hpv : (vOf g).post y = g.io.post y := rfl
  rw [hpv] at hy
  have hreg : sf.mem ⊨ memRegion (g.io.out + BitVec.ofNat 64 g.io.x.length) (g.io.o.drop g.io.x.length).length ∗
      (g.io.post y ∗ (memRegion (s0.readReg64 .x2) 8 ∗ libAfter repC env .grow o [] [] s0 sf ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      CS s0 (s0.sp - 112#64 + 0x18#64) g ∗ argPost g.adAt g.adAddr g.ad ∗
      argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗ memRegion (s0.sp - 112#64 - 5520#64) 5520 ∗ Lent env.pl ∗
      memRegion (s0.sp - 112#64 + 0x10#64) 8 ∗
      (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ Sv s0 ∗ R)) :=
    Satisfies.of_eq hy (by ac_rfl)
  obtain ⟨z, hzl, hz⟩ := AeadNoLeaksSeal.sat_region_bytes (by simp only [List.length_drop]; omega) hreg
  have hpost2 : sf.mem ⊨ g.io.post (y ++ z) ∗ (memRegion (s0.readReg64 .x2) 8 ∗
      libAfter repC env .grow o [] [] s0 sf ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      CS s0 (s0.sp - 112#64 + 0x18#64) g ∗ argPost g.adAt g.adAddr g.ad ∗
      argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗ memRegion (s0.sp - 112#64 - 5520#64) 5520 ∗ Lent env.pl ∗
      memRegion (s0.sp - 112#64 + 0x10#64) 8 ∗
      (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ Sv s0 ∗ R) := by
    rw [post_append _ hnov, hylen']
    exact Satisfies.of_eq hz (by ac_rfl)
  have hyz : (y ++ z).length = g.io.o.length := by
    rw [List.length_append, hylen', hzl, List.length_drop]; omega
  by_cases h0 : (sf.regs.regs 0#5).truncate 32 = 0#32
  swap
  · obtain ⟨v, hv⟩ := AeadNoLeaksSeal.sat_cell (Satisfies.of_eq hpost2 (by ac_rfl) :
      sf.mem ⊨ memRegion (s0.readReg64 .x2) 8 ∗ (g.io.post (y ++ z) ∗
        libAfter repC env .grow o [] [] s0 sf ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
        CS s0 (s0.sp - 112#64 + 0x18#64) g ∗ argPost g.adAt g.adAddr g.ad ∗
        argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗ memRegion (s0.sp - 112#64 - 5520#64) 5520 ∗ Lent env.pl ∗
        memRegion (s0.sp - 112#64 + 0x10#64) 8 ∗
        (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ Sv s0 ∗ R))
    have q1 : sf.mem ⊨ CS s0 (s0.sp - 112#64 + 0x18#64) g ∗ memRegion (s0.sp - 112#64 + 0x10#64) 8 ∗
        ((s0.readReg64 .x2 ↦₆₄ v) ∗ Sv s0 ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ argPost g.adAt g.adAddr g.ad ∗
        argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗ memRegion (s0.sp - 112#64 - 5520#64) 5520 ∗
        g.io.post (y ++ z) ∗ libAfter repC env .grow o [] [] s0 sf ∗ Lent env.pl ∗
        (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ R) :=
      Satisfies.of_eq hv (by ac_rfl)
    have q4 : sf.mem ⊨ (s0.readReg64 .x2 ↦₆₄ v) ∗ Sv s0 ∗
        (memRegion (s0.sp - 112#64) 64 ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ argPost g.adAt g.adAddr g.ad ∗
        argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗ memRegion (s0.sp - 112#64 - 5520#64) 5520 ∗
        g.io.post (y ++ z) ∗ libAfter repC env .grow o [] [] s0 sf ∗ Lent env.pl ∗
        (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ R) :=
      Satisfies.of_eq (cs_region q1) (by ac_rfl)
    rw [show s0.sp - 112#64 - 5520#64 = s0.sp - 5632#64 by bv_omega] at q4
    have h1 : (sf.regs.regs 0#5).truncate 32 = 1#32 ∨ (sf.regs.regs 0#5).truncate 32 ≠ 1#32 := em _
    refine go hP hret.running hret.code S 34 _ (by rfl) (ex_cbz32 0#5 (by decide) 0x18#64) ?_
    rw [if_neg h0, A4]
    obtain ⟨eL, cL, wL⟩ := sat64_read q4
    have a19 : sf.regs.regs 19#5 + 0#64 = s0.readReg64 .x2 := by
      rw [hk 19#5 (by decide) (by decide), hcr.x19, rr s0 2#5]; bv_omega
    refine go hP hret.running hret.code S 35 _ (by rfl) (ex_ldr64_gpr 8#5 19#5 (by decide) (by decide) 0#64
      (by rw [a19]; exact cL)) ?_
    rw [A4, a19, eL]
    refine go hP hret.running hret.code S 36 _ (by rfl) (ex_movz32 0#5 (by decide) 1#16) ?_
    rw [A4]
    refine go hP hret.running hret.code S 37 _ (by rfl)
      (ex_add_shift0 8#5 8#5 22#5 (by decide) (by decide) (by decide)) ?_
    rw [A4]
    refine goC hP hret.running hret.code S 38 _ (by rfl) (ex_str64_gpr 8#5 19#5 (by decide) (by decide) 0#64
      (cw wL (by simp only [upd_apply, reduceIte, BitVec.reduceEq]; rw [← a19]))) (fun hC' => ?_)
    simp only [upd_apply, reduceIte, BitVec.reduceEq] at hC' ⊢
    rw [a19] at hC' ⊢
    rw [A4]
    refine go hP hret.running hC' S 39 _ (by rfl) (ex_b 0x20#64) ?_
    rw [Abr env.pl (6676 + 4 + 4 + 4 + 4 + 4) 6728 0x20#64 (by decide)]
    have hw := sat64_write q4 (v + sf.regs.regs 22#5)
    refine Reach.mono (epi (sealS k cpu env) (g, o) R ((s0.readReg64 .x2 ↦₆₄ (v + sf.regs.regs 22#5)) ∗
      (memRegion (s0.sp - 112#64) 64 ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ argPost g.adAt g.adAddr g.ad ∗
      argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗ memRegion (s0.sp - 5632#64) 5520 ∗
      g.io.post (y ++ z) ∗ libAfter repC env .grow o [] [] s0 sf ∗ Lent env.pl ∗
      (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ R)) hP hret.running hC' hal
      (Satisfies.of_eq hw (by ac_rfl)) (fun j h1 h2 => ?_) (fun j h1 h2 => hret.vkept j h1 h2)
      (fun sf' _ htr hs' => ?_)) (fun _ hd => outcome_of_done hd)
    · have n0 : j ≠ 0#5 := by rintro rfl; simp at h1
      have n8 : j ≠ 8#5 := by rintro rfl; simp at h1
      simp only [upd_apply, n0, n8, if_false]
      rw [hk j (by omega) (by omega), hcr.kept j h1 h2]
    have r3 : sf'.mem ⊨ memRegion (s0.sp - 5632#64) 5520 ∗ memRegion (s0.sp - 112#64) 64 ∗
        memRegion (s0.sp - 48#64) 48 ∗ (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
        argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗
        ((s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length)) ∗
        argPost g.adAt g.adAddr g.ad ∗ g.io.post (y ++ z) ∗
        (s0.readReg64 .x2 ↦ₛ unpack64 (v + sf.regs.regs 22#5)) ∗ libAfter repC env .grow o [] [] s0 sf ∗
        Lent env.pl ∗ R) := by
      rw [← pointsTo64_eq_bytes]; exact Satisfies.of_eq hs' (by ac_rfl)
    rw [← wordsAt2] at r3
    exact post_any (sm := sf) (y := y ++ z) (lc := unpack64 (v + sf.regs.regs 22#5)) hyz rfl htr
      (frame_merge r3)
  · -- failure: zero the output region
    refine go hP hret.running hret.code S 34 _ (by rfl) (ex_cbz32 0#5 (by decide) 0x18#64) ?_
    rw [if_pos h0, Abr env.pl 6676 6700 0x18#64 (by decide)]
    obtain ⟨Rest, hs1, hj1⟩ := post_split g.io hok (y ++ z) hyz mlen (by omega)
    have q2 := sat_sep_mono hpost2 hs1
    rw [sepConj_assoc, List.take_of_length_le (by omega)] at q2
    have q3 := AeadNoLeaksSeal.sat_bytes_region mlen (by omega) q2
    have q5 := cs_region (Satisfies.of_eq q3 (by ac_rfl) : sf.mem ⊨
        CS s0 (s0.sp - 112#64 + 0x18#64) g ∗ memRegion (s0.sp - 112#64 + 0x10#64) 8 ∗
        (memRegion (s0.readReg64 .x2) 8 ∗ memRegion g.io.out mlen ∗ Rest ∗
        memRegion (s0.sp - 112#64 - 5520#64) 5520 ∗
        bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ argPost g.adAt g.adAddr g.ad ∗
        argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗ libAfter repC env .grow o [] [] s0 sf ∗ Lent env.pl ∗
        (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ Sv s0 ∗ R))
    rw [show s0.sp - 112#64 - 5520#64 = s0.sp - 5632#64 by bv_omega] at q5
    set G : SepProp := memRegion (s0.sp - 112#64) 64 ∗ Rest ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
        argPost g.adAt g.adAddr g.ad ∗ argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗
        libAfter repC env .grow o [] [] s0 sf ∗ Lent env.pl ∗
        (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ R with hG
    have q6 : sf.mem ⊨ memRegion g.io.out mlen ∗ memRegion (s0.readReg64 .x2) 8 ∗ Sv s0 ∗
        memRegion (s0.sp - 5632#64) 5520 ∗ G := Satisfies.of_eq q5 (by rw [hG]; ac_rfl)
    refine Reach.mono (tail (sealS k cpu env) (g, o) R G hE hret.running hret.code hal g.io.out
      (s0.readReg64 .x2) mlen (by rw [hk 20#5 (by decide) (by decide), hcr.x20])
      (by rw [hk 21#5 (by decide) (by decide), hcr.x21, hout1])
      (by rw [hk 19#5 (by decide) (by decide), hcr.x19, rr s0 2#5]) q6
      (fun j h1 h2 => by rw [hk j (by omega) (by omega), hcr.kept j h1 h2])
      (fun j h1 h2 => hret.vkept j h1 h2) (fun sf' _ htr hs' => ?_)) (fun _ hd => outcome_of_done hd)
    rw [hG] at hs'
    have r1 : sf'.mem ⊨ ((g.io.out ↦ₛ zeros mlen) ∗ Rest) ∗ (memRegion (s0.sp - 48#64) 48 ∗
        (s0.readReg64 .x2 ↦ₛ zeros 8) ∗ memRegion (s0.sp - 5632#64) 5520 ∗
        memRegion (s0.sp - 112#64) 64 ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
        argPost g.adAt g.adAddr g.ad ∗ argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗
        libAfter repC env .grow o [] [] s0 sf ∗ Lent env.pl ∗
        (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ R) :=
      Satisfies.of_eq hs' (by ac_rfl)
    have r2 := sat_sep_mono r1 (hj1 (zeros mlen) (by simp [zeros]))
    have r3 : sf'.mem ⊨ memRegion (s0.sp - 5632#64) 5520 ∗ memRegion (s0.sp - 112#64) 64 ∗
        memRegion (s0.sp - 48#64) 48 ∗ (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
        argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗
        ((s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length)) ∗
        argPost g.adAt g.adAddr g.ad ∗ g.io.post (zeros mlen ++ (y ++ z).drop mlen) ∗
        (s0.readReg64 .x2 ↦ₛ zeros 8) ∗ libAfter repC env .grow o [] [] s0 sf ∗ Lent env.pl ∗ R) :=
      Satisfies.of_eq r2 (by ac_rfl)
    rw [← wordsAt2] at r3
    exact post_any (sm := sf) (y := zeros mlen ++ (y ++ z).drop mlen) (lc := zeros 8)
      (by rw [List.length_append, List.length_drop, hyz, show (zeros mlen).length = mlen from List.length_replicate]; omega) (by simp [zeros]) htr
      (frame_merge r3)

end AeadNoLeaksSeal.Seal.PartC
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartC
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
/-! # Part C: the path with overlapping input and output -/
/-- The ghost of the call of `EVP_AEAD_CTX_sealv` with overlap. -/
def ovOf (g : OneG) (o : TlBlocks) : OvG where
  roI := false
  roA := false
  inp := g.io.inp
  out := g.io.out
  base := g.io.base
  buf := g.io.buf
  n := g.io.x.length
  m := g.io.o.length
  adAddr := g.adAddr
  adLen := g.ad.length
  lenCell := g.lenCell
  o := o

theorem ovOf_iovec (g : OneG) (o : TlBlocks) : (ovOf g o).iovec = (vOf g).iovecBytes := rfl

theorem ovOf_ivec (g : OneG) (o : TlBlocks) : (ovOf g o).ivec = (chunkOf g).ivecBytes := rfl

theorem ovOf_zeroed (g : OneG) (o : TlBlocks) :
    (ovOf g o).zeroed = (let j := (g.io.out - g.io.base).toNat
      g.io.buf.take j ++ zeros g.io.o.length ++ g.io.buf.drop (j + (zeros g.io.o.length).length)) := by
  simp [OvG.zeroed, ovOf, zeros]

@[simp] theorem ovOf_roI (g : OneG) (o : TlBlocks) : (ovOf g o).roI = false := rfl

@[simp] theorem ovOf_roA (g : OneG) (o : TlBlocks) : (ovOf g o).roA = false := rfl

theorem ovOf_post (g : OneG) (o : TlBlocks) (hov : g.io.mode = .overlap) :
    ((ovOf g o).base ↦ₛ (ovOf g o).zeroed) = g.io.post (zeros g.io.o.length) := by
  rw [ovOf_zeroed g o]; simp only [IoBuf.post, hov]; rfl

theorem ent_ov {k : Kind} {env : LibEnv} {g : OneG} {o : TlBlocks} {s0 s' : State} (ht : s'.trace = s0.trace)
    (hsp : s'.sp = s0.sp - 112#64)
    (h1 : s'.readReg64 .x1 = s0.sp - 112#64 + 0x28#64)
    (h2 : s'.readReg64 .x2 = 1#64)
    (h3 : s'.readReg64 .x3 = g.io.out + BitVec.ofNat 64 g.io.x.length)
    (h4 : s'.readReg64 .x4 = s0.readReg64 .x2)
    (h5 : (s'.readReg64 .x5).toNat = g.io.o.length - g.io.x.length)
    (hp : Pure k env g s0) (hok : g.io.Ok) (hov : g.io.mode = .overlap)
    (hle : g.io.x.length ≤ g.io.o.length) :
    W env g o s0 ∗ CS s0 (s0.sp - 112#64 + 0x18#64) g ∗ memRegion (s0.sp - 5632#64) 5520 ⊢
      ((sealvOverlapSpec cpu env).pre (ovOf g o) s' ∗ Lent env.pl) ∗
        (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
        argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ∗
        argPre g.adAt s0 g.outRegion g.adAddr g.ad) := by
  have hfr : fr "EVP_AEAD_CTX_sealv" = 5520 := rfl
  have hok' := hok
  simp only [IoBuf.Ok, hov] at hok'
  obtain ⟨hne, hbi, hbo, hib, hob, -, -, hmeet⟩ := hok'
  have hchk := hp.2.2.2.2.1
  rw [hchk] at hmeet
  simp only [sealvOverlapSpec, Spec.allowOomWhen]
  refine Entails.trans ?_ (Entails.of_eq (sepConj_assoc _ _ _).symm)
  refine ent_pure_r ?hφ ?_
  case hφ =>
    simp only [ovOf]
    exact ⟨by rw [h2]; rfl, h3, h5, hle, hp.2.2.2.2.2.2.2, hne, hmeet, hbi, hbo, hib, hob⟩
  simp only [ovOf_iovec, ovOf_ivec, h1, h4, hsp, hfr, frame, stackFrame]
  rw [show allocLog s'.trace = allocLog s0.trace from congrArg allocLog ht]
  simp only [ovOf]
  rw [show s0.sp - 112#64 - BitVec.ofNat 64 5520 = s0.sp - 5632#64 by bv_omega]
  unfold W CS
  simp only [ioSp, hov]
  have hC : (wordsAt (s0.sp - 112#64) [s0.sp - 112#64 + 0x18#64, 1#64] ∗
      bytesIn false (s0.sp - 112#64 + 0x28#64) (vOf g).iovecBytes ∗
      bytesIn false (s0.sp - 112#64 + 0x18#64) (chunkOf g).ivecBytes) ⊢
      ∃∗ av, wordsAt (s0.sp - 112#64) [av, 1#64] ∗
        bytesIn false (s0.sp - 112#64 + 0x28#64) (vOf g).iovecBytes ∗ bytesIn false av (chunkOf g).ivecBytes :=
    ent_ex (P := fun av => wordsAt (s0.sp - 112#64) [av, 1#64] ∗
        bytesIn false (s0.sp - 112#64 + 0x28#64) (vOf g).iovecBytes ∗ bytesIn false av (chunkOf g).ivecBytes) _
  refine Entails.trans (Entails.of_eq (Q := (wordsAt (s0.sp - 112#64) [s0.sp - 112#64 + 0x18#64, 1#64] ∗
      bytesIn false (s0.sp - 112#64 + 0x28#64) (vOf g).iovecBytes ∗
      bytesIn false (s0.sp - 112#64 + 0x18#64) (chunkOf g).ivecBytes) ∗
      ((g.io.base ↦ₛ g.io.buf) ∗ (s0.readReg64 .x2 ↦ₛ g.lenCell) ∗ libState repC env o (allocLog s0.trace) ∗
      memRegion (s0.sp - 5632#64) 5520 ∗ Lent env.pl ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ∗
      argPre g.adAt s0 g.outRegion g.adAddr g.ad)) (by ac_rfl))
    (Entails.trans (sepConj_mono hC (Entails.refl _)) (Entails.of_eq (by ac_rfl)))

theorem pathOv {k : Kind} {env : LibEnv} (hE : EnvOk cpu env ex) {g : OneG} {o : TlBlocks} {s0 : State}
    {R : SepProp} (hrun : s0.status = .Running) (hal : s0.sp &&& 0b1111#64 = 0#64)
    (hp : Pure k env g s0) (hok : g.io.Ok) (hov : g.io.mode = .overlap)
    (hle : (s0.regs.regs 7#5).toNat ≤ (s0.regs.regs 3#5).toNat)
    (hRng : UserSpace.Range (s0.sp - 5632#64) 5632)
    {r : BitVec 5 → BitVec 64} {m : Memory} (hr : ProRegs s0 r) (hC : (P env.pl ex).CodeLoaded m)
    (hm : m ⊨ memRegion (s0.sp - 112#64) 64 ∗ Sv s0 ∗
      (memRegion (s0.sp - 5632#64) 5520 ∗ UserSpace.within (Y env g o s0) ∗ R)) :
    Reach cpu (P env.pl ex) (St env.pl s0 6584 r (s0.sp - 112#64)
      (AddWithCarry64 (s0.regs.regs 3#5) (~~~(s0.regs.regs 7#5)) true).2 m s0.vregs.regs)
      (Outcome env.pl (sealS k cpu env) (g, o) R s0) := by
  have S := sl_seal
  have hP := placeable hE
  have hal1 : (s0.sp - 112#64) &&& 0b1111#64 = 0#64 := align_sub _ 112 (by decide) (by decide) hal
  obtain ⟨hctx, hinp, hout, hn, hchk, hol, hnl, hlc⟩ := hp
  have hp : Pure k env g s0 := ⟨hctx, hinp, hout, hn, hchk, hol, hnl, hlc⟩
  rw [rr s0 7#5] at hn
  have e3 : s0.readReg64 .x3 = s0.regs.regs 3#5 := rr s0 3#5
  have hol' : g.io.o.length = (s0.regs.regs 3#5).toNat := by
    rw [hol, e3]; unfold outRegionLen; split <;> omega
  -- idx 11: the branch to index 20
  refine go hP hrun hC S 11 _ (by rfl) (ex_bcond .CS 0x24#64) ?_
  have hc : ConditionHolds .CS (AddWithCarry64 (s0.regs.regs 3#5) (~~~(s0.regs.regs 7#5)) true).2 =
      true := by
    simp only [ConditionHolds, subs_carry, decide_eq_true_eq]; omega
  simp only [hc, if_true]
  rw [Abr env.pl 6584 6620 0x24#64 (by decide)]
  -- the AD words, read by the setup
  rw [Y_W] at hm
  have hm1 : m ⊨ UserSpace.within (wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗ W env g o s0) ∗
      (memRegion (s0.sp - 112#64) 64 ∗ Sv s0 ∗ memRegion (s0.sp - 5632#64) 5520 ∗ R) :=
    Satisfies.of_eq hm (by ac_rfl)
  have hm2 := AeadNoLeaksSeal.B.unwithin (AeadNoLeaksSeal.B.within_split' hm1)
  rw [wordsAt2] at hm2
  have hm3 : m ⊨ memRegion (s0.sp - 112#64) 64 ∗ (s0.sp ↦₆₄ g.adAddr) ∗
      ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗
      (Sv s0 ∗ memRegion (s0.sp - 5632#64) 5520 ∗ UserSpace.within (W env g o s0) ∗ R) :=
    Satisfies.of_eq hm2 (by ac_rfl)
  refine setup hP hrun hC hal hr hm3 (fun r' M hcr hC' hM => ?_)
  refine go_call hP hrun hC' S 33 6672 0x1a5c "EVP_AEAD_CTX_sealv" (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  -- ranges
  have hRb : UserSpace.Range (s0.sp - 112#64) 64 := by
    have := AeadNoLeaksSeal.B.Range_add_ofNat (o := 5520) (k := 64) hRng (by omega)
    rwa [show s0.sp - 5632#64 + BitVec.ofNat 64 5520 = s0.sp - 112#64 by bv_omega] at this
  have hRf : UserSpace.Range (s0.sp - 5632#64) 5520 := AeadNoLeaksSeal.B.Range_mono hRng (by omega)
  -- facts about `M`
  obtain ⟨eAv, -, -⟩ := sat64_read (by unfold Loc at hM; simp only [sepConj_assoc] at hM; exact hM)
  -- the precondition of the call
  have n1 : M ⊨ Loc s0 g.adAddr (BitVec.ofNat 64 g.ad.length) ∗ (memRegion (s0.sp - 5632#64) 5520 ∗
      (UserSpace.within (W env g o s0) ∗ ((s0.sp ↦₆₄ g.adAddr) ∗
      ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ Sv s0 ∗ R))) := Satisfies.of_eq hM (by ac_rfl)
  have n2 := AeadNoLeaksSeal.B.within_pre (Bnd_loc hRb) n1
  have n3 := AeadNoLeaksSeal.B.within_pre (AeadNoLeaksSeal.B.Bnd_memRegion _ _ hRf)
    (Satisfies.of_eq n2 (by ac_rfl) : M ⊨ memRegion (s0.sp - 5632#64) 5520 ∗
      (UserSpace.within (Loc s0 g.adAddr (BitVec.ofNat 64 g.ad.length)) ∗ (UserSpace.within (W env g o s0) ∗
      ((s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ Sv s0 ∗ R))))
  have hout1 : g.io.out = s0.regs.regs 1#5 := by rw [hout, rr s0 1#5]
  have hinp1 : g.io.inp = s0.regs.regs 6#5 := by rw [hinp, rr s0 6#5]
  have n4 := AeadNoLeaksSeal.B.within_split' (within_mono' (Satisfies.of_eq n3 (by ac_rfl) :
    M ⊨ UserSpace.within (Loc s0 g.adAddr (BitVec.ofNat 64 g.ad.length)) ∗
      (UserSpace.within (memRegion (s0.sp - 5632#64) 5520) ∗ UserSpace.within (W env g o s0) ∗
      ((s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ Sv s0 ∗ R)))
    (loc_cs hout1 hinp1 hn))
  have n5 := AeadNoLeaksSeal.B.unwithin (Satisfies.of_eq n4 (by ac_rfl) :
    M ⊨ UserSpace.within (memRegion (s0.sp - 112#64 + 0x10#64) 8) ∗
      (UserSpace.within (CS s0 (s0.sp - 112#64 + 0x18#64) g) ∗
      UserSpace.within (memRegion (s0.sp - 5632#64) 5520) ∗ UserSpace.within (W env g o s0) ∗
      ((s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ Sv s0 ∗ R)))
  have n6 := within_merge' (Satisfies.of_eq n5 (by ac_rfl) :
    M ⊨ UserSpace.within (CS s0 (s0.sp - 112#64 + 0x18#64) g) ∗
      UserSpace.within (memRegion (s0.sp - 5632#64) 5520) ∗ (UserSpace.within (W env g o s0) ∗
      (memRegion (s0.sp - 112#64 + 0x10#64) 8 ∗
      (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ Sv s0 ∗ R)))
  have n7 := within_merge' (Satisfies.of_eq n6 (by ac_rfl) :
    M ⊨ UserSpace.within (W env g o s0) ∗
      UserSpace.within (CS s0 (s0.sp - 112#64 + 0x18#64) g ∗ memRegion (s0.sp - 5632#64) 5520) ∗
      (memRegion (s0.sp - 112#64 + 0x10#64) 8 ∗
      (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ Sv s0 ∗ R))
  -- the registers of the call
  set s' := mkS s0 (A env.pl 6748) (upd r' 30#5 (A env.pl (6672 + 4))) (s0.sp - 112#64)
    (AddWithCarry64 (s0.regs.regs 3#5) (~~~(s0.regs.regs 7#5)) true).2 M s0.vregs.regs with hs'
  have g1 : s'.readReg64 .x1 = s0.sp - 112#64 + 0x28#64 := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x1]
  have g2 : s'.readReg64 .x2 = 1#64 := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x2]
  have hn7 : BitVec.ofNat 64 g.io.x.length = s0.regs.regs 7#5 := by
    rw [← hn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have g3 : s'.readReg64 .x3 = g.io.out + BitVec.ofNat 64 g.io.x.length := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x3, hout1, hn7]
  have g4 : s'.readReg64 .x4 = s0.readReg64 .x2 := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x4, rr s0 2#5]
  have g5 : (s'.readReg64 .x5).toNat = g.io.o.length - g.io.x.length := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]
    rw [hcr.x5, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hle), hol', hn]
  have hle' : g.io.x.length ≤ g.io.o.length := by omega
  have hX : bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ∗
      argPre g.adAt s0 g.outRegion g.adAddr g.ad ⊢ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗ argPost g.adAt g.adAddr g.ad :=
    sepConj_mono (Entails.refl _) (sepConj_mono (argPre_post _ _ _ _ _) (argPre_post _ _ _ _ _))
  have n8 := AeadNoLeaksSeal.B.within_split'
    (within_mono' n7 (ent_ov (k := k) (cpu := cpu) (o := o) (s' := s') rfl rfl g1 g2 g3 g4 g5 hp hok hov hle'))
  have n9 := AeadNoLeaksSeal.B.unwithin (Satisfies.of_eq n8 (by ac_rfl) :
    M ⊨ UserSpace.within (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
        argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ∗
        argPre g.adAt s0 g.outRegion g.adAddr g.ad) ∗
      (UserSpace.within ((sealvOverlapSpec cpu env).pre (ovOf g o) s' ∗ Lent env.pl) ∗
      (memRegion (s0.sp - 112#64 + 0x10#64) 8 ∗
      (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ Sv s0 ∗ R)))
  have n10 := sat_sep_mono n9 hX
  have n11 : M ⊨ UserSpace.within ((sealvOverlapSpec cpu env).pre (ovOf g o) s' ∗ Lent env.pl) ∗
      ((bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗ argPost g.adAt g.adAddr g.ad) ∗
      (memRegion (s0.sp - 112#64 + 0x10#64) 8 ∗
      (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ Sv s0 ∗ R)) :=
    Satisfies.of_eq n10 (by ac_rfl)
  refine call_codeOk_gen (ovOf g o) sealvOverlap_ok.2 hE (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fnAddr_of (by unfold bsslAeadText; decide +kernel)).symm _ hrun hal1 hC' n11
    (fun sf hret hpost => ?_) (fun sf hs hsf => ?_)
  rotate_left
  · have h' := hsf
    simp only [sealvOverlapSpec, Spec.allowOomWhen] at h'
    rw [sat_pure_sep] at h'
    obtain ⟨hq, hF⟩ := h'
    exact oom_err hq hs (sat_right (sat_right (sat_right (sat_right (sat_right hF)))))
  have gsp : s'.sp = s0.sp - 112#64 := rfl
  have gm : s'.mem = M := rfl
  have hpost' : sf.mem ⊨ (sealvOverlapSpec cpu env).post (ovOf g o) s' sf ∗ Lent env.pl ∗
      ((bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗ argPost g.adAt g.adAddr g.ad) ∗
      (memRegion (s0.sp - 112#64 + 0x10#64) 8 ∗
      (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ Sv s0 ∗ R)) := hpost
  have hfr : fr "EVP_AEAD_CTX_sealv" = 5520 := rfl
  simp only [sealvOverlapSpec, Spec.allowOomWhen, g1, g4, gsp, gm, eAv, hfr, frame, stackFrame,
    ovOf_post g o hov, ovOf_iovec, ovOf_ivec, ovOf_roI, ovOf_roA] at hpost'
  rw [show (ovOf g o).o = o from rfl, PartA.libAfter_tr (s0 := s') (s0' := s0) (sf := sf) (sf' := sf) rfl rfl] at hpost'
  have hs : sf = mkS sf (A env.pl 6676) sf.regs.regs (s0.sp - 112#64) sf.pstate sf.mem sf.vregs.regs := by
    conv => lhs; rw [← mkS_self sf]
    rw [hret.pc, hret.sp, upd_same]
  refine Reach.congr hs.symm ?_
  have hk : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → sf.regs.regs j = r' j := by
    intro j h1 h2; rw [hret.kept j h1 h2]; exact upd_hi h1 h2
  set mlen := (s0.regs.regs 3#5).toNat with hmlen
  rw [hol'] at hpost'
  simp only [sepConj_assoc] at hpost'
  rw [sat_pure_sep] at hpost'
  obtain ⟨hx0, hpost'⟩ := hpost'
  refine go hP hret.running hret.code S 34 _ (by rfl) (ex_cbz32 0#5 (by decide) 0x18#64) ?_
  rw [readReg32_x0] at hx0
  rw [if_pos hx0, Abr env.pl 6676 6700 0x18#64 (by decide)]
  have hml : mlen = g.io.o.length := hol'.symm
  obtain ⟨Rest, hs1, hj1⟩ := post_split g.io hok (zeros mlen) (by simp [zeros, hml]) mlen
    (by simp [zeros])
  have q1 : sf.mem ⊨ g.io.post (zeros mlen) ∗
      ((s0.readReg64 .x2 ↦ₛ zeros 8) ∗ memRegion (s0.sp - 112#64 - 5520#64) 5520 ∗
      (CS s0 (s0.sp - 112#64 + 0x18#64) g ∗ memRegion (s0.sp - 112#64 + 0x10#64) 8) ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ argPost g.adAt g.adAddr g.ad ∗
      argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗ libAfter repC env .grow o [] [] s0 sf ∗
      Lent env.pl ∗
      (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ Sv s0 ∗ R) :=
    Satisfies.of_eq hpost' (by simp only [CS, chunkOf]; ac_rfl)

  have q2 := sat_sep_mono q1 hs1
  rw [sepConj_assoc, List.take_of_length_le (by simp [zeros])] at q2
  have q3 := AeadNoLeaksSeal.sat_bytes_region mlen (by simp [zeros]) q2
  have q4 := AeadNoLeaksSeal.sat_bytes_region 8 (by simp [zeros])
    (Satisfies.of_eq q3 (by ac_rfl) : sf.mem ⊨ (s0.readReg64 .x2 ↦ₛ zeros 8) ∗
      (memRegion g.io.out mlen ∗ Rest ∗ memRegion (s0.sp - 112#64 - 5520#64) 5520 ∗
      (CS s0 (s0.sp - 112#64 + 0x18#64) g ∗ memRegion (s0.sp - 112#64 + 0x10#64) 8) ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ argPost g.adAt g.adAddr g.ad ∗
      argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗ libAfter repC env .grow o [] [] s0 sf ∗ Lent env.pl ∗
      (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ Sv s0 ∗ R))
  have q5 := cs_region (Satisfies.of_eq q4 (by ac_rfl) : sf.mem ⊨
      CS s0 (s0.sp - 112#64 + 0x18#64) g ∗ memRegion (s0.sp - 112#64 + 0x10#64) 8 ∗
      (memRegion (s0.readReg64 .x2) 8 ∗ memRegion g.io.out mlen ∗ Rest ∗
      memRegion (s0.sp - 112#64 - 5520#64) 5520 ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ argPost g.adAt g.adAddr g.ad ∗
      argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗ libAfter repC env .grow o [] [] s0 sf ∗ Lent env.pl ∗
      (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ Sv s0 ∗ R))
  rw [show s0.sp - 112#64 - 5520#64 = s0.sp - 5632#64 by bv_omega] at q5
  set G : SepProp := memRegion (s0.sp - 112#64) 64 ∗ Rest ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPost g.adAt g.adAddr g.ad ∗ argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗
      libAfter repC env .grow o [] [] s0 sf ∗ Lent env.pl ∗
      (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ R with hG
  have q6 : sf.mem ⊨ memRegion g.io.out mlen ∗ memRegion (s0.readReg64 .x2) 8 ∗ Sv s0 ∗
      memRegion (s0.sp - 5632#64) 5520 ∗ G := Satisfies.of_eq q5 (by rw [hG]; ac_rfl)
  refine Reach.mono (tail (sealS k cpu env) (g, o) R G hE hret.running hret.code hal g.io.out
    (s0.readReg64 .x2) mlen (by rw [hk 20#5 (by decide) (by decide), hcr.x20])
    (by rw [hk 21#5 (by decide) (by decide), hcr.x21, hout1])
    (by rw [hk 19#5 (by decide) (by decide), hcr.x19, rr s0 2#5]) q6
    (fun j h1 h2 => by rw [hk j (by omega) (by omega), hcr.kept j h1 h2])
    (fun j h1 h2 => hret.vkept j h1 h2) (fun sf' _ htr hs' => ?_)) (fun _ hd => outcome_of_done hd)
  rw [hG] at hs'
  have r1 : sf'.mem ⊨ ((g.io.out ↦ₛ zeros mlen) ∗ Rest) ∗ (memRegion (s0.sp - 48#64) 48 ∗
      (s0.readReg64 .x2 ↦ₛ zeros 8) ∗ memRegion (s0.sp - 5632#64) 5520 ∗
      memRegion (s0.sp - 112#64) 64 ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPost g.adAt g.adAddr g.ad ∗ argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗
      libAfter repC env .grow o [] [] s0 sf ∗ Lent env.pl ∗
      (s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ R) :=
    Satisfies.of_eq hs' (by ac_rfl)
  have r2 := sat_sep_mono r1 (hj1 (zeros mlen) (by simp [zeros]))
  have hd1 : (zeros mlen).drop mlen = g.io.o.drop mlen := by
    rw [List.drop_eq_nil_of_le (by simp [zeros]), List.drop_eq_nil_of_le (by omega)]
  rw [hd1] at r2
  have r3 : sf'.mem ⊨ memRegion (s0.sp - 5632#64) 5520 ∗ memRegion (s0.sp - 112#64) 64 ∗
      memRegion (s0.sp - 48#64) 48 ∗ (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPost g.nonceAt (s0.readReg64 .x4) g.nonce ∗
      ((s0.sp ↦₆₄ g.adAddr) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 g.ad.length)) ∗
      argPost g.adAt g.adAddr g.ad ∗ g.io.post (zeros mlen ++ g.io.o.drop mlen) ∗
      (s0.readReg64 .x2 ↦ₛ zeros 8) ∗ libAfter repC env .grow o [] [] s0 sf ∗ Lent env.pl ∗ R) :=
    Satisfies.of_eq r2 (by ac_rfl)
  rw [← wordsAt2] at r3
  exact post_any (sm := sf) (y := zeros mlen ++ g.io.o.drop mlen) (lc := zeros 8)
    (by rw [List.length_append, List.length_drop, show (zeros mlen).length = mlen from List.length_replicate]; omega)
    (by simp [zeros]) htr (frame_merge r3)

end AeadNoLeaksSeal.Seal.PartC
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartC
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
/-! # Part C: `EVP_AEAD_CTX_seal` -/
theorem outLen_lt {k : Kind} {env : LibEnv} {g : OneG} {s0 : State} (hp : Pure k env g s0) :
    g.io.o.length < 2 ^ 64 := by
  have h1 := hp.2.2.2.2.2.1
  have h2 := hp.2.2.2.1
  have a := (s0.readReg64 .x7).isLt
  have b := (s0.readReg64 .x3).isLt
  rw [h1]; unfold outRegionLen; split <;> omega

theorem had_of {k : Kind} {env : LibEnv} {g : OneG} {o : TlBlocks} {s0 : State} {R : SepProp} {m : Memory}
    (hp : Pure k env g s0) (h : m ⊨ UserSpace.within (Y env g o s0) ∗ R) : g.ad.length < 2 ^ 64 := by
  have h' : m ⊨ UserSpace.within (argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗
      (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ ioSp g.io ∗ (s0.readReg64 .x2 ↦ₛ g.lenCell) ∗
      argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ∗
      wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗ libState repC env o (allocLog s0.trace) ∗ Lent env.pl)) ∗ R :=
    Satisfies.of_eq h (by unfold Y; ac_rfl)
  have h2 := AeadNoLeaksSeal.B.within_split' h'
  rcases hat : g.adAt with ro | _
  · rw [hat] at h2
    by_cases h0 : g.ad.length = 0
    · rw [h0]; exact Nat.two_pow_pos 64
    · have := AeadNoLeaksSeal.B.rng_bytesIn (ro := ro) h2 (by omega)
      unfold UserSpace.Range at this; omega
  · rw [hat] at h2
    obtain ⟨hr, -⟩ := AeadNoLeaksSeal.B.within_pure h2
    exact readInside_lt hr (outLen_lt hp)

theorem hRI_of {k : Kind} {env : LibEnv} {g : OneG} {o : TlBlocks} {s0 : State} {R : SepProp}
    (hp : Pure k env g s0) (hok : g.io.Ok)
    (hle : (s0.regs.regs 7#5).toNat ≤ (s0.regs.regs 3#5).toNat)
    (h : s0.mem ⊨ UserSpace.within (Y env g o s0) ∗ R) :
    ∀ (s' : State) (F' : SepProp), (s'.mem ⊨ (g.io.out ↦ₛ g.io.o) ∗ F') →
      ∀ a bs, ReadInside s0 a bs g.outRegion →
        ReadInside s' a bs [(g.io.out, g.io.x.length),
          (g.io.out + BitVec.ofNat 64 g.io.x.length, g.io.o.length - g.io.x.length)] := by
  have h1 := AeadNoLeaksSeal.B.unwithin h
  unfold Y at h1
  obtain ⟨F, hF⟩ := sat_out hok (Satisfies.of_eq h1 (by ac_rfl) : s0.mem ⊨ ioSp g.io ∗
    (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ (s0.readReg64 .x2 ↦ₛ g.lenCell) ∗
    argPre g.nonceAt s0 g.outRegion (s0.readReg64 .x4) g.nonce ∗
    wordsAt s0.sp [g.adAddr, BitVec.ofNat 64 g.ad.length] ∗
    argPre g.adAt s0 g.outRegion g.adAddr g.ad ∗ libState repC env o (allocLog s0.trace) ∗ Lent env.pl ∗ R))
  intro s' F' h' a bs hr
  have hn : g.io.x.length ≤ g.io.o.length := by
    have h1 := hp.2.2.2.2.2.1
    have h2 := hp.2.2.2.1
    rw [rr s0 7#5] at h2
    rw [rr s0 3#5] at h1
    rw [h1]; unfold outRegionLen; split <;> omega
  exact readInside_transfer hF h' hr _ hn

/-- Part C. -/
theorem seal_pub (k : Kind) :
    publicOk "EVP_AEAD_CTX_seal" (ctxSealSpec (fr "EVP_AEAD_CTX_seal") repC k) := by
  refine publicOk_of 0x198c (by unfold bsslAeadLib; decide +kernel) (by unfold bsslAeadText; decide +kernel)
    (by unfold bsslAeadText; decide +kernel) (codeOk_of' ?_)
  rintro cpu env ex ⟨g, o⟩ R s0 ⟨hE, hpc, hrun, -, hal, hCL⟩ hW
  obtain ⟨hp, hok, hRng, hm⟩ := entry (k := k) (cpu := cpu) hW
  have hP := placeable hE
  refine Reach.congr (start (off := 6540) hpc).symm ?_
  have hY : s0.mem ⊨ UserSpace.within (Y env g o s0) ∗ (memRegion (s0.sp - 5632#64) 5632 ∗ R) :=
    Satisfies.of_eq hm (by ac_rfl)
  have had := had_of hp hY
  have hm1 := AeadNoLeaksSeal.sat_split 5520 112 (by omega) hm
  rw [show s0.sp - 5632#64 + BitVec.ofNat 64 5520 = s0.sp - 112#64 by bv_omega] at hm1
  refine pro hP hrun hCL hal _ (Satisfies.of_eq hm1 (by ac_rfl : _ = memRegion (s0.sp - 112#64) 112 ∗
    (memRegion (s0.sp - 5632#64) 5520 ∗ UserSpace.within (Y env g o s0) ∗ R))) (fun r m hr hC hm' => ?_)
  by_cases hlt : (s0.regs.regs 3#5).toNat < (s0.regs.regs 7#5).toNat
  · exact pathErr hE hrun hal hp hok hlt hr hC hm'
  · by_cases hov : g.io.mode = .overlap
    · exact pathOv hE hrun hal hp hok hov (by omega) hRng hr hC hm'
    · exact pathCore hE hrun hal hp hok hov (by omega) hRng had (hRI_of hp hok (by omega) hY) hr hC hm'

end AeadNoLeaksSeal.Seal.PartC
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
alias seal_pub := AeadNoLeaksSeal.Seal.PartC.seal_pub

end AeadNoLeaksSeal.Seal
end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartD
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
open AeadNoLeaksSeal.Seal.PartC
/-! # Part D: the code of `EVP_AEAD_CTX_seal_scatter` (text offset `0x1c0c`), its prologue, epilogue
and zeroing tail -/
/-- The 65 words of `EVP_AEAD_CTX_seal_scatter`. -/
def wScat : List (BitVec 32) :=
  [0xd10243ff#32, 0xa9057bfd#32, 0x910143fd#32, 0xaa0603e8#32, 0xa9065ff8#32, 0xf9402bb8#32,
   0xf94023b7#32, 0xa90757f6#32, 0xaa0503e6#32, 0xaa0203f5#32, 0xa9084ff4#32, 0xaa0403f4#32,
   0xaa0303f3#32, 0xaa0103f6#32, 0xeb180085#32, 0x54000122#32, 0x90000003#32, 0x91000063#32,
   0x528003c0#32, 0x2a1f03e1#32, 0x52800ce2#32, 0x52801704#32, 0x94000000#32, 0x14000018#32,
   0xf94027a9#32, 0xf100031f#32, 0xa9021ff6#32, 0x910083e1#32, 0x8b1802a3#32, 0xaa1303e4#32,
   0xa903a7f5#32, 0xa945aba9#32, 0xaa0803e7#32, 0xf9001bf7#32, 0xf90027f8#32, 0xa9012be9#32,
   0x52800029#32, 0x910043ea#32, 0x9a890522#32, 0xa90027ea#32, 0x94000000#32, 0x340000c0#32,
   0xf9400268#32, 0x52800020#32, 0x8b180108#32, 0xf9000268#32, 0x1400000d#32, 0xb40000b7#32,
   0xaa1603e0#32, 0x2a1f03e1#32, 0xaa1703e2#32, 0x94000000#32, 0xb40000b4#32, 0xaa1503e0#32,
   0x2a1f03e1#32, 0xaa1403e2#32, 0x94000000#32, 0x2a1f03e0#32, 0xf900027f#32, 0xa9484ff4#32,
   0xa94757f6#32, 0xa9465ff8#32, 0xa9457bfd#32, 0x910243ff#32, 0xd65f03c0#32]

theorem sl_scat : Slice 0x1c0c wScat := by unfold Slice wScat; decide +kernel

end AeadNoLeaksSeal.Seal.PartD
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartD
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
open AeadNoLeaksSeal.Seal.PartC
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
  {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
theorem ex_csinc (c : CondCode) (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (hk : k ≠ 31#5) :
    execInstWithSvc svc (.condSelect .W64 .CSINC (.gpr d) (.gpr n) (.gpr k) c)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (if ConditionHolds c ps = true then r n else r k + 1#64)) sp ps m v := by
  by_cases h : ConditionHolds c ps = true <;>
    simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn, hk, h]

/-- A pair of cells written. -/
theorem sat_stp {m : Memory} {a u0 u1 : BitVec 64} {F : SepProp}
    (h : m ⊨ (a ↦₆₄ u0) ∗ ((a + 8#64) ↦₆₄ u1) ∗ F) (v0 v1 : BitVec 64) :
    m.canWrite a 8 = true ∧ m.canWrite (a + 8#64) 8 = true ∧
      ((m.write64 a v0).write64 (a + 8#64) v1 ⊨ (a ↦₆₄ v0) ∗ ((a + 8#64) ↦₆₄ v1) ∗ F) := by
  obtain ⟨-, -, w1⟩ := sat64_read h
  obtain ⟨-, -, w2⟩ := sat64_read (Satisfies.of_eq h (Q := ((a + 8#64) ↦₆₄ u1) ∗ (a ↦₆₄ u0) ∗ F)
    (by ac_rfl))
  have q2 := sat64_write h v0
  have q3 := sat64_write (Satisfies.of_eq q2 (Q := ((a + 8#64) ↦₆₄ u1) ∗ (a ↦₆₄ v0) ∗ F) (by ac_rfl)) v1
  exact ⟨w1, w2, Satisfies.of_eq q3 (by ac_rfl)⟩

/-- A pair of cells read. -/
theorem sat_ldp {m : Memory} {a u0 u1 : BitVec 64} {F : SepProp}
    (h : m ⊨ (a ↦₆₄ u0) ∗ ((a + 8#64) ↦₆₄ u1) ∗ F) :
    m.read64 a = u0 ∧ m.canRead a 8 = true ∧ m.read64 (a + 8#64) = u1 ∧
      m.canRead (a + 8#64) 8 = true := by
  obtain ⟨e1, c1, -⟩ := sat64_read h
  obtain ⟨e2, c2, -⟩ := sat64_read (Satisfies.of_eq h (Q := ((a + 8#64) ↦₆₄ u1) ∗ (a ↦₆₄ u0) ∗ F)
    (by ac_rfl))
  exact ⟨e1, c1, e2, c2⟩

/-- The eight callee-saved registers `EVP_AEAD_CTX_seal_scatter` keeps in the top 64 bytes of its
frame. -/
def SvD (s0 : State) : SepProp :=
  let b := s0.sp - 144#64
  let r := s0.regs.regs
  (((b + 0x50#64) ↦₆₄ r 29#5) ∗ ((b + 0x50#64 + 8#64) ↦₆₄ r 30#5)) ∗
  (((b + 0x60#64) ↦₆₄ r 24#5) ∗ ((b + 0x60#64 + 8#64) ↦₆₄ r 23#5)) ∗
  (((b + 0x70#64) ↦₆₄ r 22#5) ∗ ((b + 0x70#64 + 8#64) ↦₆₄ r 21#5)) ∗
  (((b + 0x80#64) ↦₆₄ r 20#5) ∗ ((b + 0x80#64 + 8#64) ↦₆₄ r 19#5))

end AeadNoLeaksSeal.Seal.PartD
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartD
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
open AeadNoLeaksSeal.Seal.PartC
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
  {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
theorem cells_region {m : Memory} {a v0 v1 : BitVec 64} {F : SepProp}
    (h : m ⊨ ((a ↦₆₄ v0) ∗ ((a + 8#64) ↦₆₄ v1)) ∗ F) : m ⊨ memRegion a 16 ∗ F :=
  AeadNoLeaksSeal.sat_cells2_region (Satisfies.of_eq h (by ac_rfl))

theorem SvD_region {s0 : State} {m : Memory} {G : SepProp} (h : m ⊨ SvD s0 ∗ G) :
    m ⊨ memRegion (s0.sp - 64#64) 64 ∗ G := by
  unfold SvD at h
  simp only at h
  set b := s0.sp - 144#64 with hb
  have h1 := cells_region (Satisfies.of_eq h (by ac_rfl) : m ⊨
    (((b + 0x50#64) ↦₆₄ s0.regs.regs 29#5) ∗ ((b + 0x50#64 + 8#64) ↦₆₄ s0.regs.regs 30#5)) ∗
    ((((b + 0x60#64) ↦₆₄ s0.regs.regs 24#5) ∗ ((b + 0x60#64 + 8#64) ↦₆₄ s0.regs.regs 23#5)) ∗
    (((b + 0x70#64) ↦₆₄ s0.regs.regs 22#5) ∗ ((b + 0x70#64 + 8#64) ↦₆₄ s0.regs.regs 21#5)) ∗
    (((b + 0x80#64) ↦₆₄ s0.regs.regs 20#5) ∗ ((b + 0x80#64 + 8#64) ↦₆₄ s0.regs.regs 19#5)) ∗ G))
  have h2 := cells_region (Satisfies.of_eq h1 (by ac_rfl) : m ⊨
    (((b + 0x60#64) ↦₆₄ s0.regs.regs 24#5) ∗ ((b + 0x60#64 + 8#64) ↦₆₄ s0.regs.regs 23#5)) ∗
    (memRegion (b + 0x50#64) 16 ∗
    (((b + 0x70#64) ↦₆₄ s0.regs.regs 22#5) ∗ ((b + 0x70#64 + 8#64) ↦₆₄ s0.regs.regs 21#5)) ∗
    (((b + 0x80#64) ↦₆₄ s0.regs.regs 20#5) ∗ ((b + 0x80#64 + 8#64) ↦₆₄ s0.regs.regs 19#5)) ∗ G))
  have h3 := cells_region (Satisfies.of_eq h2 (by ac_rfl) : m ⊨
    (((b + 0x70#64) ↦₆₄ s0.regs.regs 22#5) ∗ ((b + 0x70#64 + 8#64) ↦₆₄ s0.regs.regs 21#5)) ∗
    (memRegion (b + 0x60#64) 16 ∗ memRegion (b + 0x50#64) 16 ∗
    (((b + 0x80#64) ↦₆₄ s0.regs.regs 20#5) ∗ ((b + 0x80#64 + 8#64) ↦₆₄ s0.regs.regs 19#5)) ∗ G))
  have h4 := cells_region (Satisfies.of_eq h3 (by ac_rfl) : m ⊨
    (((b + 0x80#64) ↦₆₄ s0.regs.regs 20#5) ∗ ((b + 0x80#64 + 8#64) ↦₆₄ s0.regs.regs 19#5)) ∗
    (memRegion (b + 0x70#64) 16 ∗ memRegion (b + 0x60#64) 16 ∗ memRegion (b + 0x50#64) 16 ∗ G))
  have h5 : m ⊨ memRegion (b + 0x50#64) 16 ∗ memRegion (b + 0x60#64) 16 ∗
      memRegion (b + 0x70#64) 16 ∗ memRegion (b + 0x80#64) 16 ∗ G := Satisfies.of_eq h4 (by ac_rfl)
  have h6 := AeadNoLeaksSeal.sat_merge (by bv_omega) (by omega) (by omega) h5
  have h7 := AeadNoLeaksSeal.sat_merge (n := 16 + 16) (k := 16) (by bv_omega) (by omega) (by omega) h6
  have h8 := AeadNoLeaksSeal.sat_merge (n := 16 + 16 + 16) (k := 16) (by bv_omega) (by omega)
    (by omega) h7
  rw [show b + 0x50#64 = s0.sp - 64#64 by bv_omega] at h8
  exact h8

/-- Callee-saved registers `x19`..`x29` restored from the eight saved cells and `r`. -/
theorem kept_epiD {s0 : State} {r : BitVec 5 → BitVec 64}
    (hr : ∀ k : BitVec 5, 25 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k) :
    ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 →
      upd (upd (upd (upd (upd (upd (upd (upd r 20#5 (s0.regs.regs 20#5)) 19#5 (s0.regs.regs 19#5))
        22#5 (s0.regs.regs 22#5)) 21#5 (s0.regs.regs 21#5)) 24#5 (s0.regs.regs 24#5)) 23#5
        (s0.regs.regs 23#5)) 29#5 (s0.regs.regs 29#5)) 30#5 (s0.regs.regs 30#5) k = s0.regs.regs k := by
  intro k h1 h2
  have hk : k = BitVec.ofNat 5 k.toNat := by simp
  generalize hj : k.toNat = j at hk h1 h2
  subst hk
  interval_cases j <;> simp [upd] <;> exact hr _ (by decide) (by decide)

/-- The epilogue (from index 59): restore the eight registers, free the frame, return. -/
theorem epiD {α : Type} (spec : Spec α) (x : α) (R G : SepProp) (hP : bsslAeadLib.Placeable pl)
    {s0 sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hC : (P pl ex).CodeLoaded m)
    (hal : s0.sp &&& 0b1111#64 = 0#64) (hm : m ⊨ SvD s0 ∗ G)
    (hr : ∀ k : BitVec 5, 25 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hpost : ∀ sf : State, sf.readReg32 .x0 = (r 0#5).truncate 32 → sf.trace = sb.trace →
      (sf.mem ⊨ memRegion (s0.sp - 64#64) 64 ∗ G) → sf.mem ⊨ spec.post x s0 sf ∗ Lent pl ∗ R) :
    Reach cpu (P pl ex) (St pl sb 7416 r (s0.sp - 144#64) ps m v) (Done pl spec x R s0) := by
  have S := sl_scat
  have hal1 : (s0.sp - 144#64) &&& 0b1111#64 = 0#64 := align_sub _ 144 (by decide) (by decide) hal
  have hm0 := hm
  unfold SvD at hm
  simp only at hm
  set b := s0.sp - 144#64 with hb
  set r0 := s0.regs.regs with hr0
  obtain ⟨e20, c20, e19, c19⟩ := sat_ldp (Satisfies.of_eq hm (by ac_rfl) : m ⊨
    ((b + 0x80#64) ↦₆₄ r0 20#5) ∗ ((b + 0x80#64 + 8#64) ↦₆₄ r0 19#5) ∗ ((((b + 0x50#64) ↦₆₄ r0 29#5) ∗ ((b + 0x50#64 + 8#64) ↦₆₄ r0 30#5)) ∗ (((b + 0x60#64) ↦₆₄ r0 24#5) ∗ ((b + 0x60#64 + 8#64) ↦₆₄ r0 23#5)) ∗ (((b + 0x70#64) ↦₆₄ r0 22#5) ∗ ((b + 0x70#64 + 8#64) ↦₆₄ r0 21#5)) ∗ G))
  obtain ⟨e22, c22, e21, c21⟩ := sat_ldp (Satisfies.of_eq hm (by ac_rfl) : m ⊨
    ((b + 0x70#64) ↦₆₄ r0 22#5) ∗ ((b + 0x70#64 + 8#64) ↦₆₄ r0 21#5) ∗ ((((b + 0x50#64) ↦₆₄ r0 29#5) ∗ ((b + 0x50#64 + 8#64) ↦₆₄ r0 30#5)) ∗ (((b + 0x60#64) ↦₆₄ r0 24#5) ∗ ((b + 0x60#64 + 8#64) ↦₆₄ r0 23#5)) ∗ (((b + 0x80#64) ↦₆₄ r0 20#5) ∗ ((b + 0x80#64 + 8#64) ↦₆₄ r0 19#5)) ∗ G))
  obtain ⟨e24, c24, e23, c23⟩ := sat_ldp (Satisfies.of_eq hm (by ac_rfl) : m ⊨
    ((b + 0x60#64) ↦₆₄ r0 24#5) ∗ ((b + 0x60#64 + 8#64) ↦₆₄ r0 23#5) ∗ ((((b + 0x50#64) ↦₆₄ r0 29#5) ∗ ((b + 0x50#64 + 8#64) ↦₆₄ r0 30#5)) ∗ (((b + 0x70#64) ↦₆₄ r0 22#5) ∗ ((b + 0x70#64 + 8#64) ↦₆₄ r0 21#5)) ∗ (((b + 0x80#64) ↦₆₄ r0 20#5) ∗ ((b + 0x80#64 + 8#64) ↦₆₄ r0 19#5)) ∗ G))
  obtain ⟨e29, c29, e30, c30⟩ := sat_ldp (Satisfies.of_eq hm (by ac_rfl) : m ⊨
    ((b + 0x50#64) ↦₆₄ r0 29#5) ∗ ((b + 0x50#64 + 8#64) ↦₆₄ r0 30#5) ∗ ((((b + 0x60#64) ↦₆₄ r0 24#5) ∗ ((b + 0x60#64 + 8#64) ↦₆₄ r0 23#5)) ∗ (((b + 0x70#64) ↦₆₄ r0 22#5) ∗ ((b + 0x70#64 + 8#64) ↦₆₄ r0 21#5)) ∗ (((b + 0x80#64) ↦₆₄ r0 20#5) ∗ ((b + 0x80#64 + 8#64) ↦₆₄ r0 19#5)) ∗ G))
  refine go hP hrun hC S 59 _ (by rfl) (ex_ldp64_sp 20#5 19#5 (by decide) (by decide) 0x80#64 hal1 c20 c19) ?_
  rw [A4, e20, e19]
  refine go hP hrun hC S 60 _ (by rfl) (ex_ldp64_sp 22#5 21#5 (by decide) (by decide) 0x70#64 hal1 c22 c21) ?_
  rw [A4, e22, e21]
  refine go hP hrun hC S 61 _ (by rfl) (ex_ldp64_sp 24#5 23#5 (by decide) (by decide) 0x60#64 hal1 c24 c23) ?_
  rw [A4, e24, e23]
  refine go hP hrun hC S 62 _ (by rfl) (ex_ldp64_sp 29#5 30#5 (by decide) (by decide) 0x50#64 hal1 c29 c30) ?_
  rw [A4, e29, e30]
  refine go hP hrun hC S 63 _ (by rfl) (ex_add_sp 0x090#12) ?_
  rw [A4]
  refine go hP hrun hC S 64 _ (by rfl) ex_ret ?_
  have hsp : b + (0x090#12).zeroExtend 64 = s0.sp := by rw [hb]; bv_omega
  rw [hsp]
  refine Reach.done (done_of_mkS hrun (by simp only [upd_same]; rfl) rfl (kept_epiD hr) hv ?_)
  refine hpost _ (by simp [State.readReg32, upd]) rfl ?_
  exact SvD_region hm0

/-- From index 57: `w0 := 0`, `*out_tag_len := 0`, the epilogue. -/
theorem fin0D {α : Type} (spec : Spec α) (x : α) (R G : SepProp) (hP : bsslAeadLib.Placeable pl)
    {s0 sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hC : (P pl ex).CodeLoaded m)
    (hal : s0.sp &&& 0b1111#64 = 0#64) (lenp : BitVec 64) (h19 : r 19#5 = lenp)
    (hm : m ⊨ memRegion lenp 8 ∗ SvD s0 ∗ G)
    (hr : ∀ k : BitVec 5, 25 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hpost : ∀ sf : State, sf.readReg32 .x0 = 0#32 → sf.trace = sb.trace →
      (sf.mem ⊨ memRegion (s0.sp - 64#64) 64 ∗ (lenp ↦ₛ zeros 8) ∗ G) →
      sf.mem ⊨ spec.post x s0 sf ∗ Lent pl ∗ R) :
    Reach cpu (P pl ex) (St pl sb 7408 r (s0.sp - 144#64) ps m v) (Done pl spec x R s0) := by
  have S := sl_scat
  refine go hP hrun hC S 57 _ (by rfl) (ex_mov_wzr 0#5 (by decide)) ?_
  rw [A4]
  obtain ⟨c, hc⟩ := AeadNoLeaksSeal.sat_cell hm
  obtain ⟨-, -, cw⟩ := sat64_read hc
  have e19 : upd r 0#5 0#64 19#5 + 0#64 = lenp := by simp [upd, h19]
  refine goC hP hrun hC S 58 _ (by rfl)
    (ex_str64_xzr 19#5 (by decide) 0#64 (by rw [e19]; exact cw)) (fun hC' => ?_)
  rw [A4, e19]
  rw [e19] at hC'
  have hw := sat64_write hc 0#64
  refine epiD spec x R ((lenp ↦₆₄ 0#64) ∗ G) hP hrun hC' hal
    (Satisfies.of_eq hw (by ac_rfl)) (fun k h1 h2 => ?_) hv (fun sf h0 htr hs => hpost sf (by simpa [upd] using h0) htr ?_)
  · have : k ≠ 0#5 := by rintro rfl; simp at h1
    rw [upd_ne _ _ this]; exact hr k h1 h2
  · rw [pointsTo64_eq_bytes, show unpack64 0#64 = zeros 8 by decide] at hs
    exact hs

theorem hk_memset {r : BitVec 5 → BitVec 64} {sf : State} {a b c d : BitVec 64}
    (hk : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 →
      sf.regs.regs k = upd (upd (upd (upd r 0#5 a) 1#5 b) 2#5 c) 30#5 d k) :
    ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → sf.regs.regs k = r k := by
  intro k h1 h2
  rw [hk k h1 h2]
  have n30 : k ≠ 30#5 := by rintro rfl; simp at h2
  have n0 : k ≠ 0#5 := by rintro rfl; simp at h1
  have n1 : k ≠ 1#5 := by rintro rfl; simp at h1
  have n2 : k ≠ 2#5 := by rintro rfl; simp at h1
  rw [upd_ne _ _ n30, upd_ne _ _ n2, upd_ne _ _ n1, upd_ne _ _ n0]

/-- The stack below the frame for `memset`. -/
theorem memset_stack {m : Memory} {s0 : State} {F : SepProp}
    (h : m ⊨ memRegion (s0.sp - 5664#64) 5520 ∗ F) :
    m ⊨ memRegion (s0.sp - 144#64 - 4096#64) 4096 ∗ memRegion (s0.sp - 5664#64) 1424 ∗ F := by
  have h2 := AeadNoLeaksSeal.sat_split 1424 4096 (by omega) h
  rw [show s0.sp - 5664#64 + BitVec.ofNat 64 1424 = s0.sp - 144#64 - 4096#64 by bv_omega] at h2
  exact Satisfies.of_eq h2 (by ac_rfl)

theorem memset_stack' {m : Memory} {s0 : State} {F : SepProp}
    (h : m ⊨ memRegion (s0.sp - 144#64 - 4096#64) 4096 ∗ memRegion (s0.sp - 5664#64) 1424 ∗ F) :
    m ⊨ memRegion (s0.sp - 5664#64) 5520 ∗ F := by
  have h1 : m ⊨ memRegion (s0.sp - 5664#64) 1424 ∗ memRegion (s0.sp - 5664#64 + BitVec.ofNat 64 1424) 4096 ∗ F := by
    rw [show s0.sp - 5664#64 + BitVec.ofNat 64 1424 = s0.sp - 144#64 - 4096#64 by bv_omega]
    exact Satisfies.of_eq h (by ac_rfl)
  exact AeadNoLeaksSeal.sat_merge rfl (by omega) (by omega) h1

theorem region0 {m : Memory} {p : BitVec 64} {F : SepProp} (h : m ⊨ memRegion p 0 ∗ F) :
    m ⊨ (p ↦ₛ zeros 0) ∗ F := by
  obtain ⟨bs, hl, hb⟩ := AeadNoLeaksSeal.sat_region_bytes (by omega) h
  rw [List.length_eq_zero_iff.mp hl] at hb
  exact Satisfies.of_eq hb (by simp only [zeros, List.replicate_zero])

/-- From index 52: `memset(out_tag, 0, max_out_tag_len)` when `max_out_tag_len ≠ 0`, then `fin0D`. -/
theorem tail1D {α : Type} (spec : Spec α) (x : α) (R G : SepProp) {env : LibEnv}
    (hE : EnvOk cpu env ex)
    {s0 sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hC : (P env.pl ex).CodeLoaded m)
    (hal : s0.sp &&& 0b1111#64 = 0#64) (tag lenp : BitVec 64) (T : Nat)
    (h20 : (r 20#5).toNat = T) (h21 : r 21#5 = tag) (h19 : r 19#5 = lenp)
    (hm : m ⊨ memRegion tag T ∗ memRegion lenp 8 ∗ SvD s0 ∗ memRegion (s0.sp - 5664#64) 5520 ∗ G)
    (hr : ∀ k : BitVec 5, 25 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hpost : ∀ sf : State, sf.readReg32 .x0 = 0#32 → sf.trace = sb.trace →
      (sf.mem ⊨ memRegion (s0.sp - 64#64) 64 ∗ (lenp ↦ₛ zeros 8) ∗ (tag ↦ₛ zeros T) ∗
        memRegion (s0.sp - 5664#64) 5520 ∗ G) →
      sf.mem ⊨ spec.post x s0 sf ∗ Lent env.pl ∗ R) :
    Reach cpu (P env.pl ex) (St env.pl sb 7388 r (s0.sp - 144#64) ps m v) (Done env.pl spec x R s0) := by
  have S := sl_scat
  have hP := placeable hE
  have hal1 : (s0.sp - 144#64) &&& 0b1111#64 = 0#64 := align_sub _ 144 (by decide) (by decide) hal
  refine go hP hrun hC S 52 _ (by rfl) (ex_cbz 20#5 (by decide) 0x14#64) ?_
  by_cases hz : r 20#5 = 0#64
  · rw [if_pos hz, Abr env.pl 7388 7408 0x14#64 (by decide)]
    have hM : T = 0 := by rw [← h20, hz]; rfl
    subst hM
    have hm' : m ⊨ memRegion lenp 8 ∗ SvD s0 ∗ ((tag ↦ₛ zeros 0) ∗ memRegion (s0.sp - 5664#64) 5520 ∗ G) :=
      Satisfies.of_eq (region0 hm) (by ac_rfl)
    exact fin0D spec x R _ hP hrun hC hal lenp h19 hm' hr hv
      (fun sf h0 htr hs => hpost sf h0 htr (Satisfies.of_eq hs (by ac_rfl)))
  · rw [if_neg hz, A4]
    refine go hP hrun hC S 53 _ (by rfl) (ex_mov 0#5 21#5 (by decide) (by decide)) ?_
    rw [A4]
    refine go hP hrun hC S 54 _ (by rfl) (ex_mov_wzr 1#5 (by decide)) ?_
    rw [A4]
    refine go hP hrun hC S 55 _ (by rfl) (ex_mov 2#5 20#5 (by decide) (by decide)) ?_
    rw [A4]
    refine go_hook hP hrun hC S 56 7404 "memset" (by decide +kernel) (by decide +kernel)
      (by decide +kernel) ?_
    have hm2 := memset_stack (Satisfies.of_eq hm (by ac_rfl) : m ⊨ memRegion (s0.sp - 5664#64) 5520 ∗
      (memRegion tag T ∗ memRegion lenp 8 ∗ SvD s0 ∗ G))
    have hm3 : m ⊨ memRegion tag T ∗ memRegion (s0.sp - 144#64 - 4096#64) 4096 ∗
        (memRegion (s0.sp - 5664#64) 1424 ∗ memRegion lenp 8 ∗ SvD s0 ∗ G) := Satisfies.of_eq hm2 (by ac_rfl)
    refine call_memset hE tag T _ hrun hal1 hC (by simp [upd, h21]) (by simp [upd])
      (by simp [upd, h20]) hm3 fun sf hret htrm hpost' => ?_
    have hs : sf = mkS sf (A env.pl (7404 + 4)) sf.regs.regs (s0.sp - 144#64) sf.pstate sf.mem
        sf.vregs.regs := by
      conv => lhs; rw [← mkS_self sf]
      rw [hret.pc, hret.sp, upd_same]
    refine Reach.congr hs.symm ?_
    have hm4 := memset_stack' (Satisfies.of_eq hpost' (by ac_rfl) : sf.mem ⊨
      memRegion (s0.sp - 144#64 - 4096#64) 4096 ∗ memRegion (s0.sp - 5664#64) 1424 ∗
      (memRegion lenp 8 ∗ SvD s0 ∗ (tag ↦ₛ zeros T) ∗ G))
    have hk := hk_memset hret.kept
    refine fin0D spec x R ((tag ↦ₛ zeros T) ∗ memRegion (s0.sp - 5664#64) 5520 ∗ G) hP hret.running
      hret.code hal lenp (by rw [hk 19#5 (by decide) (by decide), h19])
      (Satisfies.of_eq hm4 (by ac_rfl))
      (fun k h1 h2 => by rw [hk k (by omega) (by omega), hr k h1 h2])
      (fun k h1 h2 => by rw [hret.vkept k h1 h2, hv k h1 h2])
      (fun sf h0 htr hs => hpost sf h0 (htr.trans htrm) (Satisfies.of_eq hs (by ac_rfl)))

/-- The zeroing tail (from index 47): `memset(out, 0, in_len)` when `in_len ≠ 0`, then `tail1D`. -/
theorem tailD {α : Type} (spec : Spec α) (x : α) (R G : SepProp) {env : LibEnv}
    (hE : EnvOk cpu env ex)
    {s0 sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hC : (P env.pl ex).CodeLoaded m)
    (hal : s0.sp &&& 0b1111#64 = 0#64) (out tag lenp : BitVec 64) (N T : Nat)
    (h23 : (r 23#5).toNat = N) (h22 : r 22#5 = out)
    (h20 : (r 20#5).toNat = T) (h21 : r 21#5 = tag) (h19 : r 19#5 = lenp)
    (hm : m ⊨ memRegion out N ∗ memRegion tag T ∗ memRegion lenp 8 ∗ SvD s0 ∗
      memRegion (s0.sp - 5664#64) 5520 ∗ G)
    (hr : ∀ k : BitVec 5, 25 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hpost : ∀ sf : State, sf.readReg32 .x0 = 0#32 → sf.trace = sb.trace →
      (sf.mem ⊨ memRegion (s0.sp - 64#64) 64 ∗ (lenp ↦ₛ zeros 8) ∗ (out ↦ₛ zeros N) ∗
        (tag ↦ₛ zeros T) ∗ memRegion (s0.sp - 5664#64) 5520 ∗ G) →
      sf.mem ⊨ spec.post x s0 sf ∗ Lent env.pl ∗ R) :
    Reach cpu (P env.pl ex) (St env.pl sb 7368 r (s0.sp - 144#64) ps m v) (Done env.pl spec x R s0) := by
  have S := sl_scat
  have hP := placeable hE
  have hal1 : (s0.sp - 144#64) &&& 0b1111#64 = 0#64 := align_sub _ 144 (by decide) (by decide) hal
  refine go hP hrun hC S 47 _ (by rfl) (ex_cbz 23#5 (by decide) 0x14#64) ?_
  by_cases hz : r 23#5 = 0#64
  · rw [if_pos hz, Abr env.pl 7368 7388 0x14#64 (by decide)]
    have hM : N = 0 := by rw [← h23, hz]; rfl
    subst hM
    have hm' : m ⊨ memRegion tag T ∗ memRegion lenp 8 ∗ SvD s0 ∗ memRegion (s0.sp - 5664#64) 5520 ∗
        ((out ↦ₛ zeros 0) ∗ G) :=
      Satisfies.of_eq (region0 hm) (by ac_rfl)
    exact tail1D spec x R _ hE hrun hC hal tag lenp T h20 h21 h19 hm' hr hv
      (fun sf h0 htr hs => hpost sf h0 htr (Satisfies.of_eq hs (by ac_rfl)))
  · rw [if_neg hz, A4]
    refine go hP hrun hC S 48 _ (by rfl) (ex_mov 0#5 22#5 (by decide) (by decide)) ?_
    rw [A4]
    refine go hP hrun hC S 49 _ (by rfl) (ex_mov_wzr 1#5 (by decide)) ?_
    rw [A4]
    refine go hP hrun hC S 50 _ (by rfl) (ex_mov 2#5 23#5 (by decide) (by decide)) ?_
    rw [A4]
    refine go_hook hP hrun hC S 51 7384 "memset" (by decide +kernel) (by decide +kernel)
      (by decide +kernel) ?_
    have hm2 := memset_stack (Satisfies.of_eq hm (by ac_rfl) : m ⊨ memRegion (s0.sp - 5664#64) 5520 ∗
      (memRegion out N ∗ memRegion tag T ∗ memRegion lenp 8 ∗ SvD s0 ∗ G))
    have hm3 : m ⊨ memRegion out N ∗ memRegion (s0.sp - 144#64 - 4096#64) 4096 ∗
        (memRegion (s0.sp - 5664#64) 1424 ∗ memRegion tag T ∗ memRegion lenp 8 ∗ SvD s0 ∗ G) :=
      Satisfies.of_eq hm2 (by ac_rfl)
    refine call_memset hE out N _ hrun hal1 hC (by simp [upd, h22]) (by simp [upd])
      (by simp [upd, h23]) hm3 fun sf hret htrm hpost' => ?_
    have hs : sf = mkS sf (A env.pl (7384 + 4)) sf.regs.regs (s0.sp - 144#64) sf.pstate sf.mem
        sf.vregs.regs := by
      conv => lhs; rw [← mkS_self sf]
      rw [hret.pc, hret.sp, upd_same]
    refine Reach.congr hs.symm ?_
    have hm4 := memset_stack' (Satisfies.of_eq hpost' (by ac_rfl) : sf.mem ⊨
      memRegion (s0.sp - 144#64 - 4096#64) 4096 ∗ memRegion (s0.sp - 5664#64) 1424 ∗
      (memRegion tag T ∗ memRegion lenp 8 ∗ SvD s0 ∗ (out ↦ₛ zeros N) ∗ G))
    have hk := hk_memset hret.kept
    refine tail1D spec x R ((out ↦ₛ zeros N) ∗ G) hE hret.running hret.code hal tag lenp T
      (by rw [hk 20#5 (by decide) (by decide), h20]) (by rw [hk 21#5 (by decide) (by decide), h21])
      (by rw [hk 19#5 (by decide) (by decide), h19])
      (Satisfies.of_eq hm4 (by ac_rfl))
      (fun k h1 h2 => by rw [hk k (by omega) (by omega), hr k h1 h2])
      (fun k h1 h2 => by rw [hret.vkept k h1 h2, hv k h1 h2])
      (fun sf h0 htr hs => hpost sf h0 (htr.trans htrm) (Satisfies.of_eq hs (by ac_rfl)))

/-- Two adjacent cells. -/
def P2 (a u v : BitVec 64) : SepProp := (a ↦₆₄ u) ∗ ((a + 8#64) ↦₆₄ v)

theorem sat_stp2 {m : Memory} {a u0 u1 : BitVec 64} {F : SepProp}
    (h : m ⊨ P2 a u0 u1 ∗ F) (v0 v1 : BitVec 64) :
    m.canWrite a 8 = true ∧ m.canWrite (a + 8#64) 8 = true ∧
      ((m.write64 a v0).write64 (a + 8#64) v1 ⊨ P2 a v0 v1 ∗ F) := by
  unfold P2 at h ⊢; rw [sepConj_assoc] at h ⊢; exact sat_stp h v0 v1

theorem SvD_P2 (s0 : State) : SvD s0 =
    P2 (s0.sp - 144#64 + 0x50#64) (s0.regs.regs 29#5) (s0.regs.regs 30#5) ∗
    P2 (s0.sp - 144#64 + 0x60#64) (s0.regs.regs 24#5) (s0.regs.regs 23#5) ∗
    P2 (s0.sp - 144#64 + 0x70#64) (s0.regs.regs 22#5) (s0.regs.regs 21#5) ∗
    P2 (s0.sp - 144#64 + 0x80#64) (s0.regs.regs 20#5) (s0.regs.regs 19#5) := rfl

/-- The registers after the prologue (index 15), from the entry registers of `s0` and the stack words
`in_len` (`w0`) and `extra_in_len` (`w2`). -/
structure ProRegsD (s0 : State) (w0 w2 : BitVec 64) (r : BitVec 5 → BitVec 64) : Prop where
  x0 : r 0#5 = s0.regs.regs 0#5
  x5 : r 5#5 = s0.regs.regs 4#5 - w2
  x6 : r 6#5 = s0.regs.regs 5#5
  x7 : r 7#5 = s0.regs.regs 7#5
  x8 : r 8#5 = s0.regs.regs 6#5
  x19 : r 19#5 = s0.regs.regs 3#5
  x20 : r 20#5 = s0.regs.regs 4#5
  x21 : r 21#5 = s0.regs.regs 2#5
  x22 : r 22#5 = s0.regs.regs 1#5
  x23 : r 23#5 = w0
  x24 : r 24#5 = w2
  x29 : r 29#5 = s0.sp - 144#64 + 0x50#64
  kept : ∀ k : BitVec 5, 25 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k

/-- The prologue (indices 0 to 14): the frame of 144 bytes, the eight registers saved (`SvD`), the
two stack arguments `in_len` and `extra_in_len` loaded, `max_out_tag_len - extra_in_len` compared. -/
theorem proD (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    (hC : (P pl ex).CodeLoaded s0.mem) (hal : s0.sp &&& 0b1111#64 = 0#64) (w0 w2 : BitVec 64)
    (F : SepProp)
    (hm : s0.mem ⊨ memRegion (s0.sp - 144#64) 144 ∗ (s0.sp ↦₆₄ w0) ∗ ((s0.sp + 16#64) ↦₆₄ w2) ∗ F)
    {Q : State → Prop}
    (hk : ∀ (r : BitVec 5 → BitVec 64) (m : Memory), ProRegsD s0 w0 w2 r → (P pl ex).CodeLoaded m →
      (m ⊨ memRegion (s0.sp - 144#64) 80 ∗ SvD s0 ∗ (s0.sp ↦₆₄ w0) ∗ ((s0.sp + 16#64) ↦₆₄ w2) ∗ F) →
      Reach cpu (P pl ex) (St pl s0 7240 r (s0.sp - 144#64)
        (AddWithCarry64 (s0.regs.regs 4#5) (~~~w2) true).2 m s0.vregs.regs) Q) :
    Reach cpu (P pl ex) (St pl s0 7180 s0.regs.regs s0.sp s0.pstate s0.mem s0.vregs.regs) Q := by
  have S := sl_scat
  set b := s0.sp - 144#64 with hb
  have hal1 : b &&& 0b1111#64 = 0#64 := align_sub _ 144 (by decide) (by decide) hal
  obtain ⟨eA, cA, -⟩ := sat64_read (sat_right hm)
  obtain ⟨eB, cB, -⟩ := sat64_read (sat_right (sat_right hm))
  have hm0 : s0.mem ⊨ memRegion b 144 ∗ (((s0.sp ↦₆₄ w0) ∗ ((s0.sp + 16#64) ↦₆₄ w2)) ∗ F) :=
    Satisfies.of_eq hm (by ac_rfl)
  set W := (s0.sp ↦₆₄ w0) ∗ ((s0.sp + 16#64) ↦₆₄ w2) with hW
  -- the frame as locals and four pairs of cells
  have h1 := AeadNoLeaksSeal.sat_split 80 64 (by omega) hm0
  have h2 := AeadNoLeaksSeal.sat_split 16 48 (by omega) (Satisfies.of_eq h1 (by ac_rfl) :
    s0.mem ⊨ memRegion (b + BitVec.ofNat 64 80) (16 + 48) ∗ (memRegion b 80 ∗ W ∗ F))
  have h3 := AeadNoLeaksSeal.sat_split 16 32 (by omega) (Satisfies.of_eq h2 (by ac_rfl) :
    s0.mem ⊨ memRegion (b + BitVec.ofNat 64 80 + BitVec.ofNat 64 16) (16 + 32) ∗
      (memRegion (b + BitVec.ofNat 64 80) 16 ∗ memRegion b 80 ∗ W ∗ F))
  have h4 := AeadNoLeaksSeal.sat_split 16 16 (by omega) (Satisfies.of_eq h3 (by ac_rfl) :
    s0.mem ⊨ memRegion (b + BitVec.ofNat 64 80 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16) (16 + 16) ∗
      (memRegion (b + BitVec.ofNat 64 80 + BitVec.ofNat 64 16) 16 ∗
      memRegion (b + BitVec.ofNat 64 80) 16 ∗ memRegion b 80 ∗ W ∗ F))
  rw [show b + BitVec.ofNat 64 80 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 =
      b + 0x80#64 by bv_omega,
    show b + BitVec.ofNat 64 80 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 = b + 0x70#64 by bv_omega,
    show b + BitVec.ofNat 64 80 + BitVec.ofNat 64 16 = b + 0x60#64 by bv_omega,
    show b + BitVec.ofNat 64 80 = b + 0x50#64 by bv_omega] at h4
  obtain ⟨u2, u3, k1⟩ := AeadNoLeaksSeal.sat_cells2 h4
  obtain ⟨u0, u1, k2⟩ := AeadNoLeaksSeal.sat_cells2 (Satisfies.of_eq k1 (by unfold P2; ac_rfl) : s0.mem ⊨
    memRegion (b + 0x80#64) 16 ∗ P2 (b + 0x70#64) u2 u3 ∗
      (memRegion (b + 0x60#64) 16 ∗ memRegion (b + 0x50#64) 16 ∗ memRegion b 80 ∗ W ∗ F))
  obtain ⟨u4, u5, k3⟩ := AeadNoLeaksSeal.sat_cells2 (Satisfies.of_eq k2 (by unfold P2; ac_rfl) : s0.mem ⊨
    memRegion (b + 0x60#64) 16 ∗ P2 (b + 0x70#64) u2 u3 ∗ P2 (b + 0x80#64) u0 u1 ∗
      (memRegion (b + 0x50#64) 16 ∗ memRegion b 80 ∗ W ∗ F))
  obtain ⟨u6, u7, k4⟩ := AeadNoLeaksSeal.sat_cells2 (Satisfies.of_eq k3 (by unfold P2; ac_rfl) : s0.mem ⊨
    memRegion (b + 0x50#64) 16 ∗ P2 (b + 0x60#64) u4 u5 ∗ P2 (b + 0x70#64) u2 u3 ∗
      P2 (b + 0x80#64) u0 u1 ∗ (memRegion b 80 ∗ W ∗ F))
  -- idx 0: sub sp, sp, #0x90
  refine go hP hrun hC S 0 _ (by rfl) (ex_sub_sp 0x090#12) ?_
  rw [A4, show s0.sp - (0x090#12).zeroExtend 64 = b by rw [hb]; rfl]
  -- idx 1: stp x29, x30, [sp, #0x50]
  obtain ⟨w1, w2', q1⟩ := sat_stp2 (Satisfies.of_eq k4 (by unfold P2; ac_rfl) : s0.mem ⊨
    P2 (b + 0x50#64) u6 u7 ∗ (P2 (b + 0x60#64) u4 u5 ∗ P2 (b + 0x70#64) u2 u3 ∗
      P2 (b + 0x80#64) u0 u1 ∗ memRegion b 80 ∗ W ∗ F)) (s0.regs.regs 29#5) (s0.regs.regs 30#5)
  refine goC hP hrun hC S 1 _ (by rfl)
    (ex_stp64_sp 29#5 30#5 (by decide) (by decide) 0x50#64 hal1 w1 w2') (fun hC1 => ?_)
  rw [A4]
  generalize hM1 : (s0.mem.write64 (b + 0x50#64) (s0.regs.regs 29#5)).write64 (b + 0x50#64 + 8#64)
    (s0.regs.regs 30#5) = M1 at q1 hC1
  have rA : M1.canRead s0.sp 8 = true ∧ M1.read64 s0.sp = w0 ∧
      M1.canRead (s0.sp + 16#64) 8 = true ∧ M1.read64 (s0.sp + 16#64) = w2 := by
    have z := sat_right (sat_right (sat_right (sat_right (sat_right q1))))
    rw [hW, sepConj_assoc] at z
    obtain ⟨a1, a2, -⟩ := sat64_read z
    obtain ⟨a3, a4, -⟩ := sat64_read (sat_right z)
    exact ⟨a2, a1, a4, a3⟩
  -- idx 2, 3
  refine go hP hrun hC1 S 2 _ (by rfl) (ex_add_gpr_sp 29#5 (by decide) 0x050#12) ?_
  rw [A4]
  refine go hP hrun hC1 S 3 _ (by rfl) (ex_mov 8#5 6#5 (by decide) (by decide)) ?_
  rw [A4]
  -- idx 4: stp x24, x23, [sp, #0x60]
  obtain ⟨w3, w4, q2⟩ := sat_stp2 (Satisfies.of_eq q1 (by ac_rfl) : M1 ⊨
    P2 (b + 0x60#64) u4 u5 ∗ (P2 (b + 0x50#64) (s0.regs.regs 29#5) (s0.regs.regs 30#5) ∗
      P2 (b + 0x70#64) u2 u3 ∗ P2 (b + 0x80#64) u0 u1 ∗ memRegion b 80 ∗ W ∗ F))
    (s0.regs.regs 24#5) (s0.regs.regs 23#5)
  refine goC hP hrun hC1 S 4 _ (by rfl)
    (ex_stp64_sp 24#5 23#5 (by decide) (by decide) 0x60#64 hal1 w3 w4) (fun hC2 => ?_)
  simp only [upd_apply, reduceIte, BitVec.reduceEq] at hC2 ⊢
  rw [A4]
  -- the stack arguments are outside the frame: the reads are unchanged by the stores
  generalize hM2 : (M1.write64 (b + 0x60#64) (s0.regs.regs 24#5)).write64 (b + 0x60#64 + 8#64)
    (s0.regs.regs 23#5) = M2 at q2 hC2
  have rB : M2.canRead s0.sp 8 = true ∧ M2.read64 s0.sp = w0 ∧
      M2.canRead (s0.sp + 16#64) 8 = true ∧ M2.read64 (s0.sp + 16#64) = w2 := by
    have z := sat_right (sat_right (sat_right (sat_right (sat_right q2))))
    rw [hW, sepConj_assoc] at z
    obtain ⟨a1, a2, -⟩ := sat64_read z
    obtain ⟨a3, a4, -⟩ := sat64_read (sat_right z)
    exact ⟨a2, a1, a4, a3⟩
  -- idx 5: ldr x24, [x29, #0x50]; idx 6: ldr x23, [x29, #0x40]
  have a5 : b + (0x050#12).zeroExtend 64 + 0x50#64 = s0.sp + 16#64 := by rw [hb]; bv_omega
  have a6 : b + (0x050#12).zeroExtend 64 + 0x40#64 = s0.sp := by rw [hb]; bv_omega
  refine go hP hrun hC2 S 5 _ (by rfl) (ex_ldr64_gpr 24#5 29#5 (by decide) (by decide) 0x50#64
    (by simp only [upd_apply, reduceIte, BitVec.reduceEq]; rw [a5]; exact rB.2.2.1)) ?_
  simp only [upd_apply, reduceIte, BitVec.reduceEq]
  rw [A4, a5, rB.2.2.2]
  refine go hP hrun hC2 S 6 _ (by rfl) (ex_ldr64_gpr 23#5 29#5 (by decide) (by decide) 0x40#64
    (by simp only [upd_apply, reduceIte, BitVec.reduceEq]; rw [a6]; exact rB.1)) ?_
  simp only [upd_apply, reduceIte, BitVec.reduceEq]
  rw [A4, a6, rB.2.1]
  -- idx 7: stp x22, x21, [sp, #0x70]
  obtain ⟨w5, w6, q3⟩ := sat_stp2 (Satisfies.of_eq q2 (by ac_rfl) : M2 ⊨
    P2 (b + 0x70#64) u2 u3 ∗ (P2 (b + 0x60#64) (s0.regs.regs 24#5) (s0.regs.regs 23#5) ∗
      P2 (b + 0x50#64) (s0.regs.regs 29#5) (s0.regs.regs 30#5) ∗
      P2 (b + 0x80#64) u0 u1 ∗ memRegion b 80 ∗ W ∗ F))
    (s0.regs.regs 22#5) (s0.regs.regs 21#5)
  refine goC hP hrun hC2 S 7 _ (by rfl)
    (ex_stp64_sp 22#5 21#5 (by decide) (by decide) 0x70#64 hal1 w5 w6) (fun hC3 => ?_)
  simp only [upd_apply, reduceIte, BitVec.reduceEq] at hC3 ⊢
  rw [A4]
  generalize hM3 : (M2.write64 (b + 0x70#64) (s0.regs.regs 22#5)).write64 (b + 0x70#64 + 8#64)
    (s0.regs.regs 21#5) = M3 at q3 hC3
  -- idx 8, 9
  refine go hP hrun hC3 S 8 _ (by rfl) (ex_mov 6#5 5#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC3 S 9 _ (by rfl) (ex_mov 21#5 2#5 (by decide) (by decide)) ?_
  rw [A4]
  -- idx 10: stp x20, x19, [sp, #0x80]
  obtain ⟨w7, w8, q4⟩ := sat_stp2 (Satisfies.of_eq q3 (by ac_rfl) : M3 ⊨
    P2 (b + 0x80#64) u0 u1 ∗ (P2 (b + 0x70#64) (s0.regs.regs 22#5) (s0.regs.regs 21#5) ∗
      P2 (b + 0x60#64) (s0.regs.regs 24#5) (s0.regs.regs 23#5) ∗
      P2 (b + 0x50#64) (s0.regs.regs 29#5) (s0.regs.regs 30#5) ∗ memRegion b 80 ∗ W ∗ F))
    (s0.regs.regs 20#5) (s0.regs.regs 19#5)
  refine goC hP hrun hC3 S 10 _ (by rfl)
    (ex_stp64_sp 20#5 19#5 (by decide) (by decide) 0x80#64 hal1 w7 w8) (fun hC4 => ?_)
  simp only [upd_apply, reduceIte, BitVec.reduceEq] at hC4 ⊢
  rw [A4]
  generalize hM4 : (M3.write64 (b + 0x80#64) (s0.regs.regs 20#5)).write64 (b + 0x80#64 + 8#64)
    (s0.regs.regs 19#5) = M4 at q4 hC4
  -- idx 11..14
  refine go hP hrun hC4 S 11 _ (by rfl) (ex_mov 20#5 4#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC4 S 12 _ (by rfl) (ex_mov 19#5 3#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC4 S 13 _ (by rfl) (ex_mov 22#5 1#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC4 S 14 _ (by rfl) (ex_subs_shift0 5#5 4#5 24#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  simp only [upd_apply, reduceIte, BitVec.reduceEq]
  refine hk _ M4 ?_ hC4 ?_
  · constructor <;> first
      | (simp [upd]; done)
      | (simp [upd]; rfl)
      | (simp [upd]; bv_omega)
      | (intro k h1 h2
         have n5 : k ≠ 5#5 := by rintro rfl; simp at h1
         have n6 : k ≠ 6#5 := by rintro rfl; simp at h1
         have n8 : k ≠ 8#5 := by rintro rfl; simp at h1
         have n19 : k ≠ 19#5 := by rintro rfl; simp at h1
         have n20 : k ≠ 20#5 := by rintro rfl; simp at h1
         have n21 : k ≠ 21#5 := by rintro rfl; simp at h1
         have n22 : k ≠ 22#5 := by rintro rfl; simp at h1
         have n23 : k ≠ 23#5 := by rintro rfl; simp at h1
         have n24 : k ≠ 24#5 := by rintro rfl; simp at h1
         have n29 : k ≠ 29#5 := by rintro rfl; simp at h2
         simp [upd, n5, n6, n8, n19, n20, n21, n22, n23, n24, n29])
  · rw [SvD_P2, ← hb]
    rw [hW] at q4
    exact Satisfies.of_eq q4 (by ac_rfl)

end AeadNoLeaksSeal.Seal.PartD
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartD
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
open AeadNoLeaksSeal.Seal.PartC
/-! # Part D: the entry, the frame and the outcomes of `EVP_AEAD_CTX_seal_scatter` -/
/-- The five stack arguments of `EVP_AEAD_CTX_seal_scatter`. -/
def stk (g : OneG) : List (BitVec 64) :=
  [BitVec.ofNat 64 g.io.x.length, g.xAddr, BitVec.ofNat 64 g.xs.length, g.adAddr,
    BitVec.ofNat 64 g.ad.length]

/-- The spatial precondition of `EVP_AEAD_CTX_seal_scatter` without its frame, with the lent data. -/
def YD (env : LibEnv) (g : OneG) (o : TlBlocks) (s0 : State) : SepProp :=
  bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ ioSp g.io ∗ (s0.readReg64 .x2 ↦ₛ g.tagBuf) ∗
    (s0.readReg64 .x3 ↦ₛ g.lenCell) ∗ argPre g.nonceAt s0 (scatterRegions g) (s0.readReg64 .x5) g.nonce ∗
    wordsAt s0.sp (stk g) ∗ argPre g.xAt s0 (scatterRegions g) g.xAddr g.xs ∗
    argPre g.adAt s0 (scatterRegions g) g.adAddr g.ad ∗ libState repC env o (allocLog s0.trace) ∗ Lent env.pl

/-- The pure precondition of `EVP_AEAD_CTX_seal_scatter`. -/
def PureD (k : Kind) (env : LibEnv) (g : OneG) (s0 : State) : Prop :=
  CtxOk env.pl k g.ctx.key g.ctx.tl g.ctx.c ∧ g.io.inp = s0.readReg64 .x7 ∧
    g.io.out = s0.readReg64 .x1 ∧ g.io.chk = g.io.x.length ∧ g.io.o.length = g.io.x.length ∧
    (s0.readReg64 .x4).toNat = g.tagBuf.length ∧ (s0.readReg64 .x6).toNat = g.nonce.length ∧
    g.lenCell.length = 8

abbrev scatS (k : Kind) (cpu : V2.Cpu) (env : LibEnv) : Spec (OneG × TlBlocks) :=
  ctxSealScatterSpec (fr "EVP_AEAD_CTX_seal_scatter") repC k cpu env

theorem pre_eqD (k : Kind) (cpu : V2.Cpu) (env : LibEnv) (g : OneG) (o : TlBlocks) (s0 : State) :
    (scatS k cpu env).pre (g, o) s0 ∗ Lent env.pl =
      ⌜PureD k env g s0⌝ ∗ ⌜g.io.Ok⌝ ∗ (YD env g o s0 ∗ frame s0 5664) := by
  simp only [scatS, ctxSealScatterSpec, Spec.allowOomWhen, ioPre_eq, YD, PureD, stk]
  have : fr "EVP_AEAD_CTX_seal_scatter" = 5664 := rfl
  rw [this]
  ac_rfl

theorem entryD {k : Kind} {cpu : V2.Cpu} {env : LibEnv} {g : OneG} {o : TlBlocks} {s0 : State} {R : SepProp}
    (hW : s0.mem ⊨ UserSpace.within ((scatS k cpu env).pre (g, o) s0 ∗ Lent env.pl) ∗ R) :
    PureD k env g s0 ∧ g.io.Ok ∧ UserSpace.Range (s0.sp - 5664#64) 5664 ∧
      s0.mem ⊨ memRegion (s0.sp - 5664#64) 5664 ∗ UserSpace.within (YD env g o s0) ∗ R := by
  rw [pre_eqD] at hW
  obtain ⟨h1, hW⟩ := AeadNoLeaksSeal.B.within_pure (AeadNoLeaksSeal.B.within_split' hW)
  obtain ⟨h2, hW⟩ := AeadNoLeaksSeal.B.within_pure (AeadNoLeaksSeal.B.within_split' hW)
  have hW := AeadNoLeaksSeal.B.within_split' hW
  have hW' : s0.mem ⊨ UserSpace.within (frame s0 5664) ∗ (UserSpace.within (YD env g o s0) ∗ R) :=
    Satisfies.of_eq hW (by ac_rfl)
  refine ⟨h1, h2, AeadNoLeaksSeal.B.rng_stack hW' (by omega), ?_⟩
  exact AeadNoLeaksSeal.B.unwithin hW'

/-- The frame of `EVP_AEAD_CTX_seal_scatter` from the callee frames, its locals and its saved
registers. -/
theorem frame_mergeD {m : Memory} {s0 : State} {F : SepProp}
    (h : m ⊨ memRegion (s0.sp - 5664#64) 5520 ∗ memRegion (s0.sp - 144#64) 80 ∗
      memRegion (s0.sp - 64#64) 64 ∗ F) : m ⊨ frame s0 5664 ∗ F := by
  have h1 := AeadNoLeaksSeal.sat_merge (by bv_omega) (by omega) (by omega) h
  have h2 := AeadNoLeaksSeal.sat_merge (n := 5520 + 80) (k := 64) (by bv_omega) (by omega) (by omega) h1
  exact h2

/-- The outcome of a return. -/
theorem post_anyD {k : Kind} {env : LibEnv} {g : OneG} {o : TlBlocks} {s0 sm sf : State} {R : SepProp}
    {y : List (BitVec 8)} (hy : y.length = g.io.o.length) (ht : sf.trace = sm.trace) {cpu : V2.Cpu}
    (h : sf.mem ⊨ frame s0 5664 ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPost g.nonceAt (s0.readReg64 .x5) g.nonce ∗ wordsAt s0.sp (stk g) ∗
      argPost g.xAt g.xAddr g.xs ∗ argPost g.adAt g.adAddr g.ad ∗ g.io.post y ∗
      memRegion (s0.readReg64 .x2) g.tagBuf.length ∗ memRegion (s0.readReg64 .x3) 8 ∗
      libAfter repC env .grow o [] [] s0 sm ∗ Lent env.pl ∗ R) :
    sf.mem ⊨ (scatS k cpu env).post (g, o) s0 sf ∗ Lent env.pl ∗ R := by
  have e1 : fr "EVP_AEAD_CTX_seal_scatter" = 5664 := rfl
  have hio : g.io.post y ⊢ ioAny g.io := fun hh hp =>
    SepProp.holds_sepExists_iff.mpr ⟨y, pure_sepConj_holds.mpr ⟨hy, hp⟩⟩
  simp only [scatS, ctxSealScatterSpec, Spec.allowOomWhen, e1]
  rw [PartA.libAfter_tr (s0 := s0) (s0' := s0) (sf := sf) (sf' := sm) rfl ht]
  have h' := Satisfies.mono (sepConj_mono hio (Entails.refl _))
    (Satisfies.of_eq h (by ac_rfl) : sf.mem ⊨ g.io.post y ∗
      (frame s0 5664 ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPost g.nonceAt (s0.readReg64 .x5) g.nonce ∗ wordsAt s0.sp (stk g) ∗
      argPost g.xAt g.xAddr g.xs ∗ argPost g.adAt g.adAddr g.ad ∗
      memRegion (s0.readReg64 .x2) g.tagBuf.length ∗ memRegion (s0.readReg64 .x3) 8 ∗
      libAfter repC env .grow o [] [] s0 sm ∗ Lent env.pl ∗ R))
  exact Satisfies.of_eq h' (by simp only [stk]; ac_rfl)

/-- The out-of-memory outcome. -/
theorem oom_errD {k : Kind} {env : LibEnv} {g : OneG} {o : TlBlocks} {s0 sf : State} {R : SepProp}
    {cpu : V2.Cpu} (hq : NoRoom env s0 o.missing)
    (hs : sf.status = .OutOfMemory) (h : sf.mem ⊨ R) : Outcome env.pl (scatS k cpu env) (g, o) R s0 sf := by
  refine Or.inr (Or.inr (Or.inr ⟨hs, ?_⟩))
  show sf.mem ⊨ ⌜NoRoom env s0 o.missing⌝ ∗ R
  rw [sat_pure_sep]; exact ⟨hq, h⟩

/-- A read argument inside a region shorter than `2^64` is no longer than the region. -/
theorem readInside_le {s : State} {a out : BitVec 64} {bs : List (BitVec 8)} {L : Nat}
    (hr : ReadInside s a bs [(out, L)]) (hL : L < 2 ^ 64) : bs.length ≤ L := by
  by_contra hc
  obtain ⟨r0, hr0, hx0⟩ := hr.2 0 (by omega)
  simp only [List.mem_singleton] at hr0
  subst hr0
  unfold InRegion at hx0
  dsimp only at hx0
  rw [show a + BitVec.ofNat 64 0 - out = a - out by bv_omega] at hx0
  have hLb : (a - out) ≤ BitVec.ofNat 64 L := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL]; omega
  have hval : (out + BitVec.ofNat 64 L - a).toNat = L - (a - out).toNat := by
    rw [show out + BitVec.ofNat 64 L - a = BitVec.ofNat 64 L - (a - out) by bv_omega,
      BitVec.toNat_sub_of_le hLb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL]
  have hi : (out + BitVec.ofNat 64 L - a).toNat < bs.length := by omega
  obtain ⟨r, hr', hx⟩ := hr.2 _ hi
  simp only [List.mem_singleton] at hr'
  subst hr'
  unfold InRegion at hx
  have e : a + BitVec.ofNat 64 (out + BitVec.ofNat 64 L - a).toNat - out = BitVec.ofNat 64 L := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
  dsimp only at hx
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL] at hx
  omega

/-! # Part D: the `BUFFER_TOO_SMALL` path of `EVP_AEAD_CTX_seal_scatter` -/
/-- `YD` without the stack arguments. -/
def WD (env : LibEnv) (g : OneG) (o : TlBlocks) (s0 : State) : SepProp :=
  bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ ioSp g.io ∗ (s0.readReg64 .x2 ↦ₛ g.tagBuf) ∗
    (s0.readReg64 .x3 ↦ₛ g.lenCell) ∗ argPre g.nonceAt s0 (scatterRegions g) (s0.readReg64 .x5) g.nonce ∗
    argPre g.xAt s0 (scatterRegions g) g.xAddr g.xs ∗
    argPre g.adAt s0 (scatterRegions g) g.adAddr g.ad ∗ libState repC env o (allocLog s0.trace) ∗ Lent env.pl

theorem YD_WD (env : LibEnv) (g : OneG) (o : TlBlocks) (s0 : State) :
    YD env g o s0 = wordsAt s0.sp (stk g) ∗ WD env g o s0 := by
  unfold YD WD; ac_rfl

/-- The three stack arguments read after the prologue. -/
def StkR (g : OneG) (s0 : State) : SepProp :=
  ((s0.sp + 8#64) ↦₆₄ g.xAddr) ∗ ((s0.sp + 24#64) ↦₆₄ g.adAddr) ∗
    ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 g.ad.length)

theorem wordsAt5 (a v0 v1 v2 v3 v4 : BitVec 64) :
    wordsAt a [v0, v1, v2, v3, v4] = (a ↦₆₄ v0) ∗ ((a + 8#64) ↦₆₄ v1) ∗ ((a + 16#64) ↦₆₄ v2) ∗
      ((a + 24#64) ↦₆₄ v3) ∗ ((a + 32#64) ↦₆₄ v4) := by
  unfold wordsAt
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [pointsToBytes_append, leN_length, pointsToBytes_append, leN_length, pointsToBytes_append,
    leN_length, pointsToBytes_append, leN_length, cell_bytes, cell_bytes, cell_bytes, cell_bytes,
    cell_bytes]
  rw [show a + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = a + 16#64 by bv_omega,
    show a + 16#64 + BitVec.ofNat 64 8 = a + 24#64 by bv_omega,
    show a + 24#64 + BitVec.ofNat 64 8 = a + 32#64 by bv_omega,
    show a + BitVec.ofNat 64 8 = a + 8#64 by bv_omega]

theorem stk_cells (g : OneG) (s0 : State) :
    wordsAt s0.sp (stk g) = (s0.sp ↦₆₄ BitVec.ofNat 64 g.io.x.length) ∗
      ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 g.xs.length) ∗ StkR g s0 := by
  unfold stk StkR; rw [wordsAt5]; ac_rfl

end AeadNoLeaksSeal.Seal.PartD
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartD
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
open AeadNoLeaksSeal.Seal.PartC
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
/-- The path where `out_tag` is shorter than the extra input (index 15 on). -/
theorem pathErrD {k : Kind} {env : LibEnv} (hE : EnvOk cpu env ex) {g : OneG} {o : TlBlocks} {s0 : State}
    {R : SepProp} (hrun : s0.status = .Running) (hal : s0.sp &&& 0b1111#64 = 0#64)
    (hp : PureD k env g s0) (hok : g.io.Ok) (hnl : g.io.x.length < 2 ^ 64)
    (hel : g.xs.length < 2 ^ 64)
    (hlt : (s0.regs.regs 4#5).toNat < g.xs.length)
    {r : BitVec 5 → BitVec 64} {m : Memory}
    (hr : ProRegsD s0 (BitVec.ofNat 64 g.io.x.length) (BitVec.ofNat 64 g.xs.length) r)
    (hC : (P env.pl ex).CodeLoaded m)
    (hm : m ⊨ memRegion (s0.sp - 144#64) 80 ∗ SvD s0 ∗ (s0.sp ↦₆₄ BitVec.ofNat 64 g.io.x.length) ∗
      ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 g.xs.length) ∗
      (memRegion (s0.sp - 5664#64) 5520 ∗ StkR g s0 ∗ UserSpace.within (WD env g o s0) ∗ R)) :
    Reach cpu (P env.pl ex) (St env.pl s0 7240 r (s0.sp - 144#64)
      (AddWithCarry64 (s0.regs.regs 4#5) (~~~(BitVec.ofNat 64 g.xs.length)) true).2 m s0.vregs.regs)
      (Outcome env.pl (scatS k cpu env) (g, o) R s0) := by
  have S := sl_scat
  have hP := placeable hE
  have hal1 : (s0.sp - 144#64) &&& 0b1111#64 = 0#64 := align_sub _ 144 (by decide) (by decide) hal
  obtain ⟨hctx, hinp, hout, hchk, hol, htl, hnl', hlc⟩ := hp
  have he : (BitVec.ofNat 64 g.xs.length).toNat = g.xs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hel]
  -- idx 15: no branch
  refine go hP hrun hC S 15 _ (by rfl) (ex_bcond .CS 0x24#64) ?_
  have hc : ConditionHolds .CS (AddWithCarry64 (s0.regs.regs 4#5) (~~~(BitVec.ofNat 64 g.xs.length))
      true).2 = false := by
    simp only [ConditionHolds, subs_carry, decide_eq_false_iff_not]; omega
  simp only [hc, Bool.false_eq_true, if_false]
  rw [A4]
  -- idx 16..21
  refine go_adrp hP hrun hC S 16 7244 3#5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun t => ?_)
  refine go hP hrun hC S 18 _ (by rfl) (ex_movz32 0#5 (by decide) 0x1e#16) ?_
  rw [A4]
  refine go hP hrun hC S 19 _ (by rfl) (ex_mov_wzr 1#5 (by decide)) ?_
  rw [A4]
  refine go hP hrun hC S 20 _ (by rfl) (ex_movz32 2#5 (by decide) 0x67#16) ?_
  rw [A4]
  refine go hP hrun hC S 21 _ (by rfl) (ex_movz32 4#5 (by decide) 0xb8#16) ?_
  rw [A4]
  refine go_call hP hrun hC S 22 7268 0x14bc "ERR_put_error" (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  -- the memory for the call
  have hm1 : m ⊨ UserSpace.within (WD env g o s0) ∗ (memRegion (s0.sp - 5664#64) (1264 + 4256) ∗
      memRegion (s0.sp - 144#64) 80 ∗ SvD s0 ∗ (s0.sp ↦₆₄ BitVec.ofNat 64 g.io.x.length) ∗
      ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 g.xs.length) ∗ StkR g s0 ∗ R) :=
    Satisfies.of_eq hm (by ac_rfl)
  have hm2 := AeadNoLeaksSeal.B.unwithin hm1
  unfold WD at hm2
  have hm3 : m ⊨ memRegion (s0.sp - 5664#64) (1264 + 4256) ∗ (memRegion (s0.sp - 144#64) 80 ∗ SvD s0 ∗
      (s0.sp ↦₆₄ BitVec.ofNat 64 g.io.x.length) ∗
      ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 g.xs.length) ∗ StkR g s0 ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ ioSp g.io ∗ (s0.readReg64 .x2 ↦ₛ g.tagBuf) ∗
      (s0.readReg64 .x3 ↦ₛ g.lenCell) ∗ argPre g.nonceAt s0 (scatterRegions g) (s0.readReg64 .x5) g.nonce ∗
      argPre g.xAt s0 (scatterRegions g) g.xAddr g.xs ∗
      argPre g.adAt s0 (scatterRegions g) g.adAddr g.ad ∗ libState repC env o (allocLog s0.trace) ∗ Lent env.pl ∗ R) :=
    Satisfies.of_eq hm2 (by ac_rfl)
  have hm4 := AeadNoLeaksSeal.sat_split 1264 4256 (by omega) hm3
  rw [show s0.sp - 5664#64 + BitVec.ofNat 64 1264 = s0.sp - 144#64 - 4256#64 by bv_omega] at hm4
  set F : SepProp := memRegion (s0.sp - 5664#64) 1264 ∗ memRegion (s0.sp - 144#64) 80 ∗ SvD s0 ∗
      (s0.sp ↦₆₄ BitVec.ofNat 64 g.io.x.length) ∗
      ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 g.xs.length) ∗ StkR g s0 ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ ioSp g.io ∗ (s0.readReg64 .x2 ↦ₛ g.tagBuf) ∗
      (s0.readReg64 .x3 ↦ₛ g.lenCell) ∗ argPre g.nonceAt s0 (scatterRegions g) (s0.readReg64 .x5) g.nonce ∗
      argPre g.xAt s0 (scatterRegions g) g.xAddr g.xs ∗
      argPre g.adAt s0 (scatterRegions g) g.adAddr g.ad ∗ R with hF
  have hm5 : m ⊨ libState repC env o (allocLog s0.trace) ∗ memRegion (s0.sp - 144#64 - 4256#64) 4256 ∗ Lent env.pl ∗ F :=
    Satisfies.of_eq hm4 (by rw [hF]; ac_rfl)
  refine call_put hE o F hrun hal1 hC hm5 (fun sf hret hpost => ?_) (fun hq sf hs hsf => ?_)
  rotate_left
  · exact oom_errD hq hs (by rw [hF] at hsf; simp only [← sepConj_assoc] at hsf; exact sat_right hsf)
  -- back from `ERR_put_error`
  have hs : sf = mkS sf (A env.pl (7268 + 4)) sf.regs.regs (s0.sp - 144#64) sf.pstate sf.mem
      sf.vregs.regs := by
    conv => lhs; rw [← mkS_self sf]
    rw [hret.pc, hret.sp, upd_same]
  refine Reach.congr hs.symm ?_
  refine go hP hret.running hret.code S 23 _ (by rfl) (ex_b 0x60#64) ?_
  rw [Abr env.pl (7268 + 4) 7368 0x60#64 (by decide)]
  have hk : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → sf.regs.regs j = r j := by
    intro j h1 h2; rw [hret.kept j h1 h2]; repeat rw [upd_hi h1 h2]
  set N := g.io.x.length with hN
  obtain ⟨Rest, hsp, hjoin⟩ := io_split g.io N hok (by omega)
  rw [hF] at hpost
  have q1 : sf.mem ⊨ ioSp g.io ∗ ((s0.readReg64 .x2 ↦ₛ g.tagBuf) ∗ (s0.readReg64 .x3 ↦ₛ g.lenCell) ∗
      memRegion (s0.sp - 5664#64) 1264 ∗
      memRegion (s0.sp - 144#64 - 4256#64) 4256 ∗ SvD s0 ∗ memRegion (s0.sp - 144#64) 80 ∗
      (s0.sp ↦₆₄ BitVec.ofNat 64 N) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 g.xs.length) ∗ StkR g s0 ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPre g.nonceAt s0 (scatterRegions g) (s0.readReg64 .x5) g.nonce ∗
      argPre g.xAt s0 (scatterRegions g) g.xAddr g.xs ∗
      argPre g.adAt s0 (scatterRegions g) g.adAddr g.ad ∗ libAfter repC env .create o [] [] s0 sf ∗
      Lent env.pl ∗ R) := Satisfies.of_eq hpost (by ac_rfl)
  have q2 := sat_sep_mono q1 hsp
  rw [sepConj_assoc] at q2
  have q3 := AeadNoLeaksSeal.sat_bytes_region N (by simp; omega) q2
  have q4 := AeadNoLeaksSeal.sat_bytes_region g.tagBuf.length rfl (Satisfies.of_eq q3 (by ac_rfl) :
    sf.mem ⊨ (s0.readReg64 .x2 ↦ₛ g.tagBuf) ∗ (memRegion g.io.out N ∗ Rest ∗
      (s0.readReg64 .x3 ↦ₛ g.lenCell) ∗ memRegion (s0.sp - 5664#64) 1264 ∗
      memRegion (s0.sp - 144#64 - 4256#64) 4256 ∗ SvD s0 ∗ memRegion (s0.sp - 144#64) 80 ∗
      (s0.sp ↦₆₄ BitVec.ofNat 64 N) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 g.xs.length) ∗ StkR g s0 ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPre g.nonceAt s0 (scatterRegions g) (s0.readReg64 .x5) g.nonce ∗
      argPre g.xAt s0 (scatterRegions g) g.xAddr g.xs ∗
      argPre g.adAt s0 (scatterRegions g) g.adAddr g.ad ∗ libAfter repC env .create o [] [] s0 sf ∗
      Lent env.pl ∗ R))
  have q5 := AeadNoLeaksSeal.sat_bytes_region 8 hlc (Satisfies.of_eq q4 (by ac_rfl) :
    sf.mem ⊨ (s0.readReg64 .x3 ↦ₛ g.lenCell) ∗ (memRegion (s0.readReg64 .x2) g.tagBuf.length ∗
      memRegion g.io.out N ∗ Rest ∗ memRegion (s0.sp - 5664#64) 1264 ∗
      memRegion (s0.sp - 144#64 - 4256#64) 4256 ∗ SvD s0 ∗ memRegion (s0.sp - 144#64) 80 ∗
      (s0.sp ↦₆₄ BitVec.ofNat 64 N) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 g.xs.length) ∗ StkR g s0 ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPre g.nonceAt s0 (scatterRegions g) (s0.readReg64 .x5) g.nonce ∗
      argPre g.xAt s0 (scatterRegions g) g.xAddr g.xs ∗
      argPre g.adAt s0 (scatterRegions g) g.adAddr g.ad ∗ libAfter repC env .create o [] [] s0 sf ∗
      Lent env.pl ∗ R))
  have q6 : sf.mem ⊨ memRegion (s0.sp - 5664#64) 1264 ∗ memRegion (s0.sp - 144#64 - 4256#64) 4256 ∗
      (memRegion g.io.out N ∗ memRegion (s0.readReg64 .x2) g.tagBuf.length ∗
      memRegion (s0.readReg64 .x3) 8 ∗ Rest ∗ SvD s0 ∗ memRegion (s0.sp - 144#64) 80 ∗
      (s0.sp ↦₆₄ BitVec.ofNat 64 N) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 g.xs.length) ∗ StkR g s0 ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPre g.nonceAt s0 (scatterRegions g) (s0.readReg64 .x5) g.nonce ∗
      argPre g.xAt s0 (scatterRegions g) g.xAddr g.xs ∗
      argPre g.adAt s0 (scatterRegions g) g.adAddr g.ad ∗ libAfter repC env .create o [] [] s0 sf ∗
      Lent env.pl ∗ R) := Satisfies.of_eq q5 (by ac_rfl)
  have q7 := AeadNoLeaksSeal.sat_merge (by bv_omega) (by omega) (by omega) q6
  set G : SepProp := memRegion (s0.sp - 144#64) 80 ∗ Rest ∗
      (s0.sp ↦₆₄ BitVec.ofNat 64 N) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 g.xs.length) ∗ StkR g s0 ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPre g.nonceAt s0 (scatterRegions g) (s0.readReg64 .x5) g.nonce ∗
      argPre g.xAt s0 (scatterRegions g) g.xAddr g.xs ∗
      argPre g.adAt s0 (scatterRegions g) g.adAddr g.ad ∗ libAfter repC env .create o [] [] s0 sf ∗
      Lent env.pl ∗ R with hG
  have q8 : sf.mem ⊨ memRegion g.io.out N ∗ memRegion (s0.readReg64 .x2) g.tagBuf.length ∗
      memRegion (s0.readReg64 .x3) 8 ∗ SvD s0 ∗ memRegion (s0.sp - 5664#64) 5520 ∗ G :=
    Satisfies.of_eq q7 (by rw [hG]; ac_rfl)
  have hN' : (BitVec.ofNat 64 N).toNat = N := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl]
  refine Reach.mono (tailD (scatS k cpu env) (g, o) R G hE hret.running hret.code hal g.io.out
    (s0.readReg64 .x2) (s0.readReg64 .x3) N g.tagBuf.length
    (by rw [hk 23#5 (by decide) (by decide), hr.x23, hN'])
    (by rw [hk 22#5 (by decide) (by decide), hr.x22, hout, rr s0 1#5])
    (by rw [hk 20#5 (by decide) (by decide), hr.x20, ← rr s0 4#5, htl])
    (by rw [hk 21#5 (by decide) (by decide), hr.x21, rr s0 2#5])
    (by rw [hk 19#5 (by decide) (by decide), hr.x19, rr s0 3#5]) q8
    (fun j h1 h2 => by rw [hk j (by omega) (by omega), hr.kept j h1 h2])
    (fun j h1 h2 => hret.vkept j h1 h2) (fun sf' hx0 htr hs' => ?_)) (fun _ hd => outcome_of_done hd)
  rw [hG] at hs'
  have r1 : sf'.mem ⊨ ((g.io.out ↦ₛ zeros N) ∗ Rest) ∗ (memRegion (s0.sp - 64#64) 64 ∗
      (s0.readReg64 .x3 ↦ₛ zeros 8) ∗ (s0.readReg64 .x2 ↦ₛ zeros g.tagBuf.length) ∗
      memRegion (s0.sp - 5664#64) 5520 ∗
      memRegion (s0.sp - 144#64) 80 ∗
      ((s0.sp ↦₆₄ BitVec.ofNat 64 N) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 g.xs.length) ∗ StkR g s0) ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPre g.nonceAt s0 (scatterRegions g) (s0.readReg64 .x5) g.nonce ∗
      argPre g.xAt s0 (scatterRegions g) g.xAddr g.xs ∗
      argPre g.adAt s0 (scatterRegions g) g.adAddr g.ad ∗ libAfter repC env .create o [] [] s0 sf ∗
      Lent env.pl ∗ R) := Satisfies.of_eq hs' (by ac_rfl)
  have r2 := sat_sep_mono r1 (hjoin (zeros N) (by simp [zeros]))
  rw [List.drop_eq_nil_of_le (by omega), List.append_nil, ← stk_cells] at r2
  have hX : argPre g.nonceAt s0 (scatterRegions g) (s0.readReg64 .x5) g.nonce ∗
      argPre g.xAt s0 (scatterRegions g) g.xAddr g.xs ∗
      argPre g.adAt s0 (scatterRegions g) g.adAddr g.ad ⊢
      argPost g.nonceAt (s0.readReg64 .x5) g.nonce ∗ argPost g.xAt g.xAddr g.xs ∗
      argPost g.adAt g.adAddr g.ad :=
    sepConj_mono (argPre_post _ _ _ _ _) (sepConj_mono (argPre_post _ _ _ _ _) (argPre_post _ _ _ _ _))
  have r3 := sat_sep_mono (Satisfies.of_eq r2 (by ac_rfl) : sf'.mem ⊨
    (argPre g.nonceAt s0 (scatterRegions g) (s0.readReg64 .x5) g.nonce ∗
      argPre g.xAt s0 (scatterRegions g) g.xAddr g.xs ∗
      argPre g.adAt s0 (scatterRegions g) g.adAddr g.ad) ∗
    (g.io.post (zeros N) ∗ memRegion (s0.sp - 64#64) 64 ∗
      (s0.readReg64 .x3 ↦ₛ zeros 8) ∗ (s0.readReg64 .x2 ↦ₛ zeros g.tagBuf.length) ∗
      memRegion (s0.sp - 5664#64) 5520 ∗ memRegion (s0.sp - 144#64) 80 ∗ wordsAt s0.sp (stk g) ∗
      bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ libAfter repC env .create o [] [] s0 sf ∗
      Lent env.pl ∗ R)) hX
  have r4 : sf'.mem ⊨ memRegion (s0.sp - 5664#64) 5520 ∗ memRegion (s0.sp - 144#64) 80 ∗
      memRegion (s0.sp - 64#64) 64 ∗ (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPost g.nonceAt (s0.readReg64 .x5) g.nonce ∗ wordsAt s0.sp (stk g) ∗
      argPost g.xAt g.xAddr g.xs ∗ argPost g.adAt g.adAddr g.ad ∗
      g.io.post (zeros N) ∗ (s0.readReg64 .x2 ↦ₛ zeros g.tagBuf.length) ∗
      (s0.readReg64 .x3 ↦ₛ zeros 8) ∗ libAfter repC env .create o [] [] s0 sf ∗ Lent env.pl ∗ R) :=
    Satisfies.of_eq r3 (by ac_rfl)
  have r5 := frame_mergeD r4
  have r6 := Satisfies.mono (sepConj_mono (PartA.bytes_entails_memRegion' (s0.readReg64 .x2) g.tagBuf.length
      (bs := zeros g.tagBuf.length) (by simp [zeros])) (sepConj_mono (PartA.bytes_entails_memRegion'
      (s0.readReg64 .x3) 8 (bs := zeros 8) (by simp [zeros])) (sepConj_mono
      (PartA.libAfter_grow (env := env) (o := o) (l := []) (g' := []) (s0 := s0) (sf := sf)) (Entails.refl _))))
    (Satisfies.of_eq r5 (by ac_rfl) : sf'.mem ⊨ (s0.readReg64 .x2 ↦ₛ zeros g.tagBuf.length) ∗
      (s0.readReg64 .x3 ↦ₛ zeros 8) ∗ libAfter repC env .create o [] [] s0 sf ∗
      (frame s0 5664 ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      argPost g.nonceAt (s0.readReg64 .x5) g.nonce ∗ wordsAt s0.sp (stk g) ∗
      argPost g.xAt g.xAddr g.xs ∗ argPost g.adAt g.adAddr g.ad ∗
      g.io.post (zeros N) ∗ Lent env.pl ∗ R))
  exact post_anyD (y := zeros N) (sm := sf) (by simp [zeros]; omega) htr (Satisfies.of_eq r6 (by ac_rfl))

end AeadNoLeaksSeal.Seal.PartD
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartD
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
open AeadNoLeaksSeal.Seal.PartC
/-! # Part D: the setup of the call of `EVP_AEAD_CTX_sealv` (indices 24 to 39) -/
theorem cmp0_z (x : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~((0#12).zeroExtend 64)) true).2 = (x == 0#64) := by
  simp only [ConditionHolds, AddWithCarry64, if_true]
  congr 1
  bv_omega

/-- The registers at the call (index 40). -/
structure CallRegsD (s0 : State) (w0 w2 : BitVec 64) (r : BitVec 5 → BitVec 64) : Prop where
  x0 : r 0#5 = s0.regs.regs 0#5
  x1 : r 1#5 = s0.sp - 144#64 + 0x20#64
  x2 : r 2#5 = if w2 = 0#64 then 1#64 else 2#64
  x3 : r 3#5 = s0.regs.regs 2#5 + w2
  x4 : r 4#5 = s0.regs.regs 3#5
  x5 : r 5#5 = s0.regs.regs 4#5 - w2
  x6 : r 6#5 = s0.regs.regs 5#5
  x7 : r 7#5 = s0.regs.regs 6#5
  x19 : r 19#5 = s0.regs.regs 3#5
  x20 : r 20#5 = s0.regs.regs 4#5
  x21 : r 21#5 = s0.regs.regs 2#5
  x22 : r 22#5 = s0.regs.regs 1#5
  x23 : r 23#5 = w0
  x24 : r 24#5 = w2
  x29 : r 29#5 = s0.sp - 144#64 + 0x50#64
  kept : ∀ k : BitVec 5, 25 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k

/-- The locals at the call: the AAD array `[sp + 0x10]` with its length 1, the AAD chunk at
`sp + 0x10`, the two iovecs at `sp + 0x20` and `sp + 0x38`. -/
def LocD (s0 : State) (w0 w2 xA adA adL : BitVec 64) : SepProp :=
  let b := s0.sp - 144#64
  (b ↦₆₄ (b + 0x10#64)) ∗ ((b + 0x08#64) ↦₆₄ 1#64) ∗
    ((b + 0x10#64) ↦₆₄ adA) ∗ ((b + 0x18#64) ↦₆₄ adL) ∗
    ((b + 0x20#64) ↦₆₄ s0.regs.regs 1#5) ∗ ((b + 0x28#64) ↦₆₄ s0.regs.regs 7#5) ∗
    ((b + 0x30#64) ↦₆₄ w0) ∗
    ((b + 0x38#64) ↦₆₄ s0.regs.regs 2#5) ∗ ((b + 0x40#64) ↦₆₄ xA) ∗ ((b + 0x48#64) ↦₆₄ w2)

theorem sat_stp' {m : Memory} {a a' u0 u1 : BitVec 64} {F : SepProp} (ha : a + 8#64 = a')
    (h : m ⊨ (a ↦₆₄ u0) ∗ (a' ↦₆₄ u1) ∗ F) (v0 v1 : BitVec 64) :
    m.canWrite a 8 = true ∧ m.canWrite (a + 8#64) 8 = true ∧
      ((m.write64 a v0).write64 (a + 8#64) v1 ⊨ (a ↦₆₄ v0) ∗ (a' ↦₆₄ v1) ∗ F) := by
  subst ha; exact sat_stp h v0 v1

end AeadNoLeaksSeal.Seal.PartD
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartD
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
open AeadNoLeaksSeal.Seal.PartC
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
theorem setupD (hP : bsslAeadLib.Placeable pl) {s0 sb : State} (hrun : sb.status = .Running)
    {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (hC : (P pl ex).CodeLoaded m) (hal : s0.sp &&& 0b1111#64 = 0#64) {w0 w2 : BitVec 64}
    (hr : ProRegsD s0 w0 w2 r)
    {xA adA adL : BitVec 64} {G : SepProp} {Q : State → Prop}
    (hm : m ⊨ memRegion (s0.sp - 144#64) 80 ∗ ((s0.sp + 8#64) ↦₆₄ xA) ∗ ((s0.sp + 24#64) ↦₆₄ adA) ∗
      ((s0.sp + 32#64) ↦₆₄ adL) ∗ G)
    (hk : ∀ (r' : BitVec 5 → BitVec 64) (M : Memory), CallRegsD s0 w0 w2 r' → (P pl ex).CodeLoaded M →
      (M ⊨ LocD s0 w0 w2 xA adA adL ∗ ((s0.sp + 8#64) ↦₆₄ xA) ∗ ((s0.sp + 24#64) ↦₆₄ adA) ∗
        ((s0.sp + 32#64) ↦₆₄ adL) ∗ G) →
      Reach cpu (P pl ex) (St pl sb 7340 r' (s0.sp - 144#64)
        (AddWithCarry64 w2 (~~~((0#12).zeroExtend 64)) true).2 M v) Q) :
    Reach cpu (P pl ex) (St pl sb 7276 r (s0.sp - 144#64) ps m v) Q := by
  have S := sl_scat
  set b := s0.sp - 144#64 with hb
  have hal1 : b &&& 0b1111#64 = 0#64 := align_sub _ 144 (by decide) (by decide) hal
  set X := ((s0.sp + 8#64) ↦₆₄ xA) ∗ ((s0.sp + 24#64) ↦₆₄ adA) ∗ ((s0.sp + 32#64) ↦₆₄ adL) with hX
  -- the reads
  obtain ⟨eA, cA, -⟩ := sat64_read (sat_right hm)
  obtain ⟨eB, cB, -⟩ := sat64_read (sat_right (sat_right hm))
  obtain ⟨eC, cC, -⟩ := sat64_read (sat_right (sat_right (sat_right hm)))
  have hm0 : m ⊨ memRegion b 80 ∗ (X ∗ G) := Satisfies.of_eq hm (by rw [hX]; ac_rfl)
  -- the 80 bytes of locals as ten cells
  have h1 := AeadNoLeaksSeal.sat_split 16 64 (by omega) hm0
  have h2 := AeadNoLeaksSeal.sat_split 16 48 (by omega) (Satisfies.of_eq h1 (by ac_rfl) :
    m ⊨ memRegion (b + BitVec.ofNat 64 16) (16 + 48) ∗ (memRegion b 16 ∗ X ∗ G))
  have h3 := AeadNoLeaksSeal.sat_split 16 32 (by omega) (Satisfies.of_eq h2 (by ac_rfl) :
    m ⊨ memRegion (b + BitVec.ofNat 64 16 + BitVec.ofNat 64 16) (16 + 32) ∗
      (memRegion (b + BitVec.ofNat 64 16) 16 ∗ memRegion b 16 ∗ X ∗ G))
  have h4 := AeadNoLeaksSeal.sat_split 16 16 (by omega) (Satisfies.of_eq h3 (by ac_rfl) :
    m ⊨ memRegion (b + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16) (16 + 16) ∗
      (memRegion (b + BitVec.ofNat 64 16 + BitVec.ofNat 64 16) 16 ∗
      memRegion (b + BitVec.ofNat 64 16) 16 ∗ memRegion b 16 ∗ X ∗ G))
  rw [show b + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 =
      b + 0x40#64 by bv_omega,
    show b + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 = b + 0x30#64 by bv_omega,
    show b + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 = b + 0x20#64 by bv_omega,
    show b + BitVec.ofNat 64 16 = b + 0x10#64 by bv_omega] at h4
  obtain ⟨u6, u7, k1⟩ := AeadNoLeaksSeal.sat_cells2 h4
  obtain ⟨u8, u9, k2⟩ := AeadNoLeaksSeal.sat_cells2 (Satisfies.of_eq k1 (by ac_rfl) : m ⊨
    memRegion (b + 0x40#64) 16 ∗ (((b + 0x30#64) ↦₆₄ u6) ∗ ((b + 0x30#64 + 8#64) ↦₆₄ u7) ∗
      memRegion (b + 0x20#64) 16 ∗ memRegion (b + 0x10#64) 16 ∗ memRegion b 16 ∗ X ∗ G))
  obtain ⟨u4, u5, k3⟩ := AeadNoLeaksSeal.sat_cells2 (Satisfies.of_eq k2 (by ac_rfl) : m ⊨
    memRegion (b + 0x20#64) 16 ∗ (((b + 0x40#64) ↦₆₄ u8) ∗ ((b + 0x40#64 + 8#64) ↦₆₄ u9) ∗
      ((b + 0x30#64) ↦₆₄ u6) ∗ ((b + 0x30#64 + 8#64) ↦₆₄ u7) ∗
      memRegion (b + 0x10#64) 16 ∗ memRegion b 16 ∗ X ∗ G))
  obtain ⟨u2, u3, k4⟩ := AeadNoLeaksSeal.sat_cells2 (Satisfies.of_eq k3 (by ac_rfl) : m ⊨
    memRegion (b + 0x10#64) 16 ∗ (((b + 0x20#64) ↦₆₄ u4) ∗ ((b + 0x20#64 + 8#64) ↦₆₄ u5) ∗
      ((b + 0x40#64) ↦₆₄ u8) ∗ ((b + 0x40#64 + 8#64) ↦₆₄ u9) ∗
      ((b + 0x30#64) ↦₆₄ u6) ∗ ((b + 0x30#64 + 8#64) ↦₆₄ u7) ∗ memRegion b 16 ∗ X ∗ G))
  obtain ⟨u0, u1, k5⟩ := AeadNoLeaksSeal.sat_cells2 (Satisfies.of_eq k4 (by ac_rfl) : m ⊨
    memRegion b 16 ∗ (((b + 0x10#64) ↦₆₄ u2) ∗ ((b + 0x10#64 + 8#64) ↦₆₄ u3) ∗
      ((b + 0x20#64) ↦₆₄ u4) ∗ ((b + 0x20#64 + 8#64) ↦₆₄ u5) ∗
      ((b + 0x40#64) ↦₆₄ u8) ∗ ((b + 0x40#64 + 8#64) ↦₆₄ u9) ∗
      ((b + 0x30#64) ↦₆₄ u6) ∗ ((b + 0x30#64 + 8#64) ↦₆₄ u7) ∗ X ∗ G))
  rw [show b + 0x10#64 + 8#64 = b + 0x18#64 by bv_omega,
    show b + 0x20#64 + 8#64 = b + 0x28#64 by bv_omega,
    show b + 0x30#64 + 8#64 = b + 0x38#64 by bv_omega,
    show b + 0x40#64 + 8#64 = b + 0x48#64 by bv_omega,
    show b + 8#64 = b + 0x08#64 by rfl] at k5
  -- idx 24: ldr x9, [x29, #0x48]
  have a24 : r 29#5 + 0x48#64 = s0.sp + 8#64 := by rw [hr.x29]; bv_omega
  refine go hP hrun hC S 24 _ (by rfl) (ex_ldr64_gpr 9#5 29#5 (by decide) (by decide) 0x48#64
    (by rw [a24]; exact cA)) ?_
  rw [A4, a24, eA]
  -- idx 25: cmp x24, #0
  refine go hP hrun hC S 25 _ (by rfl) (ex_cmp_imm 24#5 (by decide) 0#12) ?_
  rw [A4]
  simp only [upd_apply, reduceIte, BitVec.reduceEq, hr.x24]
  -- idx 26: stp x22, x7, [sp, #0x20]
  obtain ⟨w1, w2', p1⟩ := sat_stp' (a := b + 0x20#64) (by bv_omega) (Satisfies.of_eq k5 (by ac_rfl) : m ⊨
    ((b + 0x20#64) ↦₆₄ u4) ∗ ((b + 0x28#64) ↦₆₄ u5) ∗ ((b ↦₆₄ u0) ∗ ((b + 0x08#64) ↦₆₄ u1) ∗
      ((b + 0x10#64) ↦₆₄ u2) ∗ ((b + 0x18#64) ↦₆₄ u3) ∗
      ((b + 0x30#64) ↦₆₄ u6) ∗ ((b + 0x38#64) ↦₆₄ u7) ∗
      ((b + 0x40#64) ↦₆₄ u8) ∗ ((b + 0x48#64) ↦₆₄ u9) ∗ X ∗ G))
    (s0.regs.regs 1#5) (s0.regs.regs 7#5)
  refine goC hP hrun hC S 26 _ (by rfl)
    (ex_stp64_sp 22#5 7#5 (by decide) (by decide) 0x20#64 hal1 w1 w2') (fun hC1 => ?_)
  rw [A4]
  simp only [upd_apply, reduceIte, BitVec.reduceEq] at hC1 ⊢
  rw [hr.x22, hr.x7] at hC1 ⊢
  generalize hM1 : (m.write64 (b + 0x20#64) (s0.regs.regs 1#5)).write64 (b + 0x20#64 + 8#64)
    (s0.regs.regs 7#5) = M1 at hC1 p1 ⊢
  -- idx 27..29
  refine go hP hrun hC1 S 27 _ (by rfl) (ex_add_gpr_sp 1#5 (by decide) 0x020#12) ?_
  rw [A4]
  refine go hP hrun hC1 S 28 _ (by rfl) (ex_add_shift0 3#5 21#5 24#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC1 S 29 _ (by rfl) (ex_mov 4#5 19#5 (by decide) (by decide)) ?_
  rw [A4]
  -- idx 30: stp x21, x9, [sp, #0x38]
  obtain ⟨w3, w4, p2⟩ := sat_stp' (a := b + 0x38#64) (by bv_omega) (Satisfies.of_eq p1 (by ac_rfl) : M1 ⊨
    ((b + 0x38#64) ↦₆₄ u7) ∗ ((b + 0x40#64) ↦₆₄ u8) ∗ ((b ↦₆₄ u0) ∗ ((b + 0x08#64) ↦₆₄ u1) ∗
      ((b + 0x10#64) ↦₆₄ u2) ∗ ((b + 0x18#64) ↦₆₄ u3) ∗
      ((b + 0x20#64) ↦₆₄ s0.regs.regs 1#5) ∗ ((b + 0x28#64) ↦₆₄ s0.regs.regs 7#5) ∗
      ((b + 0x30#64) ↦₆₄ u6) ∗ ((b + 0x48#64) ↦₆₄ u9) ∗ X ∗ G))
    (s0.regs.regs 2#5) xA
  refine goC hP hrun hC1 S 30 _ (by rfl)
    (ex_stp64_sp 21#5 9#5 (by decide) (by decide) 0x38#64 hal1 w3 w4) (fun hC2 => ?_)
  simp only [upd_apply, reduceIte, BitVec.reduceEq] at hC2 ⊢
  rw [hr.x21] at hC2 ⊢
  rw [A4]
  generalize hM2 : (M1.write64 (b + 0x38#64) (s0.regs.regs 2#5)).write64 (b + 0x38#64 + 8#64) xA = M2
    at hC2 p2 ⊢
  -- idx 31: ldp x9, x10, [x29, #0x58]
  have z : M2 ⊨ ((s0.sp + 24#64) ↦₆₄ adA) ∗ ((s0.sp + 32#64) ↦₆₄ adL) ∗
      (((b + 0x38#64) ↦₆₄ s0.regs.regs 2#5) ∗ ((b + 0x40#64) ↦₆₄ xA) ∗ ((s0.sp + 8#64) ↦₆₄ xA) ∗
      (b ↦₆₄ u0) ∗ ((b + 0x08#64) ↦₆₄ u1) ∗
      ((b + 0x10#64) ↦₆₄ u2) ∗ ((b + 0x18#64) ↦₆₄ u3) ∗
      ((b + 0x20#64) ↦₆₄ s0.regs.regs 1#5) ∗ ((b + 0x28#64) ↦₆₄ s0.regs.regs 7#5) ∗
      ((b + 0x30#64) ↦₆₄ u6) ∗ ((b + 0x48#64) ↦₆₄ u9) ∗ G) :=
    Satisfies.of_eq p2 (by rw [hX]; ac_rfl)
  obtain ⟨eB', cB', -⟩ := sat64_read z
  obtain ⟨eC', cC', -⟩ := sat64_read (sat_right z)
  have a31 : r 29#5 + 0x58#64 = s0.sp + 24#64 := by rw [hr.x29]; bv_omega
  have a31' : r 29#5 + 0x58#64 + 8#64 = s0.sp + 32#64 := by rw [a31]; bv_omega
  refine go hP hrun hC2 S 31 _ (by rfl) (ex_ldp64_gpr 9#5 10#5 29#5 (by decide) (by decide) (by decide)
    0x58#64 (by simp only [upd_apply, reduceIte, BitVec.reduceEq]; rw [a31]; exact cB')
    (by simp only [upd_apply, reduceIte, BitVec.reduceEq]; rw [a31']; exact cC')) ?_
  simp only [upd_apply, reduceIte, BitVec.reduceEq]
  rw [A4, a31', a31, eB', eC']
  -- idx 32: mov x7, x8
  refine go hP hrun hC2 S 32 _ (by rfl) (ex_mov 7#5 8#5 (by decide) (by decide)) ?_
  rw [A4]
  -- idx 33: str x23, [sp, #0x30]
  have z2 : M2 ⊨ ((b + 0x30#64) ↦₆₄ u6) ∗ (((b + 0x38#64) ↦₆₄ s0.regs.regs 2#5) ∗
      ((b + 0x40#64) ↦₆₄ xA) ∗ (b ↦₆₄ u0) ∗ ((b + 0x08#64) ↦₆₄ u1) ∗
      ((b + 0x10#64) ↦₆₄ u2) ∗ ((b + 0x18#64) ↦₆₄ u3) ∗
      ((b + 0x20#64) ↦₆₄ s0.regs.regs 1#5) ∗ ((b + 0x28#64) ↦₆₄ s0.regs.regs 7#5) ∗
      ((b + 0x48#64) ↦₆₄ u9) ∗ X ∗ G) := Satisfies.of_eq p2 (by ac_rfl)
  obtain ⟨-, -, w5⟩ := sat64_read z2
  refine goC hP hrun hC2 S 33 _ (by rfl) (ex_str64_sp 23#5 (by decide) 0x30#64 hal1 w5) (fun hC3 => ?_)
  simp only [upd_apply, reduceIte, BitVec.reduceEq] at hC3 ⊢
  rw [hr.x23] at hC3 ⊢
  rw [A4]
  have z3 := sat64_write z2 w0
  generalize hM3 : M2.write64 (b + 0x30#64) w0 = M3 at hC3 z3 ⊢
  -- idx 34: str x24, [sp, #0x48]
  have z4 : M3 ⊨ ((b + 0x48#64) ↦₆₄ u9) ∗ (((b + 0x30#64) ↦₆₄ w0) ∗ ((b + 0x38#64) ↦₆₄ s0.regs.regs 2#5) ∗
      ((b + 0x40#64) ↦₆₄ xA) ∗ (b ↦₆₄ u0) ∗ ((b + 0x08#64) ↦₆₄ u1) ∗
      ((b + 0x10#64) ↦₆₄ u2) ∗ ((b + 0x18#64) ↦₆₄ u3) ∗
      ((b + 0x20#64) ↦₆₄ s0.regs.regs 1#5) ∗ ((b + 0x28#64) ↦₆₄ s0.regs.regs 7#5) ∗ X ∗ G) :=
    Satisfies.of_eq z3 (by ac_rfl)
  obtain ⟨-, -, w6⟩ := sat64_read z4
  refine goC hP hrun hC3 S 34 _ (by rfl) (ex_str64_sp 24#5 (by decide) 0x48#64 hal1 w6) (fun hC4 => ?_)
  simp only [upd_apply, reduceIte, BitVec.reduceEq] at hC4 ⊢
  rw [hr.x24] at hC4 ⊢
  rw [A4]
  have z5 := sat64_write z4 w2
  generalize hM4 : M3.write64 (b + 0x48#64) w2 = M4 at hC4 z5 ⊢
  -- idx 35: stp x9, x10, [sp, #0x10]
  obtain ⟨w7, w8, z6⟩ := sat_stp' (a := b + 0x10#64) (by bv_omega) (Satisfies.of_eq z5 (by ac_rfl) : M4 ⊨
    ((b + 0x10#64) ↦₆₄ u2) ∗ ((b + 0x18#64) ↦₆₄ u3) ∗ (((b + 0x48#64) ↦₆₄ w2) ∗
      ((b + 0x30#64) ↦₆₄ w0) ∗ ((b + 0x38#64) ↦₆₄ s0.regs.regs 2#5) ∗
      ((b + 0x40#64) ↦₆₄ xA) ∗ (b ↦₆₄ u0) ∗ ((b + 0x08#64) ↦₆₄ u1) ∗
      ((b + 0x20#64) ↦₆₄ s0.regs.regs 1#5) ∗ ((b + 0x28#64) ↦₆₄ s0.regs.regs 7#5) ∗ X ∗ G))
    adA adL
  refine goC hP hrun hC4 S 35 _ (by rfl)
    (ex_stp64_sp 9#5 10#5 (by decide) (by decide) 0x10#64 hal1 w7 w8) (fun hC5 => ?_)
  simp only [upd_apply, reduceIte, BitVec.reduceEq] at hC5 ⊢
  rw [A4]
  generalize hM5 : (M4.write64 (b + 0x10#64) adA).write64 (b + 0x10#64 + 8#64) adL = M5 at hC5 z6 ⊢
  -- idx 36..38
  refine go hP hrun hC5 S 36 _ (by rfl) (ex_movz32 9#5 (by decide) 1#16) ?_
  rw [A4]
  refine go hP hrun hC5 S 37 _ (by rfl) (ex_add_gpr_sp 10#5 (by decide) 0x010#12) ?_
  rw [A4]
  refine go hP hrun hC5 S 38 _ (by rfl) (ex_csinc .EQ 2#5 9#5 9#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  -- idx 39: stp x10, x9, [sp]
  obtain ⟨w9, w10, z7⟩ := sat_stp' (a := b) (by bv_omega) (Satisfies.of_eq z6 (by ac_rfl) : M5 ⊨
    (b ↦₆₄ u0) ∗ ((b + 0x08#64) ↦₆₄ u1) ∗ (((b + 0x10#64) ↦₆₄ adA) ∗ ((b + 0x18#64) ↦₆₄ adL) ∗
      ((b + 0x48#64) ↦₆₄ w2) ∗
      ((b + 0x30#64) ↦₆₄ w0) ∗ ((b + 0x38#64) ↦₆₄ s0.regs.regs 2#5) ∗
      ((b + 0x40#64) ↦₆₄ xA) ∗
      ((b + 0x20#64) ↦₆₄ s0.regs.regs 1#5) ∗ ((b + 0x28#64) ↦₆₄ s0.regs.regs 7#5) ∗ X ∗ G))
    (b + 0x10#64) 1#64
  refine goC hP hrun hC5 S 39 _ (by rfl)
    (ex_stp64_sp 10#5 9#5 (by decide) (by decide) 0#64 hal1 (by rw [BitVec.add_zero]; exact w9)
      (by rw [BitVec.add_zero]; exact w10)) (fun hC6 => ?_)
  simp only [upd_apply, reduceIte, BitVec.reduceEq, BitVec.add_zero] at hC6 ⊢
  rw [A4]
  have e10 : b + (0x010#12).zeroExtend 64 = b + 0x10#64 := by bv_omega
  have e9 : (((1#16).zeroExtend 64).truncate 32).zeroExtend 64 = 1#64 := by decide
  rw [e10, e9] at hC6 ⊢
  generalize hM6 : (M5.write64 b (b + 0x10#64)).write64 (b + 8#64) 1#64 = M6 at hC6 z7 ⊢
  refine hk _ M6 ?_ hC6 ?_
  · constructor <;> first
      | (simp [upd, hr.x0, hr.x5, hr.x6, hr.x7, hr.x8, hr.x19, hr.x20, hr.x21, hr.x22, hr.x23,
          hr.x24, hr.x29]; done)
      | (simp [upd, hr.x0, hr.x5, hr.x6, hr.x7, hr.x8, hr.x19, hr.x20, hr.x21, hr.x22, hr.x23,
          hr.x24, hr.x29]; bv_omega)
      | (simp only [upd_apply, reduceIte, BitVec.reduceEq]
         rw [cmp0_z]
         by_cases h : w2 = 0#64 <;> simp [h] <;> done)
      | (intro k h1 h2
         have n2 : k ≠ 2#5 := by rintro rfl; simp at h1
         have n1 : k ≠ 1#5 := by rintro rfl; simp at h1
         have n3 : k ≠ 3#5 := by rintro rfl; simp at h1
         have n4 : k ≠ 4#5 := by rintro rfl; simp at h1
         have n7 : k ≠ 7#5 := by rintro rfl; simp at h1
         have n9 : k ≠ 9#5 := by rintro rfl; simp at h1
         have n10 : k ≠ 10#5 := by rintro rfl; simp at h1
         simp [upd, n1, n2, n3, n4, n7, n9, n10, hr.kept k h1 h2])
  · unfold LocD
    simp only
    rw [← hb, hX] at *
    exact Satisfies.of_eq z7 (by ac_rfl)

end AeadNoLeaksSeal.Seal.PartD
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartD
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
open AeadNoLeaksSeal.Seal.PartC
/-! # Part D: the ghost of the call of `EVP_AEAD_CTX_sealv` (one iovec, or two with an extra input) -/
/-- The read-only flag of an extra input on its own. -/
def xRo (g : OneG) : Bool := match g.xAt with | .own ro => ro | .inside => false

/-- The extra input lies inside `out`. -/
def xIn (g : OneG) : Bool := match g.xAt with | .own _ => false | .inside => true

/-- The second iovec: the extra input, its output at `out_tag`. -/
def v1D (g : OneG) (tag : BitVec 64) : IoBuf where
  mode := .separate (xRo g)
  inp := g.xAddr
  out := tag
  base := 0#64
  x := g.xs
  o := g.tagBuf.take g.xs.length
  buf := []
  chk := g.xs.length

/-- The iovecs `EVP_AEAD_CTX_seal_scatter` passes: the input, and the extra input when there is one. -/
def vsD (g : OneG) (tag : BitVec 64) : List IoBuf :=
  if g.xs.length = 0 then [g.io] else [g.io, v1D g tag]

/-- The ghost of the call of `EVP_AEAD_CTX_sealv`. -/
def vgD (g : OneG) (tag : BitVec 64) : VecG where
  roI := false
  roA := false
  vs := vsD g tag
  as := [chunkOf g]
  nonceAt := g.nonceAt
  nonce := g.nonce
  tagBuf := g.tagBuf.drop g.xs.length
  roT := false
  lenCell := g.lenCell
  q := g.q
  in2Inside := (g.xs.length != 0) && xIn g

/-- The arrays on the stack at the call. -/
def CSD (s0 : State) (g : OneG) : SepProp :=
  let b := s0.sp - 144#64
  wordsAt b [b + 0x10#64, 1#64] ∗
    bytesIn false (b + 0x20#64) ((vsD g (s0.readReg64 .x2)).flatMap (·.iovecBytes)) ∗
    bytesIn false (b + 0x10#64) ((chunkOf g).ivecBytes)

/-- The unused second iovec when there is no extra input. -/
def ExD (s0 : State) (g : OneG) : SepProp :=
  let b := s0.sp - 144#64
  if g.xs.length = 0 then
    ((b + 0x38#64) ↦₆₄ s0.regs.regs 2#5) ∗ ((b + 0x40#64) ↦₆₄ g.xAddr) ∗ ((b + 0x48#64) ↦₆₄ 0#64)
  else emp

theorem loc_csD {s0 : State} {g : OneG} (ho : g.io.out = s0.regs.regs 1#5)
    (hi : g.io.inp = s0.regs.regs 7#5) :
    LocD s0 (BitVec.ofNat 64 g.io.x.length) (BitVec.ofNat 64 g.xs.length) g.xAddr g.adAddr
        (BitVec.ofNat 64 g.ad.length) ⊢ CSD s0 g ∗ ExD s0 g := by
  have e2 : (chunkOf g).ivecBytes = leN 8 g.adAddr.toNat ++ leN 8 (BitVec.ofNat 64 g.ad.length).toNat := by
    simp only [AadChunk.ivecBytes, chunkOf, leN8_ofNat]
  have e0 : g.io.iovecBytes = leN 8 (s0.regs.regs 1#5).toNat ++ leN 8 (s0.regs.regs 7#5).toNat ++
      leN 8 (BitVec.ofNat 64 g.io.x.length).toNat := by
    simp only [IoBuf.iovecBytes, ho, hi, leN8_ofNat]
  have r2 : s0.readReg64 .x2 = s0.regs.regs 2#5 := rr s0 2#5
  by_cases h0 : g.xs.length = 0
  · simp only [LocD, CSD, ExD, vsD, h0, if_true, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      e0, e2, bytesIn, if_false, Bool.false_eq_true, bytes2, bytes3, wordsAt2]
    rw [show s0.sp - 144#64 + 0x20#64 + 8#64 = s0.sp - 144#64 + 0x28#64 by bv_omega,
      show s0.sp - 144#64 + 0x20#64 + 16#64 = s0.sp - 144#64 + 0x30#64 by bv_omega,
      show s0.sp - 144#64 + 0x10#64 + 8#64 = s0.sp - 144#64 + 0x18#64 by bv_omega]
    exact Entails.of_eq (by ac_rfl)
  · have e1 : (v1D g (s0.readReg64 .x2)).iovecBytes = leN 8 (s0.regs.regs 2#5).toNat ++
        leN 8 g.xAddr.toNat ++ leN 8 (BitVec.ofNat 64 g.xs.length).toNat := by
      simp only [IoBuf.iovecBytes, v1D, r2, leN8_ofNat]
    simp only [LocD, CSD, ExD, vsD, h0, if_false, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      e0, e1, e2, bytesIn, Bool.false_eq_true, bytes2, wordsAt2]
    rw [pointsToBytes_append, bytes3, bytes3]
    simp only [List.length_append, leN_length]
    rw [show s0.sp - 144#64 + 0x20#64 + 8#64 = s0.sp - 144#64 + 0x28#64 by bv_omega,
      show s0.sp - 144#64 + 0x20#64 + 16#64 = s0.sp - 144#64 + 0x30#64 by bv_omega,
      show s0.sp - 144#64 + 0x20#64 + BitVec.ofNat 64 (8 + 8 + 8) = s0.sp - 144#64 + 0x38#64 by bv_omega,
      show s0.sp - 144#64 + 0x38#64 + 8#64 = s0.sp - 144#64 + 0x40#64 by bv_omega,
      show s0.sp - 144#64 + 0x38#64 + 16#64 = s0.sp - 144#64 + 0x48#64 by bv_omega,
      show s0.sp - 144#64 + 0x10#64 + 8#64 = s0.sp - 144#64 + 0x18#64 by bv_omega]
    refine Entails.trans (Entails.of_eq (by ac_rfl)) (Entails.of_eq (sepConj_emp _).symm)

/-- The extra input left in the frame of the call: only without an extra iovec. -/
def XL (g : OneG) (s0 : State) : SepProp :=
  if g.xs.length = 0 then argPre g.xAt s0 (scatterRegions g) g.xAddr g.xs else emp

theorem sealRegions_vgD (g : OneG) (tag : BitVec 64) (tR : BitVec 64 × Nat) :
    ∀ y, InRegion g.io.out g.io.o.length y → ∃ r' ∈ (vgD g tag).sealRegions tR, InRegion r'.1 r'.2 y := by
  intro y hy
  unfold VecG.sealRegions vgD vsD
  by_cases h0 : g.xs.length = 0
  · simp only [h0, if_true]
    split
    · exact ⟨_, List.mem_singleton_self _, AeadNoLeaksSeal.Seal.PartA.inRegion_merge_left hy⟩
    · exact ⟨_, List.mem_singleton_self _, hy⟩
  · simp only [h0, if_false, outRegions, List.take]
    exact ⟨(g.io.out, g.io.o.length), by simp, hy⟩

end AeadNoLeaksSeal.Seal.PartD
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartD
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
open AeadNoLeaksSeal.Seal.PartC
variable {cpu : V2.Cpu}
theorem ent_pure_l {φ : Prop} {P Q : SepProp} (h : φ → P ⊢ Q) : ⌜φ⌝ ∗ P ⊢ Q := by
  by_cases hφ : φ
  · rw [pure_sepConj_eq _ hφ]; exact h hφ
  · intro hh hx
    obtain ⟨h1, h2, hd, rfl, hp, -⟩ := SepProp.holds_sepConj_iff.mp hx
    exact absurd (SepProp.holds_pure_iff.mp hp).2 hφ

theorem ent_coreD {k : Kind} {env : LibEnv} {g : OneG} {o : TlBlocks} {s0 s' : State} (ht : s'.trace = s0.trace)
    (hsp : s'.sp = s0.sp - 144#64)
    (h0 : s'.readReg64 .x0 = s0.readReg64 .x0) (h1 : s'.readReg64 .x1 = s0.sp - 144#64 + 0x20#64)
    (h2 : (s'.readReg64 .x2).toNat = (vsD g (s0.readReg64 .x2)).length)
    (h3 : s'.readReg64 .x3 = s0.readReg64 .x2 + BitVec.ofNat 64 g.xs.length)
    (h4 : s'.readReg64 .x4 = s0.readReg64 .x3)
    (h5 : (s'.readReg64 .x5).toNat = g.tagBuf.length - g.xs.length)
    (h6 : s'.readReg64 .x6 = s0.readReg64 .x5)
    (h7 : (s'.readReg64 .x7).toNat = g.nonce.length)
    (hp : PureD k env g s0) (hok : g.io.Ok) (hle : g.xs.length ≤ g.tagBuf.length)
    (hT : ∀ a bs, ReadInside s0 a bs (scatterRegions g) → ReadInside s' a bs [(g.io.out, g.io.o.length)]) :
    WD env g o s0 ∗ CSD s0 g ∗ memRegion (s0.sp - 5664#64) 5520 ⊢
      ((sealvCoreSpec k cpu env).pre (g.ctx, vgD g (s0.readReg64 .x2), o) s' ∗ Lent env.pl) ∗ XL g s0 := by
  have hfr : fr "EVP_AEAD_CTX_sealv" = 5520 := rfl
  set tag := s0.readReg64 .x2 with htag
  have hrs := sealRegions_vgD g tag (s'.readReg64 .x3, (vgD g tag).tagBuf.length)
  set RS := (vgD g tag).sealRegions (s'.readReg64 .x3, (vgD g tag).tagBuf.length) with hRSd
  have hT' : ∀ a bs, ReadInside s0 a bs (scatterRegions g) → ReadInside s' a bs RS := by
    intro a bs h
    refine AeadNoLeaksSeal.Seal.PartA.readInside_mono (hT a bs h) ?_
    intro r hr y hy
    simp only [List.mem_singleton] at hr
    subst hr
    exact hrs y hy
  simp only [sealvCoreSpec, Spec.allowOomWhen, ← hRSd]
  rw [show allocLog s'.trace = allocLog s0.trace from congrArg allocLog ht]
  by_cases hz : g.xs.length = 0
  · simp only [VecG.iovecsPreAt, vgD, vsD, hz, if_true, iovecsPre, aadPre, List.map, sepAll, arraysPre,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_singleton, h0, h1, h3, h4, h6,
      hsp, hfr, frame, stackFrame, XL, CSD, WD, List.drop_zero, BitVec.add_zero, chunkOf]
    rw [show s0.sp - 144#64 - 5520#64 = s0.sp - 5664#64 by bv_omega]
    have hψ : g.io.o.length = g.io.x.length ∧ g.io.chk = g.io.x.length := ⟨hp.2.2.2.2.1, hp.2.2.2.1⟩
    rw [ioPre_eq, pure_sepConj_eq _ hψ, pure_sepConj_eq _ hok]
    refine Entails.trans ?_ (Entails.of_eq (sepConj_assoc _ _ _).symm)
    refine ent_pure_r ?hφ ?_
    case hφ =>
      refine ⟨hp.1, by rw [h2]; simp [vsD, hz], by rw [h5]; simp [hz], hp.2.2.2.2.2.2.2, h7, ?_⟩
      unfold VecG.SealInsideShape
      simp
    have hA : argPre g.nonceAt s0 (scatterRegions g) (s0.readReg64 .x5) g.nonce ⊢
        argPre g.nonceAt s' RS (s0.readReg64 .x5) g.nonce :=
      argPre_tr _ _ _ _ _ _ _ fun _ h => hT' _ _ h
    have hB : argPre g.adAt s0 (scatterRegions g) g.adAddr g.ad ⊢ argPre g.adAt s' RS g.adAddr g.ad :=
      argPre_tr _ _ _ _ _ _ _ fun _ h => hT' _ _ h
    have hC : (wordsAt (s0.sp - 144#64) [s0.sp - 144#64 + 16#64, 1#64] ∗
        bytesIn false (s0.sp - 144#64 + 32#64) g.io.iovecBytes ∗
        bytesIn false (s0.sp - 144#64 + 16#64) (chunkOf g).ivecBytes) ⊢
        ∃∗ av, wordsAt (s0.sp - 144#64) [av, 1#64] ∗
          bytesIn false (s0.sp - 144#64 + 32#64) g.io.iovecBytes ∗ bytesIn false av (chunkOf g).ivecBytes :=
      ent_ex (P := fun av => wordsAt (s0.sp - 144#64) [av, 1#64] ∗
          bytesIn false (s0.sp - 144#64 + 32#64) g.io.iovecBytes ∗ bytesIn false av (chunkOf g).ivecBytes) _
    refine Entails.trans (Entails.of_eq (Q := (argPre g.nonceAt s0 (scatterRegions g) (s0.readReg64 .x5) g.nonce ∗
        argPre g.adAt s0 (scatterRegions g) g.adAddr g.ad ∗
        (wordsAt (s0.sp - 144#64) [s0.sp - 144#64 + 16#64, 1#64] ∗
        bytesIn false (s0.sp - 144#64 + 32#64) g.io.iovecBytes ∗
        bytesIn false (s0.sp - 144#64 + 16#64) (chunkOf g).ivecBytes)) ∗
        (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ ioSp g.io ∗
        (tag ↦ₛ g.tagBuf) ∗ (s0.readReg64 .x3 ↦ₛ g.lenCell) ∗ libState repC env o (allocLog s0.trace) ∗
        memRegion (s0.sp - 5664#64) 5520 ∗ Lent env.pl ∗
        argPre g.xAt s0 (scatterRegions g) g.xAddr g.xs)) (by rw [htag]; ac_rfl))
      (Entails.trans (sepConj_mono (sepConj_mono hA (sepConj_mono hB hC)) (Entails.refl _))
        (Entails.of_eq (by simp only [chunkOf]; ac_rfl)))
  · have hx2 : xIn g = true ∨ ∃ ro, g.xAt = .own ro := by
      unfold xIn; cases g.xAt <;> simp
    simp only [VecG.iovecsPreAt, vgD, vsD, hz, if_false, iovecsPre, aadPre, List.map, sepAll, arraysPre,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_singleton, h0, h1, h3, h4, h6,
      hsp, hfr, frame, stackFrame, XL, CSD, WD, chunkOf]
    rw [show s0.sp - 144#64 - 5520#64 = s0.sp - 5664#64 by bv_omega, sepConj_emp]
    have hψ : g.io.o.length = g.io.x.length ∧ g.io.chk = g.io.x.length := ⟨hp.2.2.2.2.1, hp.2.2.2.1⟩
    rw [ioPre_eq, pure_sepConj_eq _ hψ, pure_sepConj_eq _ hok]
    refine ent_pure_r ?hφ ?_
    case hφ =>
      refine ⟨hp.1, by rw [h2]; simp [vsD, hz], by rw [h5]; simp, hp.2.2.2.2.2.2.2, h7, ?_⟩
      unfold VecG.SealInsideShape
      simp
    have ψ1 : (v1D g tag).o.length = (v1D g tag).x.length ∧ (v1D g tag).chk = (v1D g tag).x.length :=
      ⟨by simp [v1D]; omega, rfl⟩
    have hA : argPre g.nonceAt s0 (scatterRegions g) (s0.readReg64 .x5) g.nonce ⊢
        argPre g.nonceAt s' RS (s0.readReg64 .x5) g.nonce :=
      argPre_tr _ _ _ _ _ _ _ fun _ h => hT' _ _ h
    have hB : argPre g.adAt s0 (scatterRegions g) g.adAddr g.ad ⊢ argPre g.adAt s' RS g.adAddr g.ad :=
      argPre_tr _ _ _ _ _ _ _ fun _ h => hT' _ _ h
    have hC : (wordsAt (s0.sp - 144#64) [s0.sp - 144#64 + 16#64, 1#64] ∗
        bytesIn false (s0.sp - 144#64 + 32#64) (g.io.iovecBytes ++ (v1D g tag).iovecBytes) ∗
        bytesIn false (s0.sp - 144#64 + 16#64) (chunkOf g).ivecBytes) ⊢
        ∃∗ av, wordsAt (s0.sp - 144#64) [av, 1#64] ∗
          bytesIn false (s0.sp - 144#64 + 32#64) (g.io.iovecBytes ++ (v1D g tag).iovecBytes) ∗
          bytesIn false av (chunkOf g).ivecBytes :=
      ent_ex (P := fun av => wordsAt (s0.sp - 144#64) [av, 1#64] ∗
          bytesIn false (s0.sp - 144#64 + 32#64) (g.io.iovecBytes ++ (v1D g tag).iovecBytes) ∗
          bytesIn false av (chunkOf g).ivecBytes) _
    rw [← htag, pointsToBytes_split tag g.tagBuf g.xs.length hle]
    rcases hx2 with hxi | ⟨ro, hat⟩
    · have hat : g.xAt = .inside := by
        unfold xIn at hxi; revert hxi; cases g.xAt <;> simp
      rw [if_pos (by simp [hz, hxi]), hat]
      rw [show argPre .inside s0 (scatterRegions g) g.xAddr g.xs =
        ⌜ReadInside s0 g.xAddr g.xs (scatterRegions g)⌝ from rfl]
      refine Entails.trans (Entails.of_eq (Q := ⌜ReadInside s0 g.xAddr g.xs (scatterRegions g)⌝ ∗
        ((argPre g.nonceAt s0 (scatterRegions g) (s0.readReg64 .x5) g.nonce ∗
        argPre g.adAt s0 (scatterRegions g) g.adAddr g.ad ∗
        (wordsAt (s0.sp - 144#64) [s0.sp - 144#64 + 16#64, 1#64] ∗
        bytesIn false (s0.sp - 144#64 + 32#64) (g.io.iovecBytes ++ (v1D g tag).iovecBytes) ∗
        bytesIn false (s0.sp - 144#64 + 16#64) (chunkOf g).ivecBytes)) ∗
        (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ ioSp g.io ∗
          (tag ↦ₛ g.tagBuf.take g.xs.length) ∗
          ((tag + BitVec.ofNat 64 g.xs.length) ↦ₛ g.tagBuf.drop g.xs.length) ∗
          (s0.readReg64 .x3 ↦ₛ g.lenCell) ∗ libState repC env o (allocLog s0.trace) ∗
          memRegion (s0.sp - 5664#64) 5520 ∗ Lent env.pl))) (by simp only [chunkOf]; ac_rfl)) ?_
      refine ent_pure_l fun hri => ?_
      have ψ2 : (v1D g tag).o.length = (v1D g tag).x.length ∧ (v1D g tag).chk = (v1D g tag).x.length ∧
          (∃ ro, (v1D g tag).mode = IoMode.separate ro) ∧
          ReadInside s' (v1D g tag).inp (v1D g tag).x (outRegions [g.io]) :=
        ⟨ψ1.1, ψ1.2, ⟨xRo g, rfl⟩, by simp only [v1D, outRegions, List.map]; exact hT _ _ hri⟩
      rw [pure_sepConj_eq _ ψ2]
      refine Entails.trans (sepConj_mono (sepConj_mono hA (sepConj_mono hB hC)) (Entails.refl _))
        (Entails.of_eq (by simp only [chunkOf, v1D]; ac_rfl))
    · rw [if_neg (by simp [xIn, hat]), hat]
      rw [show argPre (.own ro) s0 (scatterRegions g) g.xAddr g.xs = bytesIn ro g.xAddr g.xs from rfl]
      have hv1 : (v1D g tag).pre = ⌜True⌝ ∗ (bytesIn ro g.xAddr g.xs ∗ (tag ↦ₛ g.tagBuf.take g.xs.length)) := by
        simp only [IoBuf.pre, v1D, IoBuf.Ok, xRo, hat]
      rw [hv1, pure_sepConj_eq _ ψ1, pure_sepConj_eq _ trivial]
      refine Entails.trans (Entails.of_eq (Q := ((argPre g.nonceAt s0 (scatterRegions g) (s0.readReg64 .x5) g.nonce ∗
        argPre g.adAt s0 (scatterRegions g) g.adAddr g.ad ∗
        (wordsAt (s0.sp - 144#64) [s0.sp - 144#64 + 16#64, 1#64] ∗
        bytesIn false (s0.sp - 144#64 + 32#64) (g.io.iovecBytes ++ (v1D g tag).iovecBytes) ∗
        bytesIn false (s0.sp - 144#64 + 16#64) (chunkOf g).ivecBytes)) ∗
        ((bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ ioSp g.io ∗
          (tag ↦ₛ g.tagBuf.take g.xs.length) ∗
          ((tag + BitVec.ofNat 64 g.xs.length) ↦ₛ g.tagBuf.drop g.xs.length) ∗
          (s0.readReg64 .x3 ↦ₛ g.lenCell) ∗ libState repC env o (allocLog s0.trace) ∗
          memRegion (s0.sp - 5664#64) 5520 ∗ Lent env.pl ∗ bytesIn ro g.xAddr g.xs)))) (by simp only [chunkOf, v1D]; ac_rfl)) ?_
      refine Entails.trans (sepConj_mono (sepConj_mono hA (sepConj_mono hB hC)) (Entails.refl _))
        (Entails.of_eq (by simp only [chunkOf, v1D]; ac_rfl))

theorem post_vgD (g : OneG) (tag : BitVec 64) (s0 : State) (hle : g.xs.length ≤ g.tagBuf.length) :
    iovecsAnyAt (vgD g tag) ∗ XL g s0 ⊢
      ioAny g.io ∗ memRegion tag g.xs.length ∗ argPost g.xAt g.xAddr g.xs := by
  have hv1 : (v1D g tag).o.length = g.xs.length := by simp [v1D]; omega
  have anyv1 : ∀ ro, g.xAt = .own ro → ioAny (v1D g tag) ⊢ memRegion tag g.xs.length ∗ bytesIn ro g.xAddr g.xs := by
    intro ro hat h hh
    unfold ioAny at hh
    obtain ⟨y, hh⟩ := SepProp.holds_sepExists_iff.mp hh
    obtain ⟨hy, hh⟩ := pure_sepConj_holds.mp hh
    have e : (v1D g tag).post y = bytesIn ro g.xAddr g.xs ∗ (tag ↦ₛ y) := by
      simp only [IoBuf.post, v1D, xRo, hat]
    rw [e] at hh
    have := sepConj_mono (bytes_entails_memRegion tag y) (Entails.refl (bytesIn ro g.xAddr g.xs))
    rw [hy, hv1] at this
    exact SepProp.entails_iff.mp (Entails.trans (Entails.of_eq (sepConj_comm _ _)) this) h hh
  by_cases hz : g.xs.length = 0
  · have e : iovecsAnyAt (vgD g tag) = ioAny g.io := by
      simp only [iovecsAnyAt, vgD, vsD, hz, if_true, iovecsAny, List.map, sepAll]
    have ez : emp ⊢ memRegion tag 0 := pointsToBytes_nil tag ▸ bytes_entails_memRegion tag []
    rw [e]
    simp only [XL, hz, if_true]
    refine Entails.trans (sepConj_mono (Entails.refl _) (argPre_post _ _ _ _ _)) ?_
    refine sepConj_mono (Entails.refl _) ?_
    exact Entails.trans (Entails.of_eq (emp_sepConj _).symm) (sepConj_mono ez (Entails.refl _))
  · simp only [XL, hz, if_false, sepConj_emp]
    rcases hat : g.xAt with ro | _
    · have hx : xIn g = false := by simp [xIn, hat]
      have e : iovecsAnyAt (vgD g tag) = ioAny g.io ∗ ioAny (v1D g tag) := by
        simp only [iovecsAnyAt, vgD, vsD, hz, if_false, hx, Bool.and_false, Bool.false_eq_true, iovecsAny,
          List.map, sepAll]
      rw [e]
      exact sepConj_mono (Entails.refl _) (anyv1 ro hat)
    · have hx : xIn g = true := by simp [xIn, hat]
      have hz' : (g.xs.length != 0) = true := by simp [hz]
      have e : iovecsAnyAt (vgD g tag) = ioAny g.io ∗ memRegion (v1D g tag).out (v1D g tag).o.length := by
        simp only [iovecsAnyAt, vgD, vsD, hz, if_false, hx, hz', Bool.and_self, if_true]
      rw [e, hv1]
      simp only [argPost, sepConj_emp]
      exact Entails.refl _

/-- Back to the 80 bytes of locals. -/
theorem csD_region {m : Memory} {s0 : State} {g : OneG} {F : SepProp}
    (h : m ⊨ CSD s0 g ∗ ExD s0 g ∗ F) : m ⊨ memRegion (s0.sp - 144#64) 80 ∗ F := by
  unfold CSD ExD bytesIn wordsAt at h
  simp only [if_false, Bool.false_eq_true, sepConj_assoc] at h
  set b := s0.sp - 144#64 with hb
  have l3 : (([b + 0x10#64, 1#64] : List (BitVec 64)).flatMap fun v => leN 8 v.toNat).length = 16 := by
    simp [leN_length]
  have l2 : ((chunkOf g).ivecBytes).length = 16 := by simp [AadChunk.ivecBytes, leN_length]
  have h1 := AeadNoLeaksSeal.sat_bytes_region 16 l3 h
  have h2 := AeadNoLeaksSeal.sat_bytes_region 16 l2 (Satisfies.of_eq h1 (by ac_rfl) :
    m ⊨ ((b + 0x10#64) ↦ₛ (chunkOf g).ivecBytes) ∗ (memRegion b 16 ∗
      ((b + 0x20#64) ↦ₛ (vsD g (s0.readReg64 .x2)).flatMap (·.iovecBytes)) ∗
      (if g.xs.length = 0 then
        ((b + 0x38#64) ↦₆₄ s0.regs.regs 2#5) ∗ ((b + 0x40#64) ↦₆₄ g.xAddr) ∗ ((b + 0x48#64) ↦₆₄ 0#64)
      else emp) ∗ F))
  have h3 := AeadNoLeaksSeal.sat_merge (n := 16) (k := 16) (by bv_omega) (by omega) (by omega)
    (Satisfies.of_eq h2 (by ac_rfl) : m ⊨ memRegion b 16 ∗ memRegion (b + 0x10#64) 16 ∗
      (((b + 0x20#64) ↦ₛ (vsD g (s0.readReg64 .x2)).flatMap (·.iovecBytes)) ∗
      (if g.xs.length = 0 then
        ((b + 0x38#64) ↦₆₄ s0.regs.regs 2#5) ∗ ((b + 0x40#64) ↦₆₄ g.xAddr) ∗ ((b + 0x48#64) ↦₆₄ 0#64)
      else emp) ∗ F))
  by_cases hz : g.xs.length = 0
  · simp only [hz, if_true] at h3
    have l1 : ((vsD g (s0.readReg64 .x2)).flatMap (·.iovecBytes)).length = 24 := by
      simp [vsD, hz, IoBuf.iovecBytes, leN_length]
    have h4 := AeadNoLeaksSeal.sat_bytes_region 24 l1 (Satisfies.of_eq h3 (by ac_rfl) :
      m ⊨ ((b + 0x20#64) ↦ₛ (vsD g (s0.readReg64 .x2)).flatMap (·.iovecBytes)) ∗ (memRegion b (16 + 16) ∗
        ((b + 0x38#64) ↦₆₄ s0.regs.regs 2#5) ∗ ((b + 0x40#64) ↦₆₄ g.xAddr) ∗ ((b + 0x48#64) ↦₆₄ 0#64) ∗ F))
    have h5 := AeadNoLeaksSeal.sat_merge (n := 16 + 16) (k := 24) (by bv_omega) (by omega) (by omega)
      (Satisfies.of_eq h4 (by ac_rfl) : m ⊨ memRegion b (16 + 16) ∗ memRegion (b + 0x20#64) 24 ∗
        (((b + 0x38#64) ↦₆₄ s0.regs.regs 2#5) ∗ ((b + 0x40#64) ↦₆₄ g.xAddr) ∗ ((b + 0x48#64) ↦₆₄ 0#64) ∗ F))
    have h6 := AeadNoLeaksSeal.sat_cell_region (Satisfies.of_eq h5 (by ac_rfl) :
      m ⊨ ((b + 0x38#64) ↦₆₄ s0.regs.regs 2#5) ∗ (memRegion b (16 + 16 + 24) ∗
        ((b + 0x40#64) ↦₆₄ g.xAddr) ∗ ((b + 0x48#64) ↦₆₄ 0#64) ∗ F))
    have h7 := AeadNoLeaksSeal.sat_merge (n := 16 + 16 + 24) (k := 8) (by bv_omega) (by omega) (by omega)
      (Satisfies.of_eq h6 (by ac_rfl) : m ⊨ memRegion b (16 + 16 + 24) ∗ memRegion (b + 0x38#64) 8 ∗
        (((b + 0x40#64) ↦₆₄ g.xAddr) ∗ ((b + 0x48#64) ↦₆₄ 0#64) ∗ F))
    have h8 := AeadNoLeaksSeal.sat_cell_region (Satisfies.of_eq h7 (by ac_rfl) :
      m ⊨ ((b + 0x40#64) ↦₆₄ g.xAddr) ∗ (memRegion b (16 + 16 + 24 + 8) ∗ ((b + 0x48#64) ↦₆₄ 0#64) ∗ F))
    have h9 := AeadNoLeaksSeal.sat_merge (n := 16 + 16 + 24 + 8) (k := 8) (by bv_omega) (by omega)
      (by omega) (Satisfies.of_eq h8 (by ac_rfl) : m ⊨ memRegion b (16 + 16 + 24 + 8) ∗
        memRegion (b + 0x40#64) 8 ∗ (((b + 0x48#64) ↦₆₄ 0#64) ∗ F))
    have h10 := AeadNoLeaksSeal.sat_cell_region (Satisfies.of_eq h9 (by ac_rfl) :
      m ⊨ ((b + 0x48#64) ↦₆₄ 0#64) ∗ (memRegion b (16 + 16 + 24 + 8 + 8) ∗ F))
    exact AeadNoLeaksSeal.sat_merge (n := 16 + 16 + 24 + 8 + 8) (k := 8) (by bv_omega) (by omega)
      (by omega) (Satisfies.of_eq h10 (by ac_rfl) : m ⊨ memRegion b (16 + 16 + 24 + 8 + 8) ∗
        memRegion (b + 0x48#64) 8 ∗ F)
  · simp only [hz, if_false, emp_sepConj] at h3
    have l1 : ((vsD g (s0.readReg64 .x2)).flatMap (·.iovecBytes)).length = 48 := by
      simp [vsD, hz, IoBuf.iovecBytes, leN_length]
    have h4 := AeadNoLeaksSeal.sat_bytes_region 48 l1 (Satisfies.of_eq h3 (by ac_rfl) :
      m ⊨ ((b + 0x20#64) ↦ₛ (vsD g (s0.readReg64 .x2)).flatMap (·.iovecBytes)) ∗ (memRegion b (16 + 16) ∗ F))
    exact AeadNoLeaksSeal.sat_merge (n := 16 + 16) (k := 48) (by bv_omega) (by omega) (by omega)
      (Satisfies.of_eq h4 (by ac_rfl) : m ⊨ memRegion b (16 + 16) ∗ memRegion (b + 0x20#64) 48 ∗ F)

end AeadNoLeaksSeal.Seal.PartD
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartD
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
open AeadNoLeaksSeal.Seal.PartC
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
/-! # Part D: after a successful call (indices 41 to 46) -/

end AeadNoLeaksSeal.Seal.PartD
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartD
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
open AeadNoLeaksSeal.Seal.PartC
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
/-! # Part D: the path through the call of `EVP_AEAD_CTX_sealv` -/
theorem Bnd_locD {s0 : State} {w0 w2 xA adA adL : BitVec 64} (h : UserSpace.Range (s0.sp - 144#64) 80) :
    AeadNoLeaksSeal.B.Bnd (LocD s0 w0 w2 xA adA adL) := by
  have r : ∀ o : Nat, o + 8 ≤ 80 → UserSpace.Range (s0.sp - 144#64 + BitVec.ofNat 64 o) 8 :=
    fun o ho => AeadNoLeaksSeal.B.Range_add_ofNat h ho
  have r0 : UserSpace.Range (s0.sp - 144#64) 8 := AeadNoLeaksSeal.B.Range_mono h (by omega)
  unfold LocD
  refine AeadNoLeaksSeal.B.Bnd_sep (Bnd_cell r0) (AeadNoLeaksSeal.B.Bnd_sep (Bnd_cell (r 8 (by omega)))
    (AeadNoLeaksSeal.B.Bnd_sep (Bnd_cell (r 16 (by omega)))
    (AeadNoLeaksSeal.B.Bnd_sep (Bnd_cell (r 24 (by omega))) (AeadNoLeaksSeal.B.Bnd_sep
    (Bnd_cell (r 32 (by omega))) (AeadNoLeaksSeal.B.Bnd_sep (Bnd_cell (r 40 (by omega)))
    (AeadNoLeaksSeal.B.Bnd_sep (Bnd_cell (r 48 (by omega))) (AeadNoLeaksSeal.B.Bnd_sep
    (Bnd_cell (r 56 (by omega))) (AeadNoLeaksSeal.B.Bnd_sep (Bnd_cell (r 64 (by omega)))
    (Bnd_cell (r 72 (by omega)))))))))))

theorem pathCallD {k : Kind} {env : LibEnv} (hE : EnvOk cpu env ex) {g : OneG} {o : TlBlocks} {s0 : State}
    {R : SepProp} (hrun : s0.status = .Running) (hal : s0.sp &&& 0b1111#64 = 0#64)
    (hp : PureD k env g s0) (hok : g.io.Ok) (hnl : g.io.x.length < 2 ^ 64)
    (hel : g.xs.length < 2 ^ 64) (hsz : g.io.x.length + g.xs.length < 2 ^ 64)
    (had : g.ad.length < 2 ^ 64)
    (hle : g.xs.length ≤ (s0.regs.regs 4#5).toNat)
    (hRng : UserSpace.Range (s0.sp - 5664#64) 5664)
    (hRI : ∀ (s' : State) (F' : SepProp), (s'.mem ⊨ (g.io.out ↦ₛ g.io.o) ∗ F') →
      ∀ a bs, ReadInside s0 a bs (scatterRegions g) → ReadInside s' a bs [(g.io.out, g.io.o.length)])
    {r : BitVec 5 → BitVec 64} {m : Memory}
    (hr : ProRegsD s0 (BitVec.ofNat 64 g.io.x.length) (BitVec.ofNat 64 g.xs.length) r)
    (hC : (P env.pl ex).CodeLoaded m)
    (hm : m ⊨ memRegion (s0.sp - 144#64) 80 ∗ SvD s0 ∗ (s0.sp ↦₆₄ BitVec.ofNat 64 g.io.x.length) ∗
      ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 g.xs.length) ∗
      (memRegion (s0.sp - 5664#64) 5520 ∗ StkR g s0 ∗ UserSpace.within (WD env g o s0) ∗ R)) :
    Reach cpu (P env.pl ex) (St env.pl s0 7240 r (s0.sp - 144#64)
      (AddWithCarry64 (s0.regs.regs 4#5) (~~~(BitVec.ofNat 64 g.xs.length)) true).2 m s0.vregs.regs)
      (Outcome env.pl (scatS k cpu env) (g, o) R s0) := by
  have S := sl_scat
  have hP := placeable hE
  have hal1 : (s0.sp - 144#64) &&& 0b1111#64 = 0#64 := align_sub _ 144 (by decide) (by decide) hal
  obtain ⟨hctx, hinp, hout, hchk, hol, htl, hnl', hlc⟩ := hp
  have hp : PureD k env g s0 := ⟨hctx, hinp, hout, hchk, hol, htl, hnl', hlc⟩
  have he : (BitVec.ofNat 64 g.xs.length).toNat = g.xs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hel]
  have hn' : (BitVec.ofNat 64 g.io.x.length).toNat = g.io.x.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl]
  have e4 : (s0.regs.regs 4#5).toNat = g.tagBuf.length := by rw [← rr s0 4#5]; exact htl
  -- idx 15: the branch to index 24
  refine go hP hrun hC S 15 _ (by rfl) (ex_bcond .CS 0x24#64) ?_
  have hc : ConditionHolds .CS (AddWithCarry64 (s0.regs.regs 4#5) (~~~(BitVec.ofNat 64 g.xs.length))
      true).2 = true := by
    simp only [ConditionHolds, subs_carry, decide_eq_true_eq]; omega
  simp only [hc, if_true]
  rw [Abr env.pl 7240 7276 0x24#64 (by decide)]
  have hm1 : m ⊨ memRegion (s0.sp - 144#64) 80 ∗ ((s0.sp + 8#64) ↦₆₄ g.xAddr) ∗
      ((s0.sp + 24#64) ↦₆₄ g.adAddr) ∗ ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗
      (SvD s0 ∗ (s0.sp ↦₆₄ BitVec.ofNat 64 g.io.x.length) ∗
      ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 g.xs.length) ∗
      memRegion (s0.sp - 5664#64) 5520 ∗ UserSpace.within (WD env g o s0) ∗ R) :=
    Satisfies.of_eq hm (by unfold StkR; ac_rfl)
  refine setupD hP hrun hC hal hr hm1 (fun r' M hcr hC' hM => ?_)
  refine go_call hP hrun hC' S 40 7340 0x1a5c "EVP_AEAD_CTX_sealv" (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  -- ranges
  have hRb : UserSpace.Range (s0.sp - 144#64) 80 := by
    have := AeadNoLeaksSeal.B.Range_add_ofNat (o := 5520) (k := 80) hRng (by omega)
    rwa [show s0.sp - 5664#64 + BitVec.ofNat 64 5520 = s0.sp - 144#64 by bv_omega] at this
  have hRf : UserSpace.Range (s0.sp - 5664#64) 5520 := AeadNoLeaksSeal.B.Range_mono hRng (by omega)
  -- facts about `M`
  obtain ⟨eAv, -, -⟩ := sat64_read (by unfold LocD at hM; simp only [sepConj_assoc] at hM; exact hM)
  have hW : M ⊨ UserSpace.within (WD env g o s0) ∗ R :=
    sat_right (sat_right (sat_right (sat_right (sat_right (sat_right (sat_right (sat_right hM)))))))
  have hW' := AeadNoLeaksSeal.B.unwithin hW
  unfold WD at hW'
  obtain ⟨F', hOut⟩ := sat_out hok (Satisfies.of_eq hW' (by ac_rfl) : M ⊨ ioSp g.io ∗
    (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ (s0.readReg64 .x2 ↦ₛ g.tagBuf) ∗
    (s0.readReg64 .x3 ↦ₛ g.lenCell) ∗ argPre g.nonceAt s0 (scatterRegions g) (s0.readReg64 .x5) g.nonce ∗
    argPre g.xAt s0 (scatterRegions g) g.xAddr g.xs ∗
    argPre g.adAt s0 (scatterRegions g) g.adAddr g.ad ∗ libState repC env o (allocLog s0.trace) ∗ Lent env.pl ∗ R))
  -- the precondition of the call
  have n1 : M ⊨ LocD s0 (BitVec.ofNat 64 g.io.x.length) (BitVec.ofNat 64 g.xs.length) g.xAddr g.adAddr
      (BitVec.ofNat 64 g.ad.length) ∗ (memRegion (s0.sp - 5664#64) 5520 ∗ (UserSpace.within (WD env g o s0) ∗
      (((s0.sp + 8#64) ↦₆₄ g.xAddr) ∗ ((s0.sp + 24#64) ↦₆₄ g.adAddr) ∗
      ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ SvD s0 ∗
      (s0.sp ↦₆₄ BitVec.ofNat 64 g.io.x.length) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 g.xs.length) ∗ R))) :=
    Satisfies.of_eq hM (by ac_rfl)
  generalize hK : (((s0.sp + 8#64) ↦₆₄ g.xAddr) ∗ ((s0.sp + 24#64) ↦₆₄ g.adAddr) ∗
      ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ SvD s0 ∗
      (s0.sp ↦₆₄ BitVec.ofNat 64 g.io.x.length) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 g.xs.length) ∗ R) = K
    at n1
  have n2 := AeadNoLeaksSeal.B.within_pre (Bnd_locD hRb) n1
  have n3 := AeadNoLeaksSeal.B.within_pre (AeadNoLeaksSeal.B.Bnd_memRegion _ _ hRf)
    (Satisfies.of_eq n2 (by ac_rfl) : M ⊨ memRegion (s0.sp - 5664#64) 5520 ∗
      (UserSpace.within (LocD s0 (BitVec.ofNat 64 g.io.x.length) (BitVec.ofNat 64 g.xs.length) g.xAddr
        g.adAddr (BitVec.ofNat 64 g.ad.length)) ∗ (UserSpace.within (WD env g o s0) ∗ K)))
  have hout1 : g.io.out = s0.regs.regs 1#5 := by rw [hout, rr s0 1#5]
  have hinp1 : g.io.inp = s0.regs.regs 7#5 := by rw [hinp, rr s0 7#5]
  have n4 := AeadNoLeaksSeal.B.within_split' (within_mono' (Satisfies.of_eq n3 (by ac_rfl) :
    M ⊨ UserSpace.within (LocD s0 (BitVec.ofNat 64 g.io.x.length) (BitVec.ofNat 64 g.xs.length) g.xAddr
        g.adAddr (BitVec.ofNat 64 g.ad.length)) ∗
      (UserSpace.within (memRegion (s0.sp - 5664#64) 5520) ∗ UserSpace.within (WD env g o s0) ∗ K))
    (loc_csD hout1 hinp1))
  have n5 := AeadNoLeaksSeal.B.unwithin (Satisfies.of_eq n4 (by ac_rfl) :
    M ⊨ UserSpace.within (ExD s0 g) ∗ (UserSpace.within (CSD s0 g) ∗
      UserSpace.within (memRegion (s0.sp - 5664#64) 5520) ∗ UserSpace.within (WD env g o s0) ∗ K))
  have n6 := within_merge' (Satisfies.of_eq n5 (by ac_rfl) :
    M ⊨ UserSpace.within (CSD s0 g) ∗ UserSpace.within (memRegion (s0.sp - 5664#64) 5520) ∗
      (UserSpace.within (WD env g o s0) ∗ (ExD s0 g ∗ K)))
  have n7 := within_merge' (Satisfies.of_eq n6 (by ac_rfl) :
    M ⊨ UserSpace.within (WD env g o s0) ∗ UserSpace.within (CSD s0 g ∗ memRegion (s0.sp - 5664#64) 5520) ∗
      (ExD s0 g ∗ K))
  -- the registers of the call
  set s' := mkS s0 (A env.pl 6748) (upd r' 30#5 (A env.pl (7340 + 4))) (s0.sp - 144#64)
    (AddWithCarry64 (BitVec.ofNat 64 g.xs.length) (~~~((0#12).zeroExtend 64)) true).2 M
    s0.vregs.regs with hs'
  have g0 : s'.readReg64 .x0 = s0.readReg64 .x0 := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x0, rr s0 0#5]
  have g1 : s'.readReg64 .x1 = s0.sp - 144#64 + 0x20#64 := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x1]
  have hez : (BitVec.ofNat 64 g.xs.length = 0#64) ↔ g.xs.length = 0 := by
    constructor
    · intro h; have := congrArg BitVec.toNat h; rw [he] at this; simpa using this
    · intro h; rw [h]
  have g2 : (s'.readReg64 .x2).toNat = (vsD g (s0.readReg64 .x2)).length := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x2]
    by_cases hz : g.xs.length = 0
    · rw [if_pos (hez.mpr hz)]; simp [vsD, hz]
    · rw [if_neg (fun h => hz (hez.mp h))]; simp [vsD, hz]
  have g3 : s'.readReg64 .x3 = s0.readReg64 .x2 + BitVec.ofNat 64 g.xs.length := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x3, rr s0 2#5]
  have g4 : s'.readReg64 .x4 = s0.readReg64 .x3 := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x4, rr s0 3#5]
  have hle' : g.xs.length ≤ g.tagBuf.length := by omega
  have g5 : (s'.readReg64 .x5).toNat = g.tagBuf.length - g.xs.length := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]
    rw [hcr.x5, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, he]; omega), he, e4]
  have g6 : s'.readReg64 .x6 = s0.readReg64 .x5 := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x6, rr s0 5#5]
  have g7 : (s'.readReg64 .x7).toNat = g.nonce.length := by
    simp only [hs', mkS_readGpr, upd_apply, reduceIte, BitVec.reduceEq]; rw [hcr.x7, ← rr s0 6#5]
    exact hnl'
  have hT : ∀ a bs, ReadInside s0 a bs (scatterRegions g) →
      ReadInside s' a bs [(g.io.out, g.io.o.length)] := fun a bs h => hRI s' F' hOut a bs h
  have n8 := AeadNoLeaksSeal.B.within_split' (within_mono' n7
    (ent_coreD (k := k) (cpu := cpu) (o := o) (s' := s') rfl rfl g0 g1 g2 g3 g4 g5 g6 g7 hp hok hle' hT))
  have n9 := AeadNoLeaksSeal.B.unwithin (Satisfies.of_eq n8 (by ac_rfl) :
    M ⊨ UserSpace.within (XL g s0) ∗
      (UserSpace.within ((sealvCoreSpec k cpu env).pre (g.ctx, vgD g (s0.readReg64 .x2), o) s' ∗ Lent env.pl) ∗
      (ExD s0 g ∗ K)))
  have n10 : M ⊨ UserSpace.within ((sealvCoreSpec k cpu env).pre (g.ctx, vgD g (s0.readReg64 .x2), o) s' ∗
      Lent env.pl) ∗ (XL g s0 ∗ ExD s0 g ∗ K) := Satisfies.of_eq n9 (by ac_rfl)
  refine call_codeOk_gen (g.ctx, vgD g (s0.readReg64 .x2), o) (sealvCore_ok k).2 hE (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fnAddr_of (by unfold bsslAeadText; decide +kernel)).symm _ hrun hal1 hC' n10
    (fun sf hret hpost => ?_) (fun sf hs hsf => ?_)
  rotate_left
  · have h' := hsf
    simp only [sealvCoreSpec, Spec.allowOomWhen] at h'
    rw [sat_pure_sep] at h'
    obtain ⟨hq, hF⟩ := h'
    rw [← hK] at hF
    exact oom_errD hq hs (sat_right (sat_right (sat_right (sat_right (sat_right (sat_right
      (sat_right (sat_right hF))))))))
  have gsp : s'.sp = s0.sp - 144#64 := rfl
  have gm : s'.mem = M := rfl
  have hfr : fr "EVP_AEAD_CTX_sealv" = 5520 := rfl
  have hpost' := hpost
  rw [show env.pl.base + 6748#64 = A env.pl 6748 from rfl, ← hs'] at hpost'
  simp only [sealvCoreSpec, Spec.allowOomWhen] at hpost'
  have v_vs : (vgD g (s0.readReg64 .x2)).vs = vsD g (s0.readReg64 .x2) := rfl
  have v_as : (vgD g (s0.readReg64 .x2)).as = [chunkOf g] := rfl
  have v_nA : (vgD g (s0.readReg64 .x2)).nonceAt = g.nonceAt := rfl
  have v_n : (vgD g (s0.readReg64 .x2)).nonce = g.nonce := rfl
  have v_tb : (vgD g (s0.readReg64 .x2)).tagBuf = g.tagBuf.drop g.xs.length := rfl
  have v_roI : (vgD g (s0.readReg64 .x2)).roI = false := rfl
  have v_roA : (vgD g (s0.readReg64 .x2)).roA = false := rfl
  simp only [g0, g1, g3, g4, g6, gsp, gm, eAv, hfr, frame, stackFrame, v_vs, v_as, v_nA, v_n, v_tb,
    v_roI, v_roA, List.length_singleton, aadPost, List.map, sepAll, arraysPre, List.flatMap_cons,
    List.flatMap_nil, List.append_nil] at hpost'
  rw [show s0.sp - 144#64 - 5520#64 = s0.sp - 5664#64 by bv_omega,
    PartA.libAfter_tr (s0 := s') (s0' := s0) (sf := sf) (sf' := sf) rfl rfl] at hpost'
  have hs : sf = mkS sf (A env.pl 7344) sf.regs.regs (s0.sp - 144#64) sf.pstate sf.mem sf.vregs.regs := by
    conv => lhs; rw [← mkS_self sf]
    rw [hret.pc, hret.sp, upd_same]
  refine Reach.congr hs.symm ?_
  have hk : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → sf.regs.regs j = r' j := by
    intro j h1 h2; rw [hret.kept j h1 h2]; exact upd_hi h1 h2
  have k19 : sf.regs.regs 19#5 = s0.readReg64 .x3 := by
    rw [hk 19#5 (by decide) (by decide), hcr.x19, rr s0 3#5]
  have kr : ∀ j : BitVec 5, 25 ≤ j.toNat → j.toNat < 29 → sf.regs.regs j = s0.regs.regs j :=
    fun j h1 h2 => by rw [hk j (by omega) (by omega), hcr.kept j h1 h2]
  rw [show argPost (chunkOf g).at_ (chunkOf g).addr (chunkOf g).bytes = argPost g.adAt g.adAddr g.ad
    from rfl] at hpost'
  generalize hBc : bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c = Bc at hpost'
  generalize hAd : argPost g.adAt g.adAddr g.ad = Ad at hpost'
  generalize hNc : argPost g.nonceAt (s0.readReg64 .x5) g.nonce = Nc at hpost'
  -- the outputs, the tag buffer and the locals
  have q1 : sf.mem ⊨ (iovecsAnyAt (vgD g (s0.readReg64 .x2)) ∗ XL g s0) ∗ (CSD s0 g ∗ ExD s0 g ∗
      (memRegion (s0.readReg64 .x2 + BitVec.ofNat 64 g.xs.length) (g.tagBuf.drop g.xs.length).length ∗
      memRegion (s0.readReg64 .x3) 8 ∗ libAfter repC env .grow o [] [] s0 sf ∗
      Bc ∗ Ad ∗ Nc ∗ memRegion (s0.sp - 5664#64) 5520 ∗ Lent env.pl ∗ K)) :=
    Satisfies.of_eq hpost' (by simp only [CSD]; ac_rfl)
  have q2 := sat_sep_mono q1 (post_vgD g _ s0 hle')
  have q3 := csD_region (Satisfies.of_eq q2 (by ac_rfl) : sf.mem ⊨ CSD s0 g ∗ ExD s0 g ∗
    (ioAny g.io ∗ memRegion (s0.readReg64 .x2) g.xs.length ∗ argPost g.xAt g.xAddr g.xs ∗
      memRegion (s0.readReg64 .x2 + BitVec.ofNat 64 g.xs.length) (g.tagBuf.drop g.xs.length).length ∗
      memRegion (s0.readReg64 .x3) 8 ∗ libAfter repC env .grow o [] [] s0 sf ∗
      Bc ∗ Ad ∗ Nc ∗ memRegion (s0.sp - 5664#64) 5520 ∗ Lent env.pl ∗ K))
  have hT0 : g.xs.length + (g.tagBuf.drop g.xs.length).length = g.tagBuf.length := by
    simp only [List.length_drop]; omega
  have hTlt : g.tagBuf.length < 2 ^ 64 := by rw [← e4]; exact (s0.regs.regs 4#5).isLt
  have q4 := AeadNoLeaksSeal.sat_merge (a := s0.readReg64 .x2)
    (b := s0.readReg64 .x2 + BitVec.ofNat 64 g.xs.length) (n := g.xs.length)
    (k := (g.tagBuf.drop g.xs.length).length) rfl (by omega) (by omega)
    (Satisfies.of_eq q3 (by ac_rfl) : sf.mem ⊨ memRegion (s0.readReg64 .x2) g.xs.length ∗
      memRegion (s0.readReg64 .x2 + BitVec.ofNat 64 g.xs.length) (g.tagBuf.drop g.xs.length).length ∗
      (ioAny g.io ∗ argPost g.xAt g.xAddr g.xs ∗ memRegion (s0.sp - 144#64) 80 ∗
      memRegion (s0.readReg64 .x3) 8 ∗ libAfter repC env .grow o [] [] s0 sf ∗
      Bc ∗ Ad ∗ Nc ∗ memRegion (s0.sp - 5664#64) 5520 ∗ Lent env.pl ∗ K))
  rw [hT0] at q4
  have hio : sf.mem ⊨ ioAny g.io ∗ (memRegion (s0.readReg64 .x2) g.tagBuf.length ∗
      argPost g.xAt g.xAddr g.xs ∗ memRegion (s0.sp - 144#64) 80 ∗
      memRegion (s0.readReg64 .x3) 8 ∗ libAfter repC env .grow o [] [] s0 sf ∗
      Bc ∗ Ad ∗ Nc ∗ memRegion (s0.sp - 5664#64) 5520 ∗ Lent env.pl ∗ K) :=
    Satisfies.of_eq q4 (by ac_rfl)
  unfold ioAny at hio
  rw [sepExists_sepConj, sat_sepExists] at hio
  obtain ⟨y, hy⟩ := hio
  rw [sepConj_assoc, sat_pure_sep] at hy
  obtain ⟨hylen, hy⟩ := hy
  rw [← hK] at hy
  by_cases h0 : (sf.regs.regs 0#5).truncate 32 = 0#32
  swap
  · obtain ⟨v, hv⟩ := AeadNoLeaksSeal.sat_cell (Satisfies.of_eq hy (by ac_rfl) :
      sf.mem ⊨ memRegion (s0.readReg64 .x3) 8 ∗ (g.io.post y ∗ memRegion (s0.readReg64 .x2) g.tagBuf.length ∗
      argPost g.xAt g.xAddr g.xs ∗ memRegion (s0.sp - 144#64) 80 ∗ libAfter repC env .grow o [] [] s0 sf ∗
      Bc ∗ Ad ∗ Nc ∗ memRegion (s0.sp - 5664#64) 5520 ∗ Lent env.pl ∗
      ((s0.sp + 8#64) ↦₆₄ g.xAddr) ∗ ((s0.sp + 24#64) ↦₆₄ g.adAddr) ∗
      ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗ SvD s0 ∗
      (s0.sp ↦₆₄ BitVec.ofNat 64 g.io.x.length) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 g.xs.length) ∗ R))
    have q5 : sf.mem ⊨ (s0.readReg64 .x3 ↦₆₄ v) ∗ SvD s0 ∗
        (memRegion (s0.sp - 144#64) 80 ∗ g.io.post y ∗ memRegion (s0.readReg64 .x2) g.tagBuf.length ∗
        argPost g.xAt g.xAddr g.xs ∗ libAfter repC env .grow o [] [] s0 sf ∗
        Bc ∗ Ad ∗ Nc ∗ memRegion (s0.sp - 5664#64) 5520 ∗ Lent env.pl ∗
        ((s0.sp + 8#64) ↦₆₄ g.xAddr) ∗ ((s0.sp + 24#64) ↦₆₄ g.adAddr) ∗
        ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗
        (s0.sp ↦₆₄ BitVec.ofNat 64 g.io.x.length) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 g.xs.length) ∗ R) :=
      Satisfies.of_eq hv (by ac_rfl)
    refine go hP hret.running hret.code S 41 _ (by rfl) (ex_cbz32 0#5 (by decide) 0x18#64) ?_
    rw [if_neg h0, A4]
    obtain ⟨eL, cL, wL⟩ := sat64_read q5
    have a19 : sf.regs.regs 19#5 + 0#64 = s0.readReg64 .x3 := by rw [k19]; bv_omega
    refine go hP hret.running hret.code S 42 _ (by rfl) (ex_ldr64_gpr 8#5 19#5 (by decide) (by decide) 0#64
      (by rw [a19]; exact cL)) ?_
    rw [A4, a19, eL]
    refine go hP hret.running hret.code S 43 _ (by rfl) (ex_movz32 0#5 (by decide) 1#16) ?_
    rw [A4]
    refine go hP hret.running hret.code S 44 _ (by rfl)
      (ex_add_shift0 8#5 8#5 24#5 (by decide) (by decide) (by decide)) ?_
    rw [A4]
    refine goC hP hret.running hret.code S 45 _ (by rfl) (ex_str64_gpr 8#5 19#5 (by decide) (by decide) 0#64
      (cw wL (by simp only [upd_apply, reduceIte, BitVec.reduceEq]; rw [← a19]))) (fun hC' => ?_)
    simp only [upd_apply, reduceIte, BitVec.reduceEq] at hC' ⊢
    rw [a19] at hC' ⊢
    rw [A4]
    refine go hP hret.running hC' S 46 _ (by rfl) (ex_b 0x34#64) ?_
    rw [Abr env.pl (7344 + 4 + 4 + 4 + 4 + 4) 7416 0x34#64 (by decide)]
    have hw := sat64_write q5 (v + sf.regs.regs 24#5)
    refine Reach.mono (epiD (scatS k cpu env) (g, o) R ((s0.readReg64 .x3 ↦₆₄ (v + sf.regs.regs 24#5)) ∗
      (memRegion (s0.sp - 144#64) 80 ∗ g.io.post y ∗ memRegion (s0.readReg64 .x2) g.tagBuf.length ∗
      argPost g.xAt g.xAddr g.xs ∗ libAfter repC env .grow o [] [] s0 sf ∗
      Bc ∗ Ad ∗ Nc ∗ memRegion (s0.sp - 5664#64) 5520 ∗ Lent env.pl ∗
      ((s0.sp + 8#64) ↦₆₄ g.xAddr) ∗ ((s0.sp + 24#64) ↦₆₄ g.adAddr) ∗
      ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗
      (s0.sp ↦₆₄ BitVec.ofNat 64 g.io.x.length) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 g.xs.length) ∗ R))
      hP hret.running hC' hal (Satisfies.of_eq hw (by ac_rfl)) (fun j h1 h2 => ?_)
      (fun j h1 h2 => hret.vkept j h1 h2) (fun sf' _ htr hs' => ?_)) (fun _ hd => outcome_of_done hd)
    · have n0 : j ≠ 0#5 := by rintro rfl; simp at h1
      have n8 : j ≠ 8#5 := by rintro rfl; simp at h1
      simp only [upd_apply, n0, n8, if_false]
      exact kr j h1 h2
    subst hBc hAd hNc
    have hs2 : sf'.mem ⊨ (s0.readReg64 .x3 ↦ₛ unpack64 (v + sf.regs.regs 24#5)) ∗
        (memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 144#64) 80 ∗ g.io.post y ∗
        memRegion (s0.readReg64 .x2) g.tagBuf.length ∗ argPost g.xAt g.xAddr g.xs ∗
        libAfter repC env .grow o [] [] s0 sf ∗ bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
        argPost g.adAt g.adAddr g.ad ∗ argPost g.nonceAt (s0.readReg64 .x5) g.nonce ∗
        memRegion (s0.sp - 5664#64) 5520 ∗ Lent env.pl ∗ wordsAt s0.sp (stk g) ∗ R) := by
      rw [← pointsTo64_eq_bytes]; exact Satisfies.of_eq hs' (by rw [stk_cells, StkR]; ac_rfl)
    have hs3 := sat_sep_mono hs2 (PartA.bytes_entails_memRegion' (s0.readReg64 .x3) 8 rfl)
    have r3 : sf'.mem ⊨ memRegion (s0.sp - 5664#64) 5520 ∗ memRegion (s0.sp - 144#64) 80 ∗
        memRegion (s0.sp - 64#64) 64 ∗ (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
        argPost g.nonceAt (s0.readReg64 .x5) g.nonce ∗ wordsAt s0.sp (stk g) ∗
        argPost g.xAt g.xAddr g.xs ∗ argPost g.adAt g.adAddr g.ad ∗ g.io.post y ∗
        memRegion (s0.readReg64 .x2) g.tagBuf.length ∗ memRegion (s0.readReg64 .x3) 8 ∗
        libAfter repC env .grow o [] [] s0 sf ∗ Lent env.pl ∗ R) := Satisfies.of_eq hs3 (by ac_rfl)
    exact post_anyD (y := y) (sm := sf) hylen htr (frame_mergeD r3)
  · obtain ⟨Rest, hs1, hj1⟩ := post_split g.io hok y hylen g.io.x.length (by omega)
    have q5 := sat_sep_mono hy hs1
    rw [sepConj_assoc] at q5
    have q6 := AeadNoLeaksSeal.sat_bytes_region g.io.x.length (by simp only [List.length_take]; omega) q5
    have q7 : sf.mem ⊨ memRegion g.io.out g.io.x.length ∗ memRegion (s0.readReg64 .x2) g.tagBuf.length ∗
        memRegion (s0.readReg64 .x3) 8 ∗ SvD s0 ∗ memRegion (s0.sp - 5664#64) 5520 ∗
        (Rest ∗ memRegion (s0.sp - 144#64) 80 ∗ argPost g.xAt g.xAddr g.xs ∗
        Bc ∗ Ad ∗ Nc ∗ libAfter repC env .grow o [] [] s0 sf ∗ Lent env.pl ∗
        ((s0.sp + 8#64) ↦₆₄ g.xAddr) ∗ ((s0.sp + 24#64) ↦₆₄ g.adAddr) ∗
        ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗
        (s0.sp ↦₆₄ BitVec.ofNat 64 g.io.x.length) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 g.xs.length) ∗ R) :=
      Satisfies.of_eq q6 (by ac_rfl)
    refine go hP hret.running hret.code S 41 _ (by rfl) (ex_cbz32 0#5 (by decide) 0x18#64) ?_
    rw [if_pos h0, Abr env.pl 7344 7368 0x18#64 (by decide)]
    refine Reach.mono (tailD (scatS k cpu env) (g, o) R _ hE hret.running hret.code hal g.io.out
      (s0.readReg64 .x2) (s0.readReg64 .x3) g.io.x.length g.tagBuf.length
      (by rw [hk 23#5 (by decide) (by decide), hcr.x23, hn'])
      (by rw [hk 22#5 (by decide) (by decide), hcr.x22, hout1])
      (by rw [hk 20#5 (by decide) (by decide), hcr.x20, e4])
      (by rw [hk 21#5 (by decide) (by decide), hcr.x21, rr s0 2#5]) k19 q7 kr
      (fun j h1 h2 => hret.vkept j h1 h2) (fun sf' _ htr hs' => ?_)) (fun _ hd => outcome_of_done hd)
    have r1 : sf'.mem ⊨ ((g.io.out ↦ₛ zeros g.io.x.length) ∗ Rest) ∗ (memRegion (s0.sp - 64#64) 64 ∗
        (s0.readReg64 .x3 ↦ₛ zeros 8) ∗ (s0.readReg64 .x2 ↦ₛ zeros g.tagBuf.length) ∗
        memRegion (s0.sp - 5664#64) 5520 ∗ memRegion (s0.sp - 144#64) 80 ∗ argPost g.xAt g.xAddr g.xs ∗
        Bc ∗ Ad ∗ Nc ∗ libAfter repC env .grow o [] [] s0 sf ∗ Lent env.pl ∗
        ((s0.sp + 8#64) ↦₆₄ g.xAddr) ∗ ((s0.sp + 24#64) ↦₆₄ g.adAddr) ∗
        ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 g.ad.length) ∗
        (s0.sp ↦₆₄ BitVec.ofNat 64 g.io.x.length) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 g.xs.length) ∗ R) :=
      Satisfies.of_eq hs' (by ac_rfl)
    have r2 := sat_sep_mono r1 (hj1 (zeros g.io.x.length) (by simp [zeros]))
    subst hBc hAd hNc
    have r2' := Satisfies.mono (sepConj_mono (PartA.bytes_entails_memRegion' (s0.readReg64 .x3) 8
      (bs := zeros 8) (by simp [zeros])) (sepConj_mono (PartA.bytes_entails_memRegion' (s0.readReg64 .x2) g.tagBuf.length
      (bs := zeros g.tagBuf.length) (by simp [zeros])) (Entails.refl _)))
      (Satisfies.of_eq r2 (by rw [stk_cells, StkR]; ac_rfl) : sf'.mem ⊨ (s0.readReg64 .x3 ↦ₛ zeros 8) ∗
        (s0.readReg64 .x2 ↦ₛ zeros g.tagBuf.length) ∗
        (g.io.post (zeros g.io.x.length ++ y.drop g.io.x.length) ∗ memRegion (s0.sp - 64#64) 64 ∗
        memRegion (s0.sp - 5664#64) 5520 ∗ memRegion (s0.sp - 144#64) 80 ∗ argPost g.xAt g.xAddr g.xs ∗
        bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ argPost g.adAt g.adAddr g.ad ∗
        argPost g.nonceAt (s0.readReg64 .x5) g.nonce ∗
        libAfter repC env .grow o [] [] s0 sf ∗ Lent env.pl ∗ wordsAt s0.sp (stk g) ∗ R))
    have r3 : sf'.mem ⊨ memRegion (s0.sp - 5664#64) 5520 ∗ memRegion (s0.sp - 144#64) 80 ∗
        memRegion (s0.sp - 64#64) 64 ∗ (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
        argPost g.nonceAt (s0.readReg64 .x5) g.nonce ∗ wordsAt s0.sp (stk g) ∗
        argPost g.xAt g.xAddr g.xs ∗ argPost g.adAt g.adAddr g.ad ∗
        g.io.post (zeros g.io.x.length ++ y.drop g.io.x.length) ∗
        memRegion (s0.readReg64 .x2) g.tagBuf.length ∗ memRegion (s0.readReg64 .x3) 8 ∗
        libAfter repC env .grow o [] [] s0 sf ∗ Lent env.pl ∗ R) :=
      Satisfies.of_eq r2' (by ac_rfl)
    exact post_anyD (y := zeros g.io.x.length ++ y.drop g.io.x.length) (sm := sf)
      (by rw [List.length_append, List.length_drop, show (zeros g.io.x.length).length = g.io.x.length from List.length_replicate]; omega)
      htr (frame_mergeD r3)

end AeadNoLeaksSeal.Seal.PartD
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal.PartD
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
open AeadNoLeaksSeal.Seal.PartC
/-! # Part D: `EVP_AEAD_CTX_seal_scatter` -/
/-- A read inside `out` stays a read inside `out` while `out` keeps its bytes. -/
theorem readInside_same {s s' : State} {out a : BitVec 64} {o bs : List (BitVec 8)} {F F' : SepProp}
    (h : s.mem ⊨ (out ↦ₛ o) ∗ F) (h' : s'.mem ⊨ (out ↦ₛ o) ∗ F')
    (hr : ReadInside s a bs [(out, o.length)]) : ReadInside s' a bs [(out, o.length)] := by
  obtain ⟨h1, h2⟩ := hr
  have hin : ∀ i, i < bs.length → InRegion out o.length (a + BitVec.ofNat 64 i) := by
    intro i hi
    obtain ⟨r, hr, hx⟩ := h2 i hi
    simp only [List.mem_singleton] at hr
    subst hr; exact hx
  exact ⟨by rw [← readBytes_transfer h h' bs.length a hin]; exact h1, h2⟩

/-- The output region lies in user space. -/
theorem io_len_lt {m : Memory} {b : IoBuf} {F : SepProp} (hok : b.Ok)
    (h : m ⊨ UserSpace.within (ioSp b) ∗ F) : b.o.length < 2 ^ 49 := by
  rw [ioSp_eq_post b hok] at h
  obtain ⟨Rest, hs, -⟩ := post_split b hok b.o rfl b.o.length (le_refl _)
  have h1 := AeadNoLeaksSeal.B.within_split' (within_mono' h hs)
  rw [List.take_length] at h1
  by_cases h0 : b.o.length = 0
  · omega
  · have := AeadNoLeaksSeal.B.rng_bytes h1 (by omega)
    unfold UserSpace.Range at this; omega

/-- A read argument lies in user space or inside the output region. -/
theorem arg_len_lt {m : Memory} {g : OneG} {s0 : State} {F : SepProp} {at_ : ArgAt} {a : BitVec 64}
    {bs : List (BitVec 8)} (h : m ⊨ UserSpace.within (argPre at_ s0 (scatterRegions g) a bs) ∗ F)
    (ho : g.io.o.length < 2 ^ 49) : bs.length < 2 ^ 49 := by
  rcases at_ with ro | _
  · by_cases h0 : bs.length = 0
    · omega
    · have := AeadNoLeaksSeal.B.rng_bytesIn (ro := ro) h (by omega)
      unfold UserSpace.Range at this; omega
  · obtain ⟨hr, -⟩ := AeadNoLeaksSeal.B.within_pure h
    have := readInside_le (L := g.io.o.length) (out := g.io.out) hr (by omega)
    omega

/-- Part D. -/
theorem scatter_pub (k : Kind) :
    publicOk "EVP_AEAD_CTX_seal_scatter" (ctxSealScatterSpec (fr "EVP_AEAD_CTX_seal_scatter") repC k) := by
  refine publicOk_of 0x1c0c (by unfold bsslAeadLib; decide +kernel) (by unfold bsslAeadText; decide +kernel)
    (by unfold bsslAeadText; decide +kernel) (codeOk_of' ?_)
  rintro cpu env ex ⟨g, o⟩ R s0 ⟨hE, hpc, hrun, -, hal, hCL⟩ hW
  obtain ⟨hp, hok, hRng, hm⟩ := entryD (k := k) (cpu := cpu) hW
  have hP := placeable hE
  refine Reach.congr (start (off := 7180) hpc).symm ?_
  rw [YD_WD] at hm
  have hm2 := AeadNoLeaksSeal.B.within_split' (Satisfies.of_eq hm (by ac_rfl) : s0.mem ⊨
    UserSpace.within (wordsAt s0.sp (stk g) ∗ WD env g o s0) ∗ (memRegion (s0.sp - 5664#64) 5664 ∗ R))
  -- the lengths
  have hWD : s0.mem ⊨ UserSpace.within (WD env g o s0) ∗
      (UserSpace.within (wordsAt s0.sp (stk g)) ∗ memRegion (s0.sp - 5664#64) 5664 ∗ R) :=
    Satisfies.of_eq hm2 (by ac_rfl)
  unfold WD at hWD
  have hio := io_len_lt hok (AeadNoLeaksSeal.B.within_split' (Satisfies.of_eq hWD (by ac_rfl) :
    s0.mem ⊨ UserSpace.within (ioSp g.io ∗ (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗
      (s0.readReg64 .x2 ↦ₛ g.tagBuf) ∗ (s0.readReg64 .x3 ↦ₛ g.lenCell) ∗
      argPre g.nonceAt s0 (scatterRegions g) (s0.readReg64 .x5) g.nonce ∗
      argPre g.xAt s0 (scatterRegions g) g.xAddr g.xs ∗
      argPre g.adAt s0 (scatterRegions g) g.adAddr g.ad ∗ libState repC env o (allocLog s0.trace) ∗ Lent env.pl)) ∗
      (UserSpace.within (wordsAt s0.sp (stk g)) ∗ memRegion (s0.sp - 5664#64) 5664 ∗ R)))
  have hxs := arg_len_lt (AeadNoLeaksSeal.B.within_split' (Satisfies.of_eq hWD (by ac_rfl) :
    s0.mem ⊨ UserSpace.within (argPre g.xAt s0 (scatterRegions g) g.xAddr g.xs ∗
      (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ ioSp g.io ∗
      (s0.readReg64 .x2 ↦ₛ g.tagBuf) ∗ (s0.readReg64 .x3 ↦ₛ g.lenCell) ∗
      argPre g.nonceAt s0 (scatterRegions g) (s0.readReg64 .x5) g.nonce ∗
      argPre g.adAt s0 (scatterRegions g) g.adAddr g.ad ∗ libState repC env o (allocLog s0.trace) ∗ Lent env.pl)) ∗
      (UserSpace.within (wordsAt s0.sp (stk g)) ∗ memRegion (s0.sp - 5664#64) 5664 ∗ R))) hio
  have hads := arg_len_lt (AeadNoLeaksSeal.B.within_split' (Satisfies.of_eq hWD (by ac_rfl) :
    s0.mem ⊨ UserSpace.within (argPre g.adAt s0 (scatterRegions g) g.adAddr g.ad ∗
      (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ ioSp g.io ∗
      (s0.readReg64 .x2 ↦ₛ g.tagBuf) ∗ (s0.readReg64 .x3 ↦ₛ g.lenCell) ∗
      argPre g.nonceAt s0 (scatterRegions g) (s0.readReg64 .x5) g.nonce ∗
      argPre g.xAt s0 (scatterRegions g) g.xAddr g.xs ∗ libState repC env o (allocLog s0.trace) ∗ Lent env.pl)) ∗
      (UserSpace.within (wordsAt s0.sp (stk g)) ∗ memRegion (s0.sp - 5664#64) 5664 ∗ R))) hio
  have hol := hp.2.2.2.2.1
  have hnl : g.io.x.length < 2 ^ 64 := by omega
  have hel : g.xs.length < 2 ^ 64 := by omega
  have hsz : g.io.x.length + g.xs.length < 2 ^ 64 := by omega
  have had : g.ad.length < 2 ^ 64 := by omega
  -- the reads inside the output region
  have hW1 := AeadNoLeaksSeal.B.unwithin hWD
  obtain ⟨F0, hOut0⟩ := sat_out hok (Satisfies.of_eq hW1 (by ac_rfl) : s0.mem ⊨ ioSp g.io ∗
    (bytesIn g.ctx.ro (s0.readReg64 .x0) g.ctx.c ∗ (s0.readReg64 .x2 ↦ₛ g.tagBuf) ∗
    (s0.readReg64 .x3 ↦ₛ g.lenCell) ∗ argPre g.nonceAt s0 (scatterRegions g) (s0.readReg64 .x5) g.nonce ∗
    argPre g.xAt s0 (scatterRegions g) g.xAddr g.xs ∗
    argPre g.adAt s0 (scatterRegions g) g.adAddr g.ad ∗ libState repC env o (allocLog s0.trace) ∗ Lent env.pl ∗
    (UserSpace.within (wordsAt s0.sp (stk g)) ∗ memRegion (s0.sp - 5664#64) 5664 ∗ R)))
  have hRI : ∀ (s' : State) (F' : SepProp), (s'.mem ⊨ (g.io.out ↦ₛ g.io.o) ∗ F') →
      ∀ a bs, ReadInside s0 a bs (scatterRegions g) → ReadInside s' a bs [(g.io.out, g.io.o.length)] :=
    fun s' F' h' a bs hr => readInside_same hOut0 h' hr
  -- the stack words and the frame
  have hm3 := AeadNoLeaksSeal.B.unwithin hm2
  rw [stk_cells] at hm3
  have hm4 := AeadNoLeaksSeal.sat_split 5520 144 (by omega) (Satisfies.of_eq hm3 (by ac_rfl) :
    s0.mem ⊨ memRegion (s0.sp - 5664#64) 5664 ∗ ((s0.sp ↦₆₄ BitVec.ofNat 64 g.io.x.length) ∗
      ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 g.xs.length) ∗ StkR g s0 ∗ UserSpace.within (WD env g o s0) ∗ R))
  rw [show s0.sp - 5664#64 + BitVec.ofNat 64 5520 = s0.sp - 144#64 by bv_omega] at hm4
  refine proD hP hrun hCL hal _ _ _ (Satisfies.of_eq hm4 (by ac_rfl : _ = memRegion (s0.sp - 144#64) 144 ∗
    (s0.sp ↦₆₄ BitVec.ofNat 64 g.io.x.length) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 g.xs.length) ∗
    (memRegion (s0.sp - 5664#64) 5520 ∗ StkR g s0 ∗ UserSpace.within (WD env g o s0) ∗ R)))
    (fun r m hr hC hm' => ?_)
  by_cases hlt : (s0.regs.regs 4#5).toNat < g.xs.length
  · exact pathErrD hE hrun hal hp hok hnl hel hlt hr hC hm'
  · exact pathCallD hE hrun hal hp hok hnl hel hsz had (by omega) hRng hRI hr hC hm'

end AeadNoLeaksSeal.Seal.PartD
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AeadNoLeaksSeal.Seal
open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog
alias scatter_pub := AeadNoLeaksSeal.Seal.PartD.scatter_pub

/-- The target. -/
theorem publicOk_seal_family_dev_dev :
    ∀ k : Kind,
      publicOk "EVP_AEAD_CTX_sealv" (ctxSealvSpec (fr "EVP_AEAD_CTX_sealv") repC k) ∧
      publicOk "EVP_AEAD_CTX_seal_scatter" (ctxSealScatterSpec (fr "EVP_AEAD_CTX_seal_scatter") repC k) ∧
      publicOk "EVP_AEAD_CTX_seal" (ctxSealSpec (fr "EVP_AEAD_CTX_seal") repC k) :=
  fun k => ⟨sealv_pub k, scatter_pub k, seal_pub k⟩

end AeadNoLeaksSeal.Seal
end
end

open AeadNoLeaksBoringssl in
theorem solution :
    ∀ k : ChachaPolyBoringsslV2.Kind,
      publicOk "EVP_AEAD_CTX_sealv" (ctxSealvSpec (fr "EVP_AEAD_CTX_sealv") repC k) ∧
      publicOk "EVP_AEAD_CTX_seal_scatter" (ctxSealScatterSpec (fr "EVP_AEAD_CTX_seal_scatter") repC k) ∧
      publicOk "EVP_AEAD_CTX_seal" (ctxSealSpec (fr "EVP_AEAD_CTX_seal") repC k) :=
  AeadNoLeaksSeal.Seal.publicOk_seal_family_dev_dev
