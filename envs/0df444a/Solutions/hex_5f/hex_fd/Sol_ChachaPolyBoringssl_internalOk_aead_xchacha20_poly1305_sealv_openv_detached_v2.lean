-- Prove2me | solution 1 for ChachaPolyBoringssl.internalOk_aead_xchacha20_poly1305_sealv_openv_detached_v2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T16:45:42.825638+00:00
-- url     : https://prove2.me/submissions/d60c121f-de60-445a-b51e-ba63ed1b116d

import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Mathlib.Data.List.Induction
import Theorems.hex_e2.hex_fa.Thm_ChachaPolyBoringssl_internalOk_chacha20_poly1305_sealv_v2
import Theorems.hex_08.hex_ab.Thm_ChachaPolyBoringssl_internalOk_chacha20_poly1305_openv_detached_v2
import Theorems.hex_15.hex_9d.Thm_ChachaPolyBoringssl_internalOkAll_CRYPTO_hchacha20_v2
import Theorems.hex_b3.hex_69.Thm_ChachaPolyBoringssl_internalOkAll_ERR_put_error_v2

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

theorem GhostValid.of_union_right {h₁ h₂ : Heap} (hv : (h₁.union h₂).GhostValid) :
    h₂.GhostValid := by
  rcases hv with ⟨b, hb⟩
  refine ⟨b, fun γ hγ k => ?_⟩
  have ⟨hau, hfu⟩ := hb γ hγ k
  dsimp [Heap.union] at hau hfu
  constructor
  · cases h1 : h₁.auth γ k with
    | none => rw [h1] at hau; exact hau
    | some _ => rw [h1] at hau; contradiction
  · cases h1 : h₁.frag γ k with
    | none => rw [h1] at hfu; exact hfu
    | some _ => rw [h1] at hfu; contradiction

theorem Matches.of_union_left {h₁ h₂ : Heap} {m : Memory}
    (hm : (h₁.union h₂).Matches m) :
    h₁.Matches m :=
  ⟨fun a c h1 => hm.1 a c (by dsimp [Heap.union]; rw [h1]),
    GhostValid.of_union_left hm.2.1,
    fun a h1 => hm.2.2 a (by dsimp [Heap.union]; rw [h1, Bool.true_or])⟩

theorem Matches.of_union_right {h₁ h₂ : Heap} {m : Memory}
    (hd : h₁.Disjoint h₂) (hm : (h₁.union h₂).Matches m) :
    h₂.Matches m := by
  refine ⟨fun a c h2 => ?_, GhostValid.of_union_right hm.2.1,
    fun a h2 => hm.2.2 a (by dsimp [Heap.union]; rw [h2, Bool.or_true])⟩
  apply hm.1 a c
  rw [union_comm_of_disjoint hd]
  dsimp [Heap.union]; rw [h2]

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

theorem placeable (h : EnvOk cpu env ex) : bsslAeadLib.Placeable env.pl := h.2.1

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
theorem ne_cmp (x y : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = decide (x ≠ y) := by
  simp only [ConditionHolds, res_eq]; simp

theorem z12 (k : Nat) (hk : k < 2 ^ 12) :
    (BitVec.ofNat 12 k).zeroExtend 64 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq; simp; omega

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

theorem sat_false {m : Memory} {F : SepProp} (h : m ⊨ ⌜False⌝ ∗ F) : False :=
  (sat_pure_sep.mp h).1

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

theorem read64_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) (j : Nat) (hj : j < 8) :
    (m.read64 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 = bs[off + j]'(by omega) := by
  rw [read64_byte _ _ _ hj, add_add_ofNat]
  exact (h (off + j) (by omega)).1

/-! ## Writing -/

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
set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2XGlue

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Fw

/-! ## One v2 step keeps the code loaded -/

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
    (hL : p.CodeLoaded s.mem) : p.CodeLoaded s'.mem := by
  induction h with
  | refl _ => exact hL
  | step h1 _ ih => exact ih (step_cl h1 _ hL)

/-! ## `UserSpace.within` -/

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

theorem within_join (P Q : SepProp) :
    UserSpace.within P ∗ UserSpace.within Q ⊢ UserSpace.within (P ∗ Q) := by
  intro h hh
  obtain ⟨h₁, h₂, hd, rfl, ⟨hp, o1⟩, ⟨hq, o2⟩⟩ := SepProp.holds_sepConj_iff.mp hh
  exact ⟨SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, hp, hq⟩, heapOk_union.mpr ⟨o1, o2⟩⟩

/-- The entailment chains that build a callee's `within` precondition piece by piece. -/
theorem within_sep_mono {A B P Q : SepProp} (ha : A ⊢ UserSpace.within P)
    (hb : B ⊢ UserSpace.within Q) : A ∗ B ⊢ UserSpace.within (P ∗ Q) :=
  Entails.trans (sepConj_mono ha hb) (within_join P Q)

theorem within_elim (P : SepProp) : UserSpace.within P ⊢ P := fun _ h => h.1

theorem within_mono {P Q : SepProp} (h : P ⊢ Q) : UserSpace.within P ⊢ UserSpace.within Q :=
  fun x hx => ⟨h x hx.1, hx.2⟩

theorem within_exists_intro {α : Type} (P : α → SepProp) (a : α) :
    UserSpace.within (P a) ⊢ UserSpace.within (∃∗ x, P x) :=
  fun x hx => ⟨SepProp.holds_sepExists_iff.mpr ⟨a, hx.1⟩, hx.2⟩

theorem pure_within (p : Prop) : (⌜p⌝ : SepProp) ⊢ UserSpace.within ⌜p⌝ := by
  intro h hh
  refine ⟨hh, ?_⟩
  rw [hh.1]; exact heapOk_empty

/-- Every heap satisfying `P` is below `2^48`. -/
def Bnd (P : SepProp) : Prop := ∀ h : Heap, P.holds h → UserSpace.HeapOk h

theorem bnd_within {P : SepProp} (hb : Bnd P) : P ⊢ UserSpace.within P := fun h hh => ⟨hh, hb h hh⟩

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

theorem Bnd_memRegion (a : BitVec 64) (n : Nat) (h : UserSpace.Range a n) : Bnd (memRegion a n) := by
  intro x hx
  have := memRegion_within a n x
    (SepProp.holds_sepConj_iff.mpr ⟨Heap.empty, x, Heap.disjoint_empty_left x,
      (Heap.union_empty_left x).symm, ⟨rfl, h⟩, hx⟩)
  exact this.2

theorem Bnd_bytes' : ∀ (bs : List (BitVec 8)) (a : BitVec 64),
    (0 < bs.length → UserSpace.Range a bs.length) → Bnd (a ↦ₛ bs)
  | [], a, _ => by
    unfold pointsToBytes; exact Bnd_emp
  | b :: bs, a, h => Bnd_bytes _ a (h (by simp))

theorem Bnd_bytesIn' (ro : Bool) (a : BitVec 64) (bs : List (BitVec 8))
    (h : 0 < bs.length → UserSpace.Range a bs.length) : Bnd (bytesIn ro a bs) := by
  unfold bytesIn; cases ro
  · exact Bnd_bytes' bs a h
  · cases bs with
    | nil => unfold pointsToBytesRO; exact Bnd_emp
    | cons b bs => exact Bnd_bytesRO _ a (h (by simp))

/-- A heap below `2^48` owning `len > 0` consecutive bytes from `base`: the bytes do not wrap and
end at or below `2^48`. -/
theorem range_of_owns' {h : Heap} {base : BitVec 64} {len : Nat} (hu : UserSpace.HeapOk h)
    (hlen : 0 < len)
    (hown : ∀ i < len, (h.phys (base + BitVec.ofNat 64 i)).isSome = true) :
    UserSpace.Range base len := by
  unfold UserSpace.Range
  have h0 := hu (base + BitVec.ofNat 64 0) (Or.inl (hown 0 hlen))
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, UserSpace.Addr] at h0
  by_contra hc
  have hi : 2 ^ 48 - base.toNat < len := by omega
  have := hu (base + BitVec.ofNat 64 (2 ^ 48 - base.toNat)) (Or.inl (hown _ hi))
  unfold UserSpace.Addr at this
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (show 2 ^ 48 - base.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show base.toNat + (2 ^ 48 - base.toNat) < 2 ^ 64 by omega)] at this
  omega

theorem bytesRO_isSome : ∀ (bs : List (BitVec 8)) (a : BitVec 64) (h : Heap), (a ↦ᵣ bs).holds h →
    ∀ i < bs.length, (h.phys (a + BitVec.ofNat 64 i)).isSome = true := by
  intro bs a h hh i hi
  rw [bytesRO_phys hh i hi]; rfl

theorem unwithin {X R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within X ∗ R) : m ⊨ X ∗ R :=
  sat_sep_mono h (within_elim X)

theorem within_split' {P Q R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within (P ∗ Q) ∗ R) :
    m ⊨ UserSpace.within P ∗ UserSpace.within Q ∗ R := by
  have := sat_sep_mono h (within_split P Q)
  exact Satisfies.of_eq this (by ac_rfl)

theorem rng_bytesRO {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (a ↦ᵣ bs) ∗ F) (hn : 0 < bs.length) :
    UserSpace.Range a bs.length := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, ⟨hp, hok⟩, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  exact range_of_owns' hok hn (bytesRO_isSome bs a h₁ hp)

theorem memRegion_range (a : BitVec 64) (n : Nat) :
    UserSpace.within (memRegion a n) ⊢ ⌜0 < n → UserSpace.Range a n⌝ ∗ memRegion a n := by
  intro h ⟨hh, hok⟩
  obtain ⟨m, hm⟩ := SepProp.holds_sepExists_iff.mp hh
  have hr : h = regionHeap a n m := hm
  refine SepProp.holds_sepConj_iff.mpr ⟨Heap.empty, h, Heap.disjoint_empty_left h,
    (Heap.union_empty_left h).symm, ⟨rfl, fun hn => ?_⟩, SepProp.holds_sepExists_iff.mpr ⟨m, hm⟩⟩
  refine range_of_owns' hok hn fun i hi => ?_
  rw [hr]
  simp only [regionHeap]
  have : InRegion a n (a + BitVec.ofNat 64 i) := by
    unfold InRegion
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact lt_of_le_of_lt (Nat.mod_le _ _) hi
  simp [this]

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

/-- The lent data of the library is below `2^48`, from `within` at an entry. -/
theorem bnd_lent {pl : Placement} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (Lent pl) ∗ F) : Bnd (Lent pl) := by
  unfold Lent at h
  have h2 := within_split' h
  have hro : Bnd (roData pl) := by
    unfold roData at *
    exact Bnd_sepAll_map _ _ _ (rng_sepAll_map _ _ _ (Satisfies.of_eq h2 rfl))
  have h3 : m ⊨ UserSpace.within (weakGot pl) ∗ (UserSpace.within (roData pl) ∗ F) :=
    Satisfies.of_eq h2 (by ac_rfl)
  unfold weakGot at h3
  have h4 := within_split' h3
  have r1 := rng_bytesRO (Satisfies.of_eq h4 rfl) (by decide)
  have h5 : m ⊨ UserSpace.within (pl.ρ "OPENSSL_memory_free" ↦ᵣ zeros 8) ∗
      (UserSpace.within (pl.ρ "OPENSSL_memory_alloc" ↦ᵣ zeros 8) ∗
        UserSpace.within (roData pl) ∗ F) := Satisfies.of_eq h4 (by ac_rfl)
  have r2 := rng_bytesRO h5 (by decide)
  unfold Lent weakGot
  exact Bnd_sep hro (Bnd_sep (Bnd_bytesRO _ _ r1) (Bnd_bytesRO _ _ r2))

/-- The affine frame: dropping the left conjunct. -/
theorem sat_drop_left {A R : SepProp} {m : Memory} (h : m ⊨ A ∗ R) : m ⊨ R := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, _, hr⟩ := SepProp.holds_sepConj_iff.mp hh
  exact ⟨h₂, hr, Heap.Matches.of_union_right hd hm⟩

/-! ## Instruction shapes of the wrappers -/

section exec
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

theorem ex_ldrb_off (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 1 = true) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read8 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_str32_xzr_sp (off : BitVec 64) (hal : (sp &&& 0b1111#64) = 0#64)
    (hw : m.canWrite (sp + off) 4 = true) :
    execInstWithSvc svc (.str .W32 .xzr (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write32 (sp + off) 0#32) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_stur64_sp (a : BitVec 5) (ha : a ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hw : m.canWrite (sp + off) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr a) (.UnscaledOffset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (sp + off) (r a)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw, ha,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_mov_wzr (d : BitVec 5) (hd : d ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) .xzr .xzr .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d 0#64) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift32, State.readReg32, hd]

end exec

end ChachaPoly2XGlue

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2XGlue

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Fw

abbrev FS : Nat := 0xdfc
abbrev FO : Nat := 0xed4

def wS : List (BitVec 32) :=
  [0xd102c3ff#32, 0xf10060ff#32, 0xa9057bfd#32, 0x910143fd#32, 0xf90033fb#32, 0xa90767fa#32,
   0xa9085ff8#32, 0xa90957f6#32, 0xa90a4ff4#32, 0x540003a1#32, 0xaa0003f3#32, 0xa94667ba#32,
   0xd10083a0#32, 0xaa0103f4#32, 0x91002261#32, 0xaa0203f5#32, 0xaa0603e2#32, 0xaa0503f6#32,
   0xaa0403f7#32, 0xaa0303f8#32, 0xaa0603fb#32, 0x94000000#32, 0xf9400b68#32, 0x3948e269#32,
   0xd10083a0#32, 0x910093e6#32, 0xaa1403e1#32, 0xaa1503e2#32, 0xaa1803e3#32, 0xaa1703e4#32,
   0xaa1603e5#32, 0x52800187#32, 0xb90027ff#32, 0xf80283e8#32, 0xa900a7f9#32, 0xf90003fa#32,
   0x94000000#32, 0x14000009#32, 0x90000003#32, 0x91000063#32, 0x528003c0#32, 0x2a1f03e1#32,
   0x52800f22#32, 0x52801e84#32, 0x94000000#32, 0x2a1f03e0#32, 0xa94a4ff4#32, 0xf94033fb#32,
   0xa94957f6#32, 0xa9485ff8#32, 0xa94767fa#32, 0xa9457bfd#32, 0x9102c3ff#32, 0xd65f03c0#32]

def wO : List (BitVec 32) :=
  [0xd10283ff#32, 0xf100609f#32, 0xa9057bfd#32, 0x910143fd#32, 0xa90667fa#32, 0xa9075ff8#32,
   0xa90857f6#32, 0xa9094ff4#32, 0x54000361#32, 0xaa0003f3#32, 0xa94563b9#32, 0xd10083a0#32,
   0xaa0103f4#32, 0x91002261#32, 0xaa0203f5#32, 0xaa0303e2#32, 0xaa0603f6#32, 0xaa0503f7#32,
   0xaa0303fa#32, 0x94000000#32, 0xf9400b48#32, 0x3948e269#32, 0xd10083a0#32, 0x910093e3#32,
   0xaa1403e1#32, 0xaa1503e2#32, 0x52800184#32, 0xaa1703e5#32, 0xaa1603e6#32, 0xb90027ff#32,
   0xf80283e8#32, 0xa900a7f8#32, 0xf90003f9#32, 0x94000000#32, 0x14000009#32, 0x90000003#32,
   0x91000063#32, 0x528003c0#32, 0x2a1f03e1#32, 0x52800f22#32, 0x52802c44#32, 0x94000000#32,
   0x2a1f03e0#32, 0xa9494ff4#32, 0xa94857f6#32, 0xa9475ff8#32, 0xa94667fa#32, 0xa9457bfd#32,
   0x910283ff#32, 0xd65f03c0#32]

theorem slS : Slice FS wS := by
  unfold Slice wS FS; decide +kernel

theorem slO : Slice FO wO := by
  unfold Slice wO FO; decide +kernel

/-- The relocated offsets of each function. -/
def LS : List Nat := [3664, 3724, 3732, 3736, 3756]
def LO : List Nat := [3872, 3928, 3936, 3940, 3960]

theorem relS : (bsslAeadText.relocs.all
    fun r => decide (r.off < FS ∨ FS + 216 ≤ r.off ∨ r.off ∈ LS)) = true := by
  unfold LS; decide +kernel

theorem relO : (bsslAeadText.relocs.all
    fun r => decide (r.off < FO ∨ FO + 200 ≤ r.off ∨ r.off ∈ LO)) = true := by
  unfold LO; decide +kernel

theorem relocAt_none' {F len off : Nat} {L : List Nat}
    (h : (bsslAeadText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off ∨ r.off ∈ L)) = true)
    (h1 : F ≤ off) (h2 : off < F + len) (h3 : off ∉ L) : bsslAeadText.relocAt? off = none := by
  unfold CodeBlock.relocAt?
  rw [List.find?_eq_none]
  intro r hr
  have := of_decide_eq_true (List.all_eq_true.mp h r hr)
  simp only [beq_iff_eq]
  intro e
  rw [e] at this
  rcases this with h4 | h4 | h4
  · omega
  · omega
  · exact h3 h4

/-- `pc` at instruction `k` of the function at `F`. -/
def A (pl : Placement) (F k : Nat) : BitVec 64 := pl.base + BitVec.ofNat 64 (F + 4 * k)

theorem A4 (pl : Placement) (F k : Nat) : A pl F k + 4#64 = A pl F (k + 1) := by
  unfold A
  rw [show F + 4 * (k + 1) = F + 4 * k + 4 by omega, BitVec.ofNat_add (F + 4 * k) 4,
    BitVec.add_assoc]

theorem Abr (pl : Placement) (F k k' : Nat) (off : BitVec 64)
    (h : BitVec.ofNat 64 (F + 4 * k) + off = BitVec.ofNat 64 (F + 4 * k')) :
    A pl F k + off = A pl F k' := by
  unfold A; rw [BitVec.add_assoc, h]

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

theorem ftg (hP : bsslAeadLib.Placeable pl) {m : Memory} (hC : (P pl ex).CodeLoaded m)
    {F len : Nat} {W : List (BitVec 32)} {L : List Nat} (S : Slice F W)
    (hR : (bsslAeadText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off ∨ r.off ∈ L)) = true)
    (hlen : 4 * W.length = len) (hF : F + len ≤ 28888) (hF4 : F % 4 = 0)
    (k : Nat) (hk : k < W.length) (hL : F + 4 * k ∉ L) (ins : Instr)
    (hd : W[k]?.bind decode = some ins) :
    (P pl ex).fetchMem m (A pl F k) = some ins := by
  have hw : W[k]? = some W[k] := List.getElem?_eq_getElem hk
  rw [hw] at hd
  exact fetch_slice hP hC S k _ hw ⟨rfl, by omega, by omega⟩
    (relocAt_none' hR (by omega) (by omega) hL) hd

/-- One instruction of a slice, any next state. -/
theorem goS (hP : bsslAeadLib.Placeable pl) {F len : Nat} {W : List (BitVec 32)} {L : List Nat}
    (S : Slice F W)
    (hR : (bsslAeadText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off ∨ r.off ∈ L)) = true)
    (hlen : 4 * W.length = len) (hF : F + len ≤ 28888) (hF4 : F % 4 = 0)
    {s0 : State} (hrun : s0.status = .Running) {m : Memory} (hC : (P pl ex).CodeLoaded m)
    {k : Nat} (hk : k < W.length) (hL : F + 4 * k ∉ L) (ins : Instr)
    (hd : W[k]?.bind decode = some ins)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} {s' : State}
    (he : execInstWithSvc (evalSvc (P pl ex).svc) ins (mkS s0 (A pl F k) r sp ps m v) = s')
    (h : Reach cpu (P pl ex) s' Q)
    (hg : Gate cpu ins := by
      exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (mkS s0 (A pl F k) r sp ps m v) Q :=
  Reach.step hrun (ftg hP hC S hR hlen hF hF4 k hk hL ins hd) he h hg

/-- The relocation of a `bl sym` at `off`. -/
def blChk (off : Nat) (sym : String) : Bool :=
  match T.relocAt? off with
  | some r => (r.kind == .call26) && (r.sym == sym) && (r.addend == 0) && (T.b2bNext? r).isNone &&
      !(T.weakRefs.contains r.sym)
  | none => false

/-- `bl sym` at `off`, for a function `sym` of the block at offset `o`. -/
theorem bl_fn (hP : bsslAeadLib.Placeable pl) {off o : Nat} {sym : String}
    (hc : blChk off sym = true) (hsym : lookup sym bsslAeadText.symbols = some o)
    (hw : T.wordAt off = 0x94000000#32)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 o)
      (upd r 30#5 (pl.base + BitVec.ofNat 64 off + 4#64)) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  unfold blChk at hc
  split at hc
  · rename_i r1 h1
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hc
    obtain ⟨⟨⟨⟨k, es⟩, ea⟩, hb⟩, hnw⟩ := hc
    have f := fetch_bl hP hCL h1 k hb hnw hw
    refine Reach.step hrun f (ex_bl _) ?_
    rw [target_symbol es ea hsym,
      show pl.base + BitVec.ofNat 64 off + (pl.base + BitVec.ofNat 64 o -
        (pl.base + BitVec.ofNat 64 off)) = pl.base + BitVec.ofNat 64 o by
        rw [BitVec.add_comm, BitVec.sub_add_cancel]]
    exact h
  · cases hc

end

/-! ## The symbols -/

theorem sym_hchacha : lookup hchachaSym bsslAeadText.symbols = some 3996 := by
  unfold hchachaSym; decide +kernel
theorem sym_glueS : lookup glueSealvSym bsslAeadText.symbols = some 232 := by
  unfold glueSealvSym; decide +kernel
theorem sym_glueO : lookup glueOpenvSym bsslAeadText.symbols = some 2080 := by
  unfold glueOpenvSym; decide +kernel
theorem sym_put : lookup "ERR_put_error" bsslAeadText.symbols = some 5308 := by
  decide +kernel
theorem sym_xS : lookup xSealvSym bsslAeadText.symbols = some FS := by
  unfold xSealvSym; decide +kernel
theorem sym_xO : lookup xOpenvSym bsslAeadText.symbols = some FO := by
  unfold xOpenvSym; decide +kernel
theorem mem_xS : xSealvSym ∈ bsslAeadText.symbols.map Prod.fst := by
  unfold xSealvSym; decide +kernel
theorem mem_xO : xOpenvSym ∈ bsslAeadText.symbols.map Prod.fst := by
  unfold xOpenvSym; decide +kernel

theorem bl_S21 : blChk 3664 hchachaSym = true := by unfold hchachaSym; decide +kernel
theorem bl_S36 : blChk 3724 glueSealvSym = true := by unfold glueSealvSym; decide +kernel
theorem bl_S44 : blChk 3756 "ERR_put_error" = true := by decide +kernel
theorem bl_O19 : blChk 3872 hchachaSym = true := by unfold hchachaSym; decide +kernel
theorem bl_O33 : blChk 3928 glueOpenvSym = true := by unfold glueOpenvSym; decide +kernel
theorem bl_O41 : blChk 3960 "ERR_put_error" = true := by decide +kernel

theorem relax_S : T.relaxableAt 3732 = true := by decide +kernel
theorem relax_O : T.relaxableAt 3936 = true := by decide +kernel

end ChachaPoly2XGlue

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2XGlue

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Fw

/-! ## Determined bytes -/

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

theorem det_within {P : SepProp} {y : BitVec 64} (h : Det P y) : Det (UserSpace.within P) y := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b, fun x hx => hb x hx.1⟩

theorem det_read {X F : SepProp} {m : Memory} {y : BitVec 64} {b : BitVec 8}
    (hb : ∀ h : Heap, X.holds h → h.phys y = some (.rw b)) (hm : m ⊨ X ∗ F) : m.read8 y = b := by
  obtain ⟨h, hh, hmt⟩ := hm
  obtain ⟨h₁, h₂, _, rfl, hx, _⟩ := SepProp.holds_sepConj_iff.mp hh
  have e : (h₁.union h₂).phys y = some (.rw b) := by simp only [Heap.union, hb h₁ hx]
  exact (hmt.1 y _ e).1

/-- Two memories satisfying `X` agree on the bytes `X` determines. -/
theorem same_read {X F0 F1 : SepProp} {m0 m1 : Memory} {y : BitVec 64} (hd : Det X y)
    (h0 : m0 ⊨ X ∗ F0) (h1 : m1 ⊨ X ∗ F1) : m0.read8 y = m1.read8 y := by
  obtain ⟨b, hb⟩ := hd
  rw [det_read hb h0, det_read hb h1]

/-- The bytes of the regions `rs` read the same in `m0` and `m1`. -/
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
    simp only [List.map_cons, sepAll_cons]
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

/-! ## Carving owned bytes out of a clause -/

/-- `X` without the bytes `a ↦ₛ bs`. -/
def Sub (X : SepProp) (a : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ⟨fun h => ∃ h1 : Heap, (a ↦ₛ bs).holds h1 ∧ h1.Disjoint h ∧ X.holds (h1.union h)⟩

theorem bytes_unique : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h h' : Heap},
    (a ↦ₛ bs).holds h → (a ↦ₛ bs).holds h' → h = h'
  | _, [], h, h', e, e' => by
    rw [pointsToBytes_nil, SepProp.holds_emp_iff] at e e'; rw [e, e']
  | a, b :: bs, _, _, e, e' => by
    obtain ⟨h1, h2, _, rfl, e1, r1⟩ := SepProp.holds_sepConj_iff.mp e
    obtain ⟨h1', h2', _, rfl, e1', r1'⟩ := SepProp.holds_sepConj_iff.mp e'
    rw [holds_pointsTo8_iff] at e1 e1'
    rw [e1, e1', bytes_unique r1 r1']

theorem uncarve (X : SepProp) (a : BitVec 64) (bs : List (BitVec 8)) :
    (a ↦ₛ bs) ∗ Sub X a bs ⊢ X := by
  intro h hh
  obtain ⟨h1', h2, _, rfl, hb', h1, hb, _, hx⟩ := SepProp.holds_sepConj_iff.mp hh
  rw [bytes_unique hb hb'] at hx
  exact hx

theorem carve {X F : SepProp} {m : Memory} {a : BitVec 64} {n : Nat} (hn : n < 2 ^ 64)
    (hfix : ∀ y, InRegion a n y → Det X y) (hs : m ⊨ X ∗ F) :
    m ⊨ (a ↦ₛ m.readBytes a n) ∗ (Sub X a (m.readBytes a n) ∗ F) := by
  obtain ⟨h, hh, hm⟩ := hs
  obtain ⟨hX, hF, hd, rfl, hx, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  let h1 : Heap := regionHeap a n m
  let h2 : Heap := { hX with phys := fun y => if InRegion a n y then none else hX.phys y }
  have eX : hX = h1.union h2 := by
    apply Heap.ext
    · funext y
      simp only [Heap.union, h1, h2, regionHeap]
      by_cases hy : InRegion a n y
      · simp only [hy, if_true]
        obtain ⟨b, hb⟩ := hfix y hy
        have e := hb hX hx
        have e' : (hX.union hF).phys y = some (.rw b) := by simp only [Heap.union, e]
        rw [e, (hm.1 y _ e').1]
      · simp only [hy, if_false]
    · funext γ k; simp only [Heap.union, h1, h2, regionHeap]
    · funext γ k; simp only [Heap.union, h1, h2, regionHeap]
    · funext y; simp only [Heap.union, h1, h2, regionHeap, Bool.false_or]
  have d12 : h1.Disjoint h2 := by
    refine Heap.Disjoint.of_phys_left rfl rfl (fun y => ?_) rfl
    by_cases hy : InRegion a n y
    · right; left; simp only [h2, hy, if_true]
    · left; simp only [h1, regionHeap, hy, if_false]
  have dX : (h1.union h2).Disjoint hF := eX ▸ hd
  obtain ⟨d13, d23⟩ := (Heap.disjoint_union_left d12).mp dX
  have d1 : h1.Disjoint (h2.union hF) := (Heap.disjoint_union_right d23).mpr ⟨d12, d13⟩
  have hb1 : (a ↦ₛ m.readBytes a n).holds h1 := regionHeap_holds_bytes n a m hn
  refine ⟨hX.union hF, SepProp.holds_sepConj_iff.mpr ⟨h1, h2.union hF, d1, ?_, hb1,
    SepProp.holds_sepConj_iff.mpr ⟨h2, hF, d23, rfl, ⟨h1, hb1, d12, eX ▸ hx⟩, hf⟩⟩, hm⟩
  rw [eX, Heap.union_assoc]

/-! ## Stack pieces -/

theorem bytes8_word (l : List (BitVec 8)) (hl : l.length = 8) : ∃ v : BitVec 64, unpack64 v = l := by
  match l, hl with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    refine ⟨b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0, ?_⟩
    simp only [unpack64, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
      interval_cases i <;> simp

theorem region_bytes (a : BitVec 64) (n : Nat) (hn : n < 2 ^ 64) :
    memRegion a n ⊢ ∃∗ bs : List (BitVec 8), ⌜bs.length = n⌝ ∗ (a ↦ₛ bs) :=
  memRegion_entails_bytes a n hn

theorem bytes_region' {a : BitVec 64} {bs : List (BitVec 8)} {n : Nat} (h : bs.length = n) :
    (a ↦ₛ bs) ⊢ memRegion a n := by
  have := bytes_entails_memRegion a bs; rwa [h] at this

theorem region_slot (a : BitVec 64) : memRegion a 8 ⊢ ∃∗ v : BitVec 64, a ↦₆₄ v := by
  intro h hh
  obtain ⟨bs, hb⟩ := region_bytes a 8 (by decide) h hh
  obtain ⟨hl, hb⟩ := pure_sepConj_holds.mp hb
  obtain ⟨v, rfl⟩ := bytes8_word bs hl
  exact ⟨v, by show (a ↦₆₄ v).holds h; rw [pointsTo64_eq_bytes]; exact hb⟩

theorem slot_region (a v : BitVec 64) : (a ↦₆₄ v) ⊢ memRegion a 8 := by
  rw [pointsTo64_eq_bytes]; exact bytes_region' (by simp)

/-- Two consecutive slots. -/
def Pr (a v w : BitVec 64) : SepProp := (a ↦₆₄ v) ∗ ((a + 8#64) ↦₆₄ w)

theorem region_pr (a : BitVec 64) : memRegion a 16 ⊢ ∃∗ v : BitVec 64, ∃∗ w : BitVec 64, Pr a v w := by
  intro h hh
  have h2 := memRegion_split a 8 8 (by decide) h hh
  obtain ⟨h₁, h₂, hd, rfl, p1, p2⟩ := SepProp.holds_sepConj_iff.mp h2
  obtain ⟨v, hv⟩ := region_slot a h₁ p1
  obtain ⟨w, hw⟩ := region_slot _ h₂ p2
  exact ⟨v, w, SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, hv, hw⟩⟩

theorem pr_region (a v w : BitVec 64) : Pr a v w ⊢ memRegion a 16 :=
  Entails.trans (sepConj_mono (slot_region a v) (slot_region _ w))
    (memRegion_merge a (a + 8#64) 8 8 rfl (by decide) (by decide))

theorem pr_write {m : Memory} {a v w : BitVec 64} {F : SepProp} (hs : m ⊨ Pr a v w ∗ F)
    (v' w' : BitVec 64) :
    m.canWrite a 8 = true ∧ m.canWrite (a + 8#64) 8 = true ∧
      ((m.write64 a v').write64 (a + 8#64) w' ⊨ Pr a v' w' ∗ F) := by
  unfold Pr at hs ⊢
  have hs1 : m ⊨ (a ↦₆₄ v) ∗ ((a + 8#64) ↦₆₄ w) ∗ F := Satisfies.of_eq hs (by ac_rfl)
  have h1 := sat64_read hs1
  have hb : m ⊨ ((a + 8#64) ↦₆₄ w) ∗ ((a ↦₆₄ v) ∗ F) := Satisfies.of_eq hs1 (by ac_rfl)
  have h2 := sat64_read hb
  have w1 := sat64_write hs1 v'
  have w1' : m.write64 a v' ⊨ ((a + 8#64) ↦₆₄ w) ∗ ((a ↦₆₄ v') ∗ F) := Satisfies.of_eq w1 (by ac_rfl)
  have w2 := sat64_write w1' w'
  exact ⟨h1.2.2, h2.2.2, Satisfies.of_eq w2 (by ac_rfl)⟩

theorem pr_write1 {m : Memory} {a v w : BitVec 64} {F : SepProp} (hs : m ⊨ Pr a v w ∗ F)
    (v' : BitVec 64) : m.canWrite a 8 = true ∧ (m.write64 a v' ⊨ Pr a v' w ∗ F) := by
  unfold Pr at hs ⊢
  have hs1 : m ⊨ (a ↦₆₄ v) ∗ ((a + 8#64) ↦₆₄ w) ∗ F := Satisfies.of_eq hs (by ac_rfl)
  have w1 := sat64_write hs1 v'
  exact ⟨(sat64_read hs1).2.2, Satisfies.of_eq w1 (by ac_rfl)⟩

theorem pr_read {m : Memory} {a v w : BitVec 64} {F : SepProp} (hs : m ⊨ Pr a v w ∗ F) :
    m.read64 a = v ∧ m.canRead a 8 = true ∧ m.read64 (a + 8#64) = w ∧
      m.canRead (a + 8#64) 8 = true := by
  unfold Pr at hs
  have hs1 : m ⊨ (a ↦₆₄ v) ∗ ((a + 8#64) ↦₆₄ w) ∗ F := Satisfies.of_eq hs (by ac_rfl)
  have hb : m ⊨ ((a + 8#64) ↦₆₄ w) ∗ ((a ↦₆₄ v) ∗ F) := Satisfies.of_eq hs1 (by ac_rfl)
  have h1 := sat64_read hs1
  have h2 := sat64_read hb
  exact ⟨h1.1, h1.2.1, h2.1, h2.2.1⟩

theorem sat_write32_zero {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (hl : bs.length = 4) :
    m.canWrite a 4 = true ∧ (m.write32 a 0#32 ⊨ (a ↦ₛ zeros 4) ∗ F) := by
  refine ⟨canWrite_of fun i hi => (sat_bytes_read hs i (by omega)).2.1, ?_⟩
  have s0 := sat_bytes_write hs 0 (by omega) 0#8
  have s1 := sat_bytes_write s0 1 (by simp; omega) 0#8
  have s2 := sat_bytes_write s1 2 (by simp; omega) 0#8
  have s3 := sat_bytes_write s2 3 (by simp; omega) 0#8
  have hz : (((bs.set 0 0#8).set 1 0#8).set 2 0#8).set 3 0#8 = zeros 4 := by
    match bs, hl with
    | [_, _, _, _], _ => rfl
  rw [hz] at s3
  have em : m.write32 a 0#32 =
      (((m.write8 (a + 0#64) 0#8).write8 (a + 1#64) 0#8).write8 (a + 2#64) 0#8).write8
        (a + 3#64) 0#8 := rfl
  rw [em]; exact s3

theorem unpack64_read {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) :
    unpack64 (m.read64 (a + BitVec.ofNat 64 off)) = (bs.drop off).take 8 := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    have h1' : i < 8 := by simpa using h1
    rw [unpack64_getElem _ i h1', read64_of h off hn i h1']
    simp

end ChachaPoly2XGlue

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2XGlue

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Fw

theorem split_at (a b : BitVec 64) (n k : Nat) (hb : b = a + BitVec.ofNat 64 n)
    (hnk : n + k < 2 ^ 64) : memRegion a (n + k) ⊢ memRegion a n ∗ memRegion b k := by
  subst hb; exact memRegion_split a n k hnk

theorem merge_at (a b : BitVec 64) (n k : Nat) (hb : b = a + BitVec.ofNat 64 n)
    (hn : n < 2 ^ 64) (hk : k < 2 ^ 64) : memRegion a n ∗ memRegion b k ⊢ memRegion a (n + k) :=
  memRegion_merge a b n k hb hn hk

/-- The saved registers of `aead_xchacha20_poly1305_sealv` above `sp1 + 0x50`. -/
def SavedS (sp1 : BitVec 64) (r : BitVec 5 → BitVec 64) (j : BitVec 64) : SepProp :=
  Pr (sp1 + 0x50#64) (r 29#5) (r 30#5) ∗ Pr (sp1 + 0x60#64) (r 27#5) j ∗
    Pr (sp1 + 0x70#64) (r 26#5) (r 25#5) ∗ Pr (sp1 + 0x80#64) (r 24#5) (r 23#5) ∗
    Pr (sp1 + 0x90#64) (r 22#5) (r 21#5) ∗ Pr (sp1 + 0xa0#64) (r 20#5) (r 19#5)

/-- The saved registers of `aead_xchacha20_poly1305_openv_detached` above `sp1 + 0x50`. -/
def SavedO (sp1 : BitVec 64) (r : BitVec 5 → BitVec 64) : SepProp :=
  Pr (sp1 + 0x50#64) (r 29#5) (r 30#5) ∗ Pr (sp1 + 0x60#64) (r 26#5) (r 25#5) ∗
    Pr (sp1 + 0x70#64) (r 24#5) (r 23#5) ∗ Pr (sp1 + 0x80#64) (r 22#5) (r 21#5) ∗
    Pr (sp1 + 0x90#64) (r 20#5) (r 19#5)

theorem savedS_region (sp1 : BitVec 64) (r : BitVec 5 → BitVec 64) (j : BitVec 64) :
    SavedS sp1 r j ⊢ memRegion (sp1 + 0x50#64) 96 := by
  unfold SavedS
  refine Entails.trans (sepConj_mono (pr_region _ _ _) (sepConj_mono (pr_region _ _ _)
    (sepConj_mono (pr_region _ _ _) (sepConj_mono (pr_region _ _ _)
    (sepConj_mono (pr_region _ _ _) (pr_region _ _ _)))))) ?_
  refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (merge_at _ _ 16 16 (by bv_omega) (by decide) (by decide)))))) ?_
  refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _)
      (merge_at _ _ 16 32 (by bv_omega) (by decide) (by decide))))) ?_
  refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (merge_at _ _ 16 48 (by bv_omega) (by decide) (by decide)))) ?_
  refine Entails.trans (sepConj_mono (Entails.refl _)
      (merge_at _ _ 16 64 (by bv_omega) (by decide) (by decide))) ?_
  exact merge_at _ _ 16 80 (by bv_omega) (by decide) (by decide)

theorem savedO_region (sp1 : BitVec 64) (r : BitVec 5 → BitVec 64) :
    SavedO sp1 r ⊢ memRegion (sp1 + 0x50#64) 80 := by
  unfold SavedO
  refine Entails.trans (sepConj_mono (pr_region _ _ _) (sepConj_mono (pr_region _ _ _)
    (sepConj_mono (pr_region _ _ _) (sepConj_mono (pr_region _ _ _) (pr_region _ _ _))))) ?_
  refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _)
      (merge_at _ _ 16 16 (by bv_omega) (by decide) (by decide))))) ?_
  refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (merge_at _ _ 16 32 (by bv_omega) (by decide) (by decide)))) ?_
  refine Entails.trans (sepConj_mono (Entails.refl _)
      (merge_at _ _ 16 48 (by bv_omega) (by decide) (by decide))) ?_
  exact merge_at _ _ 16 64 (by bv_omega) (by decide) (by decide)

/-- Six pairs of slots from 96 bytes. -/
theorem prs6 {m : Memory} {b : BitVec 64} {F : SepProp} (hs : m ⊨ memRegion b 96 ∗ F) :
    ∃ v0 w0 v1 w1 v2 w2 v3 w3 v4 w4 v5 w5 : BitVec 64,
      m ⊨ Pr b v0 w0 ∗ Pr (b + 16#64) v1 w1 ∗ Pr (b + 32#64) v2 w2 ∗ Pr (b + 48#64) v3 w3 ∗
        Pr (b + 64#64) v4 w4 ∗ Pr (b + 80#64) v5 w5 ∗ F := by
  have e1 := sat_sep_mono hs (split_at b (b + 16#64) 16 80 (by bv_omega) (by decide))
  rw [sepConj_assoc] at e1
  have e2 := sat_sep_mono e1 (region_pr b)
  rw [sepExists_sepConj, sat_sepExists] at e2; obtain ⟨v0, e2⟩ := e2
  rw [sepExists_sepConj, sat_sepExists] at e2; obtain ⟨w0, e2⟩ := e2
  have e3 : m ⊨ memRegion (b + 16#64) 80 ∗ (Pr b v0 w0 ∗ F) := Satisfies.of_eq e2 (by ac_rfl)
  have e4 := sat_sep_mono e3 (split_at (b + 16#64) (b + 32#64) 16 64 (by bv_omega) (by decide))
  rw [sepConj_assoc] at e4
  have e5 := sat_sep_mono e4 (region_pr _)
  rw [sepExists_sepConj, sat_sepExists] at e5; obtain ⟨v1, e5⟩ := e5
  rw [sepExists_sepConj, sat_sepExists] at e5; obtain ⟨w1, e5⟩ := e5
  have e6 : m ⊨ memRegion (b + 32#64) 64 ∗ (Pr (b + 16#64) v1 w1 ∗ Pr b v0 w0 ∗ F) :=
    Satisfies.of_eq e5 (by ac_rfl)
  have e7 := sat_sep_mono e6 (split_at (b + 32#64) (b + 48#64) 16 48 (by bv_omega) (by decide))
  rw [sepConj_assoc] at e7
  have e8 := sat_sep_mono e7 (region_pr _)
  rw [sepExists_sepConj, sat_sepExists] at e8; obtain ⟨v2, e8⟩ := e8
  rw [sepExists_sepConj, sat_sepExists] at e8; obtain ⟨w2, e8⟩ := e8
  have e9 : m ⊨ memRegion (b + 48#64) 48 ∗
      (Pr (b + 32#64) v2 w2 ∗ Pr (b + 16#64) v1 w1 ∗ Pr b v0 w0 ∗ F) :=
    Satisfies.of_eq e8 (by ac_rfl)
  have e10 := sat_sep_mono e9 (split_at (b + 48#64) (b + 64#64) 16 32 (by bv_omega) (by decide))
  rw [sepConj_assoc] at e10
  have e11 := sat_sep_mono e10 (region_pr _)
  rw [sepExists_sepConj, sat_sepExists] at e11; obtain ⟨v3, e11⟩ := e11
  rw [sepExists_sepConj, sat_sepExists] at e11; obtain ⟨w3, e11⟩ := e11
  have e12 : m ⊨ memRegion (b + 64#64) 32 ∗
      (Pr (b + 48#64) v3 w3 ∗ Pr (b + 32#64) v2 w2 ∗ Pr (b + 16#64) v1 w1 ∗ Pr b v0 w0 ∗ F) :=
    Satisfies.of_eq e11 (by ac_rfl)
  have e13 := sat_sep_mono e12 (split_at (b + 64#64) (b + 80#64) 16 16 (by bv_omega) (by decide))
  rw [sepConj_assoc] at e13
  have e14 := sat_sep_mono e13 (region_pr _)
  rw [sepExists_sepConj, sat_sepExists] at e14; obtain ⟨v4, e14⟩ := e14
  rw [sepExists_sepConj, sat_sepExists] at e14; obtain ⟨w4, e14⟩ := e14
  have e15 : m ⊨ memRegion (b + 80#64) 16 ∗ (Pr (b + 64#64) v4 w4 ∗
      Pr (b + 48#64) v3 w3 ∗ Pr (b + 32#64) v2 w2 ∗ Pr (b + 16#64) v1 w1 ∗ Pr b v0 w0 ∗ F) :=
    Satisfies.of_eq e14 (by ac_rfl)
  have e16 := sat_sep_mono e15 (region_pr _)
  rw [sepExists_sepConj, sat_sepExists] at e16; obtain ⟨v5, e16⟩ := e16
  rw [sepExists_sepConj, sat_sepExists] at e16; obtain ⟨w5, e16⟩ := e16
  exact ⟨v0, w0, v1, w1, v2, w2, v3, w3, v4, w4, v5, w5, Satisfies.of_eq e16 (by ac_rfl)⟩

/-- Five pairs of slots from 80 bytes. -/
theorem prs5 {m : Memory} {b : BitVec 64} {F : SepProp} (hs : m ⊨ memRegion b 80 ∗ F) :
    ∃ v0 w0 v1 w1 v2 w2 v3 w3 v4 w4 : BitVec 64,
      m ⊨ Pr b v0 w0 ∗ Pr (b + 16#64) v1 w1 ∗ Pr (b + 32#64) v2 w2 ∗ Pr (b + 48#64) v3 w3 ∗
        Pr (b + 64#64) v4 w4 ∗ F := by
  have e1 := sat_sep_mono hs (split_at b (b + 16#64) 16 64 (by bv_omega) (by decide))
  rw [sepConj_assoc] at e1
  have e2 := sat_sep_mono e1 (region_pr b)
  rw [sepExists_sepConj, sat_sepExists] at e2; obtain ⟨v0, e2⟩ := e2
  rw [sepExists_sepConj, sat_sepExists] at e2; obtain ⟨w0, e2⟩ := e2
  have e3 : m ⊨ memRegion (b + 16#64) 64 ∗ (Pr b v0 w0 ∗ F) := Satisfies.of_eq e2 (by ac_rfl)
  have e4 := sat_sep_mono e3 (split_at (b + 16#64) (b + 32#64) 16 48 (by bv_omega) (by decide))
  rw [sepConj_assoc] at e4
  have e5 := sat_sep_mono e4 (region_pr _)
  rw [sepExists_sepConj, sat_sepExists] at e5; obtain ⟨v1, e5⟩ := e5
  rw [sepExists_sepConj, sat_sepExists] at e5; obtain ⟨w1, e5⟩ := e5
  have e6 : m ⊨ memRegion (b + 32#64) 48 ∗ (Pr (b + 16#64) v1 w1 ∗ Pr b v0 w0 ∗ F) :=
    Satisfies.of_eq e5 (by ac_rfl)
  have e7 := sat_sep_mono e6 (split_at (b + 32#64) (b + 48#64) 16 32 (by bv_omega) (by decide))
  rw [sepConj_assoc] at e7
  have e8 := sat_sep_mono e7 (region_pr _)
  rw [sepExists_sepConj, sat_sepExists] at e8; obtain ⟨v2, e8⟩ := e8
  rw [sepExists_sepConj, sat_sepExists] at e8; obtain ⟨w2, e8⟩ := e8
  have e9 : m ⊨ memRegion (b + 48#64) 32 ∗
      (Pr (b + 32#64) v2 w2 ∗ Pr (b + 16#64) v1 w1 ∗ Pr b v0 w0 ∗ F) :=
    Satisfies.of_eq e8 (by ac_rfl)
  have e10 := sat_sep_mono e9 (split_at (b + 48#64) (b + 64#64) 16 16 (by bv_omega) (by decide))
  rw [sepConj_assoc] at e10
  have e11 := sat_sep_mono e10 (region_pr _)
  rw [sepExists_sepConj, sat_sepExists] at e11; obtain ⟨v3, e11⟩ := e11
  rw [sepExists_sepConj, sat_sepExists] at e11; obtain ⟨w3, e11⟩ := e11
  have e12 : m ⊨ memRegion (b + 64#64) 16 ∗
      (Pr (b + 48#64) v3 w3 ∗ Pr (b + 32#64) v2 w2 ∗ Pr (b + 16#64) v1 w1 ∗ Pr b v0 w0 ∗ F) :=
    Satisfies.of_eq e11 (by ac_rfl)
  have e13 := sat_sep_mono e12 (region_pr _)
  rw [sepExists_sepConj, sat_sepExists] at e13; obtain ⟨v4, e13⟩ := e13
  rw [sepExists_sepConj, sat_sepExists] at e13; obtain ⟨w4, e13⟩ := e13
  exact ⟨v0, w0, v1, w1, v2, w2, v3, w3, v4, w4, Satisfies.of_eq e13 (by ac_rfl)⟩

theorem sub_ofNat_add (x : BitVec 64) (L N : Nat) :
    x - BitVec.ofNat 64 (L + N) = x - BitVec.ofNat 64 N - BitVec.ofNat 64 L := by
  rw [BitVec.ofNat_add]
  generalize BitVec.ofNat 64 L = a
  generalize BitVec.ofNat 64 N = b
  bv_omega

/-- The contract frame of the wrapper (`L + N` bytes) as the callee frame (`L` bytes below `sp1`),
the 80 bytes of locals at `sp1`, and the `N - 80` bytes of saved registers. -/
theorem frame_split3 (sp0 : BitVec 64) (L N : Nat) (hN : 80 ≤ N) (hLN : L + N < 2 ^ 64) :
    memRegion (sp0 - BitVec.ofNat 64 (L + N)) (L + N) ⊢
      memRegion (sp0 - BitVec.ofNat 64 N - BitVec.ofNat 64 L) L ∗
        memRegion (sp0 - BitVec.ofNat 64 N) 80 ∗
          memRegion (sp0 - BitVec.ofNat 64 N + 0x50#64) (N - 80) := by
  have hNN : N < 2 ^ 64 := by omega
  have hLL : L < 2 ^ 64 := by omega
  refine Entails.trans (split_at _ (sp0 - BitVec.ofNat 64 N) L N ?_ hLN) ?_
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hNN, Nat.mod_eq_of_lt hLL, Nat.mod_eq_of_lt hLN]
    have := sp0.isLt
    omega
  · have e : N = 80 + (N - 80) := by omega
    have e2 : sp0 - BitVec.ofNat 64 (L + N) = sp0 - BitVec.ofNat 64 N - BitVec.ofNat 64 L :=
      sub_ofNat_add sp0 L N
    rw [e2]
    refine sepConj_mono (Entails.refl _) ?_
    rw [e]
    refine Entails.trans (split_at _ _ 80 (N - 80) rfl (by omega)) ?_
    rw [show 80 + (N - 80) - 80 = N - 80 by omega]
    exact Entails.refl _

theorem frame_merge3 (sp0 : BitVec 64) (L N : Nat) (hN : 80 ≤ N) (hLN : L + N < 2 ^ 64) :
    memRegion (sp0 - BitVec.ofNat 64 N - BitVec.ofNat 64 L) L ∗
        memRegion (sp0 - BitVec.ofNat 64 N) 80 ∗
          memRegion (sp0 - BitVec.ofNat 64 N + 0x50#64) (N - 80) ⊢
      memRegion (sp0 - BitVec.ofNat 64 (L + N)) (L + N) := by
  have hNN : N < 2 ^ 64 := by omega
  have hLL : L < 2 ^ 64 := by omega
  have e2 : sp0 - BitVec.ofNat 64 (L + N) = sp0 - BitVec.ofNat 64 N - BitVec.ofNat 64 L :=
    sub_ofNat_add sp0 L N
  rw [e2]
  refine Entails.trans (sepConj_mono (Entails.refl _)
    (merge_at _ _ 80 (N - 80) rfl (by decide) (by omega))) ?_
  rw [show 80 + (N - 80) = N by omega]
  refine merge_at _ _ L N ?_ hLL hNN
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hNN, Nat.mod_eq_of_lt hLL]
  have := sp0.isLt
  omega

end ChachaPoly2XGlue

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2XGlue

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Fw

/-! ## Bytes and words -/

theorem unpack64_eq_leN (v : BitVec 64) : unpack64 v = leN 8 v.toNat := by
  simp only [unpack64, leN, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem wordsAt_nil (a : BitVec 64) : wordsAt a [] = emp := rfl

theorem wordsAt_cons (a v : BitVec 64) (vs : List (BitVec 64)) :
    wordsAt a (v :: vs) = (a ↦₆₄ v) ∗ wordsAt (a + 8#64) vs := by
  unfold wordsAt
  rw [List.flatMap_cons, pointsToBytes_append, pointsTo64_eq_bytes, unpack64_eq_leN]
  simp [leN]

theorem wordsAt_length (vs : List (BitVec 64)) :
    (vs.flatMap fun v => leN 8 v.toNat).length = 8 * vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp [leN]; omega

theorem bytesIn_append (ro : Bool) (a : BitVec 64) (xs ys : List (BitVec 8)) :
    bytesIn ro a (xs ++ ys) = bytesIn ro a xs ∗ bytesIn ro (a + BitVec.ofNat 64 xs.length) ys := by
  unfold bytesIn; cases ro
  · exact pointsToBytes_append a xs ys
  · exact pointsToBytesRO_append a xs ys

theorem bytesIn_split (ro : Bool) (a : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (hn : n ≤ bs.length) :
    bytesIn ro a bs = bytesIn ro a (bs.take n) ∗ bytesIn ro (a + BitVec.ofNat 64 n) (bs.drop n) := by
  have := bytesIn_append ro a (bs.take n) (bs.drop n)
  rwa [List.take_append_drop, List.length_take_of_le hn] at this

theorem zext_ofNat8 (tl : Nat) (h : tl < 256) :
    ((BitVec.ofNat 8 tl).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 tl := by
  apply BitVec.eq_of_toNat_eq; simp; omega

/-! ## HChaCha20 -/

theorem qround_length (st : List (BitVec 32)) (x y z w : Nat) :
    (qround st x y z w).length = st.length := by
  unfold qround; simp

theorem innerBlock_length (st : List (BitVec 32)) : (innerBlock st).length = st.length := by
  unfold innerBlock; simp only [qround_length]

theorem foldl_inner_length (l : List Nat) (st : List (BitVec 32)) :
    (l.foldl (fun st _ => innerBlock st) st).length = st.length := by
  induction l generalizing st with
  | nil => rfl
  | cons x l ih => simp only [List.foldl_cons]; rw [ih, innerBlock_length]

theorem serialize_length (st : List (BitVec 32)) : (serialize st).length = 4 * st.length := by
  unfold serialize
  induction st with
  | nil => rfl
  | cons w st ih => simp only [List.flatMap_cons, List.length_append, ih]; simp; omega

theorem hchacha20_length (key nonce : List (BitVec 8)) : (hchacha20 key nonce).length = 32 := by
  unfold hchacha20
  simp only
  rw [serialize_length, List.length_append, List.length_take, List.length_drop,
    foldl_inner_length]
  simp [constants, leWords]

theorem xNonce_eq (nonce : List (BitVec 8)) (w : BitVec 64)
    (hw : unpack64 w = (nonce.drop 16).take 8) : zeros 4 ++ unpack64 w = xNonce nonce := by
  rw [hw]; rfl

theorem xNonce_length (nonce : List (BitVec 8)) (h : nonce.length = 24) :
    (xNonce nonce).length = 12 := by
  simp [xNonce, h]

/-! ## Errors -/

theorem packOf_30_121 (s : State) (h0 : s.readReg32 .x0 = 30#32) (h2 : s.readReg32 .x2 = 121#32) :
    packOf s = eUnsupportedNonceSize := by
  unfold packOf; rw [h0, h2]; decide

theorem sealErr_x24 (room tl total : Nat) :
    sealErr .xchacha room tl 24 total = sealErrChacha room tl 12 total := by
  simp [sealErr]

theorem sealErr_xne {room tl nl total : Nat} (h : nl ≠ 24) :
    sealErr .xchacha room tl nl total = some eUnsupportedNonceSize := by
  simp [sealErr, h]

theorem openErr_x24 (tl tagLen total : Nat) :
    openErr .xchacha tl 24 tagLen total = openErrChacha tl 12 tagLen total := by
  simp [openErr]

theorem openErr_xne {tl nl tagLen total : Nat} (h : nl ≠ 24) :
    openErr .xchacha tl nl tagLen total = some eUnsupportedNonceSize := by
  simp [openErr, h]

/-! ## Pre to post on the error paths -/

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

theorem pure_sep_drop {p : Prop} {Q : SepProp} : (⌜p⌝ ∗ Q) ⊢ Q := by
  intro h hh; exact (pure_sepConj_holds.mp hh).2

theorem ioPre_post (v : IoBuf) (hv : v.NoAlias) : v.pre ⊢ v.post v.o := by
  unfold IoBuf.pre IoBuf.post
  refine Entails.trans pure_sep_drop ?_
  cases h : v.mode with
  | inPlace => exact Entails.refl _
  | separate ro => exact Entails.refl _
  | overlap => exact absurd h hv

theorem iovecsPre_post (vs : List IoBuf) (hv : ∀ v ∈ vs, v.NoAlias) :
    iovecsPre vs ⊢ iovecsPost vs (vs.map (·.o)) := by
  unfold iovecsPre iovecsPost
  induction vs with
  | nil => exact Entails.refl _
  | cons v vs ih =>
    simp only [List.map_cons, List.zip_cons_cons, sepAll_cons]
    exact sepConj_mono (Entails.trans pure_sep_drop (ioPre_post v (hv v (by simp))))
      (ih fun w hw => hv w (by simp [hw]))

theorem iovecsPreAt_post (g : VecG) (s0 : State) (hv : ∀ v ∈ g.vs, v.NoAlias) :
    g.iovecsPreAt s0 ⊢ g.iovecsPostAt (g.vs.map (·.o)) := by
  unfold VecG.iovecsPreAt VecG.iovecsPostAt
  rcases hvs : g.vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, rest⟩⟩⟩
  · rw [hvs] at hv; exact iovecsPre_post _ hv
  · rw [hvs] at hv; exact iovecsPre_post _ hv
  · rw [hvs] at hv
    simp only [List.map_cons, List.map_nil]
    split
    · refine sepConj_mono ?_ pure_sep_drop
      have := iovecsPre_post [v0] (fun w hw => hv w (by simp at hw; simp [hw]))
      simpa [iovecsPost, sepAll] using this
    · exact iovecsPre_post _ hv
  · rw [hvs] at hv; exact iovecsPre_post _ hv

/-! ## Determined bytes of the iovecs and the tag -/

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
    simp only [List.map_cons, sepAll_cons]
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

theorem inRegion_cat' {o t p : BitVec 64} {n k : Nat} (ht : t = o + BitVec.ofNat 64 n)
    (h : InRegion o (n + k) p) : InRegion o n p ∨ InRegion t k p := by
  unfold InRegion at *
  subst ht
  by_cases h1 : (p - o).toNat < n
  · exact Or.inl h1
  · right
    have : (p - o).toNat < 2 ^ 64 := BitVec.isLt _
    have hn : n < 2 ^ 64 := by omega
    bv_omega

/-- A byte inside the second edition's `sealRegions` lies in `t` (`out_tag`) or in an iovec's output. -/
theorem mem_sealRegions {g : VecG} {t : BitVec 64 × Nat} {r : BitVec 64 × Nat} {y : BitVec 64}
    (h : r ∈ g.sealRegions t) (hy : InRegion r.1 r.2 y) :
    InRegion t.1 t.2 y ∨ ∃ v ∈ g.vs, InRegion v.out v.o.length y := by
  unfold VecG.sealRegions at h
  split at h
  · rename_i v hv
    split at h
    · rename_i hc
      simp only [List.mem_singleton] at h
      subst h
      rcases inRegion_cat' hc hy with h1 | h1
      · exact Or.inr ⟨v, by simp [hv], h1⟩
      · exact Or.inl h1
    · simp only [List.mem_singleton] at h
      subst h
      exact Or.inr ⟨v, by simp [hv], hy⟩
  · obtain ⟨v, hv, e⟩ := mem_outRegions h
    subst e
    exact Or.inr ⟨v, List.mem_of_mem_take hv, hy⟩

/-! ## The glue's ghost -/

/-- The glue's view of the wrapper's ghost: the derived nonce, owned on the stack. -/
def gX (g : VecG) (n : List (BitVec 8)) : VecG := { g with nonceAt := .own false, nonce := n }

theorem gX_anyInside {g : VecG} {n : List (BitVec 8)} (h : (gX g n).AnyInside) : g.AnyInside := by
  unfold VecG.AnyInside at *
  rcases h with h | h
  · simp [gX] at h
  · exact Or.inr h

theorem gX_sealShape {g : VecG} {n : List (BitVec 8)} (h : g.SealInsideShape) :
    (gX g n).SealInsideShape :=
  ⟨fun ha => h.1 (by rcases ha with ha | ha; exact Or.inl (gX_anyInside ha); exact Or.inr ha), h.2⟩

theorem gX_insideShape {g : VecG} {n : List (BitVec 8)} (h : g.InsideShape) :
    (gX g n).InsideShape :=
  fun ha => h (gX_anyInside ha)

end ChachaPoly2XGlue

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2XGlue

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Fw

/-- A call through a `codeOk` judgment whose contract allows other outcomes than a normal return
(`call_entry_gen`, with `UserSpace.within` on the precondition). -/
theorem call_codeOk_gen {α : Type} {cpu : V2.Cpu} {entry : Placement → BitVec 64}
    {spec : V2.Cpu → LibEnv → Spec α} (x : α)
    (hI : codeOk entry spec) {env : LibEnv} {ex : String → Option (State → State)}
    (hE : EnvOk cpu env ex)
    {sb : State} {tgt : BitVec 64} (htgt : tgt = entry env.pl)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hCL : (P env.pl ex).CodeLoaded m)
    (hpres : ∀ sf, V2.Steps V2.isa cpu (P env.pl ex) (mkS sb tgt r sp ps m v) sf →
      (P env.pl ex).CodeLoaded sf.mem)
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
    hrun hal hCL hpres (by simpa only [UserSpace.Spec.within, withData, Lent] using hpre)
    (fun sf h1 h2 => ?_) hother
  exact hcont sf h1 (Satisfies.of_eq h2 (by simp only [UserSpace.Spec.within, withData, Lent, sepConj_assoc]))

/-- A call through a `codeOkAll` judgment whose contract allows other outcomes. -/
theorem call_codeOkAll_gen {α : Type} {cpu : V2.Cpu} {entry : Placement → BitVec 64}
    {spec : V2.Cpu → LibEnv → Spec α} (x : α)
    (hI : codeOkAll entry spec) {env : LibEnv} {ex : String → Option (State → State)}
    (hE : EnvOk cpu env ex)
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
        Lent env.pl ∗ F) → Reach cpu (P env.pl ex) sf Q)
    (hother : ∀ sf : State, SubroutineOutcome (withData env.pl (spec cpu env))
      x F (mkS sb tgt r sp ps m v) sf → sf.status ≠ .Running → Q sf) :
    Reach cpu (P env.pl ex) (mkS sb tgt r sp ps m v) Q := by
  have hOk := hI cpu env ex hE
  rw [← htgt] at hOk
  refine call_entry_gen (withData env.pl (spec cpu env)) x hOk F
    hrun hal hCL hpres (by simpa only [withData, Lent] using hpre)
    (fun sf h1 h2 => ?_) hother
  exact hcont sf h1 (Satisfies.of_eq h2 (by simp only [withData, Lent, sepConj_assoc]))

/-! ## The nonce, owned for the call to `CRYPTO_hchacha20` -/

theorem bytesIn_false (a : BitVec 64) (bs : List (BitVec 8)) : bytesIn false a bs = (a ↦ₛ bs) := rfl

/-- The nonce `nonce` at `a`, owned on its own or lying inside the bytes of `X`, as owned bytes
`bytesIn ro a nonce` beside a rest `W`, which gives `X` and the nonce clause back. -/
theorem nonce_pkg {X F : SepProp} {s0 : State} {at_ : ArgAt} {rs : List (BitVec 64 × Nat)}
    {a : BitVec 64} {nonce : List (BitVec 8)} (hn : nonce.length < 2 ^ 64)
    (hX : at_ = .inside → ∀ r ∈ rs, ∀ y, InRegion r.1 r.2 y → Det X y)
    (h : s0.mem ⊨ X ∗ (argPre at_ s0 rs a nonce ∗ F)) :
    ∃ (ro : Bool) (W : SepProp), (s0.mem ⊨ bytesIn ro a nonce ∗ (W ∗ F)) ∧
      (bytesIn ro a nonce ∗ W ⊢ X ∗ argPre at_ s0 rs a nonce) := by
  cases at_ with
  | own ro =>
    refine ⟨ro, X, Satisfies.of_eq h (by simp only [argPre]; ac_rfl), ?_⟩
    exact Entails.of_eq (by simp only [argPre]; ac_rfl)
  | inside =>
    have h' : s0.mem ⊨ ⌜ReadInside s0 a nonce rs⌝ ∗ (X ∗ F) :=
      Satisfies.of_eq h (by simp only [argPre]; ac_rfl)
    obtain ⟨hp, h2⟩ := sat_pure_sep.mp h'
    have hfix : ∀ y, InRegion a nonce.length y → Det X y := by
      intro y hy
      obtain ⟨r, hr, hin⟩ := hp.2 _ hy
      rw [add_sub_toNat] at hin
      exact hX rfl r hr y hin
    have hc := carve hn hfix h2
    rw [hp.1] at hc
    refine ⟨false, Sub X a nonce ∗ ⌜ReadInside s0 a nonce rs⌝, ?_, ?_⟩
    · rw [bytesIn_false]
      have : s0.mem ⊨ ⌜ReadInside s0 a nonce rs⌝ ∗ ((a ↦ₛ nonce) ∗ Sub X a nonce ∗ F) :=
        sat_pure_sep.mpr ⟨hp, hc⟩
      exact Satisfies.of_eq this (by ac_rfl)
    · rw [bytesIn_false]
      simp only [argPre]
      rw [← sepConj_assoc]
      exact sepConj_mono (uncarve X a nonce) (Entails.refl _)

/-! ## Transport -/

theorem sameOn_of_det {X F0 F1 : SepProp} {m0 m1 : Memory} {rs : List (BitVec 64 × Nat)}
    (hd : ∀ r ∈ rs, ∀ y, InRegion r.1 r.2 y → Det X y) (h0 : m0 ⊨ X ∗ F0) (h1 : m1 ⊨ X ∗ F1) :
    SameOn m0 m1 rs :=
  fun r hr y hy => same_read (hd r hr y hy) h0 h1

theorem sameOn_sub {m0 m1 : Memory} {rs rs' : List (BitVec 64 × Nat)} (h : SameOn m0 m1 rs)
    (hs : ∀ r ∈ rs', r ∈ rs) : SameOn m0 m1 rs' :=
  fun r hr => h r (hs r hr)

/-! ## Splitting `within` -/

theorem wsplit2 (P Q : SepProp) {P' Q' : SepProp} (hp : UserSpace.within P ⊢ P')
    (hq : UserSpace.within Q ⊢ Q') : UserSpace.within (P ∗ Q) ⊢ P' ∗ Q' :=
  Entails.trans (within_split P Q) (sepConj_mono hp hq)

theorem within_exists_ent {α : Type} (P : α → SepProp) :
    UserSpace.within (∃∗ x, P x) ⊢ ∃∗ x, UserSpace.within (P x) := by
  intro h hh
  obtain ⟨x, hx⟩ := SepProp.holds_sepExists_iff.mp hh.1
  exact SepProp.holds_sepExists_iff.mpr ⟨x, hx, hh.2⟩

theorem sepExists_mono {α : Type} {P Q : α → SepProp} (h : ∀ x, P x ⊢ Q x) :
    (∃∗ x, P x) ⊢ ∃∗ x, Q x := by
  intro hp hh
  obtain ⟨x, hx⟩ := SepProp.holds_sepExists_iff.mp hh
  exact SepProp.holds_sepExists_iff.mpr ⟨x, h x _ hx⟩

theorem sat_pull_exists {α : Type} {A B C : SepProp} {P : α → SepProp} {m : Memory}
    (h : m ⊨ (A ∗ ((∃∗ x, P x) ∗ B)) ∗ C) : ∃ x, m ⊨ (A ∗ (P x ∗ B)) ∗ C := by
  have h' : m ⊨ (∃∗ x, P x) ∗ ((A ∗ B) ∗ C) := Satisfies.of_eq h (by ac_rfl)
  rw [sepExists_sepConj, sat_sepExists] at h'
  obtain ⟨x, hx⟩ := h'
  exact ⟨x, Satisfies.of_eq hx (by ac_rfl)⟩

theorem wordAt_S (k : Nat) (hk : k < wS.length) (w : BitVec 32) (hw : wS[k]? = some w)
    (off : Nat) (ho : off = FS + 4 * k) : T.wordAt off = w := by
  rw [ho, wordAt_of_slice slS k hk]
  exact Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hw)

theorem wordAt_O (k : Nat) (hk : k < wO.length) (w : BitVec 32) (hw : wO[k]? = some w)
    (off : Nat) (ho : off = FO + 4 * k) : T.wordAt off = w := by
  rw [ho, wordAt_of_slice slO k hk]
  exact Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hw)

/-! ## The stack arguments -/

theorem wordsAt_read {m : Memory} {a v : BitVec 64} {vs : List (BitVec 64)} {F : SepProp}
    (h : m ⊨ wordsAt a (v :: vs) ∗ F) : m.read64 a = v ∧ m.canRead a 8 = true := by
  rw [wordsAt_cons, sepConj_assoc] at h
  have := sat64_read h
  exact ⟨this.1, this.2.1⟩

theorem wordsAt_read2 {m : Memory} {a v w : BitVec 64} {F : SepProp}
    (h : m ⊨ wordsAt a [v, w] ∗ F) :
    m.read64 a = v ∧ m.canRead a 8 = true ∧ m.read64 (a + 8#64) = w ∧
      m.canRead (a + 8#64) 8 = true := by
  rw [wordsAt_cons, wordsAt_cons, wordsAt_nil, sepConj_emp] at h
  have := pr_read (F := F) (by unfold Pr; exact h)
  exact this

end ChachaPoly2XGlue

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2XGlue

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Fw

theorem zx12 (k : Nat) (hk : k < 2 ^ 12 := by decide) :
    (BitVec.ofNat 12 k).zeroExtend 64 = BitVec.ofNat 64 k := z12 k hk

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

theorem gS (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running) {m : Memory}
    (hC : (P pl ex).CodeLoaded m) {k : Nat} {ins : Instr}
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} {s' : State}
    (he : execInstWithSvc (evalSvc (P pl ex).svc) ins (mkS s0 (A pl FS k) r sp ps m v) = s')
    (h : Reach cpu (P pl ex) s' Q)
    (hk : k < 54 := by decide) (hL : FS + 4 * k ∉ LS := by decide)
    (hd : wS[k]?.bind decode = some ins := by decide)
    (hg : Gate cpu ins := by
      exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (mkS s0 (A pl FS k) r sp ps m v) Q :=
  goS hP slS relS rfl (by decide) (by decide) hrun hC hk hL ins hd he h hg

theorem cl_write64 {m : Memory} {a : BitVec 64} (hC : (P pl ex).CodeLoaded m)
    (h : m.canWrite a 8 = true) (w : BitVec 64) : (P pl ex).CodeLoaded (m.write64 a w) :=
  cl_of_keepRx hC (keep_write64 h w)

theorem cl_write32 {m : Memory} {a : BitVec 64} (hC : (P pl ex).CodeLoaded m)
    (h : m.canWrite a 4 = true) (w : BitVec 32) : (P pl ex).CodeLoaded (m.write32 a w) :=
  cl_of_keepRx hC (keep_write32 h w)

theorem perm_write64 (m : Memory) (a w : BitVec 64) : (m.write64 a w).perm = m.perm := by
  funext x; simp only [Memory.write64, perm_write8]

theorem canWrite_write64 (m : Memory) (a w b : BitVec 64) (n : Nat) :
    (m.write64 a w).canWrite b n = m.canWrite b n := by
  unfold Memory.canWrite; exact allPerm_congr (perm_write64 m a w) _ _ _

theorem cl_stp {m : Memory} {a b : BitVec 64} (hC : (P pl ex).CodeLoaded m)
    (h1 : m.canWrite a 8 = true) (h2 : m.canWrite b 8 = true) (v w : BitVec 64) :
    (P pl ex).CodeLoaded ((m.write64 a v).write64 b w) :=
  cl_write64 (cl_write64 hC h1 v) (by rw [canWrite_write64]; exact h2) w

/-- The prologue of `aead_xchacha20_poly1305_sealv`, up to the `b.ne`. -/
theorem proS (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {r0 : BitVec 5 → BitVec 64} {sp0 : BitVec 64} {ps0 : PState} {m0 : Memory}
    {v0 : BitVec 5 → BitVec 128} (hC : (P pl ex).CodeLoaded m0) (hal : sp0 &&& 0b1111#64 = 0#64)
    {F : SepProp} (hs : m0 ⊨ memRegion (sp0 - 176#64 + 0x50#64) 96 ∗ F) {Q : State → Prop}
    (hk : ∀ (j : BitVec 64) (m : Memory), (P pl ex).CodeLoaded m →
      (m ⊨ SavedS (sp0 - 176#64) r0 j ∗ F) →
      Reach cpu (P pl ex) (mkS s0 (A pl FS 9) (upd r0 29#5 (sp0 - 176#64 + 0x50#64))
        (sp0 - 176#64) (AddWithCarry64 (r0 7#5) (~~~(BitVec.ofNat 64 24)) true).2 m v0) Q) :
    Reach cpu (P pl ex) (mkS s0 (A pl FS 0) r0 sp0 ps0 m0 v0) Q := by
  have hal1 : (sp0 - 176#64) &&& 0b1111#64 = 0#64 := al16_sub sp0 176 (by decide) (by decide) hal
  obtain ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, h6⟩ := prs6 hs
  have e1 : sp0 - 176#64 + 0x50#64 + 16#64 = sp0 - 176#64 + 0x60#64 := by bv_omega
  have e2 : sp0 - 176#64 + 0x50#64 + 32#64 = sp0 - 176#64 + 0x70#64 := by bv_omega
  have e3 : sp0 - 176#64 + 0x50#64 + 48#64 = sp0 - 176#64 + 0x80#64 := by bv_omega
  have e4 : sp0 - 176#64 + 0x50#64 + 64#64 = sp0 - 176#64 + 0x90#64 := by bv_omega
  have e5 : sp0 - 176#64 + 0x50#64 + 80#64 = sp0 - 176#64 + 0xa0#64 := by bv_omega
  rw [e1, e2, e3, e4, e5] at h6
  generalize hsp1 : sp0 - 176#64 = sp1 at hal1 h6 hk
  -- 0: sub sp, sp, #0xb0
  refine gS hP hrun hC (ex_sub_sp 0x0b0#12) ?_
  rw [zx12 176, A4, show BitVec.ofNat 64 176 = 176#64 from rfl, hsp1]
  -- 1: cmp x7, #0x18
  refine gS hP hrun hC (ex_cmp_imm 7#5 (by decide) 0x018#12) ?_
  rw [zx12 24, A4]
  -- 2: stp x29, x30, [sp, #0x50]
  obtain ⟨w1, w2, h7⟩ := pr_write h6 (r0 29#5) (r0 30#5)
  refine gS hP hrun hC (ex_stp64_sp 29#5 30#5 (by decide) (by decide) 0x50#64 hal1 w1 w2) ?_
  have hC1 := cl_stp hC w1 w2 (r0 29#5) (r0 30#5)
  rw [A4]
  -- 3: add x29, sp, #0x50
  refine gS hP hrun hC1 (ex_add_gpr_sp 29#5 (by decide) 0x050#12) ?_
  rw [A4, zx12 80]
  -- 4: str x27, [sp, #0x60]
  have h8 : _ ⊨ Pr (sp1 + 0x60#64) a1 b1 ∗ (Pr (sp1 + 0x50#64) (r0 29#5) (r0 30#5) ∗
      Pr (sp1 + 0x70#64) a2 b2 ∗ Pr (sp1 + 0x80#64) a3 b3 ∗ Pr (sp1 + 0x90#64) a4 b4 ∗
      Pr (sp1 + 0xa0#64) a5 b5 ∗ F) := Satisfies.of_eq h7 (by ac_rfl)
  obtain ⟨w3, h9⟩ := pr_write1 h8 (r0 27#5)
  refine gS hP hrun hC1 (ex_str64_sp 27#5 (by decide) 0x60#64 hal1 w3) ?_
  have hC2 := cl_write64 hC1 w3 (r0 27#5)
  rw [A4, upd_ne _ _ (by decide : (27#5 : BitVec 5) ≠ 29#5)]
  -- 5: stp x26, x25, [sp, #0x70]
  have h10 : _ ⊨ Pr (sp1 + 0x70#64) a2 b2 ∗ (Pr (sp1 + 0x50#64) (r0 29#5) (r0 30#5) ∗
      Pr (sp1 + 0x60#64) (r0 27#5) b1 ∗ Pr (sp1 + 0x80#64) a3 b3 ∗ Pr (sp1 + 0x90#64) a4 b4 ∗
      Pr (sp1 + 0xa0#64) a5 b5 ∗ F) := Satisfies.of_eq h9 (by ac_rfl)
  obtain ⟨w4, w5, h11⟩ := pr_write h10 (r0 26#5) (r0 25#5)
  refine gS hP hrun hC2 (ex_stp64_sp 26#5 25#5 (by decide) (by decide) 0x70#64 hal1 w4 w5) ?_
  have hC3 := cl_stp hC2 w4 w5 (r0 26#5) (r0 25#5)
  rw [A4, upd_ne _ _ (by decide : (26#5 : BitVec 5) ≠ 29#5),
    upd_ne _ _ (by decide : (25#5 : BitVec 5) ≠ 29#5)]
  -- 6: stp x24, x23, [sp, #0x80]
  have h12 : _ ⊨ Pr (sp1 + 0x80#64) a3 b3 ∗ (Pr (sp1 + 0x70#64) (r0 26#5) (r0 25#5) ∗
      Pr (sp1 + 0x50#64) (r0 29#5) (r0 30#5) ∗
      Pr (sp1 + 0x60#64) (r0 27#5) b1 ∗ Pr (sp1 + 0x90#64) a4 b4 ∗
      Pr (sp1 + 0xa0#64) a5 b5 ∗ F) := Satisfies.of_eq h11 (by ac_rfl)
  obtain ⟨w6, w7, h13⟩ := pr_write h12 (r0 24#5) (r0 23#5)
  refine gS hP hrun hC3 (ex_stp64_sp 24#5 23#5 (by decide) (by decide) 0x80#64 hal1 w6 w7) ?_
  have hC4 := cl_stp hC3 w6 w7 (r0 24#5) (r0 23#5)
  rw [A4, upd_ne _ _ (by decide : (24#5 : BitVec 5) ≠ 29#5),
    upd_ne _ _ (by decide : (23#5 : BitVec 5) ≠ 29#5)]
  -- 7: stp x22, x21, [sp, #0x90]
  have h14 : _ ⊨ Pr (sp1 + 0x90#64) a4 b4 ∗ (Pr (sp1 + 0x80#64) (r0 24#5) (r0 23#5) ∗
      Pr (sp1 + 0x70#64) (r0 26#5) (r0 25#5) ∗
      Pr (sp1 + 0x50#64) (r0 29#5) (r0 30#5) ∗
      Pr (sp1 + 0x60#64) (r0 27#5) b1 ∗ Pr (sp1 + 0xa0#64) a5 b5 ∗ F) := Satisfies.of_eq h13 (by ac_rfl)
  obtain ⟨w8, w9, h15⟩ := pr_write h14 (r0 22#5) (r0 21#5)
  refine gS hP hrun hC4 (ex_stp64_sp 22#5 21#5 (by decide) (by decide) 0x90#64 hal1 w8 w9) ?_
  have hC5 := cl_stp hC4 w8 w9 (r0 22#5) (r0 21#5)
  rw [A4, upd_ne _ _ (by decide : (22#5 : BitVec 5) ≠ 29#5),
    upd_ne _ _ (by decide : (21#5 : BitVec 5) ≠ 29#5)]
  -- 8: stp x20, x19, [sp, #0xa0]
  have h16 : _ ⊨ Pr (sp1 + 0xa0#64) a5 b5 ∗ (Pr (sp1 + 0x90#64) (r0 22#5) (r0 21#5) ∗
      Pr (sp1 + 0x80#64) (r0 24#5) (r0 23#5) ∗
      Pr (sp1 + 0x70#64) (r0 26#5) (r0 25#5) ∗
      Pr (sp1 + 0x50#64) (r0 29#5) (r0 30#5) ∗
      Pr (sp1 + 0x60#64) (r0 27#5) b1 ∗ F) := Satisfies.of_eq h15 (by ac_rfl)
  obtain ⟨w10, w11, h17⟩ := pr_write h16 (r0 20#5) (r0 19#5)
  refine gS hP hrun hC5 (ex_stp64_sp 20#5 19#5 (by decide) (by decide) 0xa0#64 hal1 w10 w11) ?_
  have hC6 := cl_stp hC5 w10 w11 (r0 20#5) (r0 19#5)
  rw [A4, upd_ne _ _ (by decide : (20#5 : BitVec 5) ≠ 29#5),
    upd_ne _ _ (by decide : (19#5 : BitVec 5) ≠ 29#5)]
  exact hk b1 _ hC6 (Satisfies.of_eq h17 (by unfold SavedS; ac_rfl))

/-- The registers after an epilogue: `x19`–`x30` but `x28` restored from `r0`, `x28` and `x0` those
of `r`. -/
def Restored (r' r0 r : BitVec 5 → BitVec 64) : Prop :=
  (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat ≤ 30 → k ≠ 28#5 → r' k = r0 k) ∧ r' 28#5 = r 28#5 ∧
    r' 0#5 = r 0#5

theorem bv5_cases (k : BitVec 5) (h1 : 19 ≤ k.toNat) (h2 : k.toNat ≤ 30) :
    k = 19#5 ∨ k = 20#5 ∨ k = 21#5 ∨ k = 22#5 ∨ k = 23#5 ∨ k = 24#5 ∨ k = 25#5 ∨ k = 26#5 ∨
      k = 27#5 ∨ k = 28#5 ∨ k = 29#5 ∨ k = 30#5 := by
  have hk : k = BitVec.ofNat 5 k.toNat := by simp
  generalize k.toNat = j at hk h1 h2
  subst hk
  interval_cases j <;> simp

theorem reach_pc {s0 : State} {x : BitVec 64} {R : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} {p : Program}
    (h : R 30#5 = x) (hr : Reach cpu p (mkS s0 x R sp ps m v) Q) :
    Reach cpu p (mkS s0 (R 30#5) R sp ps m v) Q := by
  rw [h]; exact hr

/-- The epilogue of `aead_xchacha20_poly1305_sealv`, from instruction 46. -/
theorem epiS (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {r r0 : BitVec 5 → BitVec 64} {sp1 : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (hC : (P pl ex).CodeLoaded m) (hal1 : sp1 &&& 0b1111#64 = 0#64)
    {j : BitVec 64} {F : SepProp} (hs : m ⊨ SavedS sp1 r0 j ∗ F) {Q : State → Prop}
    (hk : ∀ r' : BitVec 5 → BitVec 64, Restored r' r0 r →
      Reach cpu (P pl ex) (mkS s0 (r0 30#5) r' (sp1 + 0xb0#64) ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (A pl FS 46) r sp1 ps m v) Q := by
  unfold SavedS at hs
  rw [sepConj_assoc] at hs
  have p0 := pr_read hs
  have p1 := pr_read (Satisfies.of_eq hs (by ac_rfl) : m ⊨ Pr (sp1 + 0x60#64) (r0 27#5) j ∗
    (Pr (sp1 + 0x50#64) (r0 29#5) (r0 30#5) ∗ Pr (sp1 + 0x70#64) (r0 26#5) (r0 25#5) ∗
      Pr (sp1 + 0x80#64) (r0 24#5) (r0 23#5) ∗ Pr (sp1 + 0x90#64) (r0 22#5) (r0 21#5) ∗
      Pr (sp1 + 0xa0#64) (r0 20#5) (r0 19#5) ∗ F))
  have p2 := pr_read (Satisfies.of_eq hs (by ac_rfl) : m ⊨ Pr (sp1 + 0x70#64) (r0 26#5) (r0 25#5) ∗
    (Pr (sp1 + 0x50#64) (r0 29#5) (r0 30#5) ∗ Pr (sp1 + 0x60#64) (r0 27#5) j ∗
      Pr (sp1 + 0x80#64) (r0 24#5) (r0 23#5) ∗ Pr (sp1 + 0x90#64) (r0 22#5) (r0 21#5) ∗
      Pr (sp1 + 0xa0#64) (r0 20#5) (r0 19#5) ∗ F))
  have p3 := pr_read (Satisfies.of_eq hs (by ac_rfl) : m ⊨ Pr (sp1 + 0x80#64) (r0 24#5) (r0 23#5) ∗
    (Pr (sp1 + 0x50#64) (r0 29#5) (r0 30#5) ∗ Pr (sp1 + 0x60#64) (r0 27#5) j ∗
      Pr (sp1 + 0x70#64) (r0 26#5) (r0 25#5) ∗ Pr (sp1 + 0x90#64) (r0 22#5) (r0 21#5) ∗
      Pr (sp1 + 0xa0#64) (r0 20#5) (r0 19#5) ∗ F))
  have p4 := pr_read (Satisfies.of_eq hs (by ac_rfl) : m ⊨ Pr (sp1 + 0x90#64) (r0 22#5) (r0 21#5) ∗
    (Pr (sp1 + 0x50#64) (r0 29#5) (r0 30#5) ∗ Pr (sp1 + 0x60#64) (r0 27#5) j ∗
      Pr (sp1 + 0x70#64) (r0 26#5) (r0 25#5) ∗ Pr (sp1 + 0x80#64) (r0 24#5) (r0 23#5) ∗
      Pr (sp1 + 0xa0#64) (r0 20#5) (r0 19#5) ∗ F))
  have p5 := pr_read (Satisfies.of_eq hs (by ac_rfl) : m ⊨ Pr (sp1 + 0xa0#64) (r0 20#5) (r0 19#5) ∗
    (Pr (sp1 + 0x50#64) (r0 29#5) (r0 30#5) ∗ Pr (sp1 + 0x60#64) (r0 27#5) j ∗
      Pr (sp1 + 0x70#64) (r0 26#5) (r0 25#5) ∗ Pr (sp1 + 0x80#64) (r0 24#5) (r0 23#5) ∗
      Pr (sp1 + 0x90#64) (r0 22#5) (r0 21#5) ∗ F))
  refine gS hP hrun hC (ex_ldp64_sp 20#5 19#5 (by decide) (by decide) 0xa0#64 hal1 p5.2.1 p5.2.2.2) ?_
  rw [A4, p5.1, p5.2.2.1]
  refine gS hP hrun hC (ex_ldr64_sp 27#5 (by decide) 0x60#64 hal1 p1.2.1) ?_
  rw [A4, p1.1]
  refine gS hP hrun hC (ex_ldp64_sp 22#5 21#5 (by decide) (by decide) 0x90#64 hal1 p4.2.1 p4.2.2.2) ?_
  rw [A4, p4.1, p4.2.2.1]
  refine gS hP hrun hC (ex_ldp64_sp 24#5 23#5 (by decide) (by decide) 0x80#64 hal1 p3.2.1 p3.2.2.2) ?_
  rw [A4, p3.1, p3.2.2.1]
  refine gS hP hrun hC (ex_ldp64_sp 26#5 25#5 (by decide) (by decide) 0x70#64 hal1 p2.2.1 p2.2.2.2) ?_
  rw [A4, p2.1, p2.2.2.1]
  refine gS hP hrun hC (ex_ldp64_sp 29#5 30#5 (by decide) (by decide) 0x50#64 hal1 p0.2.1 p0.2.2.2) ?_
  rw [A4, p0.1, p0.2.2.1]
  refine gS hP hrun hC (ex_add_sp 0x0b0#12) ?_
  rw [A4, zx12 176]
  refine gS hP hrun hC ex_ret ?_
  refine reach_pc ?_ (hk _ ⟨fun k h1 h2 h28 => ?_, ?_, ?_⟩)
  · simp
  · rcases bv5_cases k h1 h2 with e | e | e | e | e | e | e | e | e | e | e | e <;> subst e <;>
      first | exact absurd rfl h28 | simp
  · simp
  · simp

end

end ChachaPoly2XGlue

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2XGlue

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Fw

/-- The error path's postcondition (a nonce of other than 24 bytes). -/
theorem postS_err (Rep : LibRep) (cpu : V2.Cpu) (env : LibEnv) (c key : List (BitVec 8)) (tl : Nat)
    (roC : Bool) (g : VecG) (s0 sf : State) (av : BitVec 64) (rs : List (BitVec 64 × Nat))
    (hne : g.nonce.length ≠ 24) (hav : s0.mem.read64 s0.sp = av) (h0 : sf.readReg32 .x0 = 0#32)
    (hnoal : ∀ v ∈ g.vs, v.NoAlias) {m : Memory} {R : SepProp}
    (hm : m ⊨ libPushed Rep env g.q eUnsupportedNonceSize ∗
      memRegion (s0.sp - BitVec.ofNat 64 5440) 5440 ∗ bytesIn roC (s0.readReg64 .x0) c ∗
      wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
      UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
      UserSpace.within (g.iovecsPreAt s0) ∗ UserSpace.within (aadPre s0 rs g.as) ∗
      UserSpace.within (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗
      UserSpace.within (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗
      argPre g.nonceAt s0 rs (s0.readReg64 .x6) g.nonce ∗ Lent env.pl ∗ R) :
    m ⊨ (xSealvSpec 5440 Rep cpu env).post (c, key, tl, roC, g) s0 sf ∗ Lent env.pl ∗ R := by
  simp only [xSealvSpec, Spec.allowOomWhen]
  rw [sealErr_xne hne]
  dsimp only
  rw [hav]
  have e := sat_sep_mono (P' := ⌜sf.readReg32 .x0 = 0#32⌝ ∗ libPushed Rep env g.q eUnsupportedNonceSize)
    hm (fun h hh => pure_sepConj_holds.mpr ⟨h0, hh⟩)
  have e2 : m ⊨ (⌜sf.readReg32 .x0 = 0#32⌝ ∗ libPushed Rep env g.q eUnsupportedNonceSize) ∗
      frame s0 5440 ∗ bytesIn roC (s0.readReg64 .x0) c ∗
      wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
      arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as ∗
      g.iovecsPostAt (g.vs.map (·.o)) ∗ aadPost g.as ∗
      (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗ (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗
      argPost g.nonceAt (s0.readReg64 .x6) g.nonce ∗ Lent env.pl ∗ R :=
    Satisfies.mono (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepConj_mono (Entails.refl _)
      (sepConj_mono (Entails.refl _) (sepConj_mono (within_elim _) (sepConj_mono
      (Entails.trans (within_elim _) (iovecsPreAt_post g s0 hnoal))
      (sepConj_mono (Entails.trans (within_elim _) (aadPre_post s0 rs g.as))
      (sepConj_mono (within_elim _) (sepConj_mono (within_elim _)
      (sepConj_mono (argPre_post _ _ _ _ _) (Entails.refl _))))))))))) e
  exact Satisfies.of_eq e2 (by ac_rfl)

end ChachaPoly2XGlue

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2XGlue

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Fw

/-- `CRYPTO_hchacha20(o, k, n)`: the 32 bytes at `o` become HChaCha20 of the key and the nonce. -/
theorem hch_call (hH : internalOkAll hchachaSym (fun _ _ => hchachaSpec 48)) {cpu : V2.Cpu}
    {env : LibEnv} {ex : String → Option (State → State)} (hE : EnvOk cpu env ex)
    {sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hal : sp &&& 0b1111#64 = 0#64) (hCL : (P env.pl ex).CodeLoaded m)
    {o k n : BitVec 64} {roK roN : Bool} {key nonce : List (BitVec 8)}
    (hk : key.length = 32) (hn : nonce.length = 16)
    (h0 : r 0#5 = o) (h1 : r 1#5 = k) (h2 : r 2#5 = n)
    (hm : m ⊨ memRegion o 32 ∗ bytesIn roK k key ∗ bytesIn roN n nonce ∗
      memRegion (sp - BitVec.ofNat 64 48) 48 ∗ Lent env.pl ∗ F)
    (hcont : ∀ sf : State, Ret (P env.pl ex) r sp v sf →
      sf.mem ⊨ (o ↦ₛ hchacha20 key nonce) ∗ bytesIn roK k key ∗ bytesIn roN n nonce ∗
        memRegion (sp - BitVec.ofNat 64 48) 48 ∗ Lent env.pl ∗ F → Reach cpu (P env.pl ex) sf Q) :
    Reach cpu (P env.pl ex) (mkS sb (env.pl.base + BitVec.ofNat 64 3996) r sp ps m v) Q := by
  refine call_codeOkAll_gen (spec := fun _ _ => hchachaSpec 48) (roK, roN, key, nonce) hH.2 hE
    (fnAddr_of sym_hchacha).symm F hrun hal hCL (fun sf hs => steps_cl hs hCL) ?_ ?_ ?_
  · simp only [hchachaSpec, frame, stackFrame, mkS_sp, mkS_readGpr]
    simp only [show (0#5 : BitVec 5) ≠ 31#5 by decide, show (1#5 : BitVec 5) ≠ 31#5 by decide,
      show (2#5 : BitVec 5) ≠ 31#5 by decide, if_false, h0, h1, h2]
    rw [sepConj_assoc, sepConj_assoc, sat_pure_sep]
    exact ⟨⟨hk, hn⟩, Satisfies.of_eq hm (by ac_rfl)⟩
  · intro sf hR hs
    refine hcont sf hR ?_
    simp only [hchachaSpec, frame, stackFrame, mkS_sp, mkS_readGpr] at hs
    simp only [show (0#5 : BitVec 5) ≠ 31#5 by decide, show (1#5 : BitVec 5) ≠ 31#5 by decide,
      show (2#5 : BitVec 5) ≠ 31#5 by decide, if_false, h0, h1, h2] at hs
    exact Satisfies.of_eq hs (by ac_rfl)
  · intro sf ho hs
    rcases ho with ⟨⟨_, _, h⟩, _⟩ | ⟨_, hp⟩ | ⟨_, _, hx⟩ | ⟨_, hx⟩
    · exact absurd h hs
    · exact (sat_false hp).elim
    · exact (sat_false hx).elim
    · exact (sat_false hx).elim

/-! ## The 80 bytes of locals at `sp1` -/

theorem stack80_split (a : BitVec 64) :
    memRegion a 80 ⊢ memRegion a 8 ∗ memRegion (a + 8#64) 16 ∗ memRegion (a + 0x18#64) 12 ∗
      memRegion (a + 0x24#64) 4 ∗ memRegion (a + 0x28#64) 8 ∗ memRegion (a + 0x30#64) 32 := by
  refine Entails.trans (split_at a (a + 8#64) 8 72 (by bv_omega) (by decide))
    (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (split_at _ (a + 0x18#64) 16 56 (by bv_omega) (by decide))
    (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (split_at _ (a + 0x24#64) 12 44 (by bv_omega) (by decide))
    (sepConj_mono (Entails.refl _) ?_)
  refine Entails.trans (split_at _ (a + 0x28#64) 4 40 (by bv_omega) (by decide))
    (sepConj_mono (Entails.refl _) ?_)
  exact split_at _ (a + 0x30#64) 8 32 (by bv_omega) (by decide)

theorem stack80_merge (a : BitVec 64) :
    memRegion a 24 ∗ memRegion (a + 0x18#64) 12 ∗ memRegion (a + 0x24#64) 12 ∗
      memRegion (a + 0x30#64) 32 ⊢ memRegion a 80 := by
  refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (merge_at _ (a + 0x30#64) 12 32 (by bv_omega) (by decide) (by decide)))) ?_
  refine Entails.trans (sepConj_mono (Entails.refl _)
    (merge_at _ (a + 0x24#64) 12 44 (by bv_omega) (by decide) (by decide))) ?_
  exact merge_at a (a + 0x18#64) 24 56 (by bv_omega) (by decide) (by decide)

theorem xn_bytes (a b w : BitVec 64) (hb : b = a + 4#64) :
    (a ↦ₛ zeros 4) ∗ (b ↦₆₄ w) ⊢ (a ↦ₛ (zeros 4 ++ unpack64 w)) := by
  rw [pointsToBytes_append, pointsTo64_eq_bytes, hb]
  exact Entails.refl _

theorem words3 (a x y z : BitVec 64) : (a ↦₆₄ x) ∗ Pr (a + 8#64) y z ⊢ wordsAt a [x, y, z] := by
  rw [wordsAt_cons, wordsAt_cons, wordsAt_cons, wordsAt_nil, sepConj_emp]
  exact Entails.refl _

theorem words_region (a : BitVec 64) (vs : List (BitVec 64)) :
    wordsAt a vs ⊢ memRegion a (8 * vs.length) :=
  bytes_region' (wordsAt_length vs)

/-! ## Instruction lemmas with the values named -/

section exv
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_mov_v (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) {x : BitVec 64} (hx : r n = x) :
    execInstWithSvc svc (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr n) .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d x) sp ps m v := by
  rw [ex_mov d n hd hn, hx]

theorem ex_ldp64_gpr_v (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5)
    (off : BitVec 64) {x : BitVec 64} (hx : r n = x) (hr1 : m.canRead (x + off) 8 = true)
    (hr2 : m.canRead (x + off + 8#64) 8 = true) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.Offset (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a (m.read64 (x + off))) b (m.read64 (x + off + 8#64)))
        sp ps m v := by
  subst hx; exact ex_ldp64_gpr a b n ha hb hn off hr1 hr2

theorem ex_sub_imm_v (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12)
    {y : BitVec 64} (hy : r n - imm.zeroExtend 64 = y) :
    execInstWithSvc svc (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d y) sp ps m v := by
  rw [ex_sub_imm d n hd hn imm, hy]

theorem ex_add_imm_v (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12)
    {y : BitVec 64} (hy : r n + imm.zeroExtend 64 = y) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d y) sp ps m v := by
  rw [ex_add_imm d n hd hn imm, hy]

theorem ex_add_gpr_sp_v (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 12) {y : BitVec 64}
    (hy : sp + imm.zeroExtend 64 = y) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d y) sp ps m v := by
  rw [ex_add_gpr_sp d hd imm, hy]

theorem ex_ldr64_gpr_v (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    {x : BitVec 64} (hx : r n = x) (hr : m.canRead (x + off) 8 = true) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr a) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r a (m.read64 (x + off))) sp ps m v := by
  subst hx; exact ex_ldr64_gpr a n ha hn off hr

theorem ex_ldrb_off_v (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    {x : BitVec 64} (hx : r n = x) (hr : m.canRead (x + off) 1 = true) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read8 (x + off)).zeroExtend 64)) sp ps m v := by
  subst hx; exact ex_ldrb_off t n ht hn off hr

theorem ex_stur64_sp_v (a : BitVec 5) (ha : a ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) {x : BitVec 64} (hx : r a = x)
    (hw : m.canWrite (sp + off) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr a) (.UnscaledOffset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (sp + off) x) v := by
  rw [ex_stur64_sp a ha off hal hw, hx]

theorem ex_str64_sp_v (a : BitVec 5) (ha : a ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) {x : BitVec 64} (hx : r a = x)
    (hw : m.canWrite (sp + off) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr a) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (sp + off) x) v := by
  rw [ex_str64_sp a ha off hal hw, hx]

theorem ex_stp64_sp_v (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) {x y : BitVec 64} (hx : r a = x) (hy : r b = y)
    (hw1 : m.canWrite (sp + off) 8 = true) (hw2 : m.canWrite (sp + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 (.gpr a) (.gpr b) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps ((m.write64 (sp + off) x).write64 (sp + off + 8#64) y) v := by
  rw [ex_stp64_sp a b ha hb off hal hw1 hw2, hx, hy]

theorem ex_movz32_v (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) {y : BitVec 64}
    (hy : ((imm.zeroExtend 64).truncate 32 |>.zeroExtend 64) = y) :
    execInstWithSvc svc (.moveWide .W32 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d y) sp ps m v := by
  rw [ex_movz32 d hd imm, hy]

end exv

/-! ## The glue's ghost, projected -/

section
variable (g : VecG) (n : List (BitVec 8))
@[simp] theorem gX_vs : (gX g n).vs = g.vs := rfl
@[simp] theorem gX_as : (gX g n).as = g.as := rfl
@[simp] theorem gX_roI : (gX g n).roI = g.roI := rfl
@[simp] theorem gX_roA : (gX g n).roA = g.roA := rfl
@[simp] theorem gX_tagBuf : (gX g n).tagBuf = g.tagBuf := rfl
@[simp] theorem gX_lenCell : (gX g n).lenCell = g.lenCell := rfl
@[simp] theorem gX_q : (gX g n).q = g.q := rfl
@[simp] theorem gX_nonce : (gX g n).nonce = n := rfl
@[simp] theorem gX_nonceAt : (gX g n).nonceAt = .own false := rfl
@[simp] theorem gX_iovecsPreAt (s : State) : (gX g n).iovecsPreAt s = g.iovecsPreAt s := rfl
@[simp] theorem gX_iovecsPostAt (ys : List (List (BitVec 8))) :
    (gX g n).iovecsPostAt ys = g.iovecsPostAt ys := rfl
@[simp] theorem gX_sealRegions (t : BitVec 64 × Nat) : (gX g n).sealRegions t = g.sealRegions t := rfl
@[simp] theorem gX_Sized : (gX g n).Sized ↔ g.Sized := Iff.rfl
end

/-! ## Pieces of the locals, ranges, regions -/

theorem sat_ex_front {α : Type} {m : Memory} {P : α → SepProp} {F : SepProp}
    (h : m ⊨ (∃∗ x, P x) ∗ F) : ∃ x, m ⊨ P x ∗ F := by
  rw [sepExists_sepConj, sat_sepExists] at h; exact h

theorem stack_pieces {m : Memory} {a : BitVec 64} {F : SepProp}
    (h : m ⊨ memRegion a 8 ∗ memRegion (a + 8#64) 16 ∗ memRegion (a + 0x24#64) 4 ∗
      memRegion (a + 0x28#64) 8 ∗ F) :
    ∃ (v0 v1 v2 v3 : BitVec 64) (bs : List (BitVec 8)), bs.length = 4 ∧
      m ⊨ (a ↦₆₄ v0) ∗ Pr (a + 8#64) v1 v2 ∗ ((a + 0x24#64) ↦ₛ bs) ∗ ((a + 0x28#64) ↦₆₄ v3) ∗ F := by
  have h1 := Satisfies.mono (sepConj_mono (region_slot a) (Entails.refl _)) h
  obtain ⟨v0, h1⟩ := sat_ex_front h1
  have h2 : m ⊨ memRegion (a + 8#64) 16 ∗ ((a ↦₆₄ v0) ∗ memRegion (a + 0x24#64) 4 ∗
      memRegion (a + 0x28#64) 8 ∗ F) := Satisfies.of_eq h1 (by ac_rfl)
  have h3 := Satisfies.mono (sepConj_mono (region_pr _) (Entails.refl _)) h2
  obtain ⟨v1, h3⟩ := sat_ex_front h3
  obtain ⟨v2, h3⟩ := sat_ex_front h3
  have h4 : m ⊨ memRegion (a + 0x24#64) 4 ∗ (Pr (a + 8#64) v1 v2 ∗ (a ↦₆₄ v0) ∗
      memRegion (a + 0x28#64) 8 ∗ F) := Satisfies.of_eq h3 (by ac_rfl)
  have h5 := Satisfies.mono (sepConj_mono (region_bytes _ 4 (by decide)) (Entails.refl _)) h4
  obtain ⟨bs, h5⟩ := sat_ex_front h5
  rw [sepConj_assoc, sat_pure_sep] at h5
  obtain ⟨hl, h5⟩ := h5
  have h6 : m ⊨ memRegion (a + 0x28#64) 8 ∗ (((a + 0x24#64) ↦ₛ bs) ∗ Pr (a + 8#64) v1 v2 ∗
      (a ↦₆₄ v0) ∗ F) := Satisfies.of_eq h5 (by ac_rfl)
  have h7 := Satisfies.mono (sepConj_mono (region_slot _) (Entails.refl _)) h6
  obtain ⟨v3, h7⟩ := sat_ex_front h7
  exact ⟨v0, v1, v2, v3, bs, hl, Satisfies.of_eq h7 (by ac_rfl)⟩

theorem rng_at {b0 : BitVec 64} {n : Nat} (hrng : UserSpace.Range b0 n) (o k : Nat) (h : o + k ≤ n)
    {b : BitVec 64} (hb : b0 + BitVec.ofNat 64 o = b) : UserSpace.Range b k := by
  rw [← hb]; exact Range_add_ofNat hrng h

theorem Bnd_words (a : BitVec 64) (vs : List (BitVec 64)) (h : UserSpace.Range a (8 * vs.length)) :
    Bnd (wordsAt a vs) := by
  unfold wordsAt; exact Bnd_bytes _ _ (by rw [wordsAt_length]; exact h)

theorem outRegions_sub (g : VecG) (t : BitVec 64 × Nat) (v0 v1 : IoBuf) (he : g.vs = [v0, v1]) :
    ∀ r ∈ outRegions [v0], r ∈ g.sealRegions t := by
  intro r hr; unfold VecG.sealRegions; rw [he]; simpa [outRegions] using hr

theorem iov_tr {s0 : State} {m : Memory} {rs : List (BitVec 64 × Nat)} (g : VecG)
    (hs : SameOn s0.mem m rs) (hsub : ∀ v0 v1, g.vs = [v0, v1] → ∀ r ∈ outRegions [v0], r ∈ rs)
    {s1 : State} (hm : s1.mem = m) : g.iovecsPreAt s0 ⊢ g.iovecsPreAt s1 := by
  subst hm
  exact iovecsPreAt_tr g fun v0 v1 he => sameOn_sub hs (hsub v0 v1 he)

theorem aad_tr {s0 : State} {m : Memory} {rs : List (BitVec 64 × Nat)} (as : List AadChunk)
    (hs : SameOn s0.mem m rs) {s1 : State} (hm : s1.mem = m) : aadPre s0 rs as ⊢ aadPre s1 rs as := by
  subst hm
  exact aadPre_tr hs as

end ChachaPoly2XGlue

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2XGlue

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Fw

theorem xSubkey_length (key nonce : List (BitVec 8)) : (xSubkey key nonce).length = 32 :=
  hchacha20_length _ _

/-- The wrapper's frame of `5264 + N` bytes from the glue's frame, the locals and the saves. -/
theorem frame_ok (sp0 : BitVec 64) (N : Nat) (hN : 80 ≤ N) (h : 5264 + N < 2 ^ 64) :
    memRegion (sp0 - BitVec.ofNat 64 N - BitVec.ofNat 64 5264) 5264 ∗
      memRegion (sp0 - BitVec.ofNat 64 N) 24 ∗ memRegion (sp0 - BitVec.ofNat 64 N + 0x18#64) 12 ∗
      memRegion (sp0 - BitVec.ofNat 64 N + 0x24#64) 12 ∗
      memRegion (sp0 - BitVec.ofNat 64 N + 0x30#64) 32 ∗
      memRegion (sp0 - BitVec.ofNat 64 N + 0x50#64) (N - 80) ⊢
    memRegion (sp0 - BitVec.ofNat 64 (5264 + N)) (5264 + N) := by
  refine Entails.trans (sepConj_mono (Entails.refl _) ?_) (frame_merge3 sp0 5264 N hN h)
  have := stack80_merge (sp0 - BitVec.ofNat 64 N)
  refine Entails.trans ?_ (sepConj_mono this (Entails.refl _))
  exact Entails.of_eq (by ac_rfl)

theorem bytesF_region (a : BitVec 64) {bs : List (BitVec 8)} {n : Nat} (h : bs.length = n) :
    bytesIn false a bs ⊢ memRegion a n := by
  rw [bytesIn_false]; exact bytes_region' h

/-- The frame shuffle of `postS_ok`, the result clauses `T` untouched. -/
theorem postS_frame {m : Memory} {roC : Bool} {c key : List (BitVec 8)} {g : VecG} {s0 : State}
    {av : BitVec 64} {tl : Nat} {rs : List (BitVec 64 × Nat)} {Lt R T : SepProp}
    (hn24 : g.nonce.length = 24)
    (hm : m ⊨ (bytesIn false (s0.sp - 176#64 + 48#64) (xSubkey key g.nonce) ∗
        (wordsAt (s0.sp - 176#64) [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 tl] ∗
            arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
          aadPost g.as ∗ argPost (ArgAt.own false) (s0.sp - 176#64 + 36#64) (xNonce g.nonce) ∗
              memRegion (s0.sp - 176#64 - 5264#64) 5264 ∗ T) ∗ Lt ∗
        (memRegion (s0.sp - 176#64 + 24#64) 12 ∗ memRegion (s0.sp - 176#64 + 80#64) 96 ∗
          bytesIn roC (s0.readReg64 .x0) c ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
          argPre g.nonceAt s0 rs (s0.readReg64 .x6) g.nonce ∗ R)) :
    m ⊨ (bytesIn roC (s0.readReg64 .x0) c ∗
        (wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
          arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
          aadPost g.as ∗ argPost g.nonceAt (s0.readReg64 .x6) g.nonce ∗
            memRegion (s0.sp - 5440#64) 5440 ∗ T) ∗ Lt ∗ R := by
  have hF := frame_ok s0.sp 176 (by decide) (by decide)
  simp only [Nat.reduceAdd, Nat.reduceSub] at hF
  have e1 : m ⊨ (bytesIn false (s0.sp - 176#64 + 48#64) (xSubkey key g.nonce) ∗
      wordsAt (s0.sp - 176#64) [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 tl] ∗
      argPost (ArgAt.own false) (s0.sp - 176#64 + 36#64) (xNonce g.nonce) ∗
      memRegion (s0.sp - 176#64 - 5264#64) 5264 ∗ memRegion (s0.sp - 176#64 + 24#64) 12 ∗
      memRegion (s0.sp - 176#64 + 80#64) 96) ∗
      (argPre g.nonceAt s0 rs (s0.readReg64 .x6) g.nonce ∗ (bytesIn roC (s0.readReg64 .x0) c ∗
        (wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
          arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
          aadPost g.as ∗ T ∗ Lt ∗ R)) := Satisfies.of_eq hm (by ac_rfl)
  have hfr : bytesIn false (s0.sp - 176#64 + 48#64) (xSubkey key g.nonce) ∗
      wordsAt (s0.sp - 176#64) [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 tl] ∗
      argPost (ArgAt.own false) (s0.sp - 176#64 + 36#64) (xNonce g.nonce) ∗
      memRegion (s0.sp - 176#64 - 5264#64) 5264 ∗ memRegion (s0.sp - 176#64 + 24#64) 12 ∗
      memRegion (s0.sp - 176#64 + 80#64) 96 ⊢ memRegion (s0.sp - 5440#64) 5440 := by
    refine Entails.trans (sepConj_mono (bytesF_region (s0.sp - 176#64 + 48#64) (xSubkey_length key g.nonce))
      (sepConj_mono (words_region _ _) (sepConj_mono
        (bytesF_region (s0.sp - 176#64 + 36#64) (xNonce_length _ hn24))
      (Entails.refl _)))) ?_
    refine Entails.trans (Entails.of_eq (by ac_rfl)) hF
  have e2 := Satisfies.mono (sepConj_mono hfr (sepConj_mono (argPre_post _ _ _ _ _)
    (Entails.refl _))) e1
  exact Satisfies.of_eq e2 (by ac_rfl)

theorem postS_ok (Rep : LibRep) (cpu : V2.Cpu) (env : LibEnv) (c key : List (BitVec 8)) (tl : Nat)
    (roC : Bool) (g : VecG) (s0 s1 sfg sf : State) (av : BitVec 64) (rs : List (BitVec 64 × Nat))
    (hn24 : g.nonce.length = 24) (hav : s0.mem.read64 s0.sp = av) (hav1 : s1.mem.read64 s1.sp = av)
    (hsp1 : s1.sp = s0.sp - 176#64)
    (h0 : s1.readReg64 .x0 = s0.sp - 176#64 + 0x30#64) (h1 : s1.readReg64 .x1 = s0.readReg64 .x1)
    (h3 : s1.readReg64 .x3 = s0.readReg64 .x3) (h5 : s1.readReg64 .x5 = s0.readReg64 .x5)
    (h6 : s1.readReg64 .x6 = s0.sp - 176#64 + 0x24#64)
    (hr0 : sf.readReg32 .x0 = sfg.readReg32 .x0)
    {m : Memory} {R : SepProp}
    (hm : m ⊨ (gSealvSpec 5264 Rep cpu env).post
        (xSubkey key g.nonce, false, tl, gX g (xNonce g.nonce)) s1 sfg ∗ Lent env.pl ∗
      (memRegion (s0.sp - 176#64 + 0x18#64) 12 ∗ memRegion (s0.sp - 176#64 + 0x50#64) 96 ∗
        bytesIn roC (s0.readReg64 .x0) c ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
        argPre g.nonceAt s0 rs (s0.readReg64 .x6) g.nonce ∗ R)) :
    m ⊨ (xSealvSpec 5440 Rep cpu env).post (c, key, tl, roC, g) s0 sf ∗ Lent env.pl ∗ R := by
  simp only [gSealvSpec, xSealvSpec, Spec.allowOomWhen, frame, stackFrame, gX_vs, gX_as, gX_roI,
    gX_roA, gX_tagBuf, gX_lenCell, gX_q, gX_nonce, gX_nonceAt, gX_iovecsPostAt, xaeadEncrypt,
    aeadEncrypt] at hm ⊢
  rw [h0, h1, h3, h5, h6, hav1, hsp1, xNonce_length _ hn24] at hm
  rw [hav, hn24, sealErr_x24, hr0]
  exact postS_frame hn24 hm

end ChachaPoly2XGlue

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2XGlue

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Fw

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

theorem gO (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running) {m : Memory}
    (hC : (P pl ex).CodeLoaded m) {k : Nat} {ins : Instr}
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} {s' : State}
    (he : execInstWithSvc (evalSvc (P pl ex).svc) ins (mkS s0 (A pl FO k) r sp ps m v) = s')
    (h : Reach cpu (P pl ex) s' Q)
    (hk : k < 50 := by decide) (hL : FO + 4 * k ∉ LO := by decide)
    (hd : wO[k]?.bind decode = some ins := by decide)
    (hg : Gate cpu ins := by
      exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (mkS s0 (A pl FO k) r sp ps m v) Q :=
  goS hP slO relO rfl (by decide) (by decide) hrun hC hk hL ins hd he h hg

/-- The prologue of `aead_xchacha20_poly1305_openv_detached`, up to the `b.ne`. -/
theorem proO (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {r0 : BitVec 5 → BitVec 64} {sp0 : BitVec 64} {ps0 : PState} {m0 : Memory}
    {v0 : BitVec 5 → BitVec 128} (hC : (P pl ex).CodeLoaded m0) (hal : sp0 &&& 0b1111#64 = 0#64)
    {F : SepProp} (hs : m0 ⊨ memRegion (sp0 - 160#64 + 0x50#64) 80 ∗ F) {Q : State → Prop}
    (hk : ∀ (m : Memory), (P pl ex).CodeLoaded m →
      (m ⊨ SavedO (sp0 - 160#64) r0 ∗ F) →
      Reach cpu (P pl ex) (mkS s0 (A pl FO 8) (upd r0 29#5 (sp0 - 160#64 + 0x50#64))
        (sp0 - 160#64) (AddWithCarry64 (r0 4#5) (~~~(BitVec.ofNat 64 24)) true).2 m v0) Q) :
    Reach cpu (P pl ex) (mkS s0 (A pl FO 0) r0 sp0 ps0 m0 v0) Q := by
  have hal1 : (sp0 - 160#64) &&& 0b1111#64 = 0#64 := al16_sub sp0 160 (by decide) (by decide) hal
  obtain ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, h6⟩ := prs5 hs
  have e1 : sp0 - 160#64 + 0x50#64 + 16#64 = sp0 - 160#64 + 0x60#64 := by bv_omega
  have e2 : sp0 - 160#64 + 0x50#64 + 32#64 = sp0 - 160#64 + 0x70#64 := by bv_omega
  have e3 : sp0 - 160#64 + 0x50#64 + 48#64 = sp0 - 160#64 + 0x80#64 := by bv_omega
  have e4 : sp0 - 160#64 + 0x50#64 + 64#64 = sp0 - 160#64 + 0x90#64 := by bv_omega
  rw [e1, e2, e3, e4] at h6
  generalize hsp1 : sp0 - 160#64 = sp1 at hal1 h6 hk
  -- 0: sub sp, sp, #0xa0
  refine gO hP hrun hC (ex_sub_sp 0x0a0#12) ?_
  rw [zx12 160, A4, show BitVec.ofNat 64 160 = 160#64 from rfl, hsp1]
  -- 1: cmp x4, #0x18
  refine gO hP hrun hC (ex_cmp_imm 4#5 (by decide) 0x018#12) ?_
  rw [zx12 24, A4]
  -- 2: stp x29, x30, [sp, #0x50]
  obtain ⟨w1, w2, h7⟩ := pr_write h6 (r0 29#5) (r0 30#5)
  refine gO hP hrun hC (ex_stp64_sp 29#5 30#5 (by decide) (by decide) 0x50#64 hal1 w1 w2) ?_
  have hC1 := cl_stp hC w1 w2 (r0 29#5) (r0 30#5)
  rw [A4]
  -- 3: add x29, sp, #0x50
  refine gO hP hrun hC1 (ex_add_gpr_sp 29#5 (by decide) 0x050#12) ?_
  rw [A4, zx12 80]
  -- 4: stp x26, x25, [sp, #0x60]
  have h8 : _ ⊨ Pr (sp1 + 0x60#64) a1 b1 ∗ (Pr (sp1 + 0x50#64) (r0 29#5) (r0 30#5) ∗
      Pr (sp1 + 0x70#64) a2 b2 ∗ Pr (sp1 + 0x80#64) a3 b3 ∗ Pr (sp1 + 0x90#64) a4 b4 ∗ F) :=
    Satisfies.of_eq h7 (by ac_rfl)
  obtain ⟨w3, w4, h9⟩ := pr_write h8 (r0 26#5) (r0 25#5)
  refine gO hP hrun hC1 (ex_stp64_sp 26#5 25#5 (by decide) (by decide) 0x60#64 hal1 w3 w4) ?_
  have hC2 := cl_stp hC1 w3 w4 (r0 26#5) (r0 25#5)
  rw [A4, upd_ne _ _ (by decide : (26#5 : BitVec 5) ≠ 29#5),
    upd_ne _ _ (by decide : (25#5 : BitVec 5) ≠ 29#5)]
  -- 5: stp x24, x23, [sp, #0x70]
  have h10 : _ ⊨ Pr (sp1 + 0x70#64) a2 b2 ∗ (Pr (sp1 + 0x50#64) (r0 29#5) (r0 30#5) ∗
      Pr (sp1 + 0x60#64) (r0 26#5) (r0 25#5) ∗ Pr (sp1 + 0x80#64) a3 b3 ∗
      Pr (sp1 + 0x90#64) a4 b4 ∗ F) := Satisfies.of_eq h9 (by ac_rfl)
  obtain ⟨w5, w6, h11⟩ := pr_write h10 (r0 24#5) (r0 23#5)
  refine gO hP hrun hC2 (ex_stp64_sp 24#5 23#5 (by decide) (by decide) 0x70#64 hal1 w5 w6) ?_
  have hC3 := cl_stp hC2 w5 w6 (r0 24#5) (r0 23#5)
  rw [A4, upd_ne _ _ (by decide : (24#5 : BitVec 5) ≠ 29#5),
    upd_ne _ _ (by decide : (23#5 : BitVec 5) ≠ 29#5)]
  -- 6: stp x22, x21, [sp, #0x80]
  have h12 : _ ⊨ Pr (sp1 + 0x80#64) a3 b3 ∗ (Pr (sp1 + 0x50#64) (r0 29#5) (r0 30#5) ∗
      Pr (sp1 + 0x60#64) (r0 26#5) (r0 25#5) ∗ Pr (sp1 + 0x70#64) (r0 24#5) (r0 23#5) ∗
      Pr (sp1 + 0x90#64) a4 b4 ∗ F) := Satisfies.of_eq h11 (by ac_rfl)
  obtain ⟨w7, w8, h13⟩ := pr_write h12 (r0 22#5) (r0 21#5)
  refine gO hP hrun hC3 (ex_stp64_sp 22#5 21#5 (by decide) (by decide) 0x80#64 hal1 w7 w8) ?_
  have hC4 := cl_stp hC3 w7 w8 (r0 22#5) (r0 21#5)
  rw [A4, upd_ne _ _ (by decide : (22#5 : BitVec 5) ≠ 29#5),
    upd_ne _ _ (by decide : (21#5 : BitVec 5) ≠ 29#5)]
  -- 7: stp x20, x19, [sp, #0x90]
  have h14 : _ ⊨ Pr (sp1 + 0x90#64) a4 b4 ∗ (Pr (sp1 + 0x50#64) (r0 29#5) (r0 30#5) ∗
      Pr (sp1 + 0x60#64) (r0 26#5) (r0 25#5) ∗ Pr (sp1 + 0x70#64) (r0 24#5) (r0 23#5) ∗
      Pr (sp1 + 0x80#64) (r0 22#5) (r0 21#5) ∗ F) := Satisfies.of_eq h13 (by ac_rfl)
  obtain ⟨w9, w10, h15⟩ := pr_write h14 (r0 20#5) (r0 19#5)
  refine gO hP hrun hC4 (ex_stp64_sp 20#5 19#5 (by decide) (by decide) 0x90#64 hal1 w9 w10) ?_
  have hC5 := cl_stp hC4 w9 w10 (r0 20#5) (r0 19#5)
  rw [A4, upd_ne _ _ (by decide : (20#5 : BitVec 5) ≠ 29#5),
    upd_ne _ _ (by decide : (19#5 : BitVec 5) ≠ 29#5)]
  exact hk _ hC5 (Satisfies.of_eq h15 (by unfold SavedO; ac_rfl))

/-- The registers after the epilogue of `openv`: `x19`–`x26`, `x29`, `x30` restored from `r0`; `x0`,
`x27`, `x28` those of `r`. -/
def RestoredO (r' r0 r : BitVec 5 → BitVec 64) : Prop :=
  (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat ≤ 30 → k ≠ 27#5 → k ≠ 28#5 → r' k = r0 k) ∧
    r' 27#5 = r 27#5 ∧ r' 28#5 = r 28#5 ∧ r' 0#5 = r 0#5

/-- The epilogue of `aead_xchacha20_poly1305_openv_detached`, from instruction 43. -/
theorem epiO (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {r r0 : BitVec 5 → BitVec 64} {sp1 : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (hC : (P pl ex).CodeLoaded m) (hal1 : sp1 &&& 0b1111#64 = 0#64)
    {F : SepProp} (hs : m ⊨ SavedO sp1 r0 ∗ F) {Q : State → Prop}
    (hk : ∀ r' : BitVec 5 → BitVec 64, RestoredO r' r0 r →
      Reach cpu (P pl ex) (mkS s0 (r0 30#5) r' (sp1 + 0xa0#64) ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (A pl FO 43) r sp1 ps m v) Q := by
  unfold SavedO at hs
  rw [sepConj_assoc] at hs
  have p0 := pr_read hs
  have p1 := pr_read (Satisfies.of_eq hs (by ac_rfl) : m ⊨ Pr (sp1 + 0x60#64) (r0 26#5) (r0 25#5) ∗
    (Pr (sp1 + 0x50#64) (r0 29#5) (r0 30#5) ∗ Pr (sp1 + 0x70#64) (r0 24#5) (r0 23#5) ∗
      Pr (sp1 + 0x80#64) (r0 22#5) (r0 21#5) ∗ Pr (sp1 + 0x90#64) (r0 20#5) (r0 19#5) ∗ F))
  have p2 := pr_read (Satisfies.of_eq hs (by ac_rfl) : m ⊨ Pr (sp1 + 0x70#64) (r0 24#5) (r0 23#5) ∗
    (Pr (sp1 + 0x50#64) (r0 29#5) (r0 30#5) ∗ Pr (sp1 + 0x60#64) (r0 26#5) (r0 25#5) ∗
      Pr (sp1 + 0x80#64) (r0 22#5) (r0 21#5) ∗ Pr (sp1 + 0x90#64) (r0 20#5) (r0 19#5) ∗ F))
  have p3 := pr_read (Satisfies.of_eq hs (by ac_rfl) : m ⊨ Pr (sp1 + 0x80#64) (r0 22#5) (r0 21#5) ∗
    (Pr (sp1 + 0x50#64) (r0 29#5) (r0 30#5) ∗ Pr (sp1 + 0x60#64) (r0 26#5) (r0 25#5) ∗
      Pr (sp1 + 0x70#64) (r0 24#5) (r0 23#5) ∗ Pr (sp1 + 0x90#64) (r0 20#5) (r0 19#5) ∗ F))
  have p4 := pr_read (Satisfies.of_eq hs (by ac_rfl) : m ⊨ Pr (sp1 + 0x90#64) (r0 20#5) (r0 19#5) ∗
    (Pr (sp1 + 0x50#64) (r0 29#5) (r0 30#5) ∗ Pr (sp1 + 0x60#64) (r0 26#5) (r0 25#5) ∗
      Pr (sp1 + 0x70#64) (r0 24#5) (r0 23#5) ∗ Pr (sp1 + 0x80#64) (r0 22#5) (r0 21#5) ∗ F))
  refine gO hP hrun hC (ex_ldp64_sp 20#5 19#5 (by decide) (by decide) 0x90#64 hal1 p4.2.1 p4.2.2.2) ?_
  rw [A4, p4.1, p4.2.2.1]
  refine gO hP hrun hC (ex_ldp64_sp 22#5 21#5 (by decide) (by decide) 0x80#64 hal1 p3.2.1 p3.2.2.2) ?_
  rw [A4, p3.1, p3.2.2.1]
  refine gO hP hrun hC (ex_ldp64_sp 24#5 23#5 (by decide) (by decide) 0x70#64 hal1 p2.2.1 p2.2.2.2) ?_
  rw [A4, p2.1, p2.2.2.1]
  refine gO hP hrun hC (ex_ldp64_sp 26#5 25#5 (by decide) (by decide) 0x60#64 hal1 p1.2.1 p1.2.2.2) ?_
  rw [A4, p1.1, p1.2.2.1]
  refine gO hP hrun hC (ex_ldp64_sp 29#5 30#5 (by decide) (by decide) 0x50#64 hal1 p0.2.1 p0.2.2.2) ?_
  rw [A4, p0.1, p0.2.2.1]
  refine gO hP hrun hC (ex_add_sp 0x0a0#12) ?_
  rw [A4, zx12 160]
  refine gO hP hrun hC ex_ret ?_
  refine reach_pc ?_ (hk _ ⟨fun k h1 h2 h27 h28 => ?_, ?_, ?_, ?_⟩)
  · simp
  · rcases bv5_cases k h1 h2 with e | e | e | e | e | e | e | e | e | e | e | e <;> subst e <;>
      first | exact absurd rfl h27 | exact absurd rfl h28 | simp
  · simp
  · simp
  · simp

end

end ChachaPoly2XGlue

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2XGlue

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Fw

@[simp] theorem gX_roT (g : VecG) (n : List (BitVec 8)) : (gX g n).roT = g.roT := rfl

/-- The error path's postcondition (a nonce of other than 24 bytes). -/
theorem postO_err (Rep : LibRep) (cpu : V2.Cpu) (env : LibEnv) (c key : List (BitVec 8)) (tl : Nat)
    (roC : Bool) (g : VecG) (s0 sf : State) (av : BitVec 64) (rs : List (BitVec 64 × Nat))
    (hne : g.nonce.length ≠ 24) (hav : s0.mem.read64 s0.sp = av) (h0 : sf.readReg32 .x0 = 0#32)
    (hnoal : ∀ v ∈ g.vs, v.NoAlias) {m : Memory} {R : SepProp}
    (hm : m ⊨ libPushed Rep env g.q eUnsupportedNonceSize ∗
      memRegion (s0.sp - BitVec.ofNat 64 5424) 5424 ∗ bytesIn roC (s0.readReg64 .x0) c ∗
      wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
      UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
      UserSpace.within (iovecsPre g.vs) ∗ UserSpace.within (aadPre s0 rs g.as) ∗
      UserSpace.within (bytesIn g.roT (s0.readReg64 .x5) g.tagBuf) ∗
      argPre g.nonceAt s0 rs (s0.readReg64 .x3) g.nonce ∗ Lent env.pl ∗ R) :
    m ⊨ (xOpenvSpec 5424 Rep cpu env).post (c, key, tl, roC, g) s0 sf ∗ Lent env.pl ∗ R := by
  simp only [xOpenvSpec, Spec.allowOomWhen]
  rw [openErr_xne hne]
  dsimp only
  rw [hav]
  have e := sat_sep_mono (P' := ⌜sf.readReg32 .x0 = 0#32⌝ ∗ libPushed Rep env g.q eUnsupportedNonceSize)
    hm (fun h hh => pure_sepConj_holds.mpr ⟨h0, hh⟩)
  have e2 : m ⊨ (⌜sf.readReg32 .x0 = 0#32⌝ ∗ libPushed Rep env g.q eUnsupportedNonceSize) ∗
      frame s0 5424 ∗ bytesIn roC (s0.readReg64 .x0) c ∗
      wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
      arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as ∗
      iovecsPost g.vs (g.vs.map (·.o)) ∗ aadPost g.as ∗
      bytesIn g.roT (s0.readReg64 .x5) g.tagBuf ∗
      argPost g.nonceAt (s0.readReg64 .x3) g.nonce ∗ Lent env.pl ∗ R :=
    Satisfies.mono (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepConj_mono (Entails.refl _)
      (sepConj_mono (Entails.refl _) (sepConj_mono (within_elim _) (sepConj_mono
      (Entails.trans (within_elim _) (iovecsPre_post g.vs hnoal))
      (sepConj_mono (Entails.trans (within_elim _) (aadPre_post s0 rs g.as))
      (sepConj_mono (within_elim _)
      (sepConj_mono (argPre_post _ _ _ _ _) (Entails.refl _)))))))))) e
  exact Satisfies.of_eq e2 (by ac_rfl)

/-- The frame shuffle of `postO_ok`, the result clauses `T` untouched. -/
theorem postO_frame {m : Memory} {roC : Bool} {c key : List (BitVec 8)} {g : VecG} {s0 : State}
    {av : BitVec 64} {tl : Nat} {rs : List (BitVec 64 × Nat)} {Lt R T : SepProp}
    (hn24 : g.nonce.length = 24)
    (hm : m ⊨ (bytesIn false (s0.sp - 160#64 + 48#64) (xSubkey key g.nonce) ∗
        (wordsAt (s0.sp - 160#64) [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 tl] ∗
            arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
          aadPost g.as ∗ argPost (ArgAt.own false) (s0.sp - 160#64 + 36#64) (xNonce g.nonce) ∗
          bytesIn g.roT (s0.readReg64 .x5) g.tagBuf ∗
              memRegion (s0.sp - 160#64 - 5264#64) 5264 ∗ T) ∗ Lt ∗
        (memRegion (s0.sp - 160#64 + 24#64) 12 ∗ memRegion (s0.sp - 160#64 + 80#64) 80 ∗
          bytesIn roC (s0.readReg64 .x0) c ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
          argPre g.nonceAt s0 rs (s0.readReg64 .x3) g.nonce ∗ R)) :
    m ⊨ (bytesIn roC (s0.readReg64 .x0) c ∗
        (wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
          arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
          aadPost g.as ∗ argPost g.nonceAt (s0.readReg64 .x3) g.nonce ∗
          bytesIn g.roT (s0.readReg64 .x5) g.tagBuf ∗
            memRegion (s0.sp - 5424#64) 5424 ∗ T) ∗ Lt ∗ R := by
  have hF := frame_ok s0.sp 160 (by decide) (by decide)
  simp only [Nat.reduceAdd, Nat.reduceSub] at hF
  have e1 : m ⊨ (bytesIn false (s0.sp - 160#64 + 48#64) (xSubkey key g.nonce) ∗
      wordsAt (s0.sp - 160#64) [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 tl] ∗
      argPost (ArgAt.own false) (s0.sp - 160#64 + 36#64) (xNonce g.nonce) ∗
      memRegion (s0.sp - 160#64 - 5264#64) 5264 ∗ memRegion (s0.sp - 160#64 + 24#64) 12 ∗
      memRegion (s0.sp - 160#64 + 80#64) 80) ∗
      (argPre g.nonceAt s0 rs (s0.readReg64 .x3) g.nonce ∗ (bytesIn roC (s0.readReg64 .x0) c ∗
        (wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
          arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
          aadPost g.as ∗ bytesIn g.roT (s0.readReg64 .x5) g.tagBuf ∗ T ∗ Lt ∗ R)) :=
    Satisfies.of_eq hm (by ac_rfl)
  have hfr : bytesIn false (s0.sp - 160#64 + 48#64) (xSubkey key g.nonce) ∗
      wordsAt (s0.sp - 160#64) [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 tl] ∗
      argPost (ArgAt.own false) (s0.sp - 160#64 + 36#64) (xNonce g.nonce) ∗
      memRegion (s0.sp - 160#64 - 5264#64) 5264 ∗ memRegion (s0.sp - 160#64 + 24#64) 12 ∗
      memRegion (s0.sp - 160#64 + 80#64) 80 ⊢ memRegion (s0.sp - 5424#64) 5424 := by
    refine Entails.trans (sepConj_mono (bytesF_region (s0.sp - 160#64 + 48#64) (xSubkey_length key g.nonce))
      (sepConj_mono (words_region _ _) (sepConj_mono
        (bytesF_region (s0.sp - 160#64 + 36#64) (xNonce_length _ hn24))
      (Entails.refl _)))) ?_
    refine Entails.trans (Entails.of_eq (by ac_rfl)) hF
  have e2 := Satisfies.mono (sepConj_mono hfr (sepConj_mono (argPre_post _ _ _ _ _)
    (Entails.refl _))) e1
  exact Satisfies.of_eq e2 (by ac_rfl)

theorem postO_ok (Rep : LibRep) (cpu : V2.Cpu) (env : LibEnv) (c key : List (BitVec 8)) (tl : Nat)
    (roC : Bool) (g : VecG) (s0 s1 sfg sf : State) (av : BitVec 64) (rs : List (BitVec 64 × Nat))
    (hn24 : g.nonce.length = 24) (hav : s0.mem.read64 s0.sp = av) (hav1 : s1.mem.read64 s1.sp = av)
    (hsp1 : s1.sp = s0.sp - 160#64)
    (h0 : s1.readReg64 .x0 = s0.sp - 160#64 + 0x30#64) (h1 : s1.readReg64 .x1 = s0.readReg64 .x1)
    (h3 : s1.readReg64 .x3 = s0.sp - 160#64 + 0x24#64) (h5 : s1.readReg64 .x5 = s0.readReg64 .x5)
    (hr0 : sf.readReg32 .x0 = sfg.readReg32 .x0)
    {m : Memory} {R : SepProp}
    (hm : m ⊨ (gOpenvSpec 5264 Rep cpu env).post
        (xSubkey key g.nonce, false, tl, gX g (xNonce g.nonce)) s1 sfg ∗ Lent env.pl ∗
      (memRegion (s0.sp - 160#64 + 0x18#64) 12 ∗ memRegion (s0.sp - 160#64 + 0x50#64) 80 ∗
        bytesIn roC (s0.readReg64 .x0) c ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
        argPre g.nonceAt s0 rs (s0.readReg64 .x3) g.nonce ∗ R)) :
    m ⊨ (xOpenvSpec 5424 Rep cpu env).post (c, key, tl, roC, g) s0 sf ∗ Lent env.pl ∗ R := by
  simp only [gOpenvSpec, xOpenvSpec, Spec.allowOomWhen, frame, stackFrame, gX_vs, gX_as, gX_roI,
    gX_roA, gX_tagBuf, gX_q, gX_nonce, gX_nonceAt, gX_roT, Kind.stream, Kind.tag] at hm ⊢
  simp only [hav1] at hm
  simp only [h0, h1, h3, h5, hsp1, xNonce_length _ hn24] at hm
  simp only [hav, hn24, openErr_x24, hr0]
  cases he : openErrChacha tl 12 g.tagBuf.length (inputs g.vs).length with
  | some e =>
    simp only [he] at hm ⊢
    exact postO_frame hn24 hm
  | none =>
    simp only [he] at hm ⊢
    by_cases hc : List.take tl (aeadTag (xSubkey key g.nonce) (xNonce g.nonce) (aadOf g.as)
      (inputs g.vs)) = g.tagBuf
    · simp only [hc, ↓reduceIte] at hm ⊢
      exact postO_frame hn24 hm
    · simp only [hc, ↓reduceIte] at hm ⊢
      exact postO_frame hn24 hm

end ChachaPoly2XGlue

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000


namespace ChachaPoly2XGlue

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Fw

/-- The callee frame split for `ERR_put_error` and the wrapper's locals and saves, merged back. -/
theorem frame_merge_err (sp0 : BitVec 64) (N : Nat) (hN : 80 ≤ N) (h : 5264 + N < 2 ^ 64) :
    memRegion (sp0 - BitVec.ofNat 64 N - 5264#64) 1008 ∗
      memRegion (sp0 - BitVec.ofNat 64 N - BitVec.ofNat 64 4256) 4256 ∗
      memRegion (sp0 - BitVec.ofNat 64 N) 80 ∗ memRegion (sp0 - BitVec.ofNat 64 N + 0x50#64) (N - 80) ⊢
    memRegion (sp0 - BitVec.ofNat 64 (5264 + N)) (5264 + N) := by
  rw [← sepConj_assoc]
  refine Entails.trans (sepConj_mono (merge_at _ _ 1008 4256 (by bv_omega) (by decide) (by decide))
    (Entails.refl _)) ?_
  exact frame_merge3 sp0 5264 N hN h

theorem readReg32_mkS0 (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64)
    (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) :
    (mkS s0 pc r sp ps m v).readReg32 .x0 = (r 0#5).truncate 32 := rfl

theorem readReg32_mkS2 (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64)
    (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) :
    (mkS s0 pc r sp ps m v).readReg32 .x2 = (r 2#5).truncate 32 := rfl

theorem swap3 {m : Memory} {A B C D : SepProp} (h : m ⊨ A ∗ (B ∗ (C ∗ D))) :
    m ⊨ C ∗ (A ∗ (B ∗ D)) := Satisfies.of_eq h (by ac_rfl)

theorem post_arrange {m : Memory} {A L S S' T C N W R : SepProp}
    (h : m ⊨ A ∗ (L ∗ (S ∗ (T ∗ C ∗ N ∗ W ∗ R)))) (hS : S ⊢ S') :
    m ⊨ A ∗ L ∗ (T ∗ S' ∗ C ∗ W ∗ N ∗ R) := by
  have h1 : m ⊨ S ∗ (A ∗ L ∗ T ∗ C ∗ N ∗ W ∗ R) := Satisfies.of_eq h (by ac_rfl)
  exact Satisfies.of_eq (sat_sep_mono h1 hS) (by ac_rfl)

end ChachaPoly2XGlue

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace ChachaPoly2XGlue

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Fw

theorem sealv_ok (Rep : LibRep)
    (hG : internalOk glueSealvSym (gSealvSpec 5264 Rep))
    (hH : internalOkAll hchachaSym (fun _ _ => hchachaSpec 48))
    (hE4 : internalOkAll "ERR_put_error" (putErrorSpec 4256 Rep)) :
    internalOk xSealvSym (xSealvSpec 5440 Rep) := by
  refine internalOk_of FS sym_xS mem_xS ?_
  refine codeOk_of' fun cpu env ex x R s0 hEn hW => ?_
  obtain ⟨hE, hpc, hrun, -, hal, hCL⟩ := hEn
  obtain ⟨c, key, tl, roC, g⟩ := x
  simp only [xSealvSpec, Spec.allowOomWhen] at hW
  have hP := placeable hE
  have h1 := sat_sep_mono hW (wsplit2 _ _
    (wsplit2 _ _ (within_elim _) (wsplit2 _ _ (within_elim _) (wsplit2 _ _
      (Entails.trans (within_exists_ent _) (sepExists_mono fun _ =>
        wsplit2 _ _ (within_elim _) (Entails.refl _)))
      (wsplit2 _ _ (Entails.refl _) (wsplit2 _ _ (Entails.refl _) (wsplit2 _ _ (Entails.refl _)
        (wsplit2 _ _ (Entails.refl _) (wsplit2 _ _ (within_elim _)
          (wsplit2 _ _ (Entails.refl _) (memRegion_range _ _)))))))))) (Entails.refl _))
  rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at h1
  obtain ⟨⟨hctx, hnoal, hshape, hsized, hx2, hx4, hlen8, hx7⟩, h1⟩ := h1
  obtain ⟨av, h2⟩ := sat_pull_exists h1
  clear h1
  generalize hrs : g.sealRegions (s0.readReg64 .x3, g.tagBuf.length) = rs at h2
  have h3 : s0.mem ⊨ ⌜0 < 5440 → UserSpace.Range (s0.sp - BitVec.ofNat 64 5440) 5440⌝ ∗
      (UserSpace.within (Lent env.pl) ∗ (UserSpace.within (g.iovecsPreAt s0) ∗
      UserSpace.within (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗
      argPre g.nonceAt s0 rs (s0.readReg64 .x6) g.nonce ∗
      bytesIn roC (s0.readReg64 .x0) c ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
      UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
      UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗
      UserSpace.within (libState Rep env g.q) ∗ memRegion (s0.sp - BitVec.ofNat 64 5440) 5440 ∗ R)) :=
    Satisfies.of_eq h2 (by ac_rfl)
  obtain ⟨hrng, h4⟩ := sat_pure_sep.mp h3
  replace hrng := hrng (by decide)
  have hbl := bnd_lent h4
  have h5 := unwithin h4
  clear h2 h3 h4
  -- the nonce, owned
  have h6 : s0.mem ⊨ (UserSpace.within (g.iovecsPreAt s0) ∗
      UserSpace.within (s0.readReg64 .x3 ↦ₛ g.tagBuf)) ∗
      (argPre g.nonceAt s0 rs (s0.readReg64 .x6) g.nonce ∗ (Lent env.pl ∗
      bytesIn roC (s0.readReg64 .x0) c ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
      UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
      UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗
      UserSpace.within (libState Rep env g.q) ∗ memRegion (s0.sp - BitVec.ofNat 64 5440) 5440 ∗ R)) :=
    Satisfies.of_eq h5 (by ac_rfl)
  have hdet : ∀ r ∈ rs, ∀ y, InRegion r.1 r.2 y → Det (UserSpace.within (g.iovecsPreAt s0) ∗
      UserSpace.within (s0.readReg64 .x3 ↦ₛ g.tagBuf)) y := by
    intro r hr y hy
    rw [← hrs] at hr
    rcases mem_sealRegions hr hy with hy' | ⟨v, hv, hy'⟩
    · exact det_sepR (det_within (det_bytes hy'))
    · exact det_sepL (det_within (det_iovecsPreAt g s0 hnoal hv hy'))
  have hn64 : g.nonce.length < 2 ^ 64 := by rw [← hx7]; exact BitVec.isLt _
  obtain ⟨roN, W, h7, hWent⟩ := nonce_pkg hn64 (fun _ => hdet) h6
  clear h5
  -- the frame
  have h8 : s0.mem ⊨ memRegion (s0.sp - BitVec.ofNat 64 (5264 + 176)) (5264 + 176) ∗
      (bytesIn roN (s0.readReg64 .x6) g.nonce ∗ W ∗ Lent env.pl ∗
      bytesIn roC (s0.readReg64 .x0) c ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
      UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
      UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗
      UserSpace.within (libState Rep env g.q) ∗ R) :=
    Satisfies.of_eq h7 (by ac_rfl)
  have h9 := sat_sep_mono h8 (frame_split3 s0.sp 5264 176 (by decide) (by decide))
  simp only [Nat.reduceSub] at h9
  rw [sepConj_assoc, sepConj_assoc] at h9
  have h10 : s0.mem ⊨ memRegion (s0.sp - 176#64 + 0x50#64) 96 ∗
      (memRegion (s0.sp - 176#64 - 5264#64) 5264 ∗ memRegion (s0.sp - 176#64) 80 ∗
      bytesIn roN (s0.readReg64 .x6) g.nonce ∗ W ∗ Lent env.pl ∗
      bytesIn roC (s0.readReg64 .x0) c ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
      UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
      UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗
      UserSpace.within (libState Rep env g.q) ∗ R) :=
    Satisfies.of_eq h9 (by ac_rfl)
  clear h7 h8 h9
  refine Reach.congr (s' := mkS s0 (A env.pl FS 0) s0.regs.regs s0.sp s0.pstate s0.mem
    s0.vregs.regs) (by rw [show A env.pl FS 0 = s0.pc from hpc.symm]; rfl) ?_
  refine proS hP hrun hCL hal h10 fun j m hCm hm => ?_
  clear h10
  have hr7 : s0.regs.regs 7#5 = s0.readReg64 .x7 := (readGpr_eq s0 7#5 (by decide)).symm
  have hal1 : (s0.sp - 176#64) &&& 0b1111#64 = 0#64 := al16_sub s0.sp 176 (by decide) (by decide) hal
  have hav : s0.mem.read64 s0.sp = av := by
    have : s0.mem ⊨ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
      ((UserSpace.within (g.iovecsPreAt s0) ∗
      UserSpace.within (s0.readReg64 .x3 ↦ₛ g.tagBuf)) ∗
      (argPre g.nonceAt s0 rs (s0.readReg64 .x6) g.nonce ∗ (Lent env.pl ∗
      bytesIn roC (s0.readReg64 .x0) c ∗
      UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
      UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗
      UserSpace.within (libState Rep env g.q) ∗ memRegion (s0.sp - BitVec.ofNat 64 5440) 5440 ∗ R))) :=
      Satisfies.of_eq h6 (by ac_rfl)
    exact (wordsAt_read this).1
  by_cases hn24 : g.nonce.length = 24
  · -- the 24-byte nonce
    have heq : s0.regs.regs 7#5 = BitVec.ofNat 64 24 := by
      rw [hr7]; apply BitVec.eq_of_toNat_eq; rw [hx7, hn24]; rfl
    have hq : ∀ i : BitVec 5, i ≠ 31#5 → s0.regs.regs i = s0.readReg64 (.gpr i) :=
      fun i h => (readGpr_eq s0 i h).symm
    have hct : c.length = 576 := hctx.1
    have hkey : (c.drop 8).take 32 = key := hctx.2.2.2.1
    have hw2 := wordsAt_read2 (Satisfies.of_eq hm (by ac_rfl) : m ⊨ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ (SavedS (s0.sp - 176#64) s0.regs.regs j ∗ memRegion ((s0.sp - 176#64) - 5264#64) 5264 ∗ memRegion (s0.sp - 176#64) 80 ∗ bytesIn roN (s0.readReg64 .x6) g.nonce ∗ W ∗ Lent env.pl ∗ bytesIn roC (s0.readReg64 .x0) c ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗ UserSpace.within (libState Rep env g.q) ∗ R))
    have hm1 := Satisfies.mono (sepConj_mono (Entails.refl _) (sepConj_mono
      (split_at _ ((s0.sp - 176#64) - BitVec.ofNat 64 48) 5216 48 (by bv_omega) (by decide))
      (sepConj_mono (stack80_split _) (Entails.refl _)))) hm
    rw [bytesIn_split roN (s0.readReg64 .x6) g.nonce 16 (by omega), bytesIn_split roC (s0.readReg64 .x0) c 8 (by omega),
      bytesIn_split roC ((s0.readReg64 .x0) + BitVec.ofNat 64 8) (c.drop 8) 32 (by simp; omega), hkey] at hm1
    obtain ⟨v0, v1, v2, v3, bs, hbs, hm2⟩ := stack_pieces
      (Satisfies.of_eq hm1 (by ac_rfl) : m ⊨ memRegion (s0.sp - 176#64) 8 ∗ memRegion ((s0.sp - 176#64) + 8#64) 16 ∗ memRegion ((s0.sp - 176#64) + 0x24#64) 4 ∗ memRegion ((s0.sp - 176#64) + 0x28#64) 8 ∗ (SavedS (s0.sp - 176#64) s0.regs.regs j ∗ memRegion ((s0.sp - 176#64) - 5264#64) 5216 ∗ memRegion ((s0.sp - 176#64) - BitVec.ofNat 64 48) 48 ∗ memRegion ((s0.sp - 176#64) + 0x18#64) 12 ∗ memRegion ((s0.sp - 176#64) + 0x30#64) 32 ∗ bytesIn roN (s0.readReg64 .x6) (g.nonce.take 16) ∗ bytesIn roN ((s0.readReg64 .x6) + BitVec.ofNat 64 16) (g.nonce.drop 16) ∗ W ∗ Lent env.pl ∗ bytesIn roC (s0.readReg64 .x0) (c.take 8) ∗ bytesIn roC ((s0.readReg64 .x0) + BitVec.ofNat 64 8) key ∗ bytesIn roC ((s0.readReg64 .x0) + BitVec.ofNat 64 8 + BitVec.ofNat 64 32) ((c.drop 8).drop 32) ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗ UserSpace.within (libState Rep env g.q) ∗ R))
    have hmh : m ⊨ memRegion ((s0.sp - 176#64) + 0x30#64) 32 ∗ bytesIn roC ((s0.readReg64 .x0) + BitVec.ofNat 64 8) key ∗ bytesIn roN (s0.readReg64 .x6) (g.nonce.take 16) ∗ memRegion ((s0.sp - 176#64) - BitVec.ofNat 64 48) 48 ∗ Lent env.pl ∗ (SavedS (s0.sp - 176#64) s0.regs.regs j ∗ memRegion ((s0.sp - 176#64) - 5264#64) 5216 ∗ ((s0.sp - 176#64) ↦₆₄ v0) ∗ Pr ((s0.sp - 176#64) + 8#64) v1 v2 ∗ memRegion ((s0.sp - 176#64) + 0x18#64) 12 ∗ (((s0.sp - 176#64) + 0x24#64) ↦ₛ bs) ∗ (((s0.sp - 176#64) + 0x28#64) ↦₆₄ v3) ∗ bytesIn roC (s0.readReg64 .x0) (c.take 8) ∗ bytesIn roC ((s0.readReg64 .x0) + BitVec.ofNat 64 8 + BitVec.ofNat 64 32) ((c.drop 8).drop 32) ∗ bytesIn roN ((s0.readReg64 .x6) + BitVec.ofNat 64 16) (g.nonce.drop 16) ∗ W ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗ UserSpace.within (libState Rep env g.q) ∗ R) :=
      Satisfies.of_eq hm2 (by ac_rfl)
    clear hm hm1 hm2
    refine gS hP hrun hCm (ex_bcond .NE 0x74#64) ?_
    rw [ne_cmp, heq]
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [A4]
    refine gS hP hrun hCm (ex_mov_v 19#5 0#5 (by decide) (by decide) (x := (s0.readReg64 .x0)) (by simp [hq])) ?_
    rw [A4]
    have hspfp : s0.sp - 176#64 + 0x50#64 + 0x60#64 = s0.sp := by bv_omega
    refine gS hP hrun hCm (ex_ldp64_gpr_v 26#5 25#5 29#5 (by decide) (by decide) (by decide) 0x60#64
      (x := s0.sp - 176#64 + 0x50#64) (by simp) (by rw [hspfp]; exact hw2.2.1)
      (by rw [hspfp]; exact hw2.2.2.2)) ?_
    rw [hspfp, hw2.1, hw2.2.2.1, A4]
    refine gS hP hrun hCm (ex_sub_imm_v 0#5 29#5 (by decide) (by decide) 0x020#12
      (y := (s0.sp - 176#64) + 0x30#64) (by rw [zx12 32]; simp; bv_omega)) ?_
    rw [A4]
    refine gS hP hrun hCm (ex_mov_v 20#5 1#5 (by decide) (by decide) (x := (s0.readReg64 .x1)) (by simp [hq])) ?_
    rw [A4]
    refine gS hP hrun hCm (ex_add_imm_v 1#5 19#5 (by decide) (by decide) 0x008#12
      (y := (s0.readReg64 .x0) + BitVec.ofNat 64 8) (by rw [zx12 8]; simp [hq])) ?_
    rw [A4]
    refine gS hP hrun hCm (ex_mov_v 21#5 2#5 (by decide) (by decide) (x := (s0.readReg64 .x2)) (by simp [hq])) ?_
    rw [A4]
    refine gS hP hrun hCm (ex_mov_v 2#5 6#5 (by decide) (by decide) (x := (s0.readReg64 .x6)) (by simp [hq])) ?_
    rw [A4]
    refine gS hP hrun hCm (ex_mov_v 22#5 5#5 (by decide) (by decide) (x := (s0.readReg64 .x5)) (by simp [hq])) ?_
    rw [A4]
    refine gS hP hrun hCm (ex_mov_v 23#5 4#5 (by decide) (by decide) (x := (s0.readReg64 .x4)) (by simp [hq])) ?_
    rw [A4]
    refine gS hP hrun hCm (ex_mov_v 24#5 3#5 (by decide) (by decide) (x := (s0.readReg64 .x3)) (by simp [hq])) ?_
    rw [A4]
    refine gS hP hrun hCm (ex_mov_v 27#5 6#5 (by decide) (by decide) (x := (s0.readReg64 .x6)) (by simp [hq])) ?_
    rw [A4]
    show Reach _ _ (mkS s0 (env.pl.base + BitVec.ofNat 64 3664) _ _ _ _ _) _
    refine bl_fn hP bl_S21 sym_hchacha (wordAt_S 21 (by decide) _ rfl _ rfl) hrun hCm ?_
    refine hch_call hH hE hrun (SavedS (s0.sp - 176#64) s0.regs.regs j ∗ memRegion ((s0.sp - 176#64) - 5264#64) 5216 ∗ ((s0.sp - 176#64) ↦₆₄ v0) ∗ Pr ((s0.sp - 176#64) + 8#64) v1 v2 ∗ memRegion ((s0.sp - 176#64) + 0x18#64) 12 ∗ (((s0.sp - 176#64) + 0x24#64) ↦ₛ bs) ∗ (((s0.sp - 176#64) + 0x28#64) ↦₆₄ v3) ∗ bytesIn roC (s0.readReg64 .x0) (c.take 8) ∗ bytesIn roC ((s0.readReg64 .x0) + BitVec.ofNat 64 8 + BitVec.ofNat 64 32) ((c.drop 8).drop 32) ∗ bytesIn roN ((s0.readReg64 .x6) + BitVec.ofNat 64 16) (g.nonce.drop 16) ∗ W ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗ UserSpace.within (libState Rep env g.q) ∗ R) hal1 hCm (o := (s0.sp - 176#64) + 0x30#64)
      (k := (s0.readReg64 .x0) + BitVec.ofNat 64 8) (n := (s0.readReg64 .x6)) (key := key) (nonce := g.nonce.take 16)
      hctx.2.2.1 (by simp [hn24]) (by simp) (by simp) (by simp) hmh (fun sf hR hs => ?_)
    -- after `CRYPTO_hchacha20`
    have hpc22 : sf.pc = A env.pl FS 22 := by
      rw [hR.pc, upd_same]; unfold A FS; rw [BitVec.add_assoc]; rfl
    have k19 : sf.regs.regs 19#5 = (s0.readReg64 .x0) := by
      rw [hR.kept 19#5 (by decide) (by decide)]; simp [hq]
    have k20 : sf.regs.regs 20#5 = (s0.readReg64 .x1) := by
      rw [hR.kept 20#5 (by decide) (by decide)]; simp [hq]
    have k21 : sf.regs.regs 21#5 = (s0.readReg64 .x2) := by
      rw [hR.kept 21#5 (by decide) (by decide)]; simp [hq]
    have k22 : sf.regs.regs 22#5 = (s0.readReg64 .x5) := by
      rw [hR.kept 22#5 (by decide) (by decide)]; simp [hq]
    have k23 : sf.regs.regs 23#5 = (s0.readReg64 .x4) := by
      rw [hR.kept 23#5 (by decide) (by decide)]; simp [hq]
    have k24 : sf.regs.regs 24#5 = (s0.readReg64 .x3) := by
      rw [hR.kept 24#5 (by decide) (by decide)]; simp [hq]
    have k25 : sf.regs.regs 25#5 = BitVec.ofNat 64 g.as.length := by
      rw [hR.kept 25#5 (by decide) (by decide)]; simp [hq]
    have k26 : sf.regs.regs 26#5 = av := by
      rw [hR.kept 26#5 (by decide) (by decide)]; simp [hq]
    have k27 : sf.regs.regs 27#5 = (s0.readReg64 .x6) := by
      rw [hR.kept 27#5 (by decide) (by decide)]; simp [hq]
    have k28 : sf.regs.regs 28#5 = s0.regs.regs 28#5 := by
      rw [hR.kept 28#5 (by decide) (by decide)]; simp [hq]
    have k29 : sf.regs.regs 29#5 = s0.sp - 176#64 + 0x50#64 := by
      rw [hR.kept 29#5 (by decide) (by decide)]; simp [hq]

    refine Reach.congr (mkS_self sf) ?_
    rw [hpc22, hR.sp]
    -- 22: ldr x8, [x27, #0x10]
    have hN2 : sf.mem ⊨ bytesIn roN ((s0.readReg64 .x6) + BitVec.ofNat 64 16) (g.nonce.drop 16) ∗ ((((s0.sp - 176#64) + 0x30#64) ↦ₛ hchacha20 key (g.nonce.take 16)) ∗ bytesIn roC ((s0.readReg64 .x0) + BitVec.ofNat 64 8) key ∗ bytesIn roN (s0.readReg64 .x6) (g.nonce.take 16) ∗ memRegion ((s0.sp - 176#64) - BitVec.ofNat 64 48) 48 ∗ Lent env.pl ∗ SavedS (s0.sp - 176#64) s0.regs.regs j ∗ memRegion ((s0.sp - 176#64) - 5264#64) 5216 ∗ ((s0.sp - 176#64) ↦₆₄ v0) ∗ Pr ((s0.sp - 176#64) + 8#64) v1 v2 ∗ memRegion ((s0.sp - 176#64) + 0x18#64) 12 ∗ (((s0.sp - 176#64) + 0x24#64) ↦ₛ bs) ∗ (((s0.sp - 176#64) + 0x28#64) ↦₆₄ v3) ∗ bytesIn roC (s0.readReg64 .x0) (c.take 8) ∗ bytesIn roC ((s0.readReg64 .x0) + BitVec.ofNat 64 8 + BitVec.ofNat 64 32) ((c.drop 8).drop 32) ∗ W ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗ UserSpace.within (libState Rep env g.q) ∗ R) := Satisfies.of_eq hs (by ac_rfl)
    have hrN := readable_of_bytesIn hN2
    have hu := unpack64_read hrN 0 (by simp [hn24])
    have hcr := canRead_slice hrN 0 8 (by simp [hn24])
    simp only [BitVec.add_zero, List.drop_zero] at hu hcr
    refine gS hP hR.running hR.code (ex_ldr64_gpr_v 8#5 27#5 (by decide) (by decide) 0x10#64
      (x := (s0.readReg64 .x6)) k27 hcr) ?_
    rw [A4]
    -- the context and the nonce, whole again
    have hA2 : sf.mem ⊨ bytesIn roC (s0.readReg64 .x0) c ∗ (((s0.sp - 176#64) + 0x30#64) ↦ₛ hchacha20 key (g.nonce.take 16)) ∗ UserSpace.within (g.iovecsPreAt s0) ∗ UserSpace.within (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗ argPre g.nonceAt s0 rs (s0.readReg64 .x6) g.nonce ∗ memRegion ((s0.sp - 176#64) - BitVec.ofNat 64 48) 48 ∗ Lent env.pl ∗ SavedS (s0.sp - 176#64) s0.regs.regs j ∗ memRegion ((s0.sp - 176#64) - 5264#64) 5216 ∗ ((s0.sp - 176#64) ↦₆₄ v0) ∗ Pr ((s0.sp - 176#64) + 8#64) v1 v2 ∗ memRegion ((s0.sp - 176#64) + 0x18#64) 12 ∗ (((s0.sp - 176#64) + 0x24#64) ↦ₛ bs) ∗ (((s0.sp - 176#64) + 0x28#64) ↦₆₄ v3) ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗ UserSpace.within (libState Rep env g.q) ∗ R := by
      have h' : sf.mem ⊨ (bytesIn roN (s0.readReg64 .x6) g.nonce ∗ W) ∗ (bytesIn roC (s0.readReg64 .x0) c ∗ (((s0.sp - 176#64) + 0x30#64) ↦ₛ hchacha20 key (g.nonce.take 16)) ∗ memRegion ((s0.sp - 176#64) - BitVec.ofNat 64 48) 48 ∗ Lent env.pl ∗ SavedS (s0.sp - 176#64) s0.regs.regs j ∗ memRegion ((s0.sp - 176#64) - 5264#64) 5216 ∗ ((s0.sp - 176#64) ↦₆₄ v0) ∗ Pr ((s0.sp - 176#64) + 8#64) v1 v2 ∗ memRegion ((s0.sp - 176#64) + 0x18#64) 12 ∗ (((s0.sp - 176#64) + 0x24#64) ↦ₛ bs) ∗ (((s0.sp - 176#64) + 0x28#64) ↦₆₄ v3) ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗ UserSpace.within (libState Rep env g.q) ∗ R) := by
        rw [bytesIn_split roN (s0.readReg64 .x6) g.nonce 16 (by omega), bytesIn_split roC (s0.readReg64 .x0) c 8 (by omega),
          bytesIn_split roC ((s0.readReg64 .x0) + BitVec.ofNat 64 8) (c.drop 8) 32 (by simp; omega), hkey]
        exact Satisfies.of_eq hs (by ac_rfl)
      exact Satisfies.of_eq (sat_sep_mono h' hWent) (by ac_rfl)
    clear hs hN2
    -- 23: ldrb w9, [x19, #0x238]
    have hrC := readable_of_bytesIn hA2
    have hb568 := (hrC 568 (by omega)).1
    have hcr2 := canRead_slice hrC 568 1 (by omega)
    have htl : c[568]'(by omega) = BitVec.ofNat 8 tl := by
      have := hctx.2.2.2.2.1
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
    refine gS hP hR.running hR.code (ex_ldrb_off_v 9#5 19#5 (by decide) (by decide) 0x238#64
      (x := (s0.readReg64 .x0)) k19 hcr2) ?_
    rw [hb568, htl, zext_ofNat8 tl (by have := hctx.2.2.2.2.2.2; omega), A4]
    -- 24-31: the glue's arguments
    refine gS hP hR.running hR.code (ex_sub_imm_v 0#5 29#5 (by decide) (by decide) 0x020#12
      (y := (s0.sp - 176#64) + 0x30#64) (by rw [zx12 32]; simp [k29]; bv_omega)) ?_
    rw [A4]
    refine gS hP hR.running hR.code (ex_add_gpr_sp_v 6#5 (by decide) 0x024#12
      (y := (s0.sp - 176#64) + 0x24#64) (by rw [zx12 36])) ?_
    rw [A4]
    refine gS hP hR.running hR.code (ex_mov_v 1#5 20#5 (by decide) (by decide) (x := (s0.readReg64 .x1)) (by simp [k20])) ?_
    rw [A4]
    refine gS hP hR.running hR.code (ex_mov_v 2#5 21#5 (by decide) (by decide) (x := (s0.readReg64 .x2)) (by simp [k21])) ?_
    rw [A4]
    refine gS hP hR.running hR.code (ex_mov_v 3#5 24#5 (by decide) (by decide) (x := (s0.readReg64 .x3)) (by simp [k24])) ?_
    rw [A4]
    refine gS hP hR.running hR.code (ex_mov_v 4#5 23#5 (by decide) (by decide) (x := (s0.readReg64 .x4)) (by simp [k23])) ?_
    rw [A4]
    refine gS hP hR.running hR.code (ex_mov_v 5#5 22#5 (by decide) (by decide) (x := (s0.readReg64 .x5)) (by simp [k22])) ?_
    rw [A4]
    refine gS hP hR.running hR.code (ex_movz32_v 7#5 (by decide) 0x000c#16 (y := 12#64) (by decide)) ?_
    rw [A4]
    -- 32: str wzr, [sp, #0x24]
    obtain ⟨hw32, hm32⟩ := sat_write32_zero
      (Satisfies.of_eq hA2 (by ac_rfl) : sf.mem ⊨ (((s0.sp - 176#64) + 0x24#64) ↦ₛ bs) ∗ (bytesIn roC (s0.readReg64 .x0) c ∗ (((s0.sp - 176#64) + 0x30#64) ↦ₛ hchacha20 key (g.nonce.take 16)) ∗ UserSpace.within (g.iovecsPreAt s0) ∗ UserSpace.within (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗ argPre g.nonceAt s0 rs (s0.readReg64 .x6) g.nonce ∗ memRegion ((s0.sp - 176#64) - BitVec.ofNat 64 48) 48 ∗ Lent env.pl ∗ SavedS (s0.sp - 176#64) s0.regs.regs j ∗ memRegion ((s0.sp - 176#64) - 5264#64) 5216 ∗ ((s0.sp - 176#64) ↦₆₄ v0) ∗ Pr ((s0.sp - 176#64) + 8#64) v1 v2 ∗ memRegion ((s0.sp - 176#64) + 0x18#64) 12 ∗ (((s0.sp - 176#64) + 0x28#64) ↦₆₄ v3) ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗ UserSpace.within (libState Rep env g.q) ∗ R)) hbs
    have hC32 := cl_write32 hR.code hw32 0#32
    refine gS hP hR.running hR.code (ex_str32_xzr_sp 0x24#64 hal1 hw32) ?_
    rw [A4]
    generalize sf.mem.write32 ((s0.sp - 176#64) + 0x24#64) 0#32 = m32 at hm32 hC32 ⊢
    -- 33: stur x8, [sp, #0x28]
    have h33 : m32 ⊨ (((s0.sp - 176#64) + 0x28#64) ↦₆₄ v3) ∗ (bytesIn roC (s0.readReg64 .x0) c ∗ (((s0.sp - 176#64) + 0x30#64) ↦ₛ hchacha20 key (g.nonce.take 16)) ∗ UserSpace.within (g.iovecsPreAt s0) ∗ UserSpace.within (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗ argPre g.nonceAt s0 rs (s0.readReg64 .x6) g.nonce ∗ memRegion ((s0.sp - 176#64) - BitVec.ofNat 64 48) 48 ∗ Lent env.pl ∗ SavedS (s0.sp - 176#64) s0.regs.regs j ∗ memRegion ((s0.sp - 176#64) - 5264#64) 5216 ∗ ((s0.sp - 176#64) ↦₆₄ v0) ∗ Pr ((s0.sp - 176#64) + 8#64) v1 v2 ∗ memRegion ((s0.sp - 176#64) + 0x18#64) 12 ∗ (((s0.sp - 176#64) + 0x24#64) ↦ₛ zeros 4) ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗ UserSpace.within (libState Rep env g.q) ∗ R) := Satisfies.of_eq hm32 (by ac_rfl)
    have r33 := sat64_read h33
    have hm33 := sat64_write h33 (sf.mem.read64 ((s0.readReg64 .x6) + 0x10#64))
    have hC33 := cl_write64 hC32 r33.2.2 (sf.mem.read64 ((s0.readReg64 .x6) + 0x10#64))
    refine gS hP hR.running hC32 (ex_stur64_sp_v 8#5 (by decide) 0x28#64 hal1 (x := (sf.mem.read64 ((s0.readReg64 .x6) + 0x10#64)))
      (by simp) r33.2.2) ?_
    rw [A4]
    generalize m32.write64 ((s0.sp - 176#64) + 0x28#64) (sf.mem.read64 ((s0.readReg64 .x6) + 0x10#64)) = m33 at hm33 hC33 ⊢
    -- 34: stp x25, x9, [sp, #8]
    obtain ⟨hw34a, hw34b, hm34⟩ := pr_write (Satisfies.of_eq hm33 (by ac_rfl) : m33 ⊨ Pr ((s0.sp - 176#64) + 8#64) v1 v2 ∗ (bytesIn roC (s0.readReg64 .x0) c ∗ (((s0.sp - 176#64) + 0x30#64) ↦ₛ hchacha20 key (g.nonce.take 16)) ∗ UserSpace.within (g.iovecsPreAt s0) ∗ UserSpace.within (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗ argPre g.nonceAt s0 rs (s0.readReg64 .x6) g.nonce ∗ memRegion ((s0.sp - 176#64) - BitVec.ofNat 64 48) 48 ∗ Lent env.pl ∗ SavedS (s0.sp - 176#64) s0.regs.regs j ∗ memRegion ((s0.sp - 176#64) - 5264#64) 5216 ∗ ((s0.sp - 176#64) ↦₆₄ v0) ∗ memRegion ((s0.sp - 176#64) + 0x18#64) 12 ∗ (((s0.sp - 176#64) + 0x24#64) ↦ₛ zeros 4) ∗ (((s0.sp - 176#64) + 0x28#64) ↦₆₄ (sf.mem.read64 ((s0.readReg64 .x6) + 0x10#64))) ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗ UserSpace.within (libState Rep env g.q) ∗ R))
      (BitVec.ofNat 64 g.as.length) (BitVec.ofNat 64 tl)
    have hC34 := cl_stp hC33 hw34a hw34b (BitVec.ofNat 64 g.as.length) (BitVec.ofNat 64 tl)
    refine gS hP hR.running hC33 (ex_stp64_sp_v 25#5 9#5 (by decide) (by decide) 8#64 hal1
      (x := BitVec.ofNat 64 g.as.length) (y := BitVec.ofNat 64 tl) (by simp [k25]) (by simp) hw34a hw34b) ?_
    rw [A4]
    generalize (m33.write64 ((s0.sp - 176#64) + 8#64) (BitVec.ofNat 64 g.as.length)).write64 ((s0.sp - 176#64) + 8#64 + 8#64) (BitVec.ofNat 64 tl) = m34
      at hm34 hC34 ⊢
    -- 35: str x26, [sp]
    have h35 : m34 ⊨ ((s0.sp - 176#64) ↦₆₄ v0) ∗ (bytesIn roC (s0.readReg64 .x0) c ∗ (((s0.sp - 176#64) + 0x30#64) ↦ₛ hchacha20 key (g.nonce.take 16)) ∗ UserSpace.within (g.iovecsPreAt s0) ∗ UserSpace.within (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗ argPre g.nonceAt s0 rs (s0.readReg64 .x6) g.nonce ∗ memRegion ((s0.sp - 176#64) - BitVec.ofNat 64 48) 48 ∗ Lent env.pl ∗ SavedS (s0.sp - 176#64) s0.regs.regs j ∗ memRegion ((s0.sp - 176#64) - 5264#64) 5216 ∗ Pr ((s0.sp - 176#64) + 8#64) (BitVec.ofNat 64 g.as.length) (BitVec.ofNat 64 tl) ∗ memRegion ((s0.sp - 176#64) + 0x18#64) 12 ∗ (((s0.sp - 176#64) + 0x24#64) ↦ₛ zeros 4) ∗ (((s0.sp - 176#64) + 0x28#64) ↦₆₄ (sf.mem.read64 ((s0.readReg64 .x6) + 0x10#64))) ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗ UserSpace.within (libState Rep env g.q) ∗ R) := Satisfies.of_eq hm34 (by ac_rfl)
    have r35 := sat64_read h35
    have hm35 := sat64_write h35 av
    have hC35 := cl_write64 hC34 r35.2.2 av
    refine gS hP hR.running hC34 (ex_str64_sp_v 26#5 (by decide) 0#64 hal1 (x := av) (by simp [k26])
      (by rw [BitVec.add_zero]; exact r35.2.2)) ?_
    rw [A4, BitVec.add_zero]
    generalize m34.write64 (s0.sp - 176#64) av = m35 at hm35 hC35 ⊢
    have hav35 := (sat64_read hm35).1
    -- 36: bl chacha20_poly1305_sealv
    show Reach _ _ (mkS sf (env.pl.base + BitVec.ofNat 64 3724) _ _ _ _ _) _
    refine bl_fn hP bl_S36 sym_glueS (wordAt_S 36 (by decide) _ rfl _ rfl) hR.running hC35 ?_
    -- the glue
    have hX35 : m35 ⊨ (UserSpace.within (g.iovecsPreAt s0) ∗ UserSpace.within (s0.readReg64 .x3 ↦ₛ g.tagBuf)) ∗ (bytesIn roC (s0.readReg64 .x0) c ∗ (((s0.sp - 176#64) + 0x30#64) ↦ₛ hchacha20 key (g.nonce.take 16)) ∗ argPre g.nonceAt s0 rs (s0.readReg64 .x6) g.nonce ∗ memRegion ((s0.sp - 176#64) - BitVec.ofNat 64 48) 48 ∗ Lent env.pl ∗ SavedS (s0.sp - 176#64) s0.regs.regs j ∗ memRegion ((s0.sp - 176#64) - 5264#64) 5216 ∗ ((s0.sp - 176#64) ↦₆₄ av) ∗ Pr ((s0.sp - 176#64) + 8#64) (BitVec.ofNat 64 g.as.length) (BitVec.ofNat 64 tl) ∗ memRegion ((s0.sp - 176#64) + 0x18#64) 12 ∗ (((s0.sp - 176#64) + 0x24#64) ↦ₛ zeros 4) ∗ (((s0.sp - 176#64) + 0x28#64) ↦₆₄ (sf.mem.read64 ((s0.readReg64 .x6) + 0x10#64))) ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗ UserSpace.within (libState Rep env g.q) ∗ R) :=
      Satisfies.of_eq hm35 (by ac_rfl)
    have hsame : SameOn s0.mem m35 rs := sameOn_of_det hdet h6 hX35
    have hsub : ∀ v0 v1, g.vs = [v0, v1] → ∀ r ∈ outRegions [v0], r ∈ rs := by
      intro v0 v1 he; rw [← hrs]; exact outRegions_sub g _ v0 v1 he
    have hbK : Bnd (bytesIn false ((s0.sp - 176#64) + 48#64) (xSubkey key g.nonce)) :=
      Bnd_bytesIn' _ _ _ (fun _ => by
        rw [xSubkey_length]; exact rng_at hrng 5312 32 (by omega) (by bv_omega))
    have hbW : Bnd (wordsAt (s0.sp - 176#64) [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 tl]) :=
      Bnd_words _ _ (rng_at hrng 5264 24 (by omega) (by bv_omega))
    have hbX : Bnd (bytesIn false ((s0.sp - 176#64) + 36#64) (xNonce g.nonce)) :=
      Bnd_bytesIn' _ _ _ (fun _ => by
        rw [xNonce_length _ hn24]; exact rng_at hrng 5300 12 (by omega) (by bv_omega))
    have hbF : Bnd (memRegion ((s0.sp - 176#64) - 5264#64) 5264) :=
      Bnd_memRegion _ _ (rng_at hrng 0 5264 (by omega) (by bv_omega))
    refine call_codeOk_gen (spec := gSealvSpec 5264 Rep)
      (xSubkey key g.nonce, false, tl, gX g (xNonce g.nonce)) hG.2 hE (fnAddr_of sym_glueS).symm
      (SavedS (s0.sp - 176#64) s0.regs.regs j ∗ memRegion ((s0.sp - 176#64) + 0x18#64) 12 ∗ bytesIn roC (s0.readReg64 .x0) c ∗ argPre g.nonceAt s0 rs (s0.readReg64 .x6) g.nonce ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ R) hR.running hal1 hC35 (fun sf' hs' => steps_cl hs' hC35) ?_ ?_ ?_
    · simp only [gSealvSpec, Spec.allowOomWhen, frame, stackFrame, mkS_sp, mkS_readGpr, upd_apply,
        gX_vs, gX_as, gX_roI, gX_roA, gX_tagBuf, gX_lenCell, gX_q, gX_nonce, gX_nonceAt,
        gX_iovecsPreAt, gX_sealRegions]
      simp (config := { decide := true }) only [↓reduceIte]
      rw [hrs]
      refine Satisfies.mono (sepConj_mono (within_sep_mono (within_sep_mono (pure_within _)
        (within_sep_mono (bnd_within hbK) (within_sep_mono
          (Entails.trans (within_sep_mono (bnd_within hbW) (Entails.refl _)) (within_exists_intro (fun x => wordsAt (s0.sp - 176#64) [x, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 tl] ∗
            arraysPre g.roI g.roA (s0.readReg64 .x1) x g.vs g.as) av))
        (within_sep_mono (within_mono (iov_tr g hsame hsub rfl))
        (within_sep_mono (within_mono (aad_tr g.as hsame rfl))
        (within_sep_mono (Entails.refl _) (within_sep_mono (Entails.refl _)
        (within_sep_mono (bnd_within hbX) (within_sep_mono (Entails.refl _) (bnd_within hbF))))))))))
        (bnd_within hbl)) (Entails.refl _)) ?_
      rw [sepConj_assoc, sepConj_assoc, sat_pure_sep]
      refine ⟨⟨xSubkey_length _ _, hctx.2.2.2.2.2.1, hctx.2.2.2.2.2.2, hnoal, gX_sealShape hshape,
        hsized, hx2, hx4, hlen8, by rw [xNonce_length _ hn24]; rfl⟩, ?_⟩
      have hc : m35 ⊨ ((((s0.sp - 176#64) + 0x30#64) ↦ₛ hchacha20 key (g.nonce.take 16)) ∗ (((s0.sp - 176#64) ↦₆₄ av) ∗ Pr ((s0.sp - 176#64) + 8#64) (BitVec.ofNat 64 g.as.length) (BitVec.ofNat 64 tl)) ∗ ((((s0.sp - 176#64) + 0x24#64) ↦ₛ zeros 4) ∗ (((s0.sp - 176#64) + 0x28#64) ↦₆₄ (sf.mem.read64 ((s0.readReg64 .x6) + 0x10#64)))) ∗ (memRegion ((s0.sp - 176#64) - 5264#64) 5216 ∗ memRegion ((s0.sp - 176#64) - BitVec.ofNat 64 48) 48)) ∗
          (bytesIn roC (s0.readReg64 .x0) c ∗ UserSpace.within (g.iovecsPreAt s0) ∗ UserSpace.within (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗ argPre g.nonceAt s0 rs (s0.readReg64 .x6) g.nonce ∗ Lent env.pl ∗ SavedS (s0.sp - 176#64) s0.regs.regs j ∗ memRegion ((s0.sp - 176#64) + 0x18#64) 12 ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗ UserSpace.within (libState Rep env g.q) ∗ R) := Satisfies.of_eq hm35 (by ac_rfl)
      have hc2 := Satisfies.mono (sepConj_mono (sepConj_mono (Entails.refl _) (sepConj_mono
        (words3 _ _ _ _) (sepConj_mono (xn_bytes _ ((s0.sp - 176#64) + 0x28#64) _ (by bv_omega))
        (merge_at _ _ 5216 48 (by bv_omega) (by decide) (by decide))))) (Entails.refl _)) hc
      simp only [Nat.reduceAdd] at hc2
      rw [xNonce_eq g.nonce _ hu, ← bytesIn_false ((s0.sp - 176#64) + 48#64), ← bytesIn_false ((s0.sp - 176#64) + 0x24#64),
        show hchacha20 key (g.nonce.take 16) = xSubkey key g.nonce from rfl] at hc2
      exact Satisfies.of_eq hc2 (by ac_rfl)
    · intro sf2 hR2 hs2
      have hpc37 : sf2.pc = A env.pl FS 37 := by
        rw [hR2.pc, upd_same]; unfold A FS; rw [BitVec.add_assoc]; rfl
      refine Reach.congr (mkS_self sf2) ?_
      rw [hpc37, hR2.sp]
      refine gS hP hR2.running hR2.code (ex_b 0x24#64) ?_
      rw [Abr env.pl FS 37 46 _ (by decide)]
      refine epiS hP hR2.running hR2.code hal1 (swap3 hs2) fun r' hr' => ?_
      refine Reach.done (outcome_of_done (done_of_mkS hR2.running rfl (by bv_omega) ?_ ?_ ?_))
      · intro k h1 h2
        by_cases h28 : k = 28#5
        · subst h28
          rw [hr'.2.1, hR2.kept 28#5 (by decide) (by decide)]
          simp [k28]
        · exact hr'.1 k h1 (by omega) h28
      · intro k h1 h2
        rw [hR2.vkept k h1 h2, hR.vkept k h1 h2]
      · have hm' := post_arrange hs2 (savedS_region _ _ _)
        refine postS_ok Rep cpu env c key tl roC g s0 _ sf2 _ av rs hn24 hav ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hm'
        · exact hav35
        · rfl
        · simp
        · simp
        · simp
        · simp
        · simp
        · rw [readReg32_mkS0, hr'.2.2]
          rfl
    · intro sf2 ho hs
      rcases ho with ⟨⟨_, _, h⟩, _⟩ | ⟨_, hp⟩ | ⟨_, _, hx⟩ | ⟨hoom, hm'⟩
      · exact absurd h hs
      · exact (sat_false hp).elim
      · exact (sat_false hx).elim
      · simp only [UserSpace.Spec.within, withData, gSealvSpec, Spec.allowOomWhen] at hm'
        obtain ⟨hq, h⟩ := sat_pure_sep.mp hm'
        simp only [gX_q, gX_tagBuf, gX_nonce, gX_vs, xNonce_length _ hn24] at hq
        refine Or.inr (Or.inr (Or.inr ⟨hoom, ?_⟩))
        simp only [withData, xSealvSpec, Spec.allowOomWhen]
        refine sat_pure_sep.mpr ⟨⟨hq.1, by rw [hn24, sealErr_x24]; exact hq.2⟩, ?_⟩
        repeat (replace h := sat_drop_left h)
        exact h
  -- the error path: `ERR_put_error(30, 0, 121, file, 244)`, return 0
  have hne : s0.regs.regs 7#5 ≠ BitVec.ofNat 64 24 := by
    intro e; apply hn24; rw [← hx7, ← hr7, e]; rfl
  refine gS hP hrun hCm (ex_bcond .NE 0x74#64) ?_
  rw [ne_cmp, decide_eq_true hne, if_pos rfl, Abr env.pl FS 9 38 _ (by decide)]
  obtain ⟨q1, hq1⟩ : ∃ q, T.relocAt? 3732 = some q := Option.isSome_iff_exists.mp (by decide +kernel)
  obtain ⟨q2, hq2⟩ : ∃ q, T.relocAt? (3732 + 4) = some q :=
    Option.isSome_iff_exists.mp (by decide +kernel)
  show Reach _ _ (mkS s0 (env.pl.base + BitVec.ofNat 64 3732) _ _ _ _ _) _
  refine adrp_add hP hq1 hq2 relax_S (n := 3#5) (wordAt_S 38 (by decide) _ rfl _ rfl)
    (wordAt_S 39 (by decide) _ rfl _ rfl) (by decide) hrun hCm ?_
  show Reach _ _ (mkS s0 (A env.pl FS 40) _ _ _ _ _) _
  refine gS hP hrun hCm (ex_movz32 0#5 (by decide) 0x001e#16) ?_
  rw [A4]
  refine gS hP hrun hCm (ex_mov_wzr 1#5 (by decide)) ?_
  rw [A4]
  refine gS hP hrun hCm (ex_movz32 2#5 (by decide) 0x0079#16) ?_
  rw [A4]
  refine gS hP hrun hCm (ex_movz32 4#5 (by decide) 0x00f4#16) ?_
  rw [A4]
  show Reach _ _ (mkS s0 (env.pl.base + BitVec.ofNat 64 3756) _ _ _ _ _) _
  refine bl_fn hP bl_S44 sym_put (wordAt_S 44 (by decide) _ rfl _ rfl) hrun hCm ?_
  -- `ERR_put_error`
  have hm1 : m ⊨ memRegion (s0.sp - 176#64 - 5264#64) (1008 + 4256) ∗
      (SavedS (s0.sp - 176#64) s0.regs.regs j ∗ memRegion (s0.sp - 176#64) 80 ∗
      bytesIn roN (s0.readReg64 .x6) g.nonce ∗ W ∗ Lent env.pl ∗
      bytesIn roC (s0.readReg64 .x0) c ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
      UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
      UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗
      UserSpace.within (libState Rep env g.q) ∗ R) :=
    Satisfies.of_eq hm (by ac_rfl)
  have hm2 := sat_sep_mono hm1 (split_at _ (s0.sp - 176#64 - BitVec.ofNat 64 4256) 1008 4256
    (by bv_omega) (by decide))
  rw [sepConj_assoc] at hm2
  have hm3 : m ⊨ ((libState Rep env g.q ∗ memRegion (s0.sp - 176#64 - BitVec.ofNat 64 4256) 4256) ∗
      Lent env.pl) ∗
      (SavedS (s0.sp - 176#64) s0.regs.regs j ∗ memRegion (s0.sp - 176#64 - 5264#64) 1008 ∗
      memRegion (s0.sp - 176#64) 80 ∗
      bytesIn roN (s0.readReg64 .x6) g.nonce ∗ W ∗
      bytesIn roC (s0.readReg64 .x0) c ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
      UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
      UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗
      R) := by
    have : m ⊨ UserSpace.within (libState Rep env g.q) ∗
      (memRegion (s0.sp - 176#64 - BitVec.ofNat 64 4256) 4256 ∗ Lent env.pl ∗
      SavedS (s0.sp - 176#64) s0.regs.regs j ∗ memRegion (s0.sp - 176#64 - 5264#64) 1008 ∗
      memRegion (s0.sp - 176#64) 80 ∗
      bytesIn roN (s0.readReg64 .x6) g.nonce ∗ W ∗
      bytesIn roC (s0.readReg64 .x0) c ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
      UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
      UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗
      R) := Satisfies.of_eq hm2 (by ac_rfl)
    exact Satisfies.of_eq (sat_sep_mono this (within_elim _)) (by ac_rfl)
  clear hm hm1 hm2
  refine call_codeOkAll_gen (spec := putErrorSpec 4256 Rep) g.q hE4.2 hE (fnAddr_of sym_put).symm
    (SavedS (s0.sp - 176#64) s0.regs.regs j ∗ memRegion (s0.sp - 176#64 - 5264#64) 1008 ∗
      memRegion (s0.sp - 176#64) 80 ∗
      bytesIn roN (s0.readReg64 .x6) g.nonce ∗ W ∗
      bytesIn roC (s0.readReg64 .x0) c ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
      UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
      UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗
      R)
    hrun hal1 hCm (fun sf hs => steps_cl hs hCm) ?_ ?_ ?_
  · simp only [putErrorSpec, Spec.allowOomWhen, frame, stackFrame, mkS_sp]
    rw [sepConj_assoc, sepConj_assoc, sat_pure_sep]
    refine ⟨Or.inl ?_, Satisfies.of_eq hm3 (by ac_rfl)⟩
    show BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 30#16))) ≠ 2#32
    decide
  · intro sf hR hs
    simp only [putErrorSpec, Spec.allowOomWhen, frame, stackFrame, mkS_sp] at hs
    rw [packOf_30_121 _ (by rw [readReg32_mkS0]; simp) (by rw [readReg32_mkS2]; simp)] at hs
    have hpc45 : sf.pc = A env.pl FS 45 := by
      rw [hR.pc, upd_same]; unfold A FS; rw [BitVec.add_assoc]; rfl
    refine Reach.congr (mkS_self sf) ?_
    rw [hpc45, hR.sp]
    refine gS hP hR.running hR.code (ex_mov_wzr 0#5 (by decide)) ?_
    rw [A4]
    have hs2 : sf.mem ⊨ SavedS (s0.sp - 176#64) s0.regs.regs j ∗
        (memRegion (s0.sp - 176#64 - 5264#64) 1008 ∗
        memRegion (s0.sp - 176#64 - BitVec.ofNat 64 4256) 4256 ∗ memRegion (s0.sp - 176#64) 80 ∗
        (bytesIn roN (s0.readReg64 .x6) g.nonce ∗ W) ∗
        libPushed Rep env g.q eUnsupportedNonceSize ∗ Lent env.pl ∗
        bytesIn roC (s0.readReg64 .x0) c ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
        UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
        UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗
        R) := Satisfies.of_eq hs (by ac_rfl)
    refine epiS hP hR.running hR.code hal1 hs2 fun r' hr' => ?_
    refine Reach.done (outcome_of_done (done_of_mkS hR.running rfl (by bv_omega) ?_ ?_ ?_))
    · intro k h1 h2
      by_cases h28 : k = 28#5
      · subst h28
        rw [hr'.2.1, upd_ne _ _ (by decide), hR.kept 28#5 (by decide) (by decide)]
        simp
      · exact hr'.1 k h1 (by omega) h28
    · intro k h1 h2
      exact hR.vkept k h1 h2
    · refine postS_err Rep cpu env c key tl roC g s0 _ av rs hn24 hav ?_ hnoal ?_
      · rw [readReg32_mkS0, hr'.2.2]; simp
      · have hF := frame_merge_err s0.sp 176 (by decide) (by decide)
        simp only [Nat.reduceAdd, Nat.reduceSub] at hF
        have e1 : sf.mem ⊨ (memRegion (s0.sp - 176#64 - 5264#64) 1008 ∗
            memRegion (s0.sp - 176#64 - BitVec.ofNat 64 4256) 4256 ∗ memRegion (s0.sp - 176#64) 80 ∗
            SavedS (s0.sp - 176#64) s0.regs.regs j) ∗
            (bytesIn roN (s0.readReg64 .x6) g.nonce ∗ W) ∗
            (libPushed Rep env g.q eUnsupportedNonceSize ∗ Lent env.pl ∗
            bytesIn roC (s0.readReg64 .x0) c ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
            UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
            UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗
            R) := Satisfies.of_eq hs2 (by ac_rfl)
        have e2 := Satisfies.mono (sepConj_mono (Entails.trans (sepConj_mono (Entails.refl _)
          (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (savedS_region _ _ _)))) hF)
          (sepConj_mono hWent (Entails.refl _))) e1
        exact Satisfies.of_eq e2 (by ac_rfl)
  · intro sf ho hs
    rcases ho with ⟨⟨_, _, h⟩, _⟩ | ⟨_, hp⟩ | ⟨_, _, hx⟩ | ⟨hoom, hm'⟩
    · exact absurd h hs
    · exact (sat_false hp).elim
    · exact (sat_false hx).elim
    · simp only [withData, putErrorSpec, Spec.allowOomWhen] at hm'
      obtain ⟨hq, h⟩ := sat_pure_sep.mp hm'
      refine Or.inr (Or.inr (Or.inr ⟨hoom, ?_⟩))
      simp only [withData, xSealvSpec, Spec.allowOomWhen]
      refine sat_pure_sep.mpr ⟨⟨hq, by rw [sealErr_xne hn24]; rfl⟩, ?_⟩
      repeat (replace h := sat_drop_left h)
      exact h

end ChachaPoly2XGlue

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace ChachaPoly2XGlue

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Fw

theorem openv_ok (Rep : LibRep)
    (hG : internalOk glueOpenvSym (gOpenvSpec 5264 Rep))
    (hH : internalOkAll hchachaSym (fun _ _ => hchachaSpec 48))
    (hE4 : internalOkAll "ERR_put_error" (putErrorSpec 4256 Rep)) :
    internalOk xOpenvSym (xOpenvSpec 5424 Rep) := by
  refine internalOk_of FO sym_xO mem_xO ?_
  refine codeOk_of' fun cpu env ex x R s0 hEn hW => ?_
  obtain ⟨hE, hpc, hrun, -, hal, hCL⟩ := hEn
  obtain ⟨c, key, tl, roC, g⟩ := x
  simp only [xOpenvSpec, Spec.allowOomWhen] at hW
  have hP := placeable hE
  have h1 := sat_sep_mono hW (wsplit2 _ _
    (wsplit2 _ _ (within_elim _) (wsplit2 _ _ (within_elim _) (wsplit2 _ _
      (Entails.trans (within_exists_ent _) (sepExists_mono fun _ =>
        wsplit2 _ _ (within_elim _) (Entails.refl _)))
      (wsplit2 _ _ (Entails.refl _) (wsplit2 _ _ (Entails.refl _) (wsplit2 _ _ (within_elim _)
        (wsplit2 _ _ (Entails.refl _) (wsplit2 _ _ (Entails.refl _) (memRegion_range _ _))))))))) (Entails.refl _))
  rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at h1
  obtain ⟨⟨hctx, hnoal, hshape, hsized, hx2, hx4, hx6⟩, h1⟩ := h1
  obtain ⟨av, h2⟩ := sat_pull_exists h1
  clear h1
  generalize hrs : outRegions g.vs = rs at h2
  have h3 : s0.mem ⊨ ⌜0 < 5424 → UserSpace.Range (s0.sp - BitVec.ofNat 64 5424) 5424⌝ ∗
      (UserSpace.within (Lent env.pl) ∗ (UserSpace.within (iovecsPre g.vs) ∗ argPre g.nonceAt s0 rs (s0.readReg64 .x3) g.nonce ∗ bytesIn roC (s0.readReg64 .x0) c ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (bytesIn g.roT (s0.readReg64 .x5) g.tagBuf) ∗ UserSpace.within (libState Rep env g.q) ∗ memRegion (s0.sp - BitVec.ofNat 64 5424) 5424 ∗ R)) :=
    Satisfies.of_eq h2 (by ac_rfl)
  obtain ⟨hrng, h4⟩ := sat_pure_sep.mp h3
  replace hrng := hrng (by decide)
  have hbl := bnd_lent h4
  have h5 := unwithin h4
  clear h2 h3 h4
  -- the nonce, owned
  have h6 : s0.mem ⊨ UserSpace.within (iovecsPre g.vs) ∗ (argPre g.nonceAt s0 rs (s0.readReg64 .x3) g.nonce ∗ (Lent env.pl ∗ bytesIn roC (s0.readReg64 .x0) c ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (bytesIn g.roT (s0.readReg64 .x5) g.tagBuf) ∗ UserSpace.within (libState Rep env g.q) ∗ memRegion (s0.sp - BitVec.ofNat 64 5424) 5424 ∗ R)) :=
    Satisfies.of_eq h5 (by ac_rfl)
  have hdet : ∀ r ∈ rs, ∀ y, InRegion r.1 r.2 y → Det (UserSpace.within (iovecsPre g.vs)) y := by
    intro r hr y hy
    rw [← hrs] at hr
    obtain ⟨v, hv, e⟩ := mem_outRegions hr
    subst e; exact det_within (det_iovecsPre g.vs hnoal hv hy)
  have hn64 : g.nonce.length < 2 ^ 64 := by rw [← hx4]; exact BitVec.isLt _
  obtain ⟨roN, W, h7, hWent⟩ := nonce_pkg hn64 (fun _ => hdet) h6
  clear h5
  -- the frame
  have h8 : s0.mem ⊨ memRegion (s0.sp - BitVec.ofNat 64 (5264 + 160)) (5264 + 160) ∗
      (bytesIn roN (s0.readReg64 .x3) g.nonce ∗ W ∗ Lent env.pl ∗ bytesIn roC (s0.readReg64 .x0) c ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (bytesIn g.roT (s0.readReg64 .x5) g.tagBuf) ∗ UserSpace.within (libState Rep env g.q) ∗ R) := Satisfies.of_eq h7 (by ac_rfl)
  have h9 := sat_sep_mono h8 (frame_split3 s0.sp 5264 160 (by decide) (by decide))
  simp only [Nat.reduceSub] at h9
  rw [sepConj_assoc, sepConj_assoc] at h9
  have h10 : s0.mem ⊨ memRegion ((s0.sp - 160#64) + 0x50#64) 80 ∗ (memRegion ((s0.sp - 160#64) - 5264#64) 5264 ∗ memRegion (s0.sp - 160#64) 80 ∗ bytesIn roN (s0.readReg64 .x3) g.nonce ∗ W ∗ Lent env.pl ∗ bytesIn roC (s0.readReg64 .x0) c ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (bytesIn g.roT (s0.readReg64 .x5) g.tagBuf) ∗ UserSpace.within (libState Rep env g.q) ∗ R) :=
    Satisfies.of_eq h9 (by ac_rfl)
  clear h7 h8 h9
  refine Reach.congr (s' := mkS s0 (A env.pl FO 0) s0.regs.regs s0.sp s0.pstate s0.mem
    s0.vregs.regs) (by rw [show A env.pl FO 0 = s0.pc from hpc.symm]; rfl) ?_
  refine proO hP hrun hCL hal h10 fun m hCm hm => ?_
  clear h10
  have hr4 : s0.regs.regs 4#5 = s0.readReg64 .x4 := (readGpr_eq s0 4#5 (by decide)).symm
  have hal1 : (s0.sp - 160#64) &&& 0b1111#64 = 0#64 := al16_sub s0.sp 160 (by decide) (by decide) hal
  have hav : s0.mem.read64 s0.sp = av := by
    have : s0.mem ⊨ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ (UserSpace.within (iovecsPre g.vs) ∗ argPre g.nonceAt s0 rs (s0.readReg64 .x3) g.nonce ∗ Lent env.pl ∗ bytesIn roC (s0.readReg64 .x0) c ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (bytesIn g.roT (s0.readReg64 .x5) g.tagBuf) ∗ UserSpace.within (libState Rep env g.q) ∗ memRegion (s0.sp - BitVec.ofNat 64 5424) 5424 ∗ R) := Satisfies.of_eq h6 (by ac_rfl)
    exact (wordsAt_read this).1
  by_cases hn24 : g.nonce.length = 24
  · -- the 24-byte nonce
    have heq : s0.regs.regs 4#5 = BitVec.ofNat 64 24 := by
      rw [hr4]; apply BitVec.eq_of_toNat_eq; rw [hx4, hn24]; rfl
    have hq : ∀ i : BitVec 5, i ≠ 31#5 → s0.regs.regs i = s0.readReg64 (.gpr i) :=
      fun i h => (readGpr_eq s0 i h).symm
    have hct : c.length = 576 := hctx.1
    have hkey : (c.drop 8).take 32 = key := hctx.2.2.2.1
    have hw2 := wordsAt_read2 (Satisfies.of_eq hm (by ac_rfl) : m ⊨ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ (SavedO (s0.sp - 160#64) s0.regs.regs ∗ memRegion ((s0.sp - 160#64) - 5264#64) 5264 ∗ memRegion (s0.sp - 160#64) 80 ∗ bytesIn roN (s0.readReg64 .x3) g.nonce ∗ W ∗ Lent env.pl ∗ bytesIn roC (s0.readReg64 .x0) c ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (bytesIn g.roT (s0.readReg64 .x5) g.tagBuf) ∗ UserSpace.within (libState Rep env g.q) ∗ R))
    have hm1 := Satisfies.mono (sepConj_mono (Entails.refl _) (sepConj_mono
      (split_at _ ((s0.sp - 160#64) - BitVec.ofNat 64 48) 5216 48 (by bv_omega) (by decide))
      (sepConj_mono (stack80_split _) (Entails.refl _)))) hm
    rw [bytesIn_split roN (s0.readReg64 .x3) g.nonce 16 (by omega), bytesIn_split roC (s0.readReg64 .x0) c 8 (by omega),
      bytesIn_split roC ((s0.readReg64 .x0) + BitVec.ofNat 64 8) (c.drop 8) 32 (by simp; omega), hkey] at hm1
    obtain ⟨v0, v1, v2, v3, bs, hbs, hm2⟩ := stack_pieces
      (Satisfies.of_eq hm1 (by ac_rfl) : m ⊨ memRegion (s0.sp - 160#64) 8 ∗ memRegion ((s0.sp - 160#64) + 8#64) 16 ∗ memRegion ((s0.sp - 160#64) + 0x24#64) 4 ∗ memRegion ((s0.sp - 160#64) + 0x28#64) 8 ∗ (SavedO (s0.sp - 160#64) s0.regs.regs ∗ memRegion ((s0.sp - 160#64) - 5264#64) 5216 ∗ memRegion ((s0.sp - 160#64) - BitVec.ofNat 64 48) 48 ∗ memRegion ((s0.sp - 160#64) + 0x18#64) 12 ∗ memRegion ((s0.sp - 160#64) + 0x30#64) 32 ∗ bytesIn roN (s0.readReg64 .x3) (g.nonce.take 16) ∗ bytesIn roN ((s0.readReg64 .x3) + BitVec.ofNat 64 16) (g.nonce.drop 16) ∗ W ∗ Lent env.pl ∗ bytesIn roC (s0.readReg64 .x0) (c.take 8) ∗ bytesIn roC ((s0.readReg64 .x0) + BitVec.ofNat 64 8) key ∗ bytesIn roC ((s0.readReg64 .x0) + BitVec.ofNat 64 8 + BitVec.ofNat 64 32) ((c.drop 8).drop 32) ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (bytesIn g.roT (s0.readReg64 .x5) g.tagBuf) ∗ UserSpace.within (libState Rep env g.q) ∗ R))
    have hmh : m ⊨ memRegion ((s0.sp - 160#64) + 0x30#64) 32 ∗ bytesIn roC ((s0.readReg64 .x0) + BitVec.ofNat 64 8) key ∗ bytesIn roN (s0.readReg64 .x3) (g.nonce.take 16) ∗ memRegion ((s0.sp - 160#64) - BitVec.ofNat 64 48) 48 ∗ Lent env.pl ∗ (SavedO (s0.sp - 160#64) s0.regs.regs ∗ memRegion ((s0.sp - 160#64) - 5264#64) 5216 ∗ ((s0.sp - 160#64) ↦₆₄ v0) ∗ Pr ((s0.sp - 160#64) + 8#64) v1 v2 ∗ memRegion ((s0.sp - 160#64) + 0x18#64) 12 ∗ (((s0.sp - 160#64) + 0x24#64) ↦ₛ bs) ∗ (((s0.sp - 160#64) + 0x28#64) ↦₆₄ v3) ∗ bytesIn roC (s0.readReg64 .x0) (c.take 8) ∗ bytesIn roC ((s0.readReg64 .x0) + BitVec.ofNat 64 8 + BitVec.ofNat 64 32) ((c.drop 8).drop 32) ∗ bytesIn roN ((s0.readReg64 .x3) + BitVec.ofNat 64 16) (g.nonce.drop 16) ∗ W ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (bytesIn g.roT (s0.readReg64 .x5) g.tagBuf) ∗ UserSpace.within (libState Rep env g.q) ∗ R) :=
      Satisfies.of_eq hm2 (by ac_rfl)
    clear hm hm1 hm2
    refine gO hP hrun hCm (ex_bcond .NE 0x6c#64) ?_
    rw [ne_cmp, heq]
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [A4]
    refine gO hP hrun hCm (ex_mov_v 19#5 0#5 (by decide) (by decide) (x := (s0.readReg64 .x0)) (by simp [hq])) ?_
    rw [A4]
    have hspfp : s0.sp - 160#64 + 0x50#64 + 0x50#64 = s0.sp := by bv_omega
    refine gO hP hrun hCm (ex_ldp64_gpr_v 25#5 24#5 29#5 (by decide) (by decide) (by decide) 0x50#64
      (x := s0.sp - 160#64 + 0x50#64) (by simp) (by rw [hspfp]; exact hw2.2.1)
      (by rw [hspfp]; exact hw2.2.2.2)) ?_
    rw [hspfp, hw2.1, hw2.2.2.1, A4]
    refine gO hP hrun hCm (ex_sub_imm_v 0#5 29#5 (by decide) (by decide) 0x020#12
      (y := (s0.sp - 160#64) + 0x30#64) (by rw [zx12 32]; simp; bv_omega)) ?_
    rw [A4]
    refine gO hP hrun hCm (ex_mov_v 20#5 1#5 (by decide) (by decide) (x := (s0.readReg64 .x1)) (by simp [hq])) ?_
    rw [A4]
    refine gO hP hrun hCm (ex_add_imm_v 1#5 19#5 (by decide) (by decide) 0x008#12
      (y := (s0.readReg64 .x0) + BitVec.ofNat 64 8) (by rw [zx12 8]; simp [hq])) ?_
    rw [A4]
    refine gO hP hrun hCm (ex_mov_v 21#5 2#5 (by decide) (by decide) (x := (s0.readReg64 .x2)) (by simp [hq])) ?_
    rw [A4]
    refine gO hP hrun hCm (ex_mov_v 2#5 3#5 (by decide) (by decide) (x := (s0.readReg64 .x3)) (by simp [hq])) ?_
    rw [A4]
    refine gO hP hrun hCm (ex_mov_v 22#5 6#5 (by decide) (by decide) (x := (s0.readReg64 .x6)) (by simp [hq])) ?_
    rw [A4]
    refine gO hP hrun hCm (ex_mov_v 23#5 5#5 (by decide) (by decide) (x := (s0.readReg64 .x5)) (by simp [hq])) ?_
    rw [A4]
    refine gO hP hrun hCm (ex_mov_v 26#5 3#5 (by decide) (by decide) (x := (s0.readReg64 .x3)) (by simp [hq])) ?_
    rw [A4]
    show Reach _ _ (mkS s0 (env.pl.base + BitVec.ofNat 64 3872) _ _ _ _ _) _
    refine bl_fn hP bl_O19 sym_hchacha (wordAt_O 19 (by decide) _ rfl _ rfl) hrun hCm ?_
    refine hch_call hH hE hrun (SavedO (s0.sp - 160#64) s0.regs.regs ∗ memRegion ((s0.sp - 160#64) - 5264#64) 5216 ∗ ((s0.sp - 160#64) ↦₆₄ v0) ∗ Pr ((s0.sp - 160#64) + 8#64) v1 v2 ∗ memRegion ((s0.sp - 160#64) + 0x18#64) 12 ∗ (((s0.sp - 160#64) + 0x24#64) ↦ₛ bs) ∗ (((s0.sp - 160#64) + 0x28#64) ↦₆₄ v3) ∗ bytesIn roC (s0.readReg64 .x0) (c.take 8) ∗ bytesIn roC ((s0.readReg64 .x0) + BitVec.ofNat 64 8 + BitVec.ofNat 64 32) ((c.drop 8).drop 32) ∗ bytesIn roN ((s0.readReg64 .x3) + BitVec.ofNat 64 16) (g.nonce.drop 16) ∗ W ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (bytesIn g.roT (s0.readReg64 .x5) g.tagBuf) ∗ UserSpace.within (libState Rep env g.q) ∗ R) hal1 hCm (o := (s0.sp - 160#64) + 0x30#64)
      (k := (s0.readReg64 .x0) + BitVec.ofNat 64 8) (n := (s0.readReg64 .x3)) (key := key) (nonce := g.nonce.take 16)
      hctx.2.2.1 (by simp [hn24]) (by simp) (by simp) (by simp) hmh (fun sf hR hs => ?_)
    -- after `CRYPTO_hchacha20`
    have hpc20 : sf.pc = A env.pl FO 20 := by
      rw [hR.pc, upd_same]; unfold A FO; rw [BitVec.add_assoc]; rfl
    have k19 : sf.regs.regs 19#5 = (s0.readReg64 .x0) := by
      rw [hR.kept 19#5 (by decide) (by decide)]; simp [hq]
    have k20 : sf.regs.regs 20#5 = (s0.readReg64 .x1) := by
      rw [hR.kept 20#5 (by decide) (by decide)]; simp [hq]
    have k21 : sf.regs.regs 21#5 = (s0.readReg64 .x2) := by
      rw [hR.kept 21#5 (by decide) (by decide)]; simp [hq]
    have k22 : sf.regs.regs 22#5 = (s0.readReg64 .x6) := by
      rw [hR.kept 22#5 (by decide) (by decide)]; simp [hq]
    have k23 : sf.regs.regs 23#5 = (s0.readReg64 .x5) := by
      rw [hR.kept 23#5 (by decide) (by decide)]; simp [hq]
    have k24 : sf.regs.regs 24#5 = BitVec.ofNat 64 g.as.length := by
      rw [hR.kept 24#5 (by decide) (by decide)]; simp [hq]
    have k25 : sf.regs.regs 25#5 = av := by
      rw [hR.kept 25#5 (by decide) (by decide)]; simp [hq]
    have k26 : sf.regs.regs 26#5 = (s0.readReg64 .x3) := by
      rw [hR.kept 26#5 (by decide) (by decide)]; simp [hq]
    have k27 : sf.regs.regs 27#5 = s0.regs.regs 27#5 := by
      rw [hR.kept 27#5 (by decide) (by decide)]; simp [hq]
    have k28 : sf.regs.regs 28#5 = s0.regs.regs 28#5 := by
      rw [hR.kept 28#5 (by decide) (by decide)]; simp [hq]
    have k29 : sf.regs.regs 29#5 = s0.sp - 160#64 + 0x50#64 := by
      rw [hR.kept 29#5 (by decide) (by decide)]; simp [hq]

    refine Reach.congr (mkS_self sf) ?_
    rw [hpc20, hR.sp]
    -- 20: ldr x8, [x26, #0x10]
    have hN2 : sf.mem ⊨ bytesIn roN ((s0.readReg64 .x3) + BitVec.ofNat 64 16) (g.nonce.drop 16) ∗ ((((s0.sp - 160#64) + 0x30#64) ↦ₛ hchacha20 key (g.nonce.take 16)) ∗ bytesIn roC ((s0.readReg64 .x0) + BitVec.ofNat 64 8) key ∗ bytesIn roN (s0.readReg64 .x3) (g.nonce.take 16) ∗ memRegion ((s0.sp - 160#64) - BitVec.ofNat 64 48) 48 ∗ Lent env.pl ∗ SavedO (s0.sp - 160#64) s0.regs.regs ∗ memRegion ((s0.sp - 160#64) - 5264#64) 5216 ∗ ((s0.sp - 160#64) ↦₆₄ v0) ∗ Pr ((s0.sp - 160#64) + 8#64) v1 v2 ∗ memRegion ((s0.sp - 160#64) + 0x18#64) 12 ∗ (((s0.sp - 160#64) + 0x24#64) ↦ₛ bs) ∗ (((s0.sp - 160#64) + 0x28#64) ↦₆₄ v3) ∗ bytesIn roC (s0.readReg64 .x0) (c.take 8) ∗ bytesIn roC ((s0.readReg64 .x0) + BitVec.ofNat 64 8 + BitVec.ofNat 64 32) ((c.drop 8).drop 32) ∗ W ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (bytesIn g.roT (s0.readReg64 .x5) g.tagBuf) ∗ UserSpace.within (libState Rep env g.q) ∗ R) := Satisfies.of_eq hs (by ac_rfl)
    have hrN := readable_of_bytesIn hN2
    have hu := unpack64_read hrN 0 (by simp [hn24])
    have hcr := canRead_slice hrN 0 8 (by simp [hn24])
    simp only [BitVec.add_zero, List.drop_zero] at hu hcr
    refine gO hP hR.running hR.code (ex_ldr64_gpr_v 8#5 26#5 (by decide) (by decide) 0x10#64
      (x := (s0.readReg64 .x3)) k26 hcr) ?_
    rw [A4]
    -- the context and the nonce, whole again
    have hA2 : sf.mem ⊨ bytesIn roC (s0.readReg64 .x0) c ∗ (((s0.sp - 160#64) + 0x30#64) ↦ₛ hchacha20 key (g.nonce.take 16)) ∗ UserSpace.within (iovecsPre g.vs) ∗ argPre g.nonceAt s0 rs (s0.readReg64 .x3) g.nonce ∗ memRegion ((s0.sp - 160#64) - BitVec.ofNat 64 48) 48 ∗ Lent env.pl ∗ SavedO (s0.sp - 160#64) s0.regs.regs ∗ memRegion ((s0.sp - 160#64) - 5264#64) 5216 ∗ ((s0.sp - 160#64) ↦₆₄ v0) ∗ Pr ((s0.sp - 160#64) + 8#64) v1 v2 ∗ memRegion ((s0.sp - 160#64) + 0x18#64) 12 ∗ (((s0.sp - 160#64) + 0x24#64) ↦ₛ bs) ∗ (((s0.sp - 160#64) + 0x28#64) ↦₆₄ v3) ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (bytesIn g.roT (s0.readReg64 .x5) g.tagBuf) ∗ UserSpace.within (libState Rep env g.q) ∗ R := by
      have h' : sf.mem ⊨ (bytesIn roN (s0.readReg64 .x3) g.nonce ∗ W) ∗ (bytesIn roC (s0.readReg64 .x0) c ∗ (((s0.sp - 160#64) + 0x30#64) ↦ₛ hchacha20 key (g.nonce.take 16)) ∗ memRegion ((s0.sp - 160#64) - BitVec.ofNat 64 48) 48 ∗ Lent env.pl ∗ SavedO (s0.sp - 160#64) s0.regs.regs ∗ memRegion ((s0.sp - 160#64) - 5264#64) 5216 ∗ ((s0.sp - 160#64) ↦₆₄ v0) ∗ Pr ((s0.sp - 160#64) + 8#64) v1 v2 ∗ memRegion ((s0.sp - 160#64) + 0x18#64) 12 ∗ (((s0.sp - 160#64) + 0x24#64) ↦ₛ bs) ∗ (((s0.sp - 160#64) + 0x28#64) ↦₆₄ v3) ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (bytesIn g.roT (s0.readReg64 .x5) g.tagBuf) ∗ UserSpace.within (libState Rep env g.q) ∗ R) := by
        rw [bytesIn_split roN (s0.readReg64 .x3) g.nonce 16 (by omega), bytesIn_split roC (s0.readReg64 .x0) c 8 (by omega),
          bytesIn_split roC ((s0.readReg64 .x0) + BitVec.ofNat 64 8) (c.drop 8) 32 (by simp; omega), hkey]
        exact Satisfies.of_eq hs (by ac_rfl)
      exact Satisfies.of_eq (sat_sep_mono h' hWent) (by ac_rfl)
    clear hs hN2
    -- 21: ldrb w9, [x19, #0x238]
    have hrC := readable_of_bytesIn hA2
    have hb568 := (hrC 568 (by omega)).1
    have hcr2 := canRead_slice hrC 568 1 (by omega)
    have htl : c[568]'(by omega) = BitVec.ofNat 8 tl := by
      have := hctx.2.2.2.2.1
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
    refine gO hP hR.running hR.code (ex_ldrb_off_v 9#5 19#5 (by decide) (by decide) 0x238#64
      (x := (s0.readReg64 .x0)) k19 hcr2) ?_
    rw [hb568, htl, zext_ofNat8 tl (by have := hctx.2.2.2.2.2.2; omega), A4]
    -- 22-28: the glue's arguments
    refine gO hP hR.running hR.code (ex_sub_imm_v 0#5 29#5 (by decide) (by decide) 0x020#12
      (y := (s0.sp - 160#64) + 0x30#64) (by rw [zx12 32]; simp [k29]; bv_omega)) ?_
    rw [A4]
    refine gO hP hR.running hR.code (ex_add_gpr_sp_v 3#5 (by decide) 0x024#12
      (y := (s0.sp - 160#64) + 0x24#64) (by rw [zx12 36])) ?_
    rw [A4]
    refine gO hP hR.running hR.code (ex_mov_v 1#5 20#5 (by decide) (by decide) (x := (s0.readReg64 .x1)) (by simp [k20])) ?_
    rw [A4]
    refine gO hP hR.running hR.code (ex_mov_v 2#5 21#5 (by decide) (by decide) (x := (s0.readReg64 .x2)) (by simp [k21])) ?_
    rw [A4]
    refine gO hP hR.running hR.code (ex_movz32_v 4#5 (by decide) 0x000c#16 (y := 12#64) (by decide)) ?_
    rw [A4]
    refine gO hP hR.running hR.code (ex_mov_v 5#5 23#5 (by decide) (by decide) (x := (s0.readReg64 .x5)) (by simp [k23])) ?_
    rw [A4]
    refine gO hP hR.running hR.code (ex_mov_v 6#5 22#5 (by decide) (by decide) (x := (s0.readReg64 .x6)) (by simp [k22])) ?_
    rw [A4]
    -- 29: str wzr, [sp, #0x24]
    obtain ⟨hw32, hm32⟩ := sat_write32_zero
      (Satisfies.of_eq hA2 (by ac_rfl) : sf.mem ⊨ (((s0.sp - 160#64) + 0x24#64) ↦ₛ bs) ∗ (bytesIn roC (s0.readReg64 .x0) c ∗ (((s0.sp - 160#64) + 0x30#64) ↦ₛ hchacha20 key (g.nonce.take 16)) ∗ UserSpace.within (iovecsPre g.vs) ∗ argPre g.nonceAt s0 rs (s0.readReg64 .x3) g.nonce ∗ memRegion ((s0.sp - 160#64) - BitVec.ofNat 64 48) 48 ∗ Lent env.pl ∗ SavedO (s0.sp - 160#64) s0.regs.regs ∗ memRegion ((s0.sp - 160#64) - 5264#64) 5216 ∗ ((s0.sp - 160#64) ↦₆₄ v0) ∗ Pr ((s0.sp - 160#64) + 8#64) v1 v2 ∗ memRegion ((s0.sp - 160#64) + 0x18#64) 12 ∗ (((s0.sp - 160#64) + 0x28#64) ↦₆₄ v3) ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (bytesIn g.roT (s0.readReg64 .x5) g.tagBuf) ∗ UserSpace.within (libState Rep env g.q) ∗ R)) hbs
    have hC32 := cl_write32 hR.code hw32 0#32
    refine gO hP hR.running hR.code (ex_str32_xzr_sp 0x24#64 hal1 hw32) ?_
    rw [A4]
    generalize sf.mem.write32 ((s0.sp - 160#64) + 0x24#64) 0#32 = m32 at hm32 hC32 ⊢
    -- 30: stur x8, [sp, #0x28]
    have h33 : m32 ⊨ (((s0.sp - 160#64) + 0x28#64) ↦₆₄ v3) ∗ (bytesIn roC (s0.readReg64 .x0) c ∗ (((s0.sp - 160#64) + 0x30#64) ↦ₛ hchacha20 key (g.nonce.take 16)) ∗ UserSpace.within (iovecsPre g.vs) ∗ argPre g.nonceAt s0 rs (s0.readReg64 .x3) g.nonce ∗ memRegion ((s0.sp - 160#64) - BitVec.ofNat 64 48) 48 ∗ Lent env.pl ∗ SavedO (s0.sp - 160#64) s0.regs.regs ∗ memRegion ((s0.sp - 160#64) - 5264#64) 5216 ∗ ((s0.sp - 160#64) ↦₆₄ v0) ∗ Pr ((s0.sp - 160#64) + 8#64) v1 v2 ∗ memRegion ((s0.sp - 160#64) + 0x18#64) 12 ∗ (((s0.sp - 160#64) + 0x24#64) ↦ₛ zeros 4) ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (bytesIn g.roT (s0.readReg64 .x5) g.tagBuf) ∗ UserSpace.within (libState Rep env g.q) ∗ R) := Satisfies.of_eq hm32 (by ac_rfl)
    have r33 := sat64_read h33
    have hm33 := sat64_write h33 (sf.mem.read64 ((s0.readReg64 .x3) + 0x10#64))
    have hC33 := cl_write64 hC32 r33.2.2 (sf.mem.read64 ((s0.readReg64 .x3) + 0x10#64))
    refine gO hP hR.running hC32 (ex_stur64_sp_v 8#5 (by decide) 0x28#64 hal1 (x := (sf.mem.read64 ((s0.readReg64 .x3) + 0x10#64)))
      (by simp) r33.2.2) ?_
    rw [A4]
    generalize m32.write64 ((s0.sp - 160#64) + 0x28#64) (sf.mem.read64 ((s0.readReg64 .x3) + 0x10#64)) = m33 at hm33 hC33 ⊢
    -- 31: stp x24, x9, [sp, #8]
    obtain ⟨hw34a, hw34b, hm34⟩ := pr_write (Satisfies.of_eq hm33 (by ac_rfl) : m33 ⊨ Pr ((s0.sp - 160#64) + 8#64) v1 v2 ∗ (bytesIn roC (s0.readReg64 .x0) c ∗ (((s0.sp - 160#64) + 0x30#64) ↦ₛ hchacha20 key (g.nonce.take 16)) ∗ UserSpace.within (iovecsPre g.vs) ∗ argPre g.nonceAt s0 rs (s0.readReg64 .x3) g.nonce ∗ memRegion ((s0.sp - 160#64) - BitVec.ofNat 64 48) 48 ∗ Lent env.pl ∗ SavedO (s0.sp - 160#64) s0.regs.regs ∗ memRegion ((s0.sp - 160#64) - 5264#64) 5216 ∗ ((s0.sp - 160#64) ↦₆₄ v0) ∗ memRegion ((s0.sp - 160#64) + 0x18#64) 12 ∗ (((s0.sp - 160#64) + 0x24#64) ↦ₛ zeros 4) ∗ (((s0.sp - 160#64) + 0x28#64) ↦₆₄ (sf.mem.read64 ((s0.readReg64 .x3) + 0x10#64))) ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (bytesIn g.roT (s0.readReg64 .x5) g.tagBuf) ∗ UserSpace.within (libState Rep env g.q) ∗ R))
      (BitVec.ofNat 64 g.as.length) (BitVec.ofNat 64 tl)
    have hC34 := cl_stp hC33 hw34a hw34b (BitVec.ofNat 64 g.as.length) (BitVec.ofNat 64 tl)
    refine gO hP hR.running hC33 (ex_stp64_sp_v 24#5 9#5 (by decide) (by decide) 8#64 hal1
      (x := BitVec.ofNat 64 g.as.length) (y := BitVec.ofNat 64 tl) (by simp [k24]) (by simp) hw34a hw34b) ?_
    rw [A4]
    generalize (m33.write64 ((s0.sp - 160#64) + 8#64) (BitVec.ofNat 64 g.as.length)).write64 ((s0.sp - 160#64) + 8#64 + 8#64) (BitVec.ofNat 64 tl) = m34
      at hm34 hC34 ⊢
    -- 32: str x25, [sp]
    have h35 : m34 ⊨ ((s0.sp - 160#64) ↦₆₄ v0) ∗ (bytesIn roC (s0.readReg64 .x0) c ∗ (((s0.sp - 160#64) + 0x30#64) ↦ₛ hchacha20 key (g.nonce.take 16)) ∗ UserSpace.within (iovecsPre g.vs) ∗ argPre g.nonceAt s0 rs (s0.readReg64 .x3) g.nonce ∗ memRegion ((s0.sp - 160#64) - BitVec.ofNat 64 48) 48 ∗ Lent env.pl ∗ SavedO (s0.sp - 160#64) s0.regs.regs ∗ memRegion ((s0.sp - 160#64) - 5264#64) 5216 ∗ Pr ((s0.sp - 160#64) + 8#64) (BitVec.ofNat 64 g.as.length) (BitVec.ofNat 64 tl) ∗ memRegion ((s0.sp - 160#64) + 0x18#64) 12 ∗ (((s0.sp - 160#64) + 0x24#64) ↦ₛ zeros 4) ∗ (((s0.sp - 160#64) + 0x28#64) ↦₆₄ (sf.mem.read64 ((s0.readReg64 .x3) + 0x10#64))) ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (bytesIn g.roT (s0.readReg64 .x5) g.tagBuf) ∗ UserSpace.within (libState Rep env g.q) ∗ R) := Satisfies.of_eq hm34 (by ac_rfl)
    have r35 := sat64_read h35
    have hm35 := sat64_write h35 av
    have hC35 := cl_write64 hC34 r35.2.2 av
    refine gO hP hR.running hC34 (ex_str64_sp_v 25#5 (by decide) 0#64 hal1 (x := av) (by simp [k25])
      (by rw [BitVec.add_zero]; exact r35.2.2)) ?_
    rw [A4, BitVec.add_zero]
    generalize m34.write64 (s0.sp - 160#64) av = m35 at hm35 hC35 ⊢
    have hav35 := (sat64_read hm35).1
    -- 33: bl chacha20_poly1305_openv_detached
    show Reach _ _ (mkS sf (env.pl.base + BitVec.ofNat 64 3928) _ _ _ _ _) _
    refine bl_fn hP bl_O33 sym_glueO (wordAt_O 33 (by decide) _ rfl _ rfl) hR.running hC35 ?_
    -- the glue
    have hX35 : m35 ⊨ UserSpace.within (iovecsPre g.vs) ∗ (bytesIn roC (s0.readReg64 .x0) c ∗ (((s0.sp - 160#64) + 0x30#64) ↦ₛ hchacha20 key (g.nonce.take 16)) ∗ argPre g.nonceAt s0 rs (s0.readReg64 .x3) g.nonce ∗ memRegion ((s0.sp - 160#64) - BitVec.ofNat 64 48) 48 ∗ Lent env.pl ∗ SavedO (s0.sp - 160#64) s0.regs.regs ∗ memRegion ((s0.sp - 160#64) - 5264#64) 5216 ∗ ((s0.sp - 160#64) ↦₆₄ av) ∗ Pr ((s0.sp - 160#64) + 8#64) (BitVec.ofNat 64 g.as.length) (BitVec.ofNat 64 tl) ∗ memRegion ((s0.sp - 160#64) + 0x18#64) 12 ∗ (((s0.sp - 160#64) + 0x24#64) ↦ₛ zeros 4) ∗ (((s0.sp - 160#64) + 0x28#64) ↦₆₄ (sf.mem.read64 ((s0.readReg64 .x3) + 0x10#64))) ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (bytesIn g.roT (s0.readReg64 .x5) g.tagBuf) ∗ UserSpace.within (libState Rep env g.q) ∗ R) :=
      Satisfies.of_eq hm35 (by ac_rfl)
    have hsame : SameOn s0.mem m35 rs := sameOn_of_det hdet h6 hX35
    have hbK : Bnd (bytesIn false ((s0.sp - 160#64) + 48#64) (xSubkey key g.nonce)) :=
      Bnd_bytesIn' _ _ _ (fun _ => by
        rw [xSubkey_length]; exact rng_at hrng 5312 32 (by omega) (by bv_omega))
    have hbW : Bnd (wordsAt (s0.sp - 160#64) [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 tl]) :=
      Bnd_words _ _ (rng_at hrng 5264 24 (by omega) (by bv_omega))
    have hbX : Bnd (bytesIn false ((s0.sp - 160#64) + 36#64) (xNonce g.nonce)) :=
      Bnd_bytesIn' _ _ _ (fun _ => by
        rw [xNonce_length _ hn24]; exact rng_at hrng 5300 12 (by omega) (by bv_omega))
    have hbF : Bnd (memRegion ((s0.sp - 160#64) - 5264#64) 5264) :=
      Bnd_memRegion _ _ (rng_at hrng 0 5264 (by omega) (by bv_omega))
    refine call_codeOk_gen (spec := gOpenvSpec 5264 Rep)
      (xSubkey key g.nonce, false, tl, gX g (xNonce g.nonce)) hG.2 hE (fnAddr_of sym_glueO).symm
      (SavedO (s0.sp - 160#64) s0.regs.regs ∗ memRegion ((s0.sp - 160#64) + 0x18#64) 12 ∗ bytesIn roC (s0.readReg64 .x0) c ∗ argPre g.nonceAt s0 rs (s0.readReg64 .x3) g.nonce ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ R) hR.running hal1 hC35 (fun sf' hs' => steps_cl hs' hC35) ?_ ?_ ?_
    · simp only [gOpenvSpec, Spec.allowOomWhen, frame, stackFrame, mkS_sp, mkS_readGpr, upd_apply,
        gX_vs, gX_as, gX_roI, gX_roA, gX_tagBuf, gX_q, gX_nonce, gX_nonceAt, gX_roT]
      simp (config := { decide := true }) only [↓reduceIte]
      rw [hrs]
      refine Satisfies.mono (sepConj_mono (within_sep_mono (within_sep_mono (pure_within _)
        (within_sep_mono (bnd_within hbK) (within_sep_mono
          (Entails.trans (within_sep_mono (bnd_within hbW) (Entails.refl _))
            (within_exists_intro (fun x => wordsAt (s0.sp - 160#64) [x, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 tl] ∗
              arraysPre g.roI g.roA (s0.readReg64 .x1) x g.vs g.as) av))
        (within_sep_mono (Entails.refl _)
        (within_sep_mono (within_mono (aad_tr g.as hsame rfl))
        (within_sep_mono (bnd_within hbX) (within_sep_mono (Entails.refl _)
        (within_sep_mono (Entails.refl _) (bnd_within hbF)))))))))
        (bnd_within hbl)) (Entails.refl _)) ?_
      rw [sepConj_assoc, sepConj_assoc, sat_pure_sep]
      refine ⟨⟨xSubkey_length _ _, hctx.2.2.2.2.2.1, hctx.2.2.2.2.2.2, hnoal, gX_insideShape hshape,
        hsized, hx2, by rw [xNonce_length _ hn24]; rfl, hx6⟩, ?_⟩
      have hc : m35 ⊨ ((((s0.sp - 160#64) + 0x30#64) ↦ₛ hchacha20 key (g.nonce.take 16)) ∗ (((s0.sp - 160#64) ↦₆₄ av) ∗ Pr ((s0.sp - 160#64) + 8#64) (BitVec.ofNat 64 g.as.length) (BitVec.ofNat 64 tl)) ∗ ((((s0.sp - 160#64) + 0x24#64) ↦ₛ zeros 4) ∗ (((s0.sp - 160#64) + 0x28#64) ↦₆₄ (sf.mem.read64 ((s0.readReg64 .x3) + 0x10#64)))) ∗ (memRegion ((s0.sp - 160#64) - 5264#64) 5216 ∗ memRegion ((s0.sp - 160#64) - BitVec.ofNat 64 48) 48)) ∗
          (bytesIn roC (s0.readReg64 .x0) c ∗ UserSpace.within (iovecsPre g.vs) ∗ argPre g.nonceAt s0 rs (s0.readReg64 .x3) g.nonce ∗ Lent env.pl ∗ SavedO (s0.sp - 160#64) s0.regs.regs ∗ memRegion ((s0.sp - 160#64) + 0x18#64) 12 ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (bytesIn g.roT (s0.readReg64 .x5) g.tagBuf) ∗ UserSpace.within (libState Rep env g.q) ∗ R) := Satisfies.of_eq hm35 (by ac_rfl)
      have hc2 := Satisfies.mono (sepConj_mono (sepConj_mono (Entails.refl _) (sepConj_mono
        (words3 _ _ _ _) (sepConj_mono (xn_bytes _ ((s0.sp - 160#64) + 0x28#64) _ (by bv_omega))
        (merge_at _ _ 5216 48 (by bv_omega) (by decide) (by decide))))) (Entails.refl _)) hc
      simp only [Nat.reduceAdd] at hc2
      rw [xNonce_eq g.nonce _ hu, ← bytesIn_false ((s0.sp - 160#64) + 48#64), ← bytesIn_false ((s0.sp - 160#64) + 0x24#64),
        show hchacha20 key (g.nonce.take 16) = xSubkey key g.nonce from rfl] at hc2
      exact Satisfies.of_eq hc2 (by ac_rfl)
    · intro sf2 hR2 hs2
      have hpc34 : sf2.pc = A env.pl FO 34 := by
        rw [hR2.pc, upd_same]; unfold A FO; rw [BitVec.add_assoc]; rfl
      refine Reach.congr (mkS_self sf2) ?_
      rw [hpc34, hR2.sp]
      refine gO hP hR2.running hR2.code (ex_b 0x24#64) ?_
      rw [Abr env.pl FO 34 43 _ (by decide)]
      refine epiO hP hR2.running hR2.code hal1 (swap3 hs2) fun r' hr' => ?_
      refine Reach.done (outcome_of_done (done_of_mkS hR2.running rfl (by bv_omega) ?_ ?_ ?_))
      · intro k h1 h2
        by_cases h27 : k = 27#5
        · subst h27
          rw [hr'.2.1, hR2.kept 27#5 (by decide) (by decide)]
          simp [k27]
        by_cases h28 : k = 28#5
        · subst h28
          rw [hr'.2.2.1, hR2.kept 28#5 (by decide) (by decide)]
          simp [k28]
        · exact hr'.1 k h1 (by omega) h27 h28
      · intro k h1 h2
        rw [hR2.vkept k h1 h2, hR.vkept k h1 h2]
      · have hm' := post_arrange hs2 (savedO_region _ _)
        refine postO_ok Rep cpu env c key tl roC g s0 _ sf2 _ av rs hn24 hav ?_ ?_ ?_ ?_ ?_ ?_ ?_ hm'
        · exact hav35
        · rfl
        · simp
        · simp
        · simp
        · simp
        · rw [readReg32_mkS0, hr'.2.2.2]
          rfl
    · intro sf2 ho hs
      rcases ho with ⟨⟨_, _, h⟩, _⟩ | ⟨_, hp⟩ | ⟨_, _, hx⟩ | ⟨hoom, hm'⟩
      · exact absurd h hs
      · exact (sat_false hp).elim
      · exact (sat_false hx).elim
      · simp only [UserSpace.Spec.within, withData, gOpenvSpec, Spec.allowOomWhen] at hm'
        obtain ⟨hq, h⟩ := sat_pure_sep.mp hm'
        simp only [gOpenvFails, gX_q, gX_tagBuf, gX_nonce, gX_vs, gX_as, xNonce_length _ hn24] at hq
        refine Or.inr (Or.inr (Or.inr ⟨hoom, ?_⟩))
        simp only [withData, xOpenvSpec, Spec.allowOomWhen]
        refine sat_pure_sep.mpr ⟨⟨hq.1, ?_⟩, ?_⟩
        · unfold xOpenvFails; rw [hn24, openErr_x24]; simp only [Kind.tag]; exact hq.2
        · repeat (replace h := sat_drop_left h)
          exact h
  -- the error path: `ERR_put_error(30, 0, 121, file, 354)`, return 0
  have hne : s0.regs.regs 4#5 ≠ BitVec.ofNat 64 24 := by
    intro e; apply hn24; rw [← hx4, ← hr4, e]; rfl
  refine gO hP hrun hCm (ex_bcond .NE 0x6c#64) ?_
  rw [ne_cmp, decide_eq_true hne, if_pos rfl, Abr env.pl FO 8 35 _ (by decide)]
  obtain ⟨q1, hq1⟩ : ∃ q, T.relocAt? 3936 = some q := Option.isSome_iff_exists.mp (by decide +kernel)
  obtain ⟨q2, hq2⟩ : ∃ q, T.relocAt? (3936 + 4) = some q :=
    Option.isSome_iff_exists.mp (by decide +kernel)
  show Reach _ _ (mkS s0 (env.pl.base + BitVec.ofNat 64 3936) _ _ _ _ _) _
  refine adrp_add hP hq1 hq2 relax_O (n := 3#5) (wordAt_O 35 (by decide) _ rfl _ rfl)
    (wordAt_O 36 (by decide) _ rfl _ rfl) (by decide) hrun hCm ?_
  show Reach _ _ (mkS s0 (A env.pl FO 37) _ _ _ _ _) _
  refine gO hP hrun hCm (ex_movz32 0#5 (by decide) 0x001e#16) ?_
  rw [A4]
  refine gO hP hrun hCm (ex_mov_wzr 1#5 (by decide)) ?_
  rw [A4]
  refine gO hP hrun hCm (ex_movz32 2#5 (by decide) 0x0079#16) ?_
  rw [A4]
  refine gO hP hrun hCm (ex_movz32 4#5 (by decide) 0x0162#16) ?_
  rw [A4]
  show Reach _ _ (mkS s0 (env.pl.base + BitVec.ofNat 64 3960) _ _ _ _ _) _
  refine bl_fn hP bl_O41 sym_put (wordAt_O 41 (by decide) _ rfl _ rfl) hrun hCm ?_
  -- `ERR_put_error`
  have hm1 : m ⊨ memRegion ((s0.sp - 160#64) - 5264#64) (1008 + 4256) ∗
      (SavedO (s0.sp - 160#64) s0.regs.regs ∗ memRegion (s0.sp - 160#64) 80 ∗ bytesIn roN (s0.readReg64 .x3) g.nonce ∗ W ∗ Lent env.pl ∗ bytesIn roC (s0.readReg64 .x0) c ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (bytesIn g.roT (s0.readReg64 .x5) g.tagBuf) ∗ UserSpace.within (libState Rep env g.q) ∗ R) := Satisfies.of_eq hm (by ac_rfl)
  have hm2 := sat_sep_mono hm1 (split_at _ ((s0.sp - 160#64) - BitVec.ofNat 64 4256) 1008 4256
    (by bv_omega) (by decide))
  rw [sepConj_assoc] at hm2
  have hm3 : m ⊨ ((libState Rep env g.q ∗ memRegion ((s0.sp - 160#64) - BitVec.ofNat 64 4256) 4256) ∗ Lent env.pl) ∗ (SavedO (s0.sp - 160#64) s0.regs.regs ∗ memRegion ((s0.sp - 160#64) - 5264#64) 1008 ∗ memRegion (s0.sp - 160#64) 80 ∗ bytesIn roN (s0.readReg64 .x3) g.nonce ∗ W ∗ bytesIn roC (s0.readReg64 .x0) c ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (bytesIn g.roT (s0.readReg64 .x5) g.tagBuf) ∗ R) := by
    have : m ⊨ UserSpace.within (libState Rep env g.q) ∗ (memRegion ((s0.sp - 160#64) - BitVec.ofNat 64 4256) 4256 ∗ Lent env.pl ∗ SavedO (s0.sp - 160#64) s0.regs.regs ∗ memRegion ((s0.sp - 160#64) - 5264#64) 1008 ∗ memRegion (s0.sp - 160#64) 80 ∗ bytesIn roN (s0.readReg64 .x3) g.nonce ∗ W ∗ bytesIn roC (s0.readReg64 .x0) c ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (bytesIn g.roT (s0.readReg64 .x5) g.tagBuf) ∗ R) := Satisfies.of_eq hm2 (by ac_rfl)
    exact Satisfies.of_eq (sat_sep_mono this (within_elim _)) (by ac_rfl)
  clear hm hm1 hm2
  refine call_codeOkAll_gen (spec := putErrorSpec 4256 Rep) g.q hE4.2 hE (fnAddr_of sym_put).symm
    (SavedO (s0.sp - 160#64) s0.regs.regs ∗ memRegion ((s0.sp - 160#64) - 5264#64) 1008 ∗ memRegion (s0.sp - 160#64) 80 ∗ bytesIn roN (s0.readReg64 .x3) g.nonce ∗ W ∗ bytesIn roC (s0.readReg64 .x0) c ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (bytesIn g.roT (s0.readReg64 .x5) g.tagBuf) ∗ R) hrun hal1 hCm (fun sf hs => steps_cl hs hCm) ?_ ?_ ?_
  · simp only [putErrorSpec, Spec.allowOomWhen, frame, stackFrame, mkS_sp]
    rw [sepConj_assoc, sepConj_assoc, sat_pure_sep]
    refine ⟨Or.inl ?_, Satisfies.of_eq hm3 (by ac_rfl)⟩
    show BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 30#16))) ≠ 2#32
    decide
  · intro sf hR hs
    simp only [putErrorSpec, Spec.allowOomWhen, frame, stackFrame, mkS_sp] at hs
    rw [packOf_30_121 _ (by rw [readReg32_mkS0]; simp) (by rw [readReg32_mkS2]; simp)] at hs
    have hpc42 : sf.pc = A env.pl FO 42 := by
      rw [hR.pc, upd_same]; unfold A FO; rw [BitVec.add_assoc]; rfl
    refine Reach.congr (mkS_self sf) ?_
    rw [hpc42, hR.sp]
    refine gO hP hR.running hR.code (ex_mov_wzr 0#5 (by decide)) ?_
    rw [A4]
    have hs2 : sf.mem ⊨ SavedO (s0.sp - 160#64) s0.regs.regs ∗ (memRegion ((s0.sp - 160#64) - 5264#64) 1008 ∗ memRegion ((s0.sp - 160#64) - BitVec.ofNat 64 4256) 4256 ∗ memRegion (s0.sp - 160#64) 80 ∗ (bytesIn roN (s0.readReg64 .x3) g.nonce ∗ W) ∗ libPushed Rep env g.q eUnsupportedNonceSize ∗ Lent env.pl ∗ bytesIn roC (s0.readReg64 .x0) c ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (bytesIn g.roT (s0.readReg64 .x5) g.tagBuf) ∗ R) :=
      Satisfies.of_eq hs (by ac_rfl)
    refine epiO hP hR.running hR.code hal1 hs2 fun r' hr' => ?_
    refine Reach.done (outcome_of_done (done_of_mkS hR.running rfl (by bv_omega) ?_ ?_ ?_))
    · intro k h1 h2
      by_cases h27 : k = 27#5
      · subst h27
        rw [hr'.2.1, upd_ne _ _ (by decide), hR.kept 27#5 (by decide) (by decide)]
        simp
      by_cases h28 : k = 28#5
      · subst h28
        rw [hr'.2.2.1, upd_ne _ _ (by decide), hR.kept 28#5 (by decide) (by decide)]
        simp
      · exact hr'.1 k h1 (by omega) h27 h28
    · intro k h1 h2
      exact hR.vkept k h1 h2
    · refine postO_err Rep cpu env c key tl roC g s0 _ av rs hn24 hav ?_ hnoal ?_
      · rw [readReg32_mkS0, hr'.2.2.2]; simp
      · have hF := frame_merge_err s0.sp 160 (by decide) (by decide)
        simp only [Nat.reduceAdd, Nat.reduceSub] at hF
        have e1 : sf.mem ⊨ (memRegion ((s0.sp - 160#64) - 5264#64) 1008 ∗ memRegion ((s0.sp - 160#64) - BitVec.ofNat 64 4256) 4256 ∗ memRegion (s0.sp - 160#64) 80 ∗ SavedO (s0.sp - 160#64) s0.regs.regs) ∗
            (bytesIn roN (s0.readReg64 .x3) g.nonce ∗ W) ∗ (libPushed Rep env g.q eUnsupportedNonceSize ∗ Lent env.pl ∗ bytesIn roC (s0.readReg64 .x0) c ∗ wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗ UserSpace.within (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗ UserSpace.within (aadPre s0 rs g.as) ∗ UserSpace.within (bytesIn g.roT (s0.readReg64 .x5) g.tagBuf) ∗ R) :=
          Satisfies.of_eq hs2 (by ac_rfl)
        have e2 := Satisfies.mono (sepConj_mono (Entails.trans (sepConj_mono (Entails.refl _)
          (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (savedO_region _ _)))) hF)
          (sepConj_mono hWent (Entails.refl _))) e1
        exact Satisfies.of_eq e2 (by ac_rfl)
  · intro sf ho hs
    rcases ho with ⟨⟨_, _, h⟩, _⟩ | ⟨_, hp⟩ | ⟨_, _, hx⟩ | ⟨hoom, hm'⟩
    · exact absurd h hs
    · exact (sat_false hp).elim
    · exact (sat_false hx).elim
    · simp only [withData, putErrorSpec, Spec.allowOomWhen] at hm'
      obtain ⟨hq, h⟩ := sat_pure_sep.mp hm'
      refine Or.inr (Or.inr (Or.inr ⟨hoom, ?_⟩))
      simp only [withData, xOpenvSpec, Spec.allowOomWhen]
      refine sat_pure_sep.mpr ⟨⟨hq, Or.inl (by rw [openErr_xne hn24]; rfl)⟩, ?_⟩
      repeat (replace h := sat_drop_left h)
      exact h

end ChachaPoly2XGlue

end
end

section
section
set_option autoImplicit false

open ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem xchacha_dev
    (h1 : internalOk glueSealvSym (gSealvSpec (fr "chacha20_poly1305_sealv") repC))
    (h2 : internalOk glueOpenvSym (gOpenvSpec (fr "chacha20_poly1305_openv_detached") repC))
    (h3 : internalOkAll hchachaSym (fun _ _ => hchachaSpec (fr "CRYPTO_hchacha20")))
    (h4 : internalOkAll "ERR_put_error" (putErrorSpec (fr "ERR_put_error") repC)) :
    internalOk xSealvSym (xSealvSpec (fr "aead_xchacha20_poly1305_sealv") repC) ∧
      internalOk xOpenvSym (xOpenvSpec (fr "aead_xchacha20_poly1305_openv_detached") repC) := by
  have e1 : fr "chacha20_poly1305_sealv" = 5264 := by decide
  have e2 : fr "chacha20_poly1305_openv_detached" = 5264 := by decide
  have e3 : fr "CRYPTO_hchacha20" = 48 := by decide
  have e4 : fr "ERR_put_error" = 4256 := by decide
  have e5 : fr "aead_xchacha20_poly1305_sealv" = 5440 := by decide
  have e6 : fr "aead_xchacha20_poly1305_openv_detached" = 5424 := by decide
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
  rw [e5, e6]
  exact ⟨ChachaPoly2XGlue.sealv_ok repC h1 h3 h4, ChachaPoly2XGlue.openv_ok repC h2 h3 h4⟩

end
end

section
section
set_option autoImplicit false

open ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem ChachaPolyBoringssl.internalOk_aead_xchacha20_poly1305_sealv_openv_detached_v2_dev :
    internalOk xSealvSym (xSealvSpec (fr "aead_xchacha20_poly1305_sealv") repC) ∧
      internalOk xOpenvSym (xOpenvSpec (fr "aead_xchacha20_poly1305_openv_detached") repC) :=
  xchacha_dev ChachaPolyBoringssl.internalOk_chacha20_poly1305_sealv_v2
    ChachaPolyBoringssl.internalOk_chacha20_poly1305_openv_detached_v2
    ChachaPolyBoringssl.internalOkAll_CRYPTO_hchacha20_v2
    ChachaPolyBoringssl.internalOkAll_ERR_put_error_v2

end
end

section
open ChachaPolyBoringssl ChachaPolyBoringsslV2
open ChachaPolyBoringssl

theorem solution :
    internalOk xSealvSym (xSealvSpec (fr "aead_xchacha20_poly1305_sealv") repC) ∧
      internalOk xOpenvSym (xOpenvSpec (fr "aead_xchacha20_poly1305_openv_detached") repC) := by
  apply ChachaPolyBoringssl.internalOk_aead_xchacha20_poly1305_sealv_openv_detached_v2_dev <;> assumption

end
