-- Prove2me | solution 1 for ChachaPolyBoringssl.internalOk_chacha20_poly1305_sealv_v2_nonce_overlaps_in2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T18:47:22.320177+00:00
-- url     : https://prove2.me/submissions/fba79dc0-2415-41a7-a7c5-adf04de9f118

import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Mathlib.Data.List.Induction
import Definitions.hex_39.hex_2e.Def_ChachaPolyBoringssl_Rfc8439
import Mathlib.Tactic.Conv
import Mathlib.Tactic.NormNum
import Theorems.hex_7f.hex_31.Thm_ChachaPolyBoringssl_internalOk_chacha20_poly1305_seal_v2
import Theorems.hex_b3.hex_69.Thm_ChachaPolyBoringssl_internalOkAll_ERR_put_error_v2
import Theorems.hex_aa.hex_b3.Thm_ChachaPolyBoringssl_internalOkAll_CRYPTO_chacha_20_v2
import Theorems.hex_55.hex_82.Thm_ChachaPolyBoringssl_exists_polyRep_internalOkAll_CRYPTO_poly1305_v2
import Theorems.hex_fb.hex_23.Thm_ChachaPolyBoringssl_internalOkAll_CRYPTO_chacha_20_v2_nonce_lent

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

theorem GhostValid.union {h₁ h₂ : Heap}
    (hv1 : h₁.GhostValid) (hv2 : h₂.GhostValid) :
    (h₁.union h₂).GhostValid := by
  rcases hv1 with ⟨b1, hb1⟩
  rcases hv2 with ⟨b2, hb2⟩
  refine ⟨max b1 b2, fun γ hγ k => ?_⟩
  have ⟨ha1, hf1⟩ := hb1 γ (Nat.le_trans (Nat.le_max_left b1 b2) hγ) k
  have ⟨ha2, hf2⟩ := hb2 γ (Nat.le_trans (Nat.le_max_right b1 b2) hγ) k
  dsimp [Heap.union]
  rw [ha1, ha2, hf1, hf2]
  exact ⟨rfl, rfl⟩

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

theorem Matches.union {h₁ h₂ : Heap} {m : Memory}
    (hm1 : h₁.Matches m) (hm2 : h₂.Matches m) :
    (h₁.union h₂).Matches m := by
  refine ⟨fun a c h => ?_, GhostValid.union hm1.2.1 hm2.2.1, fun a h => ?_⟩
  · dsimp [Heap.union] at h
    cases h1 : h₁.phys a with
    | none =>
      rw [h1] at h
      exact hm2.1 a c h
    | some c' =>
      rw [h1] at h; cases h
      exact hm1.1 a c h1
  · dsimp [Heap.union] at h
    cases h1 : h₁.mapped a with
    | false =>
      rw [h1, Bool.false_or] at h
      exact hm2.2.2 a h
    | true =>
      exact hm1.2.2 a h1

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

theorem satisfies_true_sepConj_frame {P F R : SepProp} {m : Memory}
    (h : m ⊨ P ∗ (F ∗ R)) : m ⊨ (⌜True⌝ : SepProp) ∗ R := by
  obtain ⟨_, hh, hm⟩ := SepProp.satisfies_iff.mp h
  obtain ⟨_, _, hd1, rfl, _, h23⟩ := SepProp.holds_sepConj_iff.mp hh
  obtain ⟨_, h₃, hd2, rfl, _, hr⟩ := SepProp.holds_sepConj_iff.mp h23
  exact SepProp.satisfies_iff.mpr ⟨h₃, SepProp.holds_sepConj_iff.mpr ⟨Heap.empty, h₃,
    Heap.disjoint_empty_left h₃, (Heap.union_empty_left h₃).symm,
    SepProp.holds_pure_iff.mpr ⟨rfl, trivial⟩, hr⟩,
    Heap.Matches.of_union_right hd2 (Heap.Matches.of_union_right hd1 hm)⟩

/-- Dropping the middle frame `F` in `m ⊨ P ∗ (F ∗ R)` under sub-heap satisfaction. -/
theorem Satisfies.drop_mid {P F R : SepProp} {m : Memory}
    (h : m ⊨ P ∗ (F ∗ R)) : m ⊨ P ∗ R := by
  obtain ⟨_, hh, hm⟩ := SepProp.satisfies_iff.mp h
  obtain ⟨h₁, _, hd1, rfl, hp, h23⟩ := SepProp.holds_sepConj_iff.mp hh
  obtain ⟨_, h₃, hd2, rfl, _, hr⟩ := SepProp.holds_sepConj_iff.mp h23
  rcases (Heap.disjoint_union_right hd2).mp hd1 with ⟨_, hd13⟩
  have hm23 := Heap.Matches.of_union_right hd1 hm
  exact SepProp.satisfies_iff.mpr ⟨h₁.union h₃,
    SepProp.holds_sepConj_iff.mpr ⟨h₁, h₃, hd13, rfl, hp, hr⟩,
    Heap.Matches.union (Heap.Matches.of_union_left hm) (Heap.Matches.of_union_right hd2 hm23)⟩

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

/-- Left commutativity of separating conjunction: `P ∗ (Q ∗ R) = Q ∗ (P ∗ R)`. -/
theorem sepConj_left_comm (P Q R : SepProp) : (P ∗ (Q ∗ R)) = (Q ∗ (P ∗ R)) := by
  rw [← sepConj_assoc, sepConj_comm P Q, sepConj_assoc]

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

theorem Reach.mono {cpu : V2.Cpu} {p : Program} {s : State} {Q Q' : State → Prop}
    (h : Reach cpu p s Q) (hq : ∀ s, Q s → Q' s) : Reach cpu p s Q' := by
  obtain ⟨sf, hst2, h⟩ := h; exact ⟨sf, hst2, hq _ h⟩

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

theorem cpuOk (h : EnvOk cpu env ex) : CpuOk cpu := h.1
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

theorem ex_strb_reg (t n k : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (hw : m.canWrite (r n + r k) 1 = true) :
    execInstWithSvc svc (.str .B8 (.gpr t) (.RegOffset (.gpr n) (.gpr k) .UXTX 0))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write8 (r n + r k) ((r t).truncate 8)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, extendVal, hw, ht, hn,
    hk, Memory.writeSized, AddrMode.baseReg]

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

theorem ex_orr_imm_xzr (d : BitVec 5) (hd : d ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .ORR (.gpr d) .xzr mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d mask) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd]

theorem ex_and_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .AND (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n &&& mask)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd, hn]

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

theorem ex_ldrb_reg (t n k : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (hr : m.canRead (r n + r k) 1 = true) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.RegOffset (.gpr n) (.gpr k) .UXTX 0))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read8 (r n + r k)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, extendVal, hr, ht,
    hn, hk, Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_sub_shift0 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - r k)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, awc_sub,
    hd, hn, hk]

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

theorem ex_csel (c : CondCode) (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (hk : k ≠ 31#5) :
    execInstWithSvc svc (.condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr k) c)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (if ConditionHolds c ps = true then r n else r k)) sp ps m v := by
  by_cases h : ConditionHolds c ps = true <;>
    simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn, hk, h]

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

theorem trunc_zext8 (x : BitVec 8) : (x.zeroExtend 64).truncate 8 = x := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp [BitVec.toNat_setWidth] <;> omega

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

/-- The `n` little-endian bytes of `v`. -/
def leBytes {w : Nat} (n : Nat) (v : BitVec w) : List (BitVec 8) :=
  (List.range n).map fun i => v.extractLsb' (8 * i) 8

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

/-- The memory bytes `readBytes` returns are `bs` when they are readable as `bs`. -/
theorem readable_take_drop {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off n : Nat) : Readable m (a + BitVec.ofNat 64 off) ((bs.drop off).take n) := by
  intro j hj
  simp only [List.length_take, List.length_drop] at hj
  have := h (off + j) (by omega)
  rw [add_add_ofNat]
  simpa using this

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

theorem memmove_hook (h : HooksOk env ex) : HookSat ex "memmove" cryptoMemcpySpec := h.2.1
theorem memmoveRO_hook (h : HooksOk env ex) : HookSat ex "memmove" cryptoMemcpyROSpec := h.2.2.1

end

theorem extern_memmove : "memmove" ∈ bsslAeadText.externs := by rw [text_externs]; decide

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

theorem ex_stpq_sp (a b : BitVec 5) (off : BitVec 64) (hal : (sp &&& 0b1111#64) = 0#64)
    (h1 : m.canWrite (sp + off) 16 = true) (h2 : m.canWrite (sp + off + 16#64) 16 = true) :
    execInstWithSvc svc (.stpSimd .Q128 a b (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps
        ((m.write128 (sp + off) (v a)).write128 (sp + off + 16#64) (v b)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.writeSimdSized, hal, h1, h2]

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

namespace ChachaPoly2GlueOpen.Frozen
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

end ChachaPoly2GlueOpen.Frozen

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpen.W

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Fw

/-- `UserSpace.range_of_owns`, proved here. -/
theorem range_of_owns' {h : Heap} {base : BitVec 64} {len : Nat} (hu : UserSpace.HeapOk h)
    (hlen : 0 < len) (hown : ∀ i < len, (h.phys (base + BitVec.ofNat 64 i)).isSome = true) :
    UserSpace.Range base len := by
  unfold UserSpace.Range
  have h0 : base.toNat < 2 ^ 48 := by
    have := hu _ (Or.inl (hown 0 hlen)); unfold UserSpace.Addr at this; simpa using this
  by_contra hc
  have hi : 2 ^ 48 - base.toNat < len := by omega
  have := hu _ (Or.inl (hown _ hi))
  unfold UserSpace.Addr at this
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  have : (base.toNat + (2 ^ 48 - base.toNat) % 2 ^ 64) % 2 ^ 64 = 2 ^ 48 := by
    rw [Nat.mod_eq_of_lt (by omega : 2 ^ 48 - base.toNat < 2 ^ 64)]; omega
  omega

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
/-- Every heap satisfying `P` is below `2^48`. -/
def Bnd (P : SepProp) : Prop := ∀ h : Heap, P.holds h → UserSpace.HeapOk h

theorem Bnd_sep {P Q : SepProp} (hp : Bnd P) (hq : Bnd Q) : Bnd (P ∗ Q) := by
  intro h hh
  obtain ⟨h₁, h₂, hd, rfl, hp', hq'⟩ := SepProp.holds_sepConj_iff.mp hh
  exact heapOk_union.mpr ⟨hp _ hp', hq _ hq'⟩

theorem Bnd_pure (p : Prop) : Bnd ⌜p⌝ := by
  intro h hh
  rw [hh.1]; exact heapOk_empty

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

theorem Bnd_memRegion (a : BitVec 64) (n : Nat) (h : UserSpace.Range a n) : Bnd (memRegion a n) := by
  intro x hx
  have := memRegion_within a n x
    (SepProp.holds_sepConj_iff.mpr ⟨Heap.empty, x, Heap.disjoint_empty_left x,
      (Heap.union_empty_left x).symm, ⟨rfl, h⟩, hx⟩)
  exact this.2


theorem Bnd_memRegion' (a : BitVec 64) (n : Nat) (h : 0 < n → UserSpace.Range a n) :
    Bnd (memRegion a n) := by
  by_cases hn : n = 0
  · subst hn
    intro x hx
    obtain ⟨m, hm⟩ := SepProp.holds_sepExists_iff.mp hx
    have hr : x = regionHeap a 0 m := hm
    intro y hy
    rcases hy with hy | hy <;> rw [hr] at hy <;> simp [regionHeap, InRegion] at hy
  · exact Bnd_memRegion a n (h (by omega))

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

theorem within_pre {P F : SepProp} {m : Memory} (hb : Bnd P) (h : m ⊨ P ∗ F) :
    m ⊨ UserSpace.within P ∗ F := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, hp, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  exact ⟨_, SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, ⟨hp, hb _ hp⟩, hf⟩, hm⟩

theorem within_split' {P Q R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within (P ∗ Q) ∗ R) :
    m ⊨ UserSpace.within P ∗ UserSpace.within Q ∗ R := by
  have := sat_sep_mono h (within_split P Q)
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
  exact range_of_owns' hok hn (bytes_phys bs a h₁ hp)

theorem rng_bytesIn {ro : Bool} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (bytesIn ro a bs) ∗ F) (hn : 0 < bs.length) :
    UserSpace.Range a bs.length := by
  unfold bytesIn at h
  cases ro
  · exact rng_bytes h hn
  · obtain ⟨h0, hh, hm⟩ := h
    obtain ⟨h₁, h₂, hd, rfl, ⟨hp, hok⟩, hf⟩ := SepProp.holds_sepConj_iff.mp hh
    exact range_of_owns' hok hn (bytesRO_phys bs a h₁ hp)

theorem rng_memRegion {a : BitVec 64} {n : Nat} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (memRegion a n) ∗ F) (hn : 0 < n) : UserSpace.Range a n := by
  have := sat_sep_mono h (memRegion_range a n)
  rw [sepConj_assoc, sat_pure_sep] at this
  exact this.1 hn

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
  exact range_of_owns' hok hn (bytesRO_phys bs a h₁ hp)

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

/-- The read-only data of the library is below `2^48`, from `within` at an entry. -/
theorem bnd_roData {pl : Placement} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (roData pl) ∗ F) : Bnd (roData pl) := by
  unfold roData at *
  exact Bnd_sepAll_map _ _ _ (rng_sepAll_map _ _ _ h)

theorem Bnd_pure_sep {p : Prop} {Q : SepProp} (h : p → Bnd Q) : Bnd (⌜p⌝ ∗ Q) := by
  intro x hx
  obtain ⟨h₁, h₂, hd, rfl, hp, hq⟩ := SepProp.holds_sepConj_iff.mp hx
  have e1 : h₁ = Heap.empty := hp.1
  rw [e1, Heap.union_empty_left]
  exact h hp.2 _ hq

theorem within_rest {A B R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within (A ∗ B) ∗ R) :
    m ⊨ UserSpace.within B ∗ (UserSpace.within A ∗ R) :=
  Satisfies.of_eq (within_split' h) (by ac_rfl)

theorem wl {A B R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within (A ∗ B) ∗ R) :
    ∃ F : SepProp, m ⊨ UserSpace.within A ∗ F := ⟨_, within_split' h⟩

theorem wr {A B R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within (A ∗ B) ∗ R) :
    ∃ F : SepProp, m ⊨ UserSpace.within B ∗ F := ⟨_, within_rest h⟩

end ChachaPoly2GlueOpen.W

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpen

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

/-- If the code is loaded in `s`, the v2 run on `cpu` reaches a state satisfying `Q`. -/
def Run (cpu : V2.Cpu) (pl : Placement) (ex : String → Option (State → State)) (s : State)
    (Q : State → Prop) : Prop :=
  (P pl ex).CodeLoaded s.mem → Reach cpu (P pl ex) s Q

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

theorem Run.done {s : State} {Q : State → Prop} (h : Q s) : Run cpu pl ex s Q :=
  fun _ => Reach.done h

/-- One instruction, with its gate. -/
theorem Run.exec {s : State} {Q : State → Prop} {i : Instr}
    (hrun : s.status = .Running)
    (hf : (P pl ex).CodeLoaded s.mem → (P pl ex).fetchMem s.mem s.pc = some i)
    (hg : Gate cpu i)
    (h : Run cpu pl ex (execInstWithSvc (evalSvc (P pl ex).svc) i s) Q) : Run cpu pl ex s Q := by
  intro hCL
  have hst : Step (P pl ex) s (execInstWithSvc (evalSvc (P pl ex).svc) i s) := Step.exec hrun (hf hCL)
  exact Reach.exec hrun (hf hCL) hg
    (h (Arm64Facts.steps_codeLoaded_v2 (Steps.step hst (Steps.refl _)) hCL))

/-- One instruction at an abstract state; the gate is discharged as in `ChachaPoly2Fw.Reach.mk`. -/
theorem Run.mk {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} (hrun : s0.status = .Running)
    (hf : (P pl ex).CodeLoaded m → (P pl ex).fetchMem m pc = some i)
    (h : Run cpu pl ex (execInstWithSvc (evalSvc (P pl ex).svc) i (mkS s0 pc r sp ps m v)) Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q :=
  Run.exec hrun hf hg h

/-- One instruction whose effect is stated as an equation. -/
theorem Run.step {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} {s' : State} (hrun : s0.status = .Running)
    (hf : (P pl ex).CodeLoaded m → (P pl ex).fetchMem m pc = some i)
    (he : execInstWithSvc (evalSvc (P pl ex).svc) i (mkS s0 pc r sp ps m v) = s')
    (h : Run cpu pl ex s' Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q :=
  Run.exec hrun hf hg (he ▸ h)

/-- What the caller knows after a call from `pc` with registers `r`, `sp`, `v`. -/
structure After (r : BitVec 5 → BitVec 64) (pc sp : BitVec 64) (v : BitVec 5 → BitVec 128)
    (sf : State) : Prop where
  running : sf.status = .Running
  pc : sf.pc = pc + 4#64
  sp : sf.sp = sp
  kept : KeptRegs sf r
  vkept : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
    (sf.vregs.regs k).truncate 64 = (v k).truncate 64

/-- A call by `bl` from `pc` to a function at `tgt` with a contract `spec` whose outcomes other than a
normal return are accepted by `Q` (`hother`). -/
theorem Run.callGen {α : Type} (spec : Spec α) (x : α) {tgt : BitVec 64}
    (hOk : V2.subroutine_ok V2.isa cpu (P pl ex) tgt spec)
    {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : s0.status = .Running)
    (hf : (P pl ex).CodeLoaded m → (P pl ex).fetchMem m pc = some (.bl (tgt - pc)))
    (hal : sp &&& 0b1111#64 = 0#64)
    (hpre : m ⊨ spec.pre x (mkS s0 tgt (upd r 30#5 (pc + 4#64)) sp ps m v) ∗ F)
    (hcont : ∀ sf : State, After r pc sp v sf →
      (sf.mem ⊨ spec.post x (mkS s0 tgt (upd r 30#5 (pc + 4#64)) sp ps m v) sf ∗ F) →
      Run cpu pl ex sf Q)
    (hother : ∀ sf : State, SubroutineOutcome spec x F (mkS s0 tgt (upd r 30#5 (pc + 4#64)) sp ps m v) sf →
      sf.status ≠ .Running → Q sf) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf ?_
  rw [ex_bl]
  have epc : pc + (tgt - pc) = tgt := by bv_omega
  rw [epc]
  intro hCL
  refine call_entry_gen spec x hOk F hrun hal hCL (fun sf h => Frozen.steps_cl h _ hCL) hpre ?_ hother
  intro sf hret hpost
  refine hcont sf ⟨hret.running, ?_, hret.sp, ?_, hret.vkept⟩ hpost hret.code
  · rw [hret.pc]; simp
  · intro k hk1 hk2
    rw [hret.kept k hk1 hk2, upd_apply, if_neg]
    intro e; subst e; simp at hk2

/-- A call by `bl` to a function whose contract forbids every outcome but a normal return. -/
theorem Run.call {α : Type} (spec : Spec α) (x : α) {tgt : BitVec 64}
    (hOk : V2.subroutine_ok V2.isa cpu (P pl ex) tgt spec)
    (hpan : ∀ x s s', spec.onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', spec.onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', spec.onOom x s s' = ⌜False⌝)
    {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : s0.status = .Running)
    (hf : (P pl ex).CodeLoaded m → (P pl ex).fetchMem m pc = some (.bl (tgt - pc)))
    (hal : sp &&& 0b1111#64 = 0#64)
    (hpre : m ⊨ spec.pre x (mkS s0 tgt (upd r 30#5 (pc + 4#64)) sp ps m v) ∗ F)
    (hcont : ∀ sf : State, After r pc sp v sf →
      (sf.mem ⊨ spec.post x (mkS s0 tgt (upd r 30#5 (pc + 4#64)) sp ps m v) sf ∗ F) →
      Run cpu pl ex sf Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine Run.callGen spec x hOk F hrun hf hal hpre hcont ?_
  intro sf ho hs
  exfalso
  rcases ho with ⟨⟨_, _, h⟩, _⟩ | ⟨_, hp⟩ | ⟨c, _, he⟩ | ⟨_, hm⟩
  · exact hs h
  · rw [hpan] at hp; exact sat_false hp
  · rw [hexit] at he; exact sat_false he
  · rw [hoom] at hm; exact sat_false hm

/-- A hooked external function `e` called by `bl` from `pc` (as `ChachaPoly2Fw.hook_entry`). -/
theorem Run.hook {α : Type} (hL : Link.PlacedLib.LinkOk bsslAeadLib pl ex) {e : String}
    (he : e ∈ bsslAeadText.externs) (spec : Spec α) (x : α) (hs : HookSat ex e spec)
    (hpan : ∀ x s s', spec.onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', spec.onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', spec.onOom x s s' = ⌜False⌝)
    {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : s0.status = .Running)
    (hf : (P pl ex).CodeLoaded m → (P pl ex).fetchMem m pc = some (.bl (pl.ρ e - pc)))
    (hal : sp &&& 0b1111#64 = 0#64)
    (hpre : m ⊨ spec.pre x (mkS s0 (pl.ρ e) (upd r 30#5 (pc + 4#64)) sp ps m v) ∗ F)
    (hcont : ∀ sf : State, After r pc sp v sf →
      (sf.mem ⊨ spec.post x (mkS s0 (pl.ρ e) (upd r 30#5 (pc + 4#64)) sp ps m v) sf ∗ F) →
      Run cpu pl ex sf Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf ?_
  rw [ex_bl]
  have epc : pc + (pl.ρ e - pc) = pl.ρ e := by bv_omega
  rw [epc]
  intro hCL
  refine hook_entry hL he spec x hs hpan hexit hoom rfl F hrun hal hCL hpre ?_
  intro sf hret hpost
  refine hcont sf ⟨hret.running, ?_, hret.sp, ?_, hret.vkept⟩ hpost hret.code
  · rw [hret.pc]; simp
  · intro k hk1 hk2
    rw [hret.kept k hk1 hk2, upd_apply, if_neg]
    intro e; subst e; simp at hk2

end

end ChachaPoly2GlueOpen

end
end

section
section
/-! # Instruction shapes of `chacha20_poly1305_openv_detached` the framework lacks -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpen

open Arm64 Arm64.Obj ChachaPoly2Fw

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_and_sp (n : BitVec 5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .AND .sp (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r (r n &&& mask) ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hn]

theorem ex_sub_sp (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUB (.gpr d) .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (sp - imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub, hd]

theorem ex_mov_sp (n : BitVec 5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.addSubImm .W64 .ADD .sp (.gpr n) 0#12 false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r (r n) ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hn]

theorem ex_mov_xzr (d : BitVec 5) (hd : d ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W64 .ORR (.gpr d) .xzr .xzr .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d 0#64) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift64, hd]

theorem ex_mov_wzr (d : BitVec 5) (hd : d ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) .xzr .xzr .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d 0#64) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift32, State.readReg32, hd]

theorem ex_ldr_reg (t n k : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (hr : m.canRead (r n + r k) 8 = true) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr t) (.RegOffset (.gpr n) (.gpr k) .UXTX 0))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t (m.read64 (r n + r k))) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, extendVal, hr, ht,
    hn, hk, Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_subs_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - imm.zeroExtend 64)) sp
        (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub, hd, hn]

theorem ex_ldpq_gpr (a b n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (h1 : m.canRead (r n + off) 16 = true) (h2 : m.canRead (r n + off + 16#64) 16 = true) :
    execInstWithSvc svc (.ldpSimd .Q128 a b (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m
        (upd (upd v a (m.read128 (r n + off))) b (m.read128 (r n + off + 16#64))) := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.readSimdSized, hn, h1, h2]

theorem ex_str32_xzr_sp (off : BitVec 64) (hal : (sp &&& 0b1111#64) = 0#64)
    (hw : m.canWrite (sp + off) 4 = true) :
    execInstWithSvc svc (.str .W32 .xzr (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write32 (sp + off) 0#32) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_cbnz (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W64 true (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if r t = 0#64 then pc + 4#64 else pc + off) r sp ps m v := by
  by_cases h : r t = 0#64 <;> simp [execInstWithSvc, State.readReg, ht, h]

theorem ex_lsl3 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 61 60) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n <<< 3)) sp ps m v := by
  rw [ex_bitfield _ _ _ hd hn]
  have e : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
  simp [evalBitfield, e]

end exec

/-- `cmp x, #imm; b.lo` (`CC`): taken exactly when `x < imm`. -/
theorem lo_cmp (x y : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat < y.toNat) := by
  simp only [ConditionHolds, c_eq]
  by_cases h : y.toNat ≤ x.toNat <;> simp [h] <;> omega

end ChachaPoly2GlueOpen

end
end

section
section
/-!
# Pure-math facts about the RFC 8439 reference functions, for the seal kernel

Lengths, the block structure of `chacha20Encrypt`, the Poly1305 loop `accumulate` on 16-aligned
pieces, the AEAD message `macData`, and the order in which the seal kernel hashes
`ct ++ ex ++ pad16 (ct ++ ex)`. `List.replicate n 0#8` plays the role of `zeros n`.
-/

namespace ChachaPolyKseal

open ChachaPolyBoringssl Poly1305Boringssl

/-! ## ChaCha20 block length -/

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

/-! ## xorBytes -/

theorem xorBytes_length (xs ks : List (BitVec 8)) :
    (xorBytes xs ks).length = min xs.length ks.length := by
  simp [xorBytes]

theorem xorBytes_nil (ks : List (BitVec 8)) : xorBytes [] ks = [] := rfl

/-! ## ChaCha20 encryption: block structure -/

theorem chacha20Encrypt_nil (key : List (BitVec 8)) (c : BitVec 32) (nonce : List (BitVec 8)) :
    chacha20Encrypt key c nonce [] = [] := by
  simp [chacha20Encrypt]

/-- One block off the front. -/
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

/-- A message of at most one block. -/
theorem chacha20Encrypt_short (key : List (BitVec 8)) (c : BitVec 32) (nonce y : List (BitVec 8))
    (hy : y.length ≤ 64) :
    chacha20Encrypt key c nonce y = xorBytes y (chacha20Block key c nonce) := by
  by_cases h : y = []
  · subst h; simp [chacha20Encrypt_nil, xorBytes_nil]
  · rw [chacha20Encrypt_cons_block key c nonce y h, List.take_of_length_le hy,
      List.drop_eq_nil_of_le hy, chacha20Encrypt_nil, List.append_nil]

/-- Splitting the message at a block boundary. -/
theorem chacha20Encrypt_split (key : List (BitVec 8)) (c : BitVec 32) (nonce x : List (BitVec 8))
    (j : Nat) (hj : 64 * j ≤ x.length) :
    chacha20Encrypt key c nonce x =
      chacha20Encrypt key c nonce (x.take (64 * j)) ++
        chacha20Encrypt key (c + BitVec.ofNat 32 j) nonce (x.drop (64 * j)) := by
  induction j generalizing c x with
  | zero => simp [chacha20Encrypt_nil]
  | succ j ih =>
    have hx : x ≠ [] := by
      intro h; subst h; simp at hj
    have hx' : x.take (64 * (j + 1)) ≠ [] := by
      intro h; rw [List.take_eq_nil_iff] at h; rcases h with h | h
      · omega
      · exact hx h
    rw [chacha20Encrypt_cons_block key c nonce x hx,
      chacha20Encrypt_cons_block key c nonce _ hx', List.take_take,
      List.drop_take, ih (c + 1#32) (x.drop 64) (by simp only [List.length_drop]; omega),
      List.drop_drop]
    have h1 : min 64 (64 * (j + 1)) = 64 := by omega
    have h2 : 64 * (j + 1) - 64 = 64 * j := by omega
    have h3 : 64 + 64 * j = 64 * (j + 1) := by omega
    have h4 : c + 1#32 + BitVec.ofNat 32 j = c + BitVec.ofNat 32 (j + 1) := by bv_omega
    rw [h1, h2, h3, h4, List.append_assoc]

/-! ## pad16 and the AEAD message -/

/-! ## Little-endian values -/

/-! ## The Poly1305 loop -/

/-! ## The AEAD tag -/

/-! ## The order in which the seal kernel hashes `ct ++ ex` -/

end ChachaPolyKseal

end
end

section
section
/-! # The code of `chacha20_poly1305_openv_detached` (text offsets `0x820`–`0xe00`) and its fetches -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpen

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2


section
variable {pl : Placement} {ex : String → Option (State → State)}

end

end ChachaPoly2GlueOpen

end
end

section
section
/-! # The frame of `chacha20_poly1305_openv_detached`: the register saves and the epilogue

The prologue stores `x29, x30` at `fp = sp₀ - 96` and `x28 … x19` above them (`Saves`); the epilogue
(`0xdc4`, `mov sp, x29` and six `ldp`) loads them back and returns (`epi`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpen

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

/-- The twelve saved registers at `fp`, in the prologue's order. -/
def Saves (fp : BitVec 64) (r : BitVec 5 → BitVec 64) : SepProp :=
  (fp ↦₆₄ r 29#5) ∗ ((fp + 8#64) ↦₆₄ r 30#5) ∗
  ((fp + 0x10#64) ↦₆₄ r 28#5) ∗ ((fp + 0x10#64 + 8#64) ↦₆₄ r 27#5) ∗
  ((fp + 0x20#64) ↦₆₄ r 26#5) ∗ ((fp + 0x20#64 + 8#64) ↦₆₄ r 25#5) ∗
  ((fp + 0x30#64) ↦₆₄ r 24#5) ∗ ((fp + 0x30#64 + 8#64) ↦₆₄ r 23#5) ∗
  ((fp + 0x40#64) ↦₆₄ r 22#5) ∗ ((fp + 0x40#64 + 8#64) ↦₆₄ r 21#5) ∗
  ((fp + 0x50#64) ↦₆₄ r 20#5) ∗ ((fp + 0x50#64 + 8#64) ↦₆₄ r 19#5)

/-- One cell of a separating conjunction, read. -/
theorem cell_read {m : Memory} {a v : BitVec 64} {F : SepProp} (hs : m ⊨ (a ↦₆₄ v) ∗ F) :
    m.read64 a = v ∧ m.canRead a 8 = true := ⟨(sat64_read hs).1, (sat64_read hs).2.1⟩

theorem sat_left {m : Memory} {A B X : SepProp} (h : m ⊨ (A ∗ B) ∗ X) : m ⊨ A ∗ (B ∗ X) := by
  rwa [sepConj_assoc] at h

theorem sat_right {m : Memory} {A B X : SepProp} (h : m ⊨ (A ∗ B) ∗ X) : m ⊨ B ∗ (A ∗ X) := by
  rwa [sepConj_assoc, sepConj_left_comm] at h

theorem saves_read {m : Memory} {fp : BitVec 64} {r : BitVec 5 → BitVec 64} {X : SepProp}
    (hm : m ⊨ Saves fp r ∗ X) :
    (m.read64 fp = r 29#5 ∧ m.canRead fp 8 = true) ∧
    (m.read64 (fp + 8#64) = r 30#5 ∧ m.canRead (fp + 8#64) 8 = true) ∧
    (m.read64 (fp + 0x10#64) = r 28#5 ∧ m.canRead (fp + 0x10#64) 8 = true) ∧
    (m.read64 (fp + 0x10#64 + 8#64) = r 27#5 ∧ m.canRead (fp + 0x10#64 + 8#64) 8 = true) ∧
    (m.read64 (fp + 0x20#64) = r 26#5 ∧ m.canRead (fp + 0x20#64) 8 = true) ∧
    (m.read64 (fp + 0x20#64 + 8#64) = r 25#5 ∧ m.canRead (fp + 0x20#64 + 8#64) 8 = true) ∧
    (m.read64 (fp + 0x30#64) = r 24#5 ∧ m.canRead (fp + 0x30#64) 8 = true) ∧
    (m.read64 (fp + 0x30#64 + 8#64) = r 23#5 ∧ m.canRead (fp + 0x30#64 + 8#64) 8 = true) ∧
    (m.read64 (fp + 0x40#64) = r 22#5 ∧ m.canRead (fp + 0x40#64) 8 = true) ∧
    (m.read64 (fp + 0x40#64 + 8#64) = r 21#5 ∧ m.canRead (fp + 0x40#64 + 8#64) 8 = true) ∧
    (m.read64 (fp + 0x50#64) = r 20#5 ∧ m.canRead (fp + 0x50#64) 8 = true) ∧
    (m.read64 (fp + 0x50#64 + 8#64) = r 19#5 ∧ m.canRead (fp + 0x50#64 + 8#64) 8 = true) := by
  unfold Saves at hm
  have L := fun {A B X : SepProp} (h : m ⊨ (A ∗ B) ∗ X) => sat_left h
  have R := fun {A B X : SepProp} (h : m ⊨ (A ∗ B) ∗ X) => sat_right h
  exact ⟨cell_read (L hm), cell_read (L (R hm)), cell_read (L (R (R hm))),
    cell_read (L (R (R (R hm)))), cell_read (L (R (R (R (R hm))))),
    cell_read (L (R (R (R (R (R hm)))))), cell_read (L (R (R (R (R (R (R hm))))))),
    cell_read (L (R (R (R (R (R (R (R hm)))))))), cell_read (L (R (R (R (R (R (R (R (R hm))))))))),
    cell_read (L (R (R (R (R (R (R (R (R (R hm)))))))))),
    cell_read (L (R (R (R (R (R (R (R (R (R (R hm))))))))))),
    cell_read (R (R (R (R (R (R (R (R (R (R (R hm)))))))))))⟩

theorem unpack64_leN (v : BitVec 64) : unpack64 v = leN 8 v.toNat := by
  simp only [unpack64, leN, List.range, List.range.loop, List.map_cons, List.map_nil]
  have e : ∀ i : Nat, i < 8 → v.extractLsb' (8 * i) 8 = BitVec.ofNat 8 (v.toNat / 256 ^ i) := by
    intro i hi
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [show 2 ^ (8 * i) = 256 ^ i by rw [pow_mul]; rfl]
  rw [show v.extractLsb' 0 8 = v.extractLsb' (8 * 0) 8 from rfl, e 0 (by omega),
    show v.extractLsb' 8 8 = v.extractLsb' (8 * 1) 8 from rfl, e 1 (by omega),
    show v.extractLsb' 16 8 = v.extractLsb' (8 * 2) 8 from rfl, e 2 (by omega),
    show v.extractLsb' 24 8 = v.extractLsb' (8 * 3) 8 from rfl, e 3 (by omega),
    show v.extractLsb' 32 8 = v.extractLsb' (8 * 4) 8 from rfl, e 4 (by omega),
    show v.extractLsb' 40 8 = v.extractLsb' (8 * 5) 8 from rfl, e 5 (by omega),
    show v.extractLsb' 48 8 = v.extractLsb' (8 * 6) 8 from rfl, e 6 (by omega),
    show v.extractLsb' 56 8 = v.extractLsb' (8 * 7) 8 from rfl, e 7 (by omega)]

theorem cell_bytes (a v : BitVec 64) : (a ↦₆₄ v) = (a ↦ₛ leN 8 v.toNat) := by
  rw [pointsTo64_eq_bytes, unpack64_leN]

theorem cell_mem (a v : BitVec 64) : (a ↦₆₄ v) ⊢ memRegion a 8 := by
  rw [pointsTo64_eq_bytes]
  have := bytes_entails_memRegion a (unpack64 v)
  rwa [unpack64_length] at this

/-- `memRegion` split at `n`, as an equation. -/
theorem memRegion_eq (a : BitVec 64) (n k : Nat) (hnk : n + k < 2 ^ 64) :
    memRegion a (n + k) = memRegion a n ∗ memRegion (a + BitVec.ofNat 64 n) k := by
  ext h
  constructor
  · exact memRegion_split a n k hnk h
  · exact memRegion_merge a _ n k rfl (by omega) (by omega) h

theorem cell_merge {a b x : BitVec 64} {n : Nat} (hb : b = a + 8#64) (hn : n < 2 ^ 64) :
    (a ↦₆₄ x) ∗ memRegion b n ⊢ memRegion a (8 + n) :=
  Entails.trans (sepConj_mono (cell_mem a x) (Entails.refl _))
    (memRegion_merge a b 8 n hb (by omega) hn)

/-- The 96 bytes of the saves, as a region. -/
theorem saves_mem (fp : BitVec 64) (r : BitVec 5 → BitVec 64) : Saves fp r ⊢ memRegion fp 96 := by
  unfold Saves
  have e11 := cell_mem (fp + 0x50#64 + 8#64) (r 19#5)
  have e10 := Entails.trans (sepConj_mono (Entails.refl ((fp + 0x50#64) ↦₆₄ r 20#5)) e11)
    (cell_merge rfl (by norm_num))
  have e9 := Entails.trans (sepConj_mono (Entails.refl ((fp + 0x40#64 + 8#64) ↦₆₄ r 21#5)) e10)
    (cell_merge (by bv_omega) (by norm_num))
  have e8 := Entails.trans (sepConj_mono (Entails.refl ((fp + 0x40#64) ↦₆₄ r 22#5)) e9)
    (cell_merge rfl (by norm_num))
  have e7 := Entails.trans (sepConj_mono (Entails.refl ((fp + 0x30#64 + 8#64) ↦₆₄ r 23#5)) e8)
    (cell_merge (by bv_omega) (by norm_num))
  have e6 := Entails.trans (sepConj_mono (Entails.refl ((fp + 0x30#64) ↦₆₄ r 24#5)) e7)
    (cell_merge rfl (by norm_num))
  have e5 := Entails.trans (sepConj_mono (Entails.refl ((fp + 0x20#64 + 8#64) ↦₆₄ r 25#5)) e6)
    (cell_merge (by bv_omega) (by norm_num))
  have e4 := Entails.trans (sepConj_mono (Entails.refl ((fp + 0x20#64) ↦₆₄ r 26#5)) e5)
    (cell_merge rfl (by norm_num))
  have e3 := Entails.trans (sepConj_mono (Entails.refl ((fp + 0x10#64 + 8#64) ↦₆₄ r 27#5)) e4)
    (cell_merge (by bv_omega) (by norm_num))
  have e2 := Entails.trans (sepConj_mono (Entails.refl ((fp + 0x10#64) ↦₆₄ r 28#5)) e3)
    (cell_merge rfl (by norm_num))
  have e1 := Entails.trans (sepConj_mono (Entails.refl ((fp + 8#64) ↦₆₄ r 30#5)) e2)
    (cell_merge (by bv_omega) (by norm_num))
  have e0 := Entails.trans (sepConj_mono (Entails.refl (fp ↦₆₄ r 29#5)) e1)
    (cell_merge rfl (by norm_num))
  exact e0

/-- A predicate on the registers `x19`–`x29`, case by case. -/
theorem regs19_29 {p : BitVec 5 → Prop} (h19 : p 19#5) (h20 : p 20#5) (h21 : p 21#5) (h22 : p 22#5)
    (h23 : p 23#5) (h24 : p 24#5) (h25 : p 25#5) (h26 : p 26#5) (h27 : p 27#5) (h28 : p 28#5)
    (h29 : p 29#5) : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → p k := by
  intro k h1 h2
  obtain ⟨⟨n, hn⟩⟩ := k
  simp only [BitVec.toNat_ofFin] at h1 h2
  interval_cases n <;> assumption

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

end

end ChachaPoly2GlueOpen

end
end

section
section
/-! # The error tail of `chacha20_poly1305_openv_detached`

`errTail`: `bl ERR_put_error` at `0xdbc`, `mov w0, wzr`, the epilogue. `errSite`: the four error sites
(`adrp x3; add x3; mov w0, #30; mov w1, wzr; mov w2, #reason; mov w4, #line`, then `b 0xdbc` or the
`bl` itself). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpen

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem fr_puterr : fr "ERR_put_error" = 4256 := by decide

theorem sat_pure_intro {m : Memory} {φ : Prop} {P : SepProp} (hφ : φ) (h : m ⊨ P) : m ⊨ ⌜φ⌝ ∗ P :=
  sat_pure_sep.mpr ⟨hφ, h⟩

/-- The last of a separating conjunction, dropping the others (the logic is affine). -/
theorem sat_last {m : Memory} {A B R : SepProp} (h : m ⊨ A ∗ (B ∗ R)) : m ⊨ R :=
  (sat_pure_sep.mp (satisfies_true_sepConj_frame h)).2

/-- Continue from the state a call returned to. -/
theorem Run.ofAfter {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    {r : BitVec 5 → BitVec 64} {pc sp : BitVec 64} {v : BitVec 5 → BitVec 128} {sf : State}
    {Q : State → Prop} (hA : After r pc sp v sf)
    (h : Run cpu pl ex (mkS sf (pc + 4#64) sf.regs.regs sp sf.pstate sf.mem sf.vregs.regs) Q) :
    Run cpu pl ex sf Q := by
  have e : mkS sf (pc + 4#64) sf.regs.regs sp sf.pstate sf.mem sf.vregs.regs = sf := by
    rw [← hA.pc, ← hA.sp]; rfl
  rw [e] at h; exact h

/-- The `subroutine_ok` of a sibling at text offset `off`. -/
theorem okAll_at {α : Type} {name : String} {spec : V2.Cpu → LibEnv → Spec α} {off : Nat}
    (h : internalOkAll name spec) (hsym : lookup name bsslAeadText.symbols = some off)
    {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)} (hE : EnvOk cpu env ex) :
    V2.subroutine_ok V2.isa cpu (P env.pl ex) (env.pl.base + BitVec.ofNat 64 off)
      (withData env.pl (spec cpu env)) := by
  have := h.2 cpu env ex hE
  simp only at this
  rwa [fnAddr_of hsym] at this

theorem ok_at {α : Type} {name : String} {spec : V2.Cpu → LibEnv → Spec α} {off : Nat}
    (h : internalOk name spec) (hsym : lookup name bsslAeadText.symbols = some off)
    {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)} (hE : EnvOk cpu env ex) :
    V2.subroutine_ok V2.isa cpu (P env.pl ex) (env.pl.base + BitVec.ofNat 64 off)
      (UserSpace.Spec.within (withData env.pl (spec cpu env))) := by
  have := h.2 cpu env ex hE
  simp only at this
  rwa [fnAddr_of hsym] at this

theorem movz_val (imm : BitVec 16) : ((imm.zeroExtend 64).truncate 32).zeroExtend 64 = imm.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  have := imm.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem bytesIn_false (a : BitVec 64) (bs : List (BitVec 8)) : bytesIn false a bs = (a ↦ₛ bs) := rfl

theorem readGpr_regs (s : State) (i : BitVec 5) (h : i ≠ 31#5) : s.readReg64 (.gpr i) = s.regs.regs i :=
  readGpr_eq s i h

end ChachaPoly2GlueOpen

end
end

section
section
/-! # Memory, layout and range lemmas for `chacha20_poly1305_openv_detached` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpen

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

/-! ## Words in memory -/

theorem eq_of_bytes64 {x y : BitVec 64}
    (h : ∀ j, j < 8 → x.extractLsb' (8 * j) 8 = y.extractLsb' (8 * j) 8) : x = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) (h (i / 8) (by omega))
  simpa [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, Nat.div_add_mod] using this

theorem read64_word {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (w : BitVec 64) (hn : off + 8 ≤ bs.length) (e : (bs.drop off).take 8 = leBytes 8 w) :
    m.read64 (a + BitVec.ofNat 64 off) = w := by
  apply eq_of_bytes64; intro j hj
  rw [read64_of h off hn j hj]
  have := congrArg (fun l : List (BitVec 8) => l[j]?) e
  simp only [List.getElem?_take, if_pos hj, List.getElem?_drop] at this
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by rw [leBytes_length]; omega),
    Option.some.injEq, leBytes_getElem] at this
  exact this

/-- A 64-bit word stored as `leN 8`. -/
theorem read64_leN {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (w : BitVec 64) (hn : off + 8 ≤ bs.length) (e : (bs.drop off).take 8 = leN 8 w.toNat) :
    m.read64 (a + BitVec.ofNat 64 off) = w :=
  read64_word h off w hn (by rw [e, ← unpack64_leN, unpack64_eq_leBytes])

theorem leN8_length (n : Nat) : (leN 8 n).length = 8 := by simp [leN]

theorem leN_ofNat (n : Nat) (hn : n < 2 ^ 64) : leN 8 n = leN 8 (BitVec.ofNat 64 n).toNat := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-- The bytes of a `read128` inside readable bytes. -/
theorem leBytes_read128 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length) :
    leBytes 16 (m.read128 (a + BitVec.ofNat 64 off)) = (bs.drop off).take 16 := by
  apply List.ext_getElem (by simp [leBytes_length]; omega)
  intro j h1 h2
  rw [leBytes_getElem, read128_of h off hn j (by simp [leBytes_length] at h1; omega)]
  simp

/-! ## Cells from regions -/

theorem bytes8_word (l : List (BitVec 8)) (hl : l.length = 8) : ∃ v : BitVec 64, unpack64 v = l := by
  match l, hl with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    refine ⟨b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0, ?_⟩
    simp only [unpack64, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
      interval_cases i <;> simp

theorem region_bytes {m : Memory} {a : BitVec 64} {n : Nat} {F : SepProp} (hn : n < 2 ^ 64)
    (h : m ⊨ memRegion a n ∗ F) : ∃ bs : List (BitVec 8), bs.length = n ∧ m ⊨ (a ↦ₛ bs) ∗ F := by
  have h2 := sat_sep_mono h (memRegion_entails_bytes a n hn)
  rw [sepExists_sepConj, sat_sepExists] at h2
  obtain ⟨bs, hb⟩ := h2
  rw [sepConj_assoc, sat_pure_sep] at hb
  exact ⟨bs, hb.1, hb.2⟩

theorem region8_cell {m : Memory} {a : BitVec 64} {F : SepProp} (h : m ⊨ memRegion a 8 ∗ F) :
    ∃ w : BitVec 64, m ⊨ (a ↦₆₄ w) ∗ F := by
  obtain ⟨bs, hl, hb⟩ := region_bytes (by norm_num) h
  obtain ⟨w, hw⟩ := bytes8_word bs hl
  refine ⟨w, ?_⟩
  rw [pointsTo64_eq_bytes, hw]; exact hb

/-- Peel an 8-byte cell off the front of a region. -/
theorem peel {m : Memory} {a : BitVec 64} {n : Nat} {F : SepProp} (h : m ⊨ memRegion a (8 + n) ∗ F)
    (b : BitVec 64) (hb : a + 8#64 = b) (hn : 8 + n < 2 ^ 64) :
    ∃ w : BitVec 64, m ⊨ (a ↦₆₄ w) ∗ (memRegion b n ∗ F) := by
  rw [memRegion_eq a 8 n hn, sepConj_assoc] at h
  obtain ⟨w, hw⟩ := region8_cell h
  refine ⟨w, ?_⟩
  rw [← hb]; exact hw

/-! ## The 32-bit zero store into four owned bytes -/

theorem sat_write32_zero {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (hl : bs.length = 4) :
    m.canWrite a 4 = true ∧ m.write32 a 0#32 ⊨ (a ↦ₛ zeros 4) ∗ F := by
  refine ⟨canWrite_of fun i hi => ?_, ?_⟩
  · have := sat_bytes_read hs i (by omega)
    rw [this.2.1]
  · have s0 := sat_bytes_write hs 0 (by simp [hl]) ((0#32 : BitVec 32).extractLsb' 0 8)
    have s1 := sat_bytes_write s0 1 (by simp [hl]) ((0#32 : BitVec 32).extractLsb' 8 8)
    have s2 := sat_bytes_write s1 2 (by simp [hl]) ((0#32 : BitVec 32).extractLsb' 16 8)
    have s3 := sat_bytes_write s2 3 (by simp [hl]) ((0#32 : BitVec 32).extractLsb' 24 8)
    have e : (((bs.set 0 ((0#32 : BitVec 32).extractLsb' 0 8)).set 1 ((0#32 : BitVec 32).extractLsb' 8 8)).set 2
        ((0#32 : BitVec 32).extractLsb' 16 8)).set 3 ((0#32 : BitVec 32).extractLsb' 24 8) = zeros 4 := by
      match bs, hl with
      | [_, _, _, _], _ => rfl
    rw [e] at s3
    simpa [Memory.write32] using s3

/-! ## The frame -/

/-- The bytes of the frame that the function never uses: below the deepest callee frame, and
between the 64-aligned locals and the saves. -/
def Junk (sp0 sp1 : BitVec 64) (d : Nat) : SepProp :=
  memRegion (sp0 - BitVec.ofNat 64 5264) (48 - d) ∗ memRegion (sp1 + 0x360#64) d

/-- The frame of `5264` bytes, cut at the 64-aligned `sp1 = sp0 - 960 - d`. -/
theorem frame_eq (sp0 sp1 : BitVec 64) (d : Nat) (hd : d ≤ 48)
    (hsp1 : sp1 + BitVec.ofNat 64 (960 + d) = sp0) :
    memRegion (sp0 - BitVec.ofNat 64 5264) 5264 =
      Junk sp0 sp1 d ∗ memRegion (sp1 - BitVec.ofNat 64 4256) 4256 ∗ memRegion sp1 0x78 ∗
        memRegion (sp1 + 0x78#64) 8 ∗ memRegion (sp1 + 0x80#64) 0x2e0 ∗
        memRegion (sp0 + 0xffffffffffffffa0#64) 96 := by
  have e : (5264 : Nat) = (48 - d) + (4256 + (0x78 + (8 + (0x2e0 + (d + 96))))) := by omega
  unfold Junk
  generalize hB : sp0 - BitVec.ofNat 64 5264 = B
  rw [e, memRegion_eq _ _ _ (by omega), memRegion_eq _ _ _ (by omega), memRegion_eq _ _ _ (by omega),
    memRegion_eq _ _ _ (by omega), memRegion_eq _ _ _ (by omega), memRegion_eq _ _ _ (by omega)]
  simp only [add_add_ofNat]
  have a1 : B + BitVec.ofNat 64 (48 - d) = sp1 - BitVec.ofNat 64 4256 := by
    rw [← hB, ← hsp1]; bv_omega
  have a2 : B + BitVec.ofNat 64 (48 - d + 4256) = sp1 := by
    rw [← hB, ← hsp1]; bv_omega
  have a3 : B + BitVec.ofNat 64 (48 - d + 4256 + 0x78) = sp1 + 0x78#64 := by
    rw [← hB, ← hsp1]; bv_omega
  have a4 : B + BitVec.ofNat 64 (48 - d + 4256 + 0x78 + 8) = sp1 + 0x80#64 := by
    rw [← hB, ← hsp1]; bv_omega
  have a5 : B + BitVec.ofNat 64 (48 - d + 4256 + 0x78 + 8 + 0x2e0) =
      sp1 + 0x360#64 := by
    rw [← hB, ← hsp1]; bv_omega
  have a6 : B + BitVec.ofNat 64 (48 - d + 4256 + 0x78 + 8 + 0x2e0 + d) =
      sp0 + 0xffffffffffffffa0#64 := by
    rw [← hB, ← hsp1]; bv_omega
  rw [a1, a2, a3, a4, a5, a6]
  ac_rfl

/-- The 64-byte alignment of the prologue: `sp1 = x &&& ~63` is `x - (x mod 64)`. -/
theorem and_m64_toNat (x : BitVec 64) : (x &&& 0xffffffffffffffc0#64).toNat = x.toNat / 64 * 64 := by
  have e : x &&& 0xffffffffffffffc0#64 = (x >>> 6) <<< 6 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    interval_cases i <;> simp
  rw [e]; simp [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]; omega

theorem align64 (sp0 : BitVec 64) (hal : sp0 &&& 0b1111#64 = 0#64) :
    ∃ d : Nat, d ≤ 48 ∧
      ((sp0 + 0xffffffffffffffa0#64 - (0x360#12).zeroExtend 64) &&& 0xffffffffffffffc0#64) +
        BitVec.ofNat 64 (960 + d) = sp0 ∧
      ((sp0 + 0xffffffffffffffa0#64 - (0x360#12).zeroExtend 64) &&& 0xffffffffffffffc0#64) &&& 0b1111#64 =
        0#64 := by
  have h16 : sp0.toNat % 16 = 0 := by
    have := congrArg BitVec.toNat hal
    rw [BitVec.toNat_and] at this
    have e : (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 := rfl
    rw [e, Nat.and_two_pow_sub_one_eq_mod] at this
    simpa using this
  generalize hx : sp0 + 0xffffffffffffffa0#64 - (0x360#12).zeroExtend 64 = x
  have hxs : x + 960#64 = sp0 := by rw [← hx]; simp only [show (0x360#12).zeroExtend 64 = 864#64 from rfl]; bv_omega
  have hxn : (x.toNat + 960) % 2 ^ 64 = sp0.toNat := by
    have := congrArg BitVec.toNat hxs; rw [BitVec.toNat_add] at this; simpa using this
  have hx16 : x.toNat % 16 = 0 := by have := x.isLt; have := sp0.isLt; omega
  refine ⟨x.toNat % 64, by omega, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, and_m64_toNat, BitVec.toNat_ofNat, ← hxn]
    have := x.isLt
    rw [Nat.mod_eq_of_lt (show 960 + x.toNat % 64 < 2 ^ 64 by omega)]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, and_m64_toNat]
    have e : (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 := rfl
    rw [e, Nat.and_two_pow_sub_one_eq_mod]
    simp; omega

end ChachaPoly2GlueOpen

end
end

section
section
/-! # Pure facts for the C paths of the vector glue (`openv_detached`, `sealv`)

* the ChaCha20 stream cut at block boundaries, and `take` of a stream;
* the Poly1305 key from `CRYPTO_chacha_20` over 32 zero bytes with counter 0;
* `cutLike` as an explicit list, `inputs` sliced by iovec;
* `macData` as the code's sequence of updates. -/

set_option autoImplicit false

namespace ChachaPoly2GlueOpenC

open ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyKseal

/-! ## ChaCha20 streams -/

theorem xorBytes_take (y ks : List (BitVec 8)) (L : Nat) :
    (xorBytes y ks).take L = xorBytes (y.take L) ks := by
  simp only [xorBytes, List.take_zipWith]
  induction y generalizing ks L with
  | nil => simp
  | cons a y ih =>
    cases ks with
    | nil => simp
    | cons k ks =>
      cases L with
      | zero => simp
      | succ L => simp [List.zipWith_cons_cons, ih]

theorem chacha_take (key : List (BitVec 8)) (c : BitVec 32) (nonce y : List (BitVec 8)) (L : Nat) :
    (chacha20Encrypt key c nonce y).take L = chacha20Encrypt key c nonce (y.take L) := by
  induction L using Nat.strongRecOn generalizing c y with
  | _ L ih =>
    by_cases hy : y = []
    · subst hy; simp [chacha20Encrypt_nil]
    by_cases hL : L ≤ 64
    · rw [chacha20Encrypt_cons_block key c nonce y hy, List.take_append,
        xorBytes_take, List.take_take]
      by_cases hl : y.length ≤ 64
      · rw [List.drop_eq_nil_of_le hl, chacha20Encrypt_nil, List.take_nil, List.append_nil,
          chacha20Encrypt_short key c nonce _ (by simp only [List.length_take]; omega),
          Nat.min_eq_left hL]
      · have hlen : (xorBytes (y.take 64) (chacha20Block key c nonce)).length = 64 := by
          rw [xorBytes_length, chacha20Block_length, List.length_take]; omega
        rw [hlen, show L - 64 = 0 by omega, List.take_zero, List.append_nil,
          chacha20Encrypt_short key c nonce _ (by simp only [List.length_take]; omega),
          Nat.min_eq_left hL]
    · have hy' : y.take L ≠ [] := by
        intro h; rw [List.take_eq_nil_iff] at h; rcases h with h | h
        · omega
        · exact hy h
      rw [chacha20Encrypt_cons_block key c nonce y hy, chacha20Encrypt_cons_block key c nonce _ hy',
        List.take_append, List.take_take, List.drop_take,
        ← ih (L - 64) (by omega) (c + 1#32) (y.drop 64)]
      have hlen : (xorBytes (y.take 64) (chacha20Block key c nonce)).length = min y.length 64 := by
        rw [xorBytes_length, chacha20Block_length, List.length_take]; omega
      rw [Nat.min_eq_left (show 64 ≤ L by omega), List.take_of_length_le (by rw [hlen]; omega), hlen]
      by_cases h64 : 64 ≤ y.length
      · rw [Nat.min_eq_right h64]
      · rw [List.drop_eq_nil_of_le (show y.length ≤ 64 by omega), chacha20Encrypt_nil,
          List.take_nil, List.take_nil]

theorem chacha_drop (key : List (BitVec 8)) (c : BitVec 32) (nonce y : List (BitVec 8)) (j : Nat)
    (hj : 64 * j ≤ y.length) :
    (chacha20Encrypt key c nonce y).drop (64 * j) =
      chacha20Encrypt key (c + BitVec.ofNat 32 j) nonce (y.drop (64 * j)) := by
  rw [chacha20Encrypt_split key c nonce y j hj, List.drop_left' (by
    rw [chacha20Encrypt_length, List.length_take]; omega)]

/-- A window of the stream starting at a block boundary `p = 64 j`. -/
theorem chacha_window (key : List (BitVec 8)) (c : BitVec 32) (nonce y : List (BitVec 8)) (p L : Nat)
    (hp : p % 64 = 0) (hpl : p ≤ y.length) :
    ((chacha20Encrypt key c nonce y).drop p).take L =
      chacha20Encrypt key (c + BitVec.ofNat 32 (p / 64)) nonce ((y.drop p).take L) := by
  have e : p = 64 * (p / 64) := by omega
  conv_lhs => rw [e]
  conv_rhs => rw [e]
  rw [chacha_drop key c nonce y (p / 64) (by omega), chacha_take]
  rw [Nat.mul_div_cancel_left _ (by norm_num)]

/-- The Poly1305 key: `CRYPTO_chacha_20` over 32 zero bytes, counter 0. -/
theorem chacha_zeros_key (key nonce : List (BitVec 8)) :
    chacha20Encrypt key 0#32 nonce (zeros 32) = poly1305KeyGen key nonce := by
  rw [chacha20Encrypt_short key 0#32 nonce _ (by simp [zeros]), poly1305KeyGen]
  apply List.ext_getElem
  · rw [xorBytes_length, chacha20Block_length, List.length_take, chacha20Block_length]; simp [zeros]
  · intro i h1 h2
    simp only [xorBytes, zeros, List.getElem_zipWith, List.getElem_replicate, List.getElem_take]
    exact BitVec.zero_xor

/-! ## Iovec slices -/

/-- Where iovec `i` starts in the concatenated inputs. -/
def stOf (vs : List IoBuf) (i : Nat) : Nat := (inputs (vs.take i)).length

theorem inputs_cons (v : IoBuf) (vs : List IoBuf) : inputs (v :: vs) = v.x ++ inputs vs := by
  simp [inputs]

theorem inputs_append (a b : List IoBuf) : inputs (a ++ b) = inputs a ++ inputs b := by
  simp [inputs]

theorem inputs_nil : inputs [] = [] := rfl

theorem stOf_zero (vs : List IoBuf) : stOf vs 0 = 0 := by simp [stOf, inputs]

theorem stOf_succ (vs : List IoBuf) (i : Nat) (hi : i < vs.length) :
    stOf vs (i + 1) = stOf vs i + vs[i].x.length := by
  unfold stOf
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, inputs_append,
    List.length_append, inputs_cons, inputs_nil, List.append_nil]

theorem stOf_le (vs : List IoBuf) (i : Nat) : stOf vs i ≤ (inputs vs).length := by
  unfold stOf
  conv_rhs => rw [← List.take_append_drop i vs]
  rw [inputs_append, List.length_append]; omega

theorem stOf_length (vs : List IoBuf) : stOf vs vs.length = (inputs vs).length := by
  simp [stOf]

theorem stOf_mono (vs : List IoBuf) {i j : Nat} (h : i ≤ j) : stOf vs i ≤ stOf vs j := by
  unfold stOf
  have : vs.take i = (vs.take j).take i := by rw [List.take_take, Nat.min_eq_left h]
  rw [this]
  conv_rhs => rw [← List.take_append_drop i (vs.take j)]
  rw [inputs_append, List.length_append]; omega

theorem inputs_split (vs : List IoBuf) (i : Nat) (hi : i < vs.length) :
    inputs vs = inputs (vs.take i) ++ vs[i].x ++ inputs (vs.drop (i + 1)) := by
  conv_lhs => rw [← List.take_append_drop i vs]
  rw [List.drop_eq_getElem_cons hi, inputs_append, inputs_cons, List.append_assoc]

/-- Bytes of the concatenated inputs inside iovec `i`. -/
theorem inputs_slice (vs : List IoBuf) (i : Nat) (hi : i < vs.length) (k n : Nat)
    (hk : k + n ≤ vs[i].x.length) :
    ((inputs vs).drop (stOf vs i + k)).take n = (vs[i].x.drop k).take n := by
  rw [inputs_split vs i hi, stOf, List.append_assoc, ← List.drop_drop, List.drop_left,
    List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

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

/-! ## Poly1305 message -/

theorem leN_eq_num8 (n : Nat) : leN 8 n = numTo8LeBytes n := rfl

theorem pad16_eq (x : List (BitVec 8)) (h : x.length % 16 ≠ 0) :
    pad16 x = zeros (16 - x.length % 16) := by
  simp [pad16, h, zeros]

theorem pad16_zero (x : List (BitVec 8)) (h : x.length % 16 = 0) : pad16 x = [] := by
  simp [pad16, h]

theorem macData_eq' (ad ct : List (BitVec 8)) :
    macData ad ct = (ad ++ pad16 ad) ++ ct ++ pad16 ct ++ numTo8LeBytes ad.length ++
      numTo8LeBytes ct.length := by
  simp [macData, List.append_assoc]

theorem aadOf_cons (a : AadChunk) (as : List AadChunk) : aadOf (a :: as) = a.bytes ++ aadOf as := by
  simp [aadOf]

theorem aadOf_append (a b : List AadChunk) : aadOf (a ++ b) = aadOf a ++ aadOf b := by
  simp [aadOf]

theorem aadOf_nil : aadOf [] = [] := rfl

end ChachaPoly2GlueOpenC

end
end

section
section
/-! # The iovecs during a block-range pass, by the global position `p`

`IoS vs st p R`: the iovecs `vs` (the first starting at byte `st` of the concatenated inputs) after the
bytes before position `p` have been written: iovec `v` starting at `st` holds `ioCur v R st p`, the
stream `R` on its first `min len (p - st)` bytes and its original output after. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpenC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

/-- The pure facts of an iovec on entry (with `NoAlias`). -/
def Good (v : IoBuf) : Prop := v.NoAlias ∧ v.Ok ∧ v.o.length = v.x.length

/-- The output region of `v` after the bytes before `p` were written (`v` starts at `st`). -/
def ioCur (v : IoBuf) (R : List (BitVec 8)) (st p : Nat) : List (BitVec 8) :=
  (R.drop st).take (min v.x.length (p - st)) ++ v.o.drop (min v.x.length (p - st))

/-- The iovecs at position `p`. -/
def IoS : List IoBuf → Nat → Nat → List (BitVec 8) → SepProp
  | [], _, _, _ => emp
  | v :: vs, st, p, R => v.post (ioCur v R st p) ∗ IoS vs (st + v.x.length) p R

theorem sepAll_cons' (p : SepProp) (ps : List SepProp) : sepAll (p :: ps) = p ∗ sepAll ps := by
  cases ps with
  | nil => simp only [sepAll]; rw [sepConj_emp]
  | cons q qs => rfl

theorem IoS_append (a b : List IoBuf) (st p : Nat) (R : List (BitVec 8)) :
    IoS (a ++ b) st p R = IoS a st p R ∗ IoS b (st + (inputs a).length) p R := by
  induction a generalizing st with
  | nil => simp [IoS, emp_sepConj, inputs_nil]
  | cons v a ih =>
    simp only [List.cons_append, IoS, ih, inputs_cons, List.length_append, sepConj_assoc, Nat.add_assoc]

/-- Iovec `i` out of the list. -/
theorem IoS_split (vs : List IoBuf) (i : Nat) (hi : i < vs.length) (st p : Nat) (R : List (BitVec 8)) :
    IoS vs st p R = vs[i].post (ioCur vs[i] R (st + stOf vs i) p) ∗
      (IoS (vs.take i) st p R ∗ IoS (vs.drop (i + 1)) (st + stOf vs (i + 1)) p R) := by
  conv_lhs => rw [← List.take_append_drop i vs, List.drop_eq_getElem_cons hi]
  rw [IoS_append, IoS, stOf_succ vs i hi, stOf]
  rw [Nat.add_assoc]
  ac_rfl

theorem ioCur_full (v : IoBuf) (R : List (BitVec 8)) (st p : Nat) (hp : st + v.x.length ≤ p)
    (hl : v.o.length = v.x.length) : ioCur v R st p = (R.drop st).take v.x.length := by
  unfold ioCur
  rw [Nat.min_eq_left (by omega), List.drop_eq_nil_of_le (as := v.o) (by omega), List.append_nil]

theorem ioCur_zero (v : IoBuf) (R : List (BitVec 8)) (st p : Nat) (hp : p ≤ st) :
    ioCur v R st p = v.o := by
  unfold ioCur
  rw [show p - st = 0 by omega, Nat.min_zero, List.take_zero, List.drop_zero, List.nil_append]

theorem IoS_congr_done (vs : List IoBuf) (st p p' : Nat) (R : List (BitVec 8))
    (hp : st + (inputs vs).length ≤ p) (hp' : st + (inputs vs).length ≤ p') :
    IoS vs st p R = IoS vs st p' R := by
  induction vs generalizing st with
  | nil => rfl
  | cons v vs ih =>
    simp only [inputs_cons, List.length_append] at hp hp'
    simp only [IoS]
    have e : ioCur v R st p = ioCur v R st p' := by
      unfold ioCur
      rw [Nat.min_eq_left (show v.x.length ≤ p - st by omega),
        Nat.min_eq_left (show v.x.length ≤ p' - st by omega)]
    rw [e, ih (st + v.x.length) (by omega) (by omega)]

theorem IoS_congr_fresh (vs : List IoBuf) (st p p' : Nat) (R : List (BitVec 8)) (hp : p ≤ st)
    (hp' : p' ≤ st) : IoS vs st p R = IoS vs st p' R := by
  induction vs generalizing st with
  | nil => rfl
  | cons v vs ih =>
    simp only [IoS]
    rw [ioCur_zero v R st p hp, ioCur_zero v R st p' hp', ih (st + v.x.length) (by omega) (by omega)]

/-- Moving the position inside iovec `i`: the other iovecs are unchanged. -/
theorem IoS_move (vs : List IoBuf) (i : Nat) (hi : i < vs.length) (p p' : Nat) (R : List (BitVec 8))
    (h1 : stOf vs i ≤ p) (h2 : p ≤ stOf vs (i + 1)) (h1' : stOf vs i ≤ p') (h2' : p' ≤ stOf vs (i + 1)) :
    ∃ Oth : SepProp, IoS vs 0 p R = vs[i].post (ioCur vs[i] R (stOf vs i) p) ∗ Oth ∧
      IoS vs 0 p' R = vs[i].post (ioCur vs[i] R (stOf vs i) p') ∗ Oth := by
  refine ⟨IoS (vs.take i) 0 p R ∗ IoS (vs.drop (i + 1)) (stOf vs (i + 1)) p R, ?_, ?_⟩
  · rw [IoS_split vs i hi 0 p R, Nat.zero_add, Nat.zero_add]
  · rw [IoS_split vs i hi 0 p' R, Nat.zero_add, Nat.zero_add]
    have hlt : (inputs (vs.take i)).length = stOf vs i := rfl
    rw [IoS_congr_done (vs.take i) 0 p' p R (by omega) (by omega),
      IoS_congr_fresh (vs.drop (i + 1)) (stOf vs (i + 1)) p' p R h2' h2]

/-! ## Windows of one iovec -/

theorem bytesIn_split (ro : Bool) (a : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (hn : n ≤ bs.length) :
    bytesIn ro a bs = bytesIn ro a (bs.take n) ∗ bytesIn ro (a + BitVec.ofNat 64 n) (bs.drop n) := by
  cases ro
  · simp only [bytesIn, Bool.false_eq_true, if_false]; exact pointsToBytes_split a bs n hn
  · simp only [bytesIn, if_true]; exact pointsToBytesRO_split a bs n hn

theorem bytesIn_win (ro : Bool) (a : BitVec 64) (bs : List (BitVec 8)) (k L : Nat)
    (h : k + L ≤ bs.length) :
    bytesIn ro a bs = bytesIn ro (a + BitVec.ofNat 64 k) ((bs.drop k).take L) ∗
      (bytesIn ro a (bs.take k) ∗ bytesIn ro (a + BitVec.ofNat 64 (k + L)) (bs.drop (k + L))) := by
  rw [bytesIn_split ro a bs k (by omega),
    bytesIn_split ro (a + BitVec.ofNat 64 k) (bs.drop k) L (by simp; omega), add_add_ofNat,
    List.drop_drop]
  ac_rfl

theorem bytes_win (a : BitVec 64) (bs : List (BitVec 8)) (k L : Nat) (h : k + L ≤ bs.length) :
    (a ↦ₛ bs) = ((a + BitVec.ofNat 64 k) ↦ₛ (bs.drop k).take L) ∗
      ((a ↦ₛ bs.take k) ∗ ((a + BitVec.ofNat 64 (k + L)) ↦ₛ bs.drop (k + L))) :=
  bytesIn_win false a bs k L h

/-- The input bytes of a separate iovec (none in place). -/
def ioIn (v : IoBuf) : SepProp :=
  match v.mode with
  | .separate ro => bytesIn ro v.inp v.x
  | _ => emp

theorem post_eq (v : IoBuf) (hv : v.NoAlias) (Y : List (BitVec 8)) :
    v.post Y = ioIn v ∗ (v.out ↦ₛ Y) := by
  obtain ⟨mode, inp, out, base, x, o, buf, chk⟩ := v
  unfold IoBuf.NoAlias at hv
  cases mode with
  | inPlace => simp only [IoBuf.post, ioIn]; rw [emp_sepConj]
  | separate ro => rfl
  | overlap => exact absurd rfl hv

/-- What stays when a window `[k, k + L)` of the output is written. -/
def outFrm (v : IoBuf) (k L : Nat) (Y : List (BitVec 8)) : SepProp :=
  ioIn v ∗ (v.out ↦ₛ Y.take k) ∗ ((v.out + BitVec.ofNat 64 (k + L)) ↦ₛ Y.drop (k + L))

theorem post_outWin (v : IoBuf) (hv : v.NoAlias) (Y : List (BitVec 8)) (k L : Nat)
    (h : k + L ≤ Y.length) :
    v.post Y = ((v.out + BitVec.ofNat 64 k) ↦ₛ (Y.drop k).take L) ∗ outFrm v k L Y := by
  rw [post_eq v hv, bytes_win v.out Y k L h, outFrm]; ac_rfl

theorem splice_take (Y y : List (BitVec 8)) (k L : Nat) (hy : y.length = L) (h : k + L ≤ Y.length) :
    (Y.take k ++ y ++ Y.drop (k + L)).take k = Y.take k := by
  rw [List.append_assoc, List.take_left' (by simp; omega)]

theorem splice_drop (Y y : List (BitVec 8)) (k L : Nat) (hy : y.length = L) (h : k + L ≤ Y.length) :
    (Y.take k ++ y ++ Y.drop (k + L)).drop (k + L) = Y.drop (k + L) := by
  rw [List.append_assoc, ← List.drop_drop, List.drop_left' (by simp; omega), List.drop_left' hy]

theorem splice_win (Y y : List (BitVec 8)) (k L : Nat) (hy : y.length = L) (h : k + L ≤ Y.length) :
    ((Y.take k ++ y ++ Y.drop (k + L)).drop k).take L = y := by
  rw [List.append_assoc, List.drop_left' (by simp; omega), List.take_left' hy]

theorem splice_length (Y y : List (BitVec 8)) (k L : Nat) (hy : y.length = L) (h : k + L ≤ Y.length) :
    (Y.take k ++ y ++ Y.drop (k + L)).length = Y.length := by
  simp only [List.length_append, List.length_take, List.length_drop, hy]; omega

theorem post_outWin' (v : IoBuf) (hv : v.NoAlias) (Y y : List (BitVec 8)) (k L : Nat)
    (hy : y.length = L) (h : k + L ≤ Y.length) :
    v.post (Y.take k ++ y ++ Y.drop (k + L)) = ((v.out + BitVec.ofNat 64 k) ↦ₛ y) ∗ outFrm v k L Y := by
  rw [post_outWin v hv _ k L (by rw [splice_length Y y k L hy h]; exact h), splice_win Y y k L hy h]
  unfold outFrm
  rw [splice_take Y y k L hy h, splice_drop Y y k L hy h]

/-- The sub-iovec `[k, k + L)` of `v`, its output `ow`, for a `CRYPTO_chacha_20` call. -/
def subIo (v : IoBuf) (k L : Nat) (ow : List (BitVec 8)) : IoBuf :=
  { mode := v.mode, inp := v.inp + BitVec.ofNat 64 k, out := v.out + BitVec.ofNat 64 k, base := 0,
    x := (v.x.drop k).take L, o := ow, buf := [], chk := L }

/-- What stays when a sub-iovec is cut out. -/
def subFrm (v : IoBuf) (k L : Nat) (Y : List (BitVec 8)) : SepProp :=
  (match v.mode with
    | .separate ro => bytesIn ro v.inp (v.x.take k) ∗
        bytesIn ro (v.inp + BitVec.ofNat 64 (k + L)) (v.x.drop (k + L))
    | _ => emp) ∗
    (v.out ↦ₛ Y.take k) ∗ ((v.out + BitVec.ofNat 64 (k + L)) ↦ₛ Y.drop (k + L))

theorem post_sub (v : IoBuf) (hv : Good v) (Y : List (BitVec 8)) (k L : Nat)
    (hY : Y.length = v.x.length) (h : k + L ≤ v.x.length)
    (hw : v.mode = .inPlace → (Y.drop k).take L = (v.x.drop k).take L) :
    v.post Y = (subIo v k L ((Y.drop k).take L)).pre ∗ subFrm v k L Y := by
  obtain ⟨hna, hok, hlo⟩ := hv
  obtain ⟨mode, inp, out, base, x, o, buf, chk⟩ := v
  unfold IoBuf.NoAlias at hna
  simp only at hna hok hlo hY h hw ⊢
  cases mode with
  | inPlace =>
    have hw' := hw rfl
    simp only [IoBuf.post, IoBuf.pre, subIo, subFrm]
    rw [pure_sepConj_eq _ ?_, bytes_win out Y k L (by omega), emp_sepConj]
    simp only [IoBuf.Ok] at hok ⊢
    refine ⟨by rw [hok.1], by rw [hw'], by rw [hw', List.take_length]⟩
  | separate ro =>
    simp only [IoBuf.post, IoBuf.pre, subIo, subFrm]
    rw [pure_sepConj_eq _ (by simp [IoBuf.Ok]), bytes_win out Y k L (by omega),
      bytesIn_win ro inp x k L h]
    ac_rfl
  | overlap => exact absurd rfl hna

theorem post_sub' (v : IoBuf) (hv : Good v) (Y y : List (BitVec 8)) (k L : Nat)
    (hY : Y.length = v.x.length) (h : k + L ≤ v.x.length) (hy : y.length = L) (ow : List (BitVec 8)) :
    (subIo v k L ow).post y ∗ subFrm v k L Y = v.post (Y.take k ++ y ++ Y.drop (k + L)) := by
  obtain ⟨hna, hok, hlo⟩ := hv
  obtain ⟨mode, inp, out, base, x, o, buf, chk⟩ := v
  unfold IoBuf.NoAlias at hna
  simp only at hna hok hlo hY h ⊢
  have hYl : k + L ≤ Y.length := by omega
  cases mode with
  | inPlace =>
    simp only [IoBuf.post, subIo, subFrm]
    rw [bytes_win out (Y.take k ++ y ++ Y.drop (k + L)) k L (by rw [splice_length Y y k L hy hYl]; omega),
      splice_win Y y k L hy hYl, splice_take Y y k L hy hYl, splice_drop Y y k L hy hYl, emp_sepConj]
  | separate ro =>
    simp only [IoBuf.post, subIo, subFrm]
    rw [bytes_win out (Y.take k ++ y ++ Y.drop (k + L)) k L (by rw [splice_length Y y k L hy hYl]; omega),
      splice_win Y y k L hy hYl, splice_take Y y k L hy hYl, splice_drop Y y k L hy hYl,
      bytesIn_win ro inp x k L h]
    ac_rfl
  | overlap => exact absurd rfl hna

/-! ## `ioCur` moves -/

theorem ioCur_length (v : IoBuf) (R : List (BitVec 8)) (st p : Nat) (hl : v.o.length = v.x.length)
    (hR : st + v.x.length ≤ R.length) : (ioCur v R st p).length = v.x.length := by
  unfold ioCur
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

/-- Writing the stream on `[p, p + L)` inside iovec `v` (which starts at `st`). -/
theorem ioCur_step (v : IoBuf) (R : List (BitVec 8)) (st p L : Nat) (hl : v.o.length = v.x.length)
    (hR : st + v.x.length ≤ R.length) (h1 : st ≤ p) (h2 : p + L ≤ st + v.x.length) :
    ioCur v R st (p + L) =
      (ioCur v R st p).take (p - st) ++ (R.drop p).take L ++ (ioCur v R st p).drop (p - st + L) := by
  unfold ioCur
  rw [Nat.min_eq_right (show p + L - st ≤ v.x.length by omega),
    Nat.min_eq_right (show p - st ≤ v.x.length by omega)]
  have e1 : ((R.drop st).take (p - st) ++ v.o.drop (p - st)).take (p - st) = (R.drop st).take (p - st) := by
    rw [List.take_left' (by simp; omega)]
  have e2 : ((R.drop st).take (p - st) ++ v.o.drop (p - st)).drop (p - st + L) = v.o.drop (p + L - st) := by
    rw [← List.drop_drop, List.drop_left' (by simp; omega), List.drop_drop]
    congr 1; omega
  rw [e1, e2, show p + L - st = (p - st) + L by omega]
  have e3 : (R.drop st).take (p - st + L) = (R.drop st).take (p - st) ++ (R.drop p).take L := by
    rw [List.take_add, List.drop_drop, show st + (p - st) = p by omega]
  rw [e3]

/-- The unwritten output of an in-place iovec is its input. -/
theorem ioCur_drop_inPlace (v : IoBuf) (hv : Good v) (hm : v.mode = .inPlace) (R : List (BitVec 8))
    (st p k : Nat) (hR : st + v.x.length ≤ R.length) (hk : p - st ≤ k) :
    (ioCur v R st p).drop k = v.x.drop k := by
  obtain ⟨_, hok, hlo⟩ := hv
  have hox : v.o = v.x := by
    unfold IoBuf.Ok at hok; rw [hm] at hok
    obtain ⟨_, _, h3⟩ := hok
    rw [← h3, List.take_of_length_le (by omega)]
  unfold ioCur
  generalize hj : min v.x.length (p - st) = j
  have hjk : j ≤ k := by omega
  have hA : ((R.drop st).take j).length = j := by simp; omega
  rw [← Nat.add_sub_cancel' hjk, ← List.drop_drop, List.drop_left' hA, List.drop_drop, hox,
    Nat.add_sub_cancel' hjk]

/-! ## Reading the inputs not yet written -/

theorem sat_mid {m : Memory} {A B F : SepProp} (h : m ⊨ (A ∗ B) ∗ F) : m ⊨ A ∗ (B ∗ F) := by
  rwa [sepConj_assoc] at h

theorem readable_suffix {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs) (k : Nat) :
    Readable m (a + BitVec.ofNat 64 k) (bs.drop k) := by
  have := readable_take_drop h k (bs.drop k).length
  rwa [List.take_of_length_le (le_refl _)] at this

theorem readable_post {m : Memory} {v : IoBuf} (hv : Good v) {R : List (BitVec 8)} {st p k : Nat}
    (hR : st + v.x.length ≤ R.length) (hk : p - st ≤ k) {F : SepProp} (h : m ⊨ v.post (ioCur v R st p) ∗ F) :
    Readable m (v.inp + BitVec.ofNat 64 k) (v.x.drop k) := by
  obtain ⟨hna, hok, hlo⟩ := hv
  obtain ⟨mode, inp, out, base, x, o, buf, chk⟩ := v
  unfold IoBuf.NoAlias at hna
  cases mode with
  | inPlace =>
    have hd := ioCur_drop_inPlace _ ⟨hna, hok, hlo⟩ rfl R st p k hR hk
    simp only [IoBuf.post] at h hd ⊢
    have hr := readable_suffix (readable_of_rw h) k
    simp only [IoBuf.Ok] at hok
    rw [hd, ← hok.1] at hr
    exact hr
  | separate ro =>
    simp only [IoBuf.post] at h ⊢
    exact readable_suffix (readable_of_bytesIn (sat_mid h)) k
  | overlap => exact absurd rfl hna

/-- The input bytes of iovec `i` from offset `k` on, not yet written at position `p`. -/
theorem readable_IoS {m : Memory} {vs : List IoBuf} (hg : ∀ v ∈ vs, Good v) {R : List (BitVec 8)}
    (hR : (inputs vs).length ≤ R.length)
    {p : Nat} {F : SepProp} (h : m ⊨ IoS vs 0 p R ∗ F) (i : Nat) (hi : i < vs.length) (k : Nat)
    (hk : p ≤ stOf vs i + k) : Readable m (vs[i].inp + BitVec.ofNat 64 k) (vs[i].x.drop k) := by
  rw [IoS_split vs i hi 0 p R, Nat.zero_add, sepConj_assoc] at h
  have h1 := stOf_succ vs i hi
  have h2 := stOf_le vs (i + 1)
  exact readable_post (hg _ (List.getElem_mem hi)) (by omega) (by omega) h

/-! ## Entry and exit -/

theorem IoS_of_pre {m : Memory} (R : List (BitVec 8)) :
    ∀ (vs : List IoBuf) (st : Nat) {F : SepProp}, (∀ v ∈ vs, v.NoAlias) → (m ⊨ iovecsPre vs ∗ F) →
      (∀ v ∈ vs, Good v ∧ v.chk = v.x.length) ∧ (m ⊨ IoS vs st 0 R ∗ F)
  | [], st, F, _, h => by
    refine ⟨fun _ hv => (nomatch hv), ?_⟩
    simpa [IoS, iovecsPre, sepAll] using h
  | v :: vs, st, F, hna, h => by
    rw [iovecsPre, List.map_cons, sepAll_cons', sepConj_assoc, sepConj_assoc, sat_pure_sep] at h
    obtain ⟨⟨hlo, hchk⟩, h⟩ := h
    obtain ⟨mode, inp, out, base, x, o, buf, chk⟩ := v
    have hn := hna _ (List.mem_cons_self ..)
    unfold IoBuf.NoAlias at hn
    simp only at hlo hchk hn
    have hpre : IoBuf.pre ⟨mode, inp, out, base, x, o, buf, chk⟩ =
        ⌜IoBuf.Ok ⟨mode, inp, out, base, x, o, buf, chk⟩⌝ ∗
          IoBuf.post ⟨mode, inp, out, base, x, o, buf, chk⟩ o := by
      cases mode with
      | inPlace => rfl
      | separate ro => rfl
      | overlap => exact absurd rfl hn
    rw [hpre, sepConj_assoc, sat_pure_sep] at h
    obtain ⟨hok, h⟩ := h
    have h' : m ⊨ sepAll (vs.map fun v => ⌜v.o.length = v.x.length ∧ v.chk = v.x.length⌝ ∗ v.pre) ∗
        (IoBuf.post ⟨mode, inp, out, base, x, o, buf, chk⟩ o ∗ F) := Satisfies.of_eq h (by ac_rfl)
    obtain ⟨hg, h2⟩ := IoS_of_pre R vs (st + x.length) (fun w hw => hna w (List.mem_cons_of_mem _ hw)) h'
    refine ⟨fun w hw => ?_, ?_⟩
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨⟨hn, hok, hlo⟩, hchk⟩
      · exact hg w hw
    · simp only [IoS]
      rw [ioCur_zero _ R st 0 (Nat.zero_le _)]
      exact Satisfies.of_eq h2 (by ac_rfl)

theorem IoS_post {m : Memory} (R : List (BitVec 8)) :
    ∀ (vs : List IoBuf) (st p : Nat) {F : SepProp}, (∀ v ∈ vs, Good v) →
      st + (inputs vs).length ≤ p → st + (inputs vs).length ≤ R.length →
      (m ⊨ IoS vs st p R ∗ F) → m ⊨ iovecsPost vs (cutFrom vs R st) ∗ F
  | [], _, _, F, _, _, _, h => by simpa [IoS, iovecsPost, sepAll, cutFrom] using h
  | v :: vs, st, p, F, hg, hp, hR, h => by
    simp only [inputs_cons, List.length_append] at hp hR
    simp only [IoS] at h
    rw [ioCur_full v R st p (by omega) (hg v (List.mem_cons_self ..)).2.2, sepConj_assoc] at h
    have h' : m ⊨ IoS vs (st + v.x.length) p R ∗ (v.post ((R.drop st).take v.x.length) ∗ F) :=
      Satisfies.of_eq h (by ac_rfl)
    have ih := IoS_post R vs (st + v.x.length) p (fun w hw => hg w (List.mem_cons_of_mem _ hw))
      (by omega) (by omega) h'
    simp only [iovecsPost, cutFrom, List.zip_cons_cons, List.map_cons]
    rw [sepAll_cons']
    simp only [iovecsPost] at ih
    exact Satisfies.of_eq ih (by ac_rfl)

end ChachaPoly2GlueOpenC

end
end

section
section
/-! # Instruction shapes of the C path that the framework lacks -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpenC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

/-- `movi v0.2d, #0`. -/
theorem ex_movi0 :
    execInstWithSvc svc (.simdImmShift true true 0x0#4 0x0#3 0x1c#5 0x00#5 0x00#5) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v 0#5 0#128) := by
  simp [execInstWithSvc]

/-- `ands xd, xn, #mask`. -/
theorem ex_ands_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .ANDS (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n &&& mask)) sp
        { n := (r n &&& mask).msb, z := (r n &&& mask) == 0#64, c := false, v := false } m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd, hn]

/-- `movn xd, #imm`. -/
theorem ex_movn64 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W64 .MOVN (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (~~~(imm.zeroExtend 64))) sp ps m v := by
  simp [execInstWithSvc, execMoveWide, State.writeReg, hd]

/-- `madd xd, xn, xm, xa`. -/
theorem ex_madd (d n k a : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) (ha : a ≠ 31#5) :
    execInstWithSvc svc (.dataProc3 .W64 .MADD (.gpr d) (.gpr n) (.gpr k) (.gpr a)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r a + r n * r k)) sp ps m v := by
  simp [execInstWithSvc, State.writeReg, hd, hn, hk, ha]

/-- `neg xd, xn` (`sub xd, xzr, xn`). -/
theorem ex_neg (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUB (.gpr d) .xzr (.gpr n) .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (0#64 - r n)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, awc_sub, hd, hn]

/-- `subs xd, xn, xm`. -/
theorem ex_subs_reg (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUBS (.gpr d) (.gpr n) (.gpr k) .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - r k)) sp (AddWithCarry64 (r n) (~~~(r k)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, awc_sub, hd, hn, hk]

/-- `mov wd, wn` with `xn < 2^32`. -/
theorem ex_mov32 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (h : (r n).toNat < 2 ^ 32) :
    execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) .xzr (.gpr n) .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n)) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift32, State.readReg32, hd, hn]
  have e : BitVec.setWidth 64 (BitVec.setWidth 32 (r n)) = r n := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [e]

/-- `add wd, wn, wm` with a small sum. -/
theorem ex_add32 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (h : (r n).toNat + (r k).toNat < 2 ^ 32) :
    execInstWithSvc svc (.addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + r k)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift32,
    State.readReg32, hd, hn, hk]
  have e : BitVec.setWidth 64 (AddWithCarry32 (BitVec.setWidth 32 (r n)) (BitVec.setWidth 32 (r k)) false).1 =
      r n + r k := by
    apply BitVec.eq_of_toNat_eq
    simp [AddWithCarry32, BitVec.toNat_setWidth, BitVec.toNat_add]
    omega
  rw [e]

/-- `and wd, wn, #0xff` with `xn < 256`. -/
theorem ex_and32_ff (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (h : (r n).toNat < 256) :
    execInstWithSvc svc (.logicalImm .W32 .AND (.gpr d) (.gpr n) 0x000000ff000000ff#64)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, State.readReg32, hd, hn]
  have e : BitVec.setWidth 64 (BitVec.setWidth 32 (r n)) &&& 255#64 = r n := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (255#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp; omega
  rw [e]

theorem c32_eq (x y : BitVec 32) :
    ((AddWithCarry32 x (~~~y) true).2.c) = decide (y.toNat ≤ x.toNat) := by
  simp only [AddWithCarry32, if_true]
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.msb_eq_decide]
  simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not]
  omega

theorem z32_eq (x y : BitVec 32) : ((AddWithCarry32 x (~~~y) true).2.z) = decide (x = y) := by
  simp only [AddWithCarry32, if_true]
  have hx := x.isLt; have hy := y.isLt
  by_cases h : x = y
  · subst h; simp; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not]; omega
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro e; apply h; apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat e
    simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not] at this
    omega

/-- `cmp wn, #imm` with `xn < 2^32`: the flags of the 64-bit compare for `CS` and `EQ`. -/
theorem ex_cmp32_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) (h : (r n).toNat < 2 ^ 32) :
    ∃ ps' : PState, execInstWithSvc svc (.addSubImm .W32 .SUBS .xzr (.gpr n) imm false)
        (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps' m v ∧
      ConditionHolds .CS ps' = decide (imm.toNat ≤ (r n).toNat) ∧
      ConditionHolds .EQ ps' = decide (imm.toNat = (r n).toNat) := by
  refine ⟨(AddWithCarry32 ((r n).setWidth 32) (~~~((imm.zeroExtend 64).setWidth 32)) true).2, ?_, ?_, ?_⟩
  · simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, State.readReg32, hn]
  · have hx : ((r n).setWidth 32).toNat = (r n).toNat := by simp; omega
    have hy : ((imm.zeroExtend 64).setWidth 32).toNat = imm.toNat := by
      have := imm.isLt; simp; omega
    simp only [ConditionHolds, c32_eq, hx, hy]
  · have hx : ((r n).setWidth 32).toNat = (r n).toNat := by simp; omega
    have hy : ((imm.zeroExtend 64).setWidth 32).toNat = imm.toNat := by
      have := imm.isLt; simp; omega
    simp only [ConditionHolds, z32_eq]
    have hiff : (BitVec.setWidth 32 (r n) = BitVec.setWidth 32 (BitVec.zeroExtend 64 imm)) ↔
        imm.toNat = (r n).toNat := by
      rw [← BitVec.toNat_inj, hx, hy]; exact eq_comm
    exact decide_eq_decide.mpr hiff

/-- `strb wzr, [sp, #off]`. -/
theorem ex_strb_xzr_sp (off : BitVec 64) (hal : (sp &&& 0b1111#64) = 0#64)
    (hw : m.canWrite (sp + off) 1 = true) :
    execInstWithSvc svc (.str .B8 .xzr (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write8 (sp + off) 0#8) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw,
    Memory.writeSized, AddrMode.baseReg]

/-- `strb wt, [sp, #off]`. -/
theorem ex_strb_sp (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) (hal : (sp &&& 0b1111#64) = 0#64)
    (hw : m.canWrite (sp + off) 1 = true) :
    execInstWithSvc svc (.str .B8 (.gpr t) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write8 (sp + off) ((r t).truncate 8)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw, ht,
    Memory.writeSized, AddrMode.baseReg]

/-- `ldrb wt, [sp, #off]`. -/
theorem ex_ldrb_sp (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) (hal : (sp &&& 0b1111#64) = 0#64)
    (hr : m.canRead (sp + off) 1 = true) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read8 (sp + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hr, ht,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

/-- `ldrb wt, [xn], #1`. -/
theorem ex_ldrb_post (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (htn : t ≠ n)
    (hr : m.canRead (r n) 1 = true) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.PostIndex (.gpr n) 1#64)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r n (r n + 1#64)) t ((m.read8 (r n)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

/-- `strb wt, [xn], #1`. -/
theorem ex_strb_post (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5)
    (hw : m.canWrite (r n) 1 = true) :
    execInstWithSvc svc (.str .B8 (.gpr t) (.PostIndex (.gpr n) 1#64)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + 1#64)) sp ps (m.write8 (r n) ((r t).truncate 8)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ht, hn,
    Memory.writeSized, AddrMode.baseReg]

/-- `ldr xt, [xn], #off`. -/
theorem ex_ldr64_post (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (htn : t ≠ n) (off : BitVec 64)
    (hr : m.canRead (r n) 8 = true) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr t) (.PostIndex (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r n (r n + off)) t (m.read64 (r n))) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

/-- `sub sp, sp, #imm`. -/
theorem ex_sub_spsp (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUB .sp .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r (sp - imm.zeroExtend 64) ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub]

/-- `add sp, sp, #imm`. -/
theorem ex_add_spsp (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD .sp .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r (sp + imm.zeroExtend 64) ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst]

end exec

end ChachaPoly2GlueOpenC

end
end

section
section
/-! # Fetches of the C path: `calc_tag_post` (text offsets `0x794`–`0x820`), the relocated calls and
the `adrp`/`add` pairs of the two `padding` objects -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpenC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen

/-- The words of `calc_tag_post`, text offsets `0x794`–`0x820` (unrelocated). -/
def W2 : List (BitVec 32) :=
  [3506504703#32, 2835503094#32, 2852324342#32, 2852258805#32, 2835566580#32, 2852193267#32, 4064283720#32,
   2852127732#32, 2835446781#32, 2432713725#32, 1409286368#32, 1384120841#32, 2415919105#32, 2432696353#32,
   3406299426#32, 2853438432#32, 2483027968#32, 2432705505#32, 2853438432#32, 1384120578#32, 4177528822#32,
   2483027968#32, 2432705505#32, 2853438432#32, 1384120578#32, 4177528821#32, 2483027968#32, 2853438432#32,
   2853372897#32, 2483027968#32, 2839760884#32, 2839697398#32, 2839641085#32, 2432762879#32, 3596551104#32]

theorem sl2 : Slice 0x794 W2 := by
  unfold Slice W2
  decide +kernel

section
variable {pl : Placement} {ex : String → Option (State → State)}

/-- Fetch of an unrelocated instruction of `calc_tag_post`. -/
theorem fw2 (hP : bsslAeadLib.Placeable pl) {m : Memory} (off : Nat) (ins : Instr)
    (hd : (W2[(off - 0x794) / 4]?).bind decode = some ins := by decide +kernel)
    (hoff : off % 4 = 0 ∧ 0x794 ≤ off ∧ off < 0x820 := by decide)
    (hr : bsslAeadText.relocAt? off = none := by decide +kernel) :
    (P pl ex).CodeLoaded m → (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  intro hC
  have hk : (off - 0x794) / 4 < W2.length := by
    have : W2.length = 35 := by unfold W2; rfl
    omega
  have hw : W2[(off - 0x794) / 4]? = some W2[(off - 0x794) / 4] := List.getElem?_eq_getElem hk
  rw [hw] at hd
  exact fetch_slice hP hC sl2 ((off - 0x794) / 4) off hw ⟨by omega, hoff.1, by omega⟩ hr hd

/-- A `bl` at `off` relocated against the function `sym` of the block at offset `o`. -/
theorem f_call (hP : bsslAeadLib.Placeable pl) {m : Memory} (off : Nat) (sym : String) (o : Nat)
    (hr : bsslAeadText.relocAt? off = some ⟨off, .call26, sym, 0, false⟩ := by decide +kernel)
    (hb : bsslAeadText.b2bNext? ⟨off, .call26, sym, 0, false⟩ = none := by decide +kernel)
    (hnw : bsslAeadText.weakRefs.contains sym = false := by decide +kernel)
    (hw : bsslAeadText.wordAt off = 0x94000000#32 := by decide +kernel)
    (hs : lookup sym bsslAeadText.symbols = some o := by decide +kernel) :
    (P pl ex).CodeLoaded m → (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (.bl (pl.base + BitVec.ofNat 64 o - (pl.base + BitVec.ofNat 64 off))) := by
  intro hC
  rw [fetch_bl hP hC hr rfl hb hnw hw, target_symbol (o := o) rfl rfl hs]

/-- A `bl memmove` at `off`. -/
theorem f_ext (hP : bsslAeadLib.Placeable pl) {m : Memory} (off : Nat) (sym : String)
    (hr : bsslAeadText.relocAt? off = some ⟨off, .call26, sym, 0, false⟩ := by decide +kernel)
    (hb : bsslAeadText.b2bNext? ⟨off, .call26, sym, 0, false⟩ = none := by decide +kernel)
    (hnw : bsslAeadText.weakRefs.contains sym = false := by decide +kernel)
    (hw : bsslAeadText.wordAt off = 0x94000000#32 := by decide +kernel)
    (hs : lookup sym bsslAeadText.symbols = none := by decide +kernel) :
    (P pl ex).CodeLoaded m → (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (.bl (pl.ρ sym - (pl.base + BitVec.ofNat 64 off))) := by
  intro hC
  rw [fetch_bl hP hC hr rfl hb hnw hw, target_extern rfl rfl hs]

/-- `adrp xn, sym; add xn, xn, :lo12:sym` at `off`, `sym` a data object. -/
theorem f_adrpd {cpu : V2.Cpu} (hP : bsslAeadLib.Placeable pl) (off : Nat) (sym : String) (n : BitVec 5)
    (hr1 : bsslAeadText.relocAt? off = some ⟨off, .adrpHi21, sym, 0, false⟩ := by decide +kernel)
    (hr2 : bsslAeadText.relocAt? (off + 4) = some ⟨off + 4, .addLo12, sym, 0, false⟩ := by decide +kernel)
    (hg : bsslAeadText.relaxableAt off = true := by decide +kernel)
    (hrd : (bsslAeadText.wordAt off).extractLsb' 0 5 = n := by decide +kernel)
    (hs : lookup sym bsslAeadText.symbols = none := by decide +kernel)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (h : Run cpu pl ex (mkS s0 (pl.base + BitVec.ofNat 64 (off + 8)) (upd r n (pl.ρ sym)) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  intro hC
  have e := target_extern (pl := pl) (r := ⟨off, .adrpHi21, sym, 0, false⟩) rfl rfl hs
  exact adrp_add hP hr1 hr2 hg rfl rfl hrd hrun hC (by rw [e]; exact h hC)

end

end ChachaPoly2GlueOpenC

end
end

section
section
/-! # The calls of the C path, through the sibling contracts and the `memmove` hook -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpenC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen VerifiedLibraries.Musl ProofLib

/-- The sibling contracts at their addresses. -/
structure Sibs (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State)) (Rep : PolyRep) : Prop where
  hc : V2.subroutine_ok V2.isa cpu (P env.pl ex) (env.pl.base + BitVec.ofNat 64 4496)
    (withData env.pl (chacha20Spec 400))
  hi : V2.subroutine_ok V2.isa cpu (P env.pl ex) (env.pl.base + BitVec.ofNat 64 10144)
    (withData env.pl (polyInitSpec 0 Rep))
  hu : V2.subroutine_ok V2.isa cpu (P env.pl ex) (env.pl.base + BitVec.ofNat 64 10272)
    (withData env.pl (polyUpdateSpec 4192 Rep))
  hf : V2.subroutine_ok V2.isa cpu (P env.pl ex) (env.pl.base + BitVec.ofNat 64 11024)
    (withData env.pl (polyFinishSpec 4176 Rep))

theorem sibs_of
    (hc : internalOkAll "CRYPTO_chacha_20" (fun _ _ => chacha20Spec (fr "CRYPTO_chacha_20")))
    {Rep : PolyRep}
    (hi : internalOkAll "CRYPTO_poly1305_init" (fun _ _ => polyInitSpec 0 Rep))
    (hu : internalOkAll "CRYPTO_poly1305_update" (fun _ _ => polyUpdateSpec (fr "CRYPTO_poly1305_update") Rep))
    (hf : internalOkAll "CRYPTO_poly1305_finish" (fun _ _ => polyFinishSpec (fr "CRYPTO_poly1305_finish") Rep))
    {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)} (hE : EnvOk cpu env ex) :
    Sibs cpu env ex Rep :=
  ⟨okAll_at hc (off := 4496) (by decide +kernel) hE, okAll_at hi (off := 10144) (by decide +kernel) hE,
    okAll_at hu (off := 10272) (by decide +kernel) hE, okAll_at hf (off := 11024) (by decide +kernel) hE⟩

theorem sat_pure3 {m : Memory} {φ : Prop} {X L F : SepProp} :
    (m ⊨ ((⌜φ⌝ ∗ X) ∗ L) ∗ F) ↔ φ ∧ (m ⊨ X ∗ (L ∗ F)) := by
  rw [sepConj_assoc (⌜φ⌝ ∗ X), sepConj_assoc ⌜φ⌝, sat_pure_sep]

theorem memRegion_zero_intro {m : Memory} (a : BitVec 64) {X : SepProp} (h : m ⊨ X) :
    m ⊨ memRegion a 0 ∗ X := by
  have e := bytes_entails_memRegion a []
  rw [pointsToBytes_nil] at e
  have h' : m ⊨ SepProp.emp ∗ X := by rw [emp_sepConj]; exact h
  exact sat_sep_mono h' e

section
variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)} {Rep : PolyRep}
  {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
  {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}

/-- `bl CRYPTO_chacha_20`. -/
theorem callChacha (S : Sibs cpu env ex Rep) (hrun : s0.status = .Running)
    (hf : (P env.pl ex).CodeLoaded m → (P env.pl ex).fetchMem m pc =
      some (.bl (env.pl.base + BitVec.ofNat 64 4496 - pc)))
    (hal : sp &&& 0b1111#64 = 0#64)
    (io : IoBuf) (roK roC : Bool) (key nonce : List (BitVec 8)) (ctr : BitVec 32)
    (hna : io.NoAlias) (hk : key.length = 32) (hn : nonce.length = 12) (hol : io.o.length = io.x.length)
    (h2 : (r 2#5).toNat = io.x.length) (h5 : (r 5#5).truncate 32 = ctr) (h1 : io.inp = r 1#5)
    (h0 : io.out = r 0#5) (F : SepProp)
    (hm : m ⊨ io.pre ∗ bytesIn roK (r 3#5) key ∗ bytesIn roC (r 4#5) nonce ∗
      memRegion (sp - BitVec.ofNat 64 400) 400 ∗ Lent env.pl ∗ F)
    (K : ∀ sf : State, After r pc sp v sf →
      (sf.mem ⊨ io.post (chacha20Encrypt key ctr nonce io.x) ∗ bytesIn roK (r 3#5) key ∗
        bytesIn roC (r 4#5) nonce ∗ memRegion (sp - BitVec.ofNat 64 400) 400 ∗ Lent env.pl ∗ F) →
      Run cpu env.pl ex sf Q) :
    Run cpu env.pl ex (mkS s0 pc r sp ps m v) Q := by
  refine Run.call _ ⟨io, roK, roC, key, ctr, nonce, false, false⟩ S.hc (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) F hrun hf hal ?_ ?_
  · simp only [withData, chacha20Spec, ChachaG.keyPre, ChachaG.keyPost, argPre, argPost, Bool.false_eq_true, if_false, frame, stackFrame, mkS_readGpr, mkS_sp, upd_apply, BitVec.reduceEq,
      if_false, State.readReg32, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.x5]
    rw [sat_pure3]
    refine ⟨⟨hna, hk, hn, hol, h2, h5, h1, h0⟩, ?_⟩
    unfold Lent at hm
    exact Satisfies.of_eq hm (by ac_rfl)
  · intro sf hA hsf
    refine K sf hA ?_
    simp only [withData, chacha20Spec, ChachaG.keyPre, ChachaG.keyPost, argPre, argPost, Bool.false_eq_true, if_false, frame, stackFrame, mkS_readGpr, mkS_sp, upd_apply, BitVec.reduceEq,
      if_false, Reg.x3, Reg.x4] at hsf
    unfold Lent
    exact Satisfies.of_eq hsf (by ac_rfl)

/-- `bl CRYPTO_poly1305_update`. -/
theorem callUpdate (S : Sibs cpu env ex Rep) (hrun : s0.status = .Running)
    (hf : (P env.pl ex).CodeLoaded m → (P env.pl ex).fetchMem m pc =
      some (.bl (env.pl.base + BitVec.ofNat 64 10272 - pc)))
    (hal : sp &&& 0b1111#64 = 0#64)
    (ro : Bool) (st key msg inp : List (BitVec 8)) (hst : st.length = 512) (hrep : Rep (r 0#5) st key msg)
    (h2 : (r 2#5).toNat = inp.length) (F : SepProp)
    (hm : m ⊨ (r 0#5 ↦ₛ st) ∗ bytesIn ro (r 1#5) inp ∗ memRegion (sp - BitVec.ofNat 64 4192) 4192 ∗
      Lent env.pl ∗ F)
    (K : ∀ sf : State, After r pc sp v sf → ∀ st' : List (BitVec 8), st'.length = 512 →
      Rep (r 0#5) st' key (msg ++ inp) →
      (sf.mem ⊨ (r 0#5 ↦ₛ st') ∗ bytesIn ro (r 1#5) inp ∗ memRegion (sp - BitVec.ofNat 64 4192) 4192 ∗
        Lent env.pl ∗ F) →
      Run cpu env.pl ex sf Q) :
    Run cpu env.pl ex (mkS s0 pc r sp ps m v) Q := by
  refine Run.call _ (ro, st, key, msg, inp) S.hu (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) F hrun hf hal ?_ ?_
  · simp only [withData, polyUpdateSpec, frame, stackFrame, mkS_readGpr, mkS_sp, upd_apply, BitVec.reduceEq,
      if_false, Reg.x0, Reg.x1, Reg.x2]
    rw [sat_pure3]
    refine ⟨⟨hst, hrep, h2⟩, ?_⟩
    unfold Lent at hm
    exact Satisfies.of_eq hm (by ac_rfl)
  · intro sf hA hsf
    simp only [withData, polyUpdateSpec, frame, stackFrame, mkS_readGpr, mkS_sp, upd_apply, BitVec.reduceEq,
      if_false, Reg.x0, Reg.x1] at hsf
    have h' : sf.mem ⊨ (∃∗ st' : List (BitVec 8), ⌜st'.length = 512 ∧ Rep (r 0#5) st' key (msg ++ inp)⌝ ∗
        (r 0#5 ↦ₛ st')) ∗ (bytesIn ro (r 1#5) inp ∗ memRegion (sp - BitVec.ofNat 64 4192) 4192 ∗
          Lent env.pl ∗ F) := by
      unfold Lent; exact Satisfies.of_eq hsf (by ac_rfl)
    rw [sepExists_sepConj, sat_sepExists] at h'
    obtain ⟨st', h'⟩ := h'
    rw [sepConj_assoc, sat_pure_sep] at h'
    exact K sf hA st' h'.1.1 h'.1.2 h'.2

/-- `bl CRYPTO_poly1305_init` (no stack). -/
theorem callInit (S : Sibs cpu env ex Rep) (hrun : s0.status = .Running)
    (hf : (P env.pl ex).CodeLoaded m → (P env.pl ex).fetchMem m pc =
      some (.bl (env.pl.base + BitVec.ofNat 64 10144 - pc)))
    (hal : sp &&& 0b1111#64 = 0#64)
    (ro : Bool) (st key : List (BitVec 8)) (hst : st.length = 512) (hk : key.length = 32) (F : SepProp)
    (hm : m ⊨ (r 0#5 ↦ₛ st) ∗ bytesIn ro (r 1#5) key ∗ Lent env.pl ∗ F)
    (K : ∀ sf : State, After r pc sp v sf → ∀ st' : List (BitVec 8), st'.length = 512 →
      Rep (r 0#5) st' key [] →
      (sf.mem ⊨ (r 0#5 ↦ₛ st') ∗ bytesIn ro (r 1#5) key ∗ Lent env.pl ∗ F) →
      Run cpu env.pl ex sf Q) :
    Run cpu env.pl ex (mkS s0 pc r sp ps m v) Q := by
  refine Run.call _ (ro, st, key) S.hi (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) F hrun hf hal ?_ ?_
  · simp only [withData, polyInitSpec, frame, stackFrame, mkS_readGpr, mkS_sp, upd_apply, BitVec.reduceEq,
      if_false, Reg.x0, Reg.x1]
    rw [sat_pure3]
    refine ⟨⟨hst, hk⟩, ?_⟩
    unfold Lent at hm
    have h' := memRegion_zero_intro (sp - BitVec.ofNat 64 0) hm
    exact Satisfies.of_eq h' (by ac_rfl)
  · intro sf hA hsf
    simp only [withData, polyInitSpec, frame, stackFrame, mkS_readGpr, mkS_sp, upd_apply, BitVec.reduceEq,
      if_false, Reg.x0, Reg.x1] at hsf
    have h' : sf.mem ⊨ (∃∗ st' : List (BitVec 8), ⌜st'.length = 512 ∧ Rep (r 0#5) st' key []⌝ ∗
        (r 0#5 ↦ₛ st')) ∗ (memRegion (sp - BitVec.ofNat 64 0) 0 ∗ (bytesIn ro (r 1#5) key ∗
          Lent env.pl ∗ F)) := by
      unfold Lent; exact Satisfies.of_eq hsf (by ac_rfl)
    rw [sepExists_sepConj, sat_sepExists] at h'
    obtain ⟨st', h'⟩ := h'
    rw [sepConj_assoc, sat_pure_sep] at h'
    exact K sf hA st' h'.1.1 h'.1.2 (Satisfies.drop_mid h'.2)

/-- `bl CRYPTO_poly1305_finish`. -/
theorem callFinish (S : Sibs cpu env ex Rep) (hrun : s0.status = .Running)
    (hf : (P env.pl ex).CodeLoaded m → (P env.pl ex).fetchMem m pc =
      some (.bl (env.pl.base + BitVec.ofNat 64 11024 - pc)))
    (hal : sp &&& 0b1111#64 = 0#64)
    (st key msg mac : List (BitVec 8)) (hst : st.length = 512) (hrep : Rep (r 0#5) st key msg)
    (hmac : mac.length = 16) (F : SepProp)
    (hm : m ⊨ (r 0#5 ↦ₛ st) ∗ (r 1#5 ↦ₛ mac) ∗ memRegion (sp - BitVec.ofNat 64 4176) 4176 ∗
      Lent env.pl ∗ F)
    (K : ∀ sf : State, After r pc sp v sf → ∀ st' : List (BitVec 8), st'.length = 512 →
      (sf.mem ⊨ (r 0#5 ↦ₛ st') ∗ (r 1#5 ↦ₛ Poly1305Boringssl.poly1305Mac msg key) ∗
        memRegion (sp - BitVec.ofNat 64 4176) 4176 ∗ Lent env.pl ∗ F) →
      Run cpu env.pl ex sf Q) :
    Run cpu env.pl ex (mkS s0 pc r sp ps m v) Q := by
  refine Run.call _ (st, key, msg, mac) S.hf (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) F hrun hf hal ?_ ?_
  · simp only [withData, polyFinishSpec, frame, stackFrame, mkS_readGpr, mkS_sp, upd_apply, BitVec.reduceEq,
      if_false, Reg.x0, Reg.x1]
    rw [sat_pure3]
    refine ⟨⟨hst, hrep, hmac⟩, ?_⟩
    unfold Lent at hm
    exact Satisfies.of_eq hm (by ac_rfl)
  · intro sf hA hsf
    simp only [withData, polyFinishSpec, frame, stackFrame, mkS_readGpr, mkS_sp, upd_apply, BitVec.reduceEq,
      if_false, Reg.x0, Reg.x1] at hsf
    have h' : sf.mem ⊨ (∃∗ st' : List (BitVec 8), ⌜st'.length = 512⌝ ∗ (r 0#5 ↦ₛ st')) ∗
        ((r 1#5 ↦ₛ Poly1305Boringssl.poly1305Mac msg key) ∗ memRegion (sp - BitVec.ofNat 64 4176) 4176 ∗
          Lent env.pl ∗ F) := by
      unfold Lent; exact Satisfies.of_eq hsf (by ac_rfl)
    rw [sepExists_sepConj, sat_sepExists] at h'
    obtain ⟨st', h'⟩ := h'
    rw [sepConj_assoc, sat_pure_sep] at h'
    exact K sf hA st' h'.1 h'.2

/-- `bl memmove` (relocated against the hook), copying `bs` from `src` to `dst`. -/
theorem callMemmove (hE : EnvOk cpu env ex) (hrun : s0.status = .Running)
    (hf : (P env.pl ex).CodeLoaded m → (P env.pl ex).fetchMem m pc =
      some (.bl (env.pl.ρ "memmove" - pc)))
    (hal : sp &&& 0b1111#64 = 0#64)
    (dst src : BitVec 64) (bs : List (BitVec 8)) (h0 : r 0#5 = dst) (h1 : r 1#5 = src)
    (h2 : r 2#5 = BitVec.ofNat 64 bs.length) (F : SepProp)
    (hm : m ⊨ memRegion dst bs.length ∗ (src ↦ₛ bs) ∗ memRegion (sp - BitVec.ofNat 64 4096) 4096 ∗ F)
    (K : ∀ sf : State, After r pc sp v sf →
      (sf.mem ⊨ (dst ↦ₛ bs) ∗ (src ↦ₛ bs) ∗ memRegion (sp - BitVec.ofNat 64 4096) 4096 ∗ F) →
      Run cpu env.pl ex sf Q) :
    Run cpu env.pl ex (mkS s0 pc r sp ps m v) Q := by
  refine Run.hook (linkOk hE) extern_memmove cryptoMemcpySpec (dst, src, bs) (memmove_hook (hooksOk hE))
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) F hrun hf hal ?_ ?_
  · simp only [cryptoMemcpySpec, cExtern, stackAt, mkS_readGpr, mkS_sp, upd_apply, BitVec.reduceEq,
      if_false, Reg.x0, Reg.x1, Reg.x2]
    rw [sepConj_assoc, sat_pure_sep]
    exact ⟨⟨h0, h1, h2⟩, Satisfies.of_eq hm (by ac_rfl)⟩
  · intro sf hA hsf
    simp only [cryptoMemcpySpec, cExtern, stackAt, mkS_sp] at hsf
    have h' : sf.mem ⊨ ⌜sf.readReg64 .x0 = dst⌝ ∗ ((dst ↦ₛ bs) ∗ (src ↦ₛ bs) ∗
        memRegion (sp - BitVec.ofNat 64 4096) 4096 ∗ F) := Satisfies.of_eq hsf (by ac_rfl)
    rw [sat_pure_sep] at h'
    exact K sf hA h'.2

end

end ChachaPoly2GlueOpenC

end
end

section
section
/-! # Separation-logic helpers of the C path

* read-only bytes are duplicable; the two `padding` objects out of the lent data;
* a byte list next to an owned byte has fewer than `2^64` bytes (the array lengths);
* the stack below `sp` split for a callee frame;
* the iovecs at stream position `p` (`IoS`): writing an output window, the input window of a
  direct ChaCha20 call. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpenC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal

/-! ## Arrays (copied from `ChachaPoly2GlueOpen.Body`, which imports the stub) -/

theorem chunk_slice' {β : Type} (f : β → List (BitVec 8)) (c : Nat) (hf : ∀ b, (f b).length = c) :
    ∀ (l : List β) (i : Nat) (hi : i < l.length), ((l.flatMap f).drop (c * i)).take c = f l[i]
  | b :: l, 0, _ => by
    simp only [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
    exact List.take_left' (hf b)
  | b :: l, i + 1, hi => by
    rw [List.flatMap_cons, show c * (i + 1) = c + c * i by rw [Nat.mul_succ]; omega, ← List.drop_drop,
      List.drop_left' (hf b)]
    exact chunk_slice' f c hf l i (by simp at hi; omega)

theorem chunk_length' {β : Type} (f : β → List (BitVec 8)) (c : Nat) (hf : ∀ b, (f b).length = c) :
    ∀ l : List β, (l.flatMap f).length = c * l.length
  | [] => by simp
  | b :: l => by
    rw [List.flatMap_cons, List.length_append, hf, chunk_length' f c hf l, List.length_cons, Nat.mul_succ]; omega

theorem iovecBytes_length' (v : IoBuf) : v.iovecBytes.length = 24 := by
  simp [IoBuf.iovecBytes, leN8_length]

theorem ivecBytes_length' (a : AadChunk) : a.ivecBytes.length = 16 := by
  simp [AadChunk.ivecBytes, leN8_length]

/-! ## Read-only bytes are duplicable -/

theorem ro8_dup (a : BitVec 64) (b : BitVec 8) :
    pointsTo8RO a b ⊢ pointsTo8RO a b ∗ pointsTo8RO a b := by
  intro h hh
  rw [holds_pointsTo8RO_iff] at hh
  subst hh
  refine SepProp.holds_sepConj_iff.mpr ⟨Heap.singletonRO a b, Heap.singletonRO a b, ?_, ?_,
    holds_pointsTo8RO_iff.mpr rfl, holds_pointsTo8RO_iff.mpr rfl⟩
  · refine ⟨fun x => ?_, fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl, ?_, fun _ => Or.inl rfl⟩
    · by_cases hx : x = a
      · exact Or.inr (Or.inr ⟨b, by simp [Heap.singletonRO, hx], by simp [Heap.singletonRO, hx]⟩)
      · exact Or.inl (by simp [Heap.singletonRO, hx])
    · intro γ k oa v hc
      rcases hc with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by simp [Heap.singletonRO])
  · apply Heap.ext
    · funext x; simp only [Heap.union]; split <;> simp_all
    · funext γ k; simp [Heap.union, Heap.singletonRO]
    · funext γ k; simp [Heap.union, Heap.singletonRO]
    · funext x; simp [Heap.union, Heap.singletonRO]

theorem ro_dup : ∀ (a : BitVec 64) (bs : List (BitVec 8)), (a ↦ᵣ bs) ⊢ (a ↦ᵣ bs) ∗ (a ↦ᵣ bs)
  | a, [] => by
    show (emp : SepProp) ⊢ emp ∗ emp
    rw [emp_sepConj]; exact Entails.refl _
  | a, b :: bs => by
    show pointsTo8RO a b ∗ ((a + 1#64) ↦ᵣ bs) ⊢ (pointsTo8RO a b ∗ ((a + 1#64) ↦ᵣ bs)) ∗
      (pointsTo8RO a b ∗ ((a + 1#64) ↦ᵣ bs))
    have e : (pointsTo8RO a b ∗ ((a + 1#64) ↦ᵣ bs)) ∗ (pointsTo8RO a b ∗ ((a + 1#64) ↦ᵣ bs)) =
        (pointsTo8RO a b ∗ pointsTo8RO a b) ∗ (((a + 1#64) ↦ᵣ bs) ∗ ((a + 1#64) ↦ᵣ bs)) := by ac_rfl
    rw [e]
    exact sepConj_mono (ro8_dup a b) (ro_dup (a + 1#64) bs)

/-- Duplicate read-only bytes at the front. -/
theorem sat_ro_dup {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (h : m ⊨ (a ↦ᵣ bs) ∗ F) : m ⊨ (a ↦ᵣ bs) ∗ ((a ↦ᵣ bs) ∗ F) := by
  have := sat_sep_mono h (ro_dup a bs)
  rwa [sepConj_assoc] at this

/-! ## The `padding` objects -/

def padPre : String :=
  "_ZZL12calc_tag_prePA512_hPKhS2_N4bssl4SpanIK14crypto_ivec_stLm18446744073709551615EEEE7padding [crypto_cipher_e_chacha20poly1305_cc]"

def padPost : String := "_ZZL13calc_tag_postPA512_hPhmmE7padding [crypto_cipher_e_chacha20poly1305_cc]"

theorem sepAll_mid' (x : SepProp) :
    ∀ (l1 l2 : List SepProp), sepAll (l1 ++ x :: l2) = x ∗ sepAll (l1 ++ l2)
  | [], l2 => by simp only [List.nil_append]; rw [sepAll_cons']
  | a :: l1, l2 => by
    rw [List.cons_append, sepAll_cons', sepAll_mid' x l1 l2, List.cons_append, sepAll_cons']; ac_rfl

theorem roData_obj (pl : Placement) (i : Nat) (hi : i < bsslAeadData.length)
    (hro : bsslAeadData[i].readOnly = true) :
    ∃ R : SepProp, roData pl = (pl.ρ bsslAeadData[i].sym ↦ᵣ lib.patchedData pl bsslAeadData[i]) ∗ R := by
  have h : lib.data = bsslAeadData := by unfold lib bsslAeadLib; rfl
  have hd : bsslAeadData = bsslAeadData.take i ++ bsslAeadData[i] :: bsslAeadData.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i bsslAeadData, List.drop_eq_getElem_cons hi]
  refine ⟨sepAll (((bsslAeadData.take i).filter (·.readOnly) ++
    (bsslAeadData.drop (i + 1)).filter (·.readOnly)).map fun d =>
      pl.ρ d.sym ↦ᵣ lib.patchedData pl d), ?_⟩
  unfold roData
  rw [h]
  conv_lhs => rw [hd]
  rw [List.filter_append, List.filter_cons_of_pos hro, List.map_append, List.map_cons, sepAll_mid',
    ← List.map_append]

theorem pad_obj (pl : Placement) (i : Nat) (sym : String) (hi : i < bsslAeadData.length)
    (hs : bsslAeadData[i].sym = sym) (hro : bsslAeadData[i].readOnly = true)
    (hb : lib.patchedData pl bsslAeadData[i] = zeros 16) :
    ∃ R : SepProp, roData pl = (pl.ρ sym ↦ᵣ zeros 16) ∗ R := by
  obtain ⟨R, e⟩ := roData_obj pl i hi hro
  rw [hs, hb] at e
  exact ⟨R, e⟩

theorem pd3 (pl : Placement) : ∃ R : SepProp, roData pl = (pl.ρ padPre ↦ᵣ zeros 16) ∗ R :=
  pad_obj pl 3 padPre (by decide) (by decide +kernel) (by decide +kernel)
    (by unfold PlacedLib.patchedData; simp [bsslAeadData, bsslAeadPlacedData3, zeros])

theorem pd4 (pl : Placement) : ∃ R : SepProp, roData pl = (pl.ρ padPost ↦ᵣ zeros 16) ∗ R :=
  pad_obj pl 4 padPost (by decide) (by decide +kernel) (by decide +kernel)
    (by unfold PlacedLib.patchedData; simp [bsslAeadData, bsslAeadPlacedData4, zeros])

/-- The first `n ≤ 16` zero bytes of a `padding` object, lent next to `Lent`. -/
theorem lent_pad {pl : Placement} {sym : String} (hp : ∃ R : SepProp, roData pl = (pl.ρ sym ↦ᵣ zeros 16) ∗ R)
    {m : Memory} {F : SepProp} (h : m ⊨ Lent pl ∗ F) (n : Nat) (hn : n ≤ 16) :
    m ⊨ bytesIn true (pl.ρ sym) (zeros n) ∗ (Lent pl ∗ F) := by
  obtain ⟨R, e⟩ := hp
  unfold Lent at h ⊢
  rw [e] at h ⊢
  have h1 : m ⊨ (pl.ρ sym ↦ᵣ zeros 16) ∗ (R ∗ weakGot pl ∗ F) := Satisfies.of_eq h (by ac_rfl)
  have h2 := sat_ro_dup h1
  have hn' : n ≤ (zeros 16).length := by rw [show (zeros 16).length = 16 from rfl]; exact hn
  have h3 : m ⊨ ((pl.ρ sym ↦ᵣ (zeros 16).take n) ∗ ((pl.ρ sym + BitVec.ofNat 64 n) ↦ᵣ (zeros 16).drop n)) ∗
      ((pl.ρ sym ↦ᵣ zeros 16) ∗ (R ∗ weakGot pl ∗ F)) := by
    rw [← pointsToBytesRO_split _ _ n hn']; exact h2
  rw [sepConj_assoc] at h3
  have h4 := Satisfies.drop_mid h3
  have e2 : (zeros 16).take n = zeros n := by
    simp only [zeros, List.take_replicate, Nat.min_eq_left hn]
  rw [e2] at h4
  show m ⊨ (pl.ρ sym ↦ᵣ zeros n) ∗ _
  exact Satisfies.of_eq h4 (by ac_rfl)

/-! ## Lengths below `2^64` -/

theorem bytesIn_phys {ro : Bool} {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap}
    (hh : (bytesIn ro a bs).holds h) (j : Nat) (hj : j < bs.length) :
    h.phys (a + BitVec.ofNat 64 j) ≠ none := by
  cases ro
  · simp only [bytesIn, Bool.false_eq_true, if_false] at hh
    rw [bytes_phys hh j hj]; simp
  · simp only [bytesIn, if_true] at hh
    rw [bytesRO_phys hh j hj]; simp

/-- Bytes disjoint from an owned byte number fewer than `2^64`. -/
theorem len_lt_of_byte {m : Memory} {ro : Bool} {a b : BitVec 64} {bs : List (BitVec 8)} {x : BitVec 8}
    {F G : SepProp} (h : m ⊨ bytesIn ro a bs ∗ (G ∗ ((b ↦ₛ [x]) ∗ F))) : bs.length < 2 ^ 64 := by
  have h' : m ⊨ bytesIn ro a bs ∗ ((b ↦ₛ [x]) ∗ (G ∗ F)) := Satisfies.of_eq h (by ac_rfl)
  obtain ⟨hh, hhh, _⟩ := SepProp.satisfies_iff.mp h'
  obtain ⟨h1, h2, hd, _, h1h, h2h⟩ := SepProp.holds_sepConj_iff.mp hhh
  obtain ⟨h3, h4, _, e2, h3h, _⟩ := SepProp.holds_sepConj_iff.mp h2h
  have p3 := bytes_phys h3h 0 (by simp)
  have e0 : b + BitVec.ofNat 64 0 = b := by simp
  rw [e0] at p3
  have p2 : h2.phys b = some (.rw x) := by
    rw [e2]; simp only [Heap.union, p3]; rfl
  by_contra hl
  have p1 := bytesIn_phys h1h (b - a).toNat (by have := (b - a).isLt; omega)
  have e : a + BitVec.ofNat 64 (b - a).toNat = b := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
  rw [e] at p1
  rcases hd.1 b with h0 | h0 | ⟨c, _, h2c⟩
  · exact p1 h0
  · rw [p2] at h0; cases h0
  · rw [p2] at h2c; cases h2c

/-! ## The stack below `sp` -/

theorem low_split (sp : BitVec 64) (N : Nat) (hN : N ≤ 4256) :
    memRegion (sp - BitVec.ofNat 64 4256) 4256 =
      memRegion (sp - BitVec.ofNat 64 N) N ∗ memRegion (sp - BitVec.ofNat 64 4256) (4256 - N) := by
  have e := memRegion_eq (sp - BitVec.ofNat 64 4256) (4256 - N) N (by omega)
  rw [show 4256 - N + N = 4256 by omega] at e
  rw [e, sepConj_comm]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-! ## Output and input windows of the iovecs -/

section io
variable {vs : List IoBuf} {R : List (BitVec 8)}

/-- Writing `L` bytes of the stream at position `p` into iovec `j`. -/
theorem IoS_out (hg : ∀ v ∈ vs, Good v) (hR : (inputs vs).length ≤ R.length) (j : Nat) (hj : j < vs.length)
    (p L : Nat) (h1 : stOf vs j ≤ p) (h2 : p + L ≤ stOf vs (j + 1)) {m : Memory} {F : SepProp}
    (h : m ⊨ IoS vs 0 p R ∗ F) :
    ∃ (O : SepProp) (W : List (BitVec 8)), W.length = L ∧
      (m ⊨ ((vs[j].out + BitVec.ofNat 64 (p - stOf vs j)) ↦ₛ W) ∗ (O ∗ F)) ∧
      ∀ (m' : Memory) (F' : SepProp),
        (m' ⊨ ((vs[j].out + BitVec.ofNat 64 (p - stOf vs j)) ↦ₛ (R.drop p).take L) ∗ (O ∗ F')) →
        m' ⊨ IoS vs 0 (p + L) R ∗ F' := by
  have hs := stOf_succ vs j hj
  have hle := stOf_le vs (j + 1)
  obtain ⟨Oth, e1, e2⟩ := IoS_move vs j hj p (p + L) R h1 (by omega) (by omega) h2
  have hgj := hg vs[j] (List.getElem_mem hj)
  have hl := ioCur_length vs[j] R (stOf vs j) p hgj.2.2 (by omega)
  set Y := ioCur vs[j] R (stOf vs j) p with hY
  refine ⟨outFrm vs[j] (p - stOf vs j) L Y ∗ Oth, (Y.drop (p - stOf vs j)).take L, ?_, ?_, ?_⟩
  · simp only [List.length_take, List.length_drop, hl]; omega
  · rw [e1, post_outWin vs[j] hgj.1 Y (p - stOf vs j) L (by omega)] at h
    exact Satisfies.of_eq h (by ac_rfl)
  · intro m' F' hm'
    rw [e2, ioCur_step vs[j] R (stOf vs j) p L hgj.2.2 (by omega) h1 (by omega), ← hY,
      post_outWin' vs[j] hgj.1 Y _ (p - stOf vs j) L (by simp; omega) (by omega)]
    exact Satisfies.of_eq hm' (by ac_rfl)

/-- A direct `CRYPTO_chacha_20` over `L` bytes of iovec `j` at stream position `p` (a block boundary):
the sub-iovec before the call, and the iovecs at `p + L` after it. -/
theorem IoS_sub (hg : ∀ v ∈ vs, Good v) (key nonce : List (BitVec 8))
    (hR : R = chacha20Encrypt key 1#32 nonce (inputs vs)) (j : Nat) (hj : j < vs.length)
    (p L : Nat) (h1 : stOf vs j ≤ p) (h2 : p + L ≤ stOf vs (j + 1)) (hp : p % 64 = 0)
    {m : Memory} {F : SepProp} (h : m ⊨ IoS vs 0 p R ∗ F) :
    ∃ (O : SepProp) (ow : List (BitVec 8)), ow.length = L ∧
      (vs[j].mode = .inPlace → ow = (vs[j].x.drop (p - stOf vs j)).take L ∧ vs[j].inp = vs[j].out) ∧
      (m ⊨ (subIo vs[j] (p - stOf vs j) L ow).pre ∗ (O ∗ F)) ∧
      ∀ (m' : Memory) (F' : SepProp), (m' ⊨ (subIo vs[j] (p - stOf vs j) L ow).post
          (chacha20Encrypt key (1#32 + BitVec.ofNat 32 (p / 64)) nonce ((vs[j].x.drop (p - stOf vs j)).take L)) ∗
            (O ∗ F')) →
        m' ⊨ IoS vs 0 (p + L) R ∗ F' := by
  have hs := stOf_succ vs j hj
  have hle := stOf_le vs (j + 1)
  have hRl : R.length = (inputs vs).length := by rw [hR, chacha20Encrypt_length]
  obtain ⟨Oth, e1, e2⟩ := IoS_move vs j hj p (p + L) R h1 (by omega) (by omega) h2
  have hgj := hg vs[j] (List.getElem_mem hj)
  have hl := ioCur_length vs[j] R (stOf vs j) p hgj.2.2 (by omega)
  set Y := ioCur vs[j] R (stOf vs j) p with hY
  set k := p - stOf vs j with hk
  have hip : vs[j].mode = .inPlace → (Y.drop k).take L = (vs[j].x.drop k).take L := by
    intro hm
    rw [ioCur_drop_inPlace vs[j] hgj hm R (stOf vs j) p k (by omega) (by omega)]
  have hinp : vs[j].mode = .inPlace → vs[j].inp = vs[j].out := by
    intro hm
    have hok := hgj.2.1
    unfold IoBuf.Ok at hok; rw [hm] at hok
    exact hok.1
  refine ⟨subFrm vs[j] k L Y ∗ Oth, (Y.drop k).take L, ?_, fun hm => ⟨hip hm, hinp hm⟩, ?_, ?_⟩
  · simp only [List.length_take, List.length_drop, hl]; omega
  · rw [e1, post_sub vs[j] hgj Y k L hl (by omega) hip] at h
    exact Satisfies.of_eq h (by ac_rfl)
  · intro m' F' hm'
    have hwin : chacha20Encrypt key (1#32 + BitVec.ofNat 32 (p / 64)) nonce ((vs[j].x.drop k).take L) =
        (R.drop p).take L := by
      rw [hR, chacha_window key 1#32 nonce (inputs vs) p L hp (by omega)]
      congr 1
      rw [show p = stOf vs j + k by omega, inputs_slice vs j hj k L (by omega)]
    rw [hwin] at hm'
    have hm2 : m' ⊨ ((subIo vs[j] k L ((Y.drop k).take L)).post ((R.drop p).take L) ∗ subFrm vs[j] k L Y) ∗
        (Oth ∗ F') := Satisfies.of_eq hm' (by ac_rfl)
    rw [post_sub' vs[j] hgj Y _ k L hl (by omega) (by simp; omega)] at hm2
    rw [e2, ioCur_step vs[j] R (stOf vs j) p L hgj.2.2 (by omega) h1 (by omega), ← hY]
    exact Satisfies.of_eq hm2 (by ac_rfl)

end io

end ChachaPoly2GlueOpenC

end
end

section
section
/-! # The state of the C path: context, stack cells, memory invariant -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpenC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen

namespace Cx

end Cx

end ChachaPoly2GlueOpenC

end
end

section
section
/-! # The C path from `0x980` to `0x9c0`: the Poly1305 key and `CRYPTO_poly1305_init` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpenC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal

/-- The low halves of `v8`–`v15` agree. -/
def VK (v' v : BitVec 5 → BitVec 128) : Prop :=
  ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat < 16 → (v' i).truncate 64 = (v i).truncate 64

theorem VK.trans {a b c : BitVec 5 → BitVec 128} (h1 : VK a b) (h2 : VK b c) : VK a c :=
  fun i h h' => (h1 i h h').trans (h2 i h h')

theorem VK.refl (a : BitVec 5 → BitVec 128) : VK a a := fun _ _ _ => rfl

/-- Callee-saved registers `x19`–`x29` agree. -/
def CS (r' r : BitVec 5 → BitVec 64) : Prop := ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat < 30 → r' i = r i

theorem leBytes16_zero : leBytes 16 (0#128) = zeros 16 := by decide

theorem ib_zero (ib : List (BitVec 8)) (h : ib.length = 64) :
    splice (splice ib 0 (leBytes 16 0#128)) 16 (leBytes 16 0#128) = zeros 32 ++ ib.drop 32 := by
  rw [leBytes16_zero]
  have l16 : (zeros 16).length = 16 := rfl
  unfold splice
  simp only [l16, List.take_zero, List.nil_append, Nat.zero_add]
  rw [List.take_append_of_le_length (by simp [l16])]
  simp [zeros, List.drop_drop]

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)} {Rep : PolyRep}

end

end ChachaPoly2GlueOpenC

end
end

section
section
/-! # Generic pieces of the C path: the `CRYPTO_poly1305_update` call on the state at `sp + 0x80`, the
two arrays, the AAD chunks -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpenC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal

/-! ## The update call -/

section
variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)} {Rep : PolyRep}
  {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
  {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}

end

/-! ## The arrays -/

/-- Field `f` (`0`: out, `8`: in, `16`: len) of iovec `j`. -/
theorem iov_field (vs : List IoBuf) (j : Nat) (hj : j < vs.length) :
    ((vs.flatMap (·.iovecBytes)).drop (24 * j)).take 24 = leN 8 vs[j].out.toNat ++ leN 8 vs[j].inp.toNat ++
      leN 8 vs[j].x.length :=
  chunk_slice' (fun v : IoBuf => v.iovecBytes) 24 iovecBytes_length' vs j hj

theorem read_iov {m : Memory} {iv : BitVec 64} {vs : List IoBuf} (h : Readable m iv (vs.flatMap (·.iovecBytes)))
    (j : Nat) (hj : j < vs.length) (hx : vs[j].x.length < 2 ^ 64) :
    m.read64 (iv + BitVec.ofNat 64 (24 * j)) = vs[j].out ∧
    m.read64 (iv + BitVec.ofNat 64 (24 * j + 8)) = vs[j].inp ∧
    m.read64 (iv + BitVec.ofNat 64 (24 * j + 16)) = BitVec.ofNat 64 vs[j].x.length ∧
    m.canRead (iv + BitVec.ofNat 64 (24 * j)) 8 = true ∧
    m.canRead (iv + BitVec.ofNat 64 (24 * j + 8)) 8 = true ∧
    m.canRead (iv + BitVec.ofNat 64 (24 * j + 16)) 8 = true := by
  have hl := chunk_length' (fun v : IoBuf => v.iovecBytes) 24 iovecBytes_length' vs
  have hf := iov_field vs j hj
  have s0 : ((vs.flatMap (·.iovecBytes)).drop (24 * j)).take 8 = leN 8 vs[j].out.toNat := by
    have : ((vs.flatMap (·.iovecBytes)).drop (24 * j)).take 8 =
        (((vs.flatMap (·.iovecBytes)).drop (24 * j)).take 24).take 8 := by rw [List.take_take]; rfl
    rw [this, hf, List.append_assoc, List.take_left' (leN8_length _)]
  have s1 : ((vs.flatMap (·.iovecBytes)).drop (24 * j + 8)).take 8 = leN 8 vs[j].inp.toNat := by
    have : ((vs.flatMap (·.iovecBytes)).drop (24 * j + 8)).take 8 =
        ((((vs.flatMap (·.iovecBytes)).drop (24 * j)).take 24).drop 8).take 8 := by
      rw [List.drop_take, List.take_take, List.drop_drop]; rfl
    rw [this, hf, List.append_assoc, List.drop_left' (leN8_length _), List.take_left' (leN8_length _)]
  have s2 : ((vs.flatMap (·.iovecBytes)).drop (24 * j + 16)).take 8 = leN 8 (BitVec.ofNat 64 vs[j].x.length).toNat := by
    have : ((vs.flatMap (·.iovecBytes)).drop (24 * j + 16)).take 8 =
        ((((vs.flatMap (·.iovecBytes)).drop (24 * j)).take 24).drop 16).take 8 := by
      rw [List.drop_take, List.take_take, List.drop_drop]; rfl
    rw [this, hf, show (16 : Nat) = 8 + 8 from rfl, ← List.drop_drop, List.append_assoc,
      List.drop_left' (leN8_length _), List.drop_left' (leN8_length _),
      List.take_of_length_le (by rw [leN8_length]), ← leN_ofNat _ hx]
  refine ⟨read64_leN h _ _ (by rw [hl]; omega) s0, read64_leN h _ _ (by rw [hl]; omega) s1,
    read64_leN h _ _ (by rw [hl]; omega) s2, canRead_slice h _ 8 (by rw [hl]; omega),
    canRead_slice h _ 8 (by rw [hl]; omega), canRead_slice h _ 8 (by rw [hl]; omega)⟩

theorem read_aad {m : Memory} {av : BitVec 64} {as : List AadChunk} (h : Readable m av (as.flatMap (·.ivecBytes)))
    (j : Nat) (hj : j < as.length) (hx : as[j].bytes.length < 2 ^ 64) :
    m.read64 (av + BitVec.ofNat 64 (16 * j)) = as[j].addr ∧
    m.read64 (av + BitVec.ofNat 64 (16 * j + 8)) = BitVec.ofNat 64 as[j].bytes.length ∧
    m.canRead (av + BitVec.ofNat 64 (16 * j)) 8 = true ∧
    m.canRead (av + BitVec.ofNat 64 (16 * j + 8)) 8 = true := by
  have hl := chunk_length' (fun a : AadChunk => a.ivecBytes) 16 ivecBytes_length' as
  have hf : ((as.flatMap (·.ivecBytes)).drop (16 * j)).take 16 = leN 8 as[j].addr.toNat ++
      leN 8 as[j].bytes.length := chunk_slice' (fun a : AadChunk => a.ivecBytes) 16 ivecBytes_length' as j hj
  have s0 : ((as.flatMap (·.ivecBytes)).drop (16 * j)).take 8 = leN 8 as[j].addr.toNat := by
    have : ((as.flatMap (·.ivecBytes)).drop (16 * j)).take 8 =
        (((as.flatMap (·.ivecBytes)).drop (16 * j)).take 16).take 8 := by rw [List.take_take]; rfl
    rw [this, hf, List.take_left' (leN8_length _)]
  have s1 : ((as.flatMap (·.ivecBytes)).drop (16 * j + 8)).take 8 =
      leN 8 (BitVec.ofNat 64 as[j].bytes.length).toNat := by
    have : ((as.flatMap (·.ivecBytes)).drop (16 * j + 8)).take 8 =
        ((((as.flatMap (·.ivecBytes)).drop (16 * j)).take 16).drop 8).take 8 := by
      rw [List.drop_take, List.take_take, List.drop_drop]; rfl
    rw [this, hf, List.drop_left' (leN8_length _), List.take_of_length_le (by rw [leN8_length]),
      ← leN_ofNat _ hx]
  refine ⟨read64_leN h _ _ (by rw [hl]; omega) s0, read64_leN h _ _ (by rw [hl]; omega) s1,
    canRead_slice h _ 8 (by rw [hl]; omega), canRead_slice h _ 8 (by rw [hl]; omega)⟩

/-! ## The AAD chunks -/

theorem aadPost_focus (as : List AadChunk) (j : Nat) (hj : j < as.length) (ro : Bool)
    (hat : as[j].at_ = .own ro) :
    aadPost as = bytesIn ro as[j].addr as[j].bytes ∗
      sepAll ((as.take j ++ as.drop (j + 1)).map fun a => argPost a.at_ a.addr a.bytes) := by
  unfold aadPost
  conv_lhs => rw [← List.take_append_drop j as, List.drop_eq_getElem_cons hj]
  rw [List.map_append, List.map_cons, sepAll_mid', ← List.map_append, hat]
  rfl

theorem own_of (a : AadChunk) (h : a.at_ ≠ .inside) : ∃ ro, a.at_ = .own ro := by
  cases hh : a.at_ with
  | own ro => exact ⟨ro, rfl⟩
  | inside => exact absurd hh h

theorem aadOf_take_succ (as : List AadChunk) (j : Nat) (hj : j < as.length) :
    aadOf (as.take (j + 1)) = aadOf (as.take j) ++ as[j].bytes := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, aadOf_append, aadOf_cons,
    aadOf_nil, List.append_nil]

theorem aadOf_take_le (as : List AadChunk) (j : Nat) : (aadOf (as.take j)).length ≤ (aadOf as).length := by
  conv_rhs => rw [← List.take_append_drop j as]
  rw [aadOf_append, List.length_append]; omega

end ChachaPoly2GlueOpenC

end
end

section
section
/-! # Entry and exit memory conversions of the C path -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpenC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal

theorem mr_split (a b : BitVec 64) (n k : Nat) (hb : a + BitVec.ofNat 64 n = b) (h : n + k < 2 ^ 64) :
    memRegion a (n + k) = memRegion a n ∗ memRegion b k := by
  rw [memRegion_eq a n k h, hb]

end ChachaPoly2GlueOpenC

end
end

section
section
/-! # The AAD of the C path (`calc_tag_pre`): `0x9c0`–`0xa18` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpenC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal

theorem add_ofNat_inj (a : BitVec 64) (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    a + BitVec.ofNat 64 x = a + BitVec.ofNat 64 y ↔ x = y := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    have ha := a.isLt
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
    omega
  · intro h; rw [h]

theorem ofNat_add_ofNat (x y : Nat) : BitVec.ofNat 64 x + BitVec.ofNat 64 y = BitVec.ofNat 64 (x + y) := by
  rw [BitVec.ofNat_add]

/-- Registers `x19`–`x29` other than the listed ones agree. -/
def Others (r' r : BitVec 5 → BitVec 64) (l : List (BitVec 5)) : Prop :=
  ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat < 30 → i ∉ l → r' i = r i

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)} {Rep : PolyRep}

theorem and15 (x : BitVec 64) : (x &&& 0x000000000000000f#64).toNat = x.toNat % 16 := by
  rw [BitVec.toNat_and, show (0x000000000000000f#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

end

end ChachaPoly2GlueOpenC

end
end

section
section
/-! # `calc_tag_post` (text offsets `0x794`–`0x820`): padding, the two lengths, the tag -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpenC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal

/-- Two cells at `a`, `a + 8`. -/
def P2 (a x y : BitVec 64) : SepProp := (a ↦₆₄ x) ∗ ((a + 8#64) ↦₆₄ y)

theorem p2_rd {m : Memory} {a x y : BitVec 64} {F : SepProp} (h : m ⊨ P2 a x y ∗ F) :
    m.read64 a = x ∧ m.read64 (a + 8#64) = y ∧ m.canRead a 8 = true ∧ m.canRead (a + 8#64) 8 = true := by
  unfold P2 at h
  have h1 : m ⊨ (a ↦₆₄ x) ∗ (((a + 8#64) ↦₆₄ y) ∗ F) := Satisfies.of_eq h (by ac_rfl)
  have h2 : m ⊨ ((a + 8#64) ↦₆₄ y) ∗ ((a ↦₆₄ x) ∗ F) := Satisfies.of_eq h (by ac_rfl)
  obtain ⟨r1, c1, _⟩ := sat64_read h1
  obtain ⟨r2, c2, _⟩ := sat64_read h2
  exact ⟨r1, r2, c1, c2⟩

theorem p2_wr {m : Memory} {a x y : BitVec 64} {F : SepProp} (h : m ⊨ P2 a x y ∗ F) :
    m.canWrite a 8 = true ∧ m.canWrite (a + 8#64) 8 = true ∧
    ∀ x' y' : BitVec 64, (m.write64 a x').write64 (a + 8#64) y' ⊨ P2 a x' y' ∗ F := by
  unfold P2 at h ⊢
  have h1 : m ⊨ (a ↦₆₄ x) ∗ (((a + 8#64) ↦₆₄ y) ∗ F) := Satisfies.of_eq h (by ac_rfl)
  have h2 : m ⊨ ((a + 8#64) ↦₆₄ y) ∗ ((a ↦₆₄ x) ∗ F) := Satisfies.of_eq h (by ac_rfl)
  refine ⟨(sat64_read h1).2.2, (sat64_read h2).2.2, fun x' y' => ?_⟩
  have h3 := sat64_write h1 x'
  have h4 : m.write64 a x' ⊨ ((a + 8#64) ↦₆₄ y) ∗ ((a ↦₆₄ x') ∗ F) := Satisfies.of_eq h3 (by ac_rfl)
  have h5 := sat64_write h4 y'
  exact Satisfies.of_eq h5 (by ac_rfl)

theorem p2_mem (a x y : BitVec 64) : P2 a x y ⊢ memRegion a 16 := by
  unfold P2
  have e : memRegion a 16 = memRegion a 8 ∗ memRegion (a + 8#64) 8 := mr_split a (a + 8#64) 8 8 rfl (by norm_num)
  rw [e]; exact sepConj_mono (cell_mem _ _) (cell_mem _ _)

theorem p2_intro {m : Memory} {a : BitVec 64} {F : SepProp} (h : m ⊨ memRegion a 16 ∗ F) :
    ∃ x y : BitVec 64, m ⊨ P2 a x y ∗ F := by
  have e : memRegion a 16 = memRegion a 8 ∗ memRegion (a + 8#64) 8 := mr_split a (a + 8#64) 8 8 rfl (by norm_num)
  rw [e, sepConj_assoc] at h
  obtain ⟨x, hx⟩ := region8_cell h
  have h2 : m ⊨ memRegion (a + 8#64) 8 ∗ ((a ↦₆₄ x) ∗ F) := Satisfies.of_eq hx (by ac_rfl)
  obtain ⟨y, hy⟩ := region8_cell h2
  exact ⟨x, y, by unfold P2; exact Satisfies.of_eq hy (by ac_rfl)⟩

/-- The 64-byte frame of `calc_tag_post` as eight cells. -/
def TF (q a0 a1 b0 b1 c0 c1 d0 d1 : BitVec 64) : SepProp :=
  P2 q a0 a1 ∗ P2 (q + 0x10#64) b0 b1 ∗ P2 (q + 0x20#64) c0 c1 ∗ P2 (q + 0x30#64) d0 d1

theorem tf_split (q : BitVec 64) : memRegion q 64 = memRegion q 16 ∗ memRegion (q + 0x10#64) 16 ∗
    memRegion (q + 0x20#64) 16 ∗ memRegion (q + 0x30#64) 16 := by
  have e1 : memRegion q 64 = memRegion q 16 ∗ memRegion (q + 0x10#64) 48 :=
    mr_split q (q + 0x10#64) 16 48 rfl (by norm_num)
  have e2 : memRegion (q + 0x10#64) 48 = memRegion (q + 0x10#64) 16 ∗ memRegion (q + 0x20#64) 32 :=
    mr_split (q + 0x10#64) (q + 0x20#64) 16 32 (by rw [BitVec.add_assoc]; rfl) (by norm_num)
  have e3 : memRegion (q + 0x20#64) 32 = memRegion (q + 0x20#64) 16 ∗ memRegion (q + 0x30#64) 16 :=
    mr_split (q + 0x20#64) (q + 0x30#64) 16 16 (by rw [BitVec.add_assoc]; rfl) (by norm_num)
  rw [e1, e2, e3]

theorem tf_mem (q a0 a1 b0 b1 c0 c1 d0 d1 : BitVec 64) : TF q a0 a1 b0 b1 c0 c1 d0 d1 ⊢ memRegion q 64 := by
  unfold TF
  rw [tf_split]
  exact sepConj_mono (p2_mem _ _ _) (sepConj_mono (p2_mem _ _ _) (sepConj_mono (p2_mem _ _ _) (p2_mem _ _ _)))

theorem tf_intro {m : Memory} {q : BitVec 64} {F : SepProp} (h : m ⊨ memRegion q 64 ∗ F) :
    ∃ a0 a1 b0 b1 c0 c1 d0 d1 : BitVec 64, m ⊨ TF q a0 a1 b0 b1 c0 c1 d0 d1 ∗ F := by
  rw [tf_split, sepConj_assoc] at h
  obtain ⟨a0, a1, h1⟩ := p2_intro h
  have h1' : m ⊨ memRegion (q + 0x10#64) 16 ∗ (P2 q a0 a1 ∗ ((memRegion (q + 0x20#64) 16 ∗
      memRegion (q + 0x30#64) 16) ∗ F)) := Satisfies.of_eq h1 (by ac_rfl)
  obtain ⟨b0, b1, h2⟩ := p2_intro h1'
  have h2' : m ⊨ memRegion (q + 0x20#64) 16 ∗ (P2 (q + 0x10#64) b0 b1 ∗ P2 q a0 a1 ∗
      memRegion (q + 0x30#64) 16 ∗ F) := Satisfies.of_eq h2 (by ac_rfl)
  obtain ⟨c0, c1, h3⟩ := p2_intro h2'
  have h3' : m ⊨ memRegion (q + 0x30#64) 16 ∗ (P2 (q + 0x20#64) c0 c1 ∗ P2 (q + 0x10#64) b0 b1 ∗
      P2 q a0 a1 ∗ F) := Satisfies.of_eq h3 (by ac_rfl)
  obtain ⟨d0, d1, h4⟩ := p2_intro h3'
  exact ⟨a0, a1, b0, b1, c0, c1, d0, d1, by unfold TF; exact Satisfies.of_eq h4 (by ac_rfl)⟩

section tf
variable {m : Memory} {q a0 a1 b0 b1 c0 c1 d0 d1 : BitVec 64} {F : SepProp}

theorem tf_wb (h : m ⊨ TF q a0 a1 b0 b1 c0 c1 d0 d1 ∗ F) :
    m.canWrite (q + 0x10#64) 8 = true ∧ m.canWrite (q + 0x10#64 + 8#64) 8 = true ∧
    ∀ x y : BitVec 64, (m.write64 (q + 0x10#64) x).write64 (q + 0x10#64 + 8#64) y ⊨
      TF q a0 a1 x y c0 c1 d0 d1 ∗ F := by
  unfold TF at h ⊢
  have h' : m ⊨ P2 (q + 0x10#64) b0 b1 ∗ (P2 q a0 a1 ∗ P2 (q + 0x20#64) c0 c1 ∗ P2 (q + 0x30#64) d0 d1 ∗ F) :=
    Satisfies.of_eq h (by ac_rfl)
  obtain ⟨w1, w2, hw⟩ := p2_wr h'
  exact ⟨w1, w2, fun x y => Satisfies.of_eq (hw x y) (by ac_rfl)⟩

theorem tf_wc (h : m ⊨ TF q a0 a1 b0 b1 c0 c1 d0 d1 ∗ F) :
    m.canWrite (q + 0x20#64) 8 = true ∧ m.canWrite (q + 0x20#64 + 8#64) 8 = true ∧
    ∀ x y : BitVec 64, (m.write64 (q + 0x20#64) x).write64 (q + 0x20#64 + 8#64) y ⊨
      TF q a0 a1 b0 b1 x y d0 d1 ∗ F := by
  unfold TF at h ⊢
  have h' : m ⊨ P2 (q + 0x20#64) c0 c1 ∗ (P2 q a0 a1 ∗ P2 (q + 0x10#64) b0 b1 ∗ P2 (q + 0x30#64) d0 d1 ∗ F) :=
    Satisfies.of_eq h (by ac_rfl)
  obtain ⟨w1, w2, hw⟩ := p2_wr h'
  exact ⟨w1, w2, fun x y => Satisfies.of_eq (hw x y) (by ac_rfl)⟩

theorem tf_wd (h : m ⊨ TF q a0 a1 b0 b1 c0 c1 d0 d1 ∗ F) :
    m.canWrite (q + 0x30#64) 8 = true ∧ m.canWrite (q + 0x30#64 + 8#64) 8 = true ∧
    ∀ x y : BitVec 64, (m.write64 (q + 0x30#64) x).write64 (q + 0x30#64 + 8#64) y ⊨
      TF q a0 a1 b0 b1 c0 c1 x y ∗ F := by
  unfold TF at h ⊢
  have h' : m ⊨ P2 (q + 0x30#64) d0 d1 ∗ (P2 q a0 a1 ∗ P2 (q + 0x10#64) b0 b1 ∗ P2 (q + 0x20#64) c0 c1 ∗ F) :=
    Satisfies.of_eq h (by ac_rfl)
  obtain ⟨w1, w2, hw⟩ := p2_wr h'
  exact ⟨w1, w2, fun x y => Satisfies.of_eq (hw x y) (by ac_rfl)⟩

theorem tf_rb (h : m ⊨ TF q a0 a1 b0 b1 c0 c1 d0 d1 ∗ F) :
    m.read64 (q + 0x10#64) = b0 ∧ m.read64 (q + 0x10#64 + 8#64) = b1 ∧
    m.canRead (q + 0x10#64) 8 = true ∧ m.canRead (q + 0x10#64 + 8#64) 8 = true := by
  unfold TF at h
  exact p2_rd (Satisfies.of_eq h (by ac_rfl) :
    m ⊨ P2 (q + 0x10#64) b0 b1 ∗ (P2 q a0 a1 ∗ P2 (q + 0x20#64) c0 c1 ∗ P2 (q + 0x30#64) d0 d1 ∗ F))

theorem tf_rc (h : m ⊨ TF q a0 a1 b0 b1 c0 c1 d0 d1 ∗ F) :
    m.read64 (q + 0x20#64) = c0 ∧ m.read64 (q + 0x20#64 + 8#64) = c1 ∧
    m.canRead (q + 0x20#64) 8 = true ∧ m.canRead (q + 0x20#64 + 8#64) 8 = true := by
  unfold TF at h
  exact p2_rd (Satisfies.of_eq h (by ac_rfl) :
    m ⊨ P2 (q + 0x20#64) c0 c1 ∗ (P2 q a0 a1 ∗ P2 (q + 0x10#64) b0 b1 ∗ P2 (q + 0x30#64) d0 d1 ∗ F))

theorem tf_rd (h : m ⊨ TF q a0 a1 b0 b1 c0 c1 d0 d1 ∗ F) :
    m.read64 (q + 0x30#64) = d0 ∧ m.read64 (q + 0x30#64 + 8#64) = d1 ∧
    m.canRead (q + 0x30#64) 8 = true ∧ m.canRead (q + 0x30#64 + 8#64) 8 = true := by
  unfold TF at h
  exact p2_rd (Satisfies.of_eq h (by ac_rfl) :
    m ⊨ P2 (q + 0x30#64) d0 d1 ∗ (P2 q a0 a1 ∗ P2 (q + 0x10#64) b0 b1 ∗ P2 (q + 0x20#64) c0 c1 ∗ F))

/-- The cell at `q + 8` as bytes, the rest of the frame. -/
def TF1 (q a0 b0 b1 c0 c1 d0 d1 : BitVec 64) : SepProp :=
  (q ↦₆₄ a0) ∗ P2 (q + 0x10#64) b0 b1 ∗ P2 (q + 0x20#64) c0 c1 ∗ P2 (q + 0x30#64) d0 d1

theorem tf_cell1 (q a0 a1 b0 b1 c0 c1 d0 d1 : BitVec 64) : TF q a0 a1 b0 b1 c0 c1 d0 d1 =
    ((q + 8#64) ↦ₛ leN 8 a1.toNat) ∗ TF1 q a0 b0 b1 c0 c1 d0 d1 := by
  unfold TF TF1 P2
  rw [cell_bytes (q + 8#64) a1]
  ac_rfl

theorem tf_w1 (h : m ⊨ TF q a0 a1 b0 b1 c0 c1 d0 d1 ∗ F) :
    m.canWrite (q + 8#64) 8 = true ∧
    ∀ x : BitVec 64, m.write64 (q + 8#64) x ⊨ TF q a0 x b0 b1 c0 c1 d0 d1 ∗ F := by
  unfold TF at h ⊢
  rw [show P2 q a0 a1 = (q ↦₆₄ a0) ∗ ((q + 8#64) ↦₆₄ a1) from rfl] at h
  have h' : m ⊨ ((q + 8#64) ↦₆₄ a1) ∗ ((q ↦₆₄ a0) ∗ P2 (q + 0x10#64) b0 b1 ∗ P2 (q + 0x20#64) c0 c1 ∗
      P2 (q + 0x30#64) d0 d1 ∗ F) := Satisfies.of_eq h (by ac_rfl)
  refine ⟨(sat64_read h').2.2, fun x => ?_⟩
  rw [show P2 q a0 x = (q ↦₆₄ a0) ∗ ((q + 8#64) ↦₆₄ x) from rfl]
  exact Satisfies.of_eq (sat64_write h' x) (by ac_rfl)

end tf

theorem tn64 (n : Nat) (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem sub_sub_ofNat (sp : BitVec 64) (a b : Nat) (hab : a + b < 2 ^ 64) :
    sp - BitVec.ofNat 64 a - BitVec.ofNat 64 b = sp - BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt hab]
  have := sp.isLt
  omega

theorem low_fin (sp : BitVec 64) : memRegion (sp - BitVec.ofNat 64 4256) 4192 =
    memRegion (sp - BitVec.ofNat 64 4256) 16 ∗ memRegion (sp - BitVec.ofNat 64 64 - BitVec.ofNat 64 4176) 4176 := by
  refine mr_split _ _ 16 4176 ?_ (by norm_num)
  rw [sub_sub_ofNat sp 64 4176 (by norm_num)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := sp.isLt
  omega

theorem num8_length (n : Nat) : (numTo8LeBytes n).length = 8 := by simp [numTo8LeBytes]

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)} {Rep : PolyRep}

theorem tag_msg (ad ct : List (BitVec 8)) :
    ((((ad ++ pad16 ad) ++ ct) ++ pad16 ct) ++ numTo8LeBytes ad.length) ++ numTo8LeBytes ct.length =
      macData ad ct := by
  simp only [macData_eq', List.append_assoc]

end

end ChachaPoly2GlueOpenC

end
end

section
section
/-! # Direct calls on a window of one iovec; the final direct piece (`0xd4c`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpenC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal

theorem ctr_trunc (p : Nat) (hp : 1 + p / 64 < 2 ^ 64) :
    (BitVec.ofNat 64 (1 + p / 64)).truncate 32 = 1#32 + BitVec.ofNat 32 (p / 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add]
  rw [Nat.mod_eq_of_lt hp]
  omega

theorem take_win (ct : List (BitVec 8)) (p L : Nat) : ct.take p ++ (ct.drop p).take L = ct.take (p + L) :=
  (List.take_add ..).symm

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)} {Rep : PolyRep}

end

end ChachaPoly2GlueOpenC

end
end

section
section
/-! # The trailing empty iovecs (`0xa1c`–`0xa44`) and the all-empty case (`0xa48`–`0xa74`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpenC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal

theorem stOf_tail (vs : List IoBuf) (j : Nat) (h : ∀ t (ht : t < vs.length), j < t → vs[t].x.length = 0) :
    ∀ t, j + 1 ≤ t → t ≤ vs.length → stOf vs t = stOf vs (j + 1) := by
  intro t
  induction t with
  | zero => intro h1; omega
  | succ t ih =>
    intro h1 h2
    by_cases e : t + 1 = j + 1
    · rw [e]
    · rw [stOf_succ vs t (by omega), h t (by omega) (by omega), Nat.add_zero]
      exact ih (by omega) (by omega)

theorem stOf_end (vs : List IoBuf) (j : Nat) (hj : j < vs.length)
    (h : ∀ t (ht : t < vs.length), j < t → vs[t].x.length = 0) : stOf vs (j + 1) = (inputs vs).length := by
  rw [← stOf_length, stOf_tail vs j h vs.length (by omega) (le_refl _)]

theorem ofNat_ne_zero (n : Nat) (hn : n < 2 ^ 64) : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; rw [tn64 n hn] at this; exact this
  · intro h; rw [h]

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)} {Rep : PolyRep}

end

end ChachaPoly2GlueOpenC

end
end

section
section
/-! # Scattering a decrypted block from the buffer at `sp + 0x2c0` (`0xc5c`–`0xca0`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpenC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}

end

end ChachaPoly2GlueOpenC

end
end

section
section
/-! # The final scatter (`0xcf4`–`0xd38`), a renaming of the block scatter -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpenC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}

end

end ChachaPoly2GlueOpenC

end
end

section
section
/-! # The input buffer at `sp + 0x300`, the count byte at `sp + 0x340`, and the calls on the buffers -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpenC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal

theorem bytesIn_false (a : BitVec 64) (bs : List (BitVec 8)) : bytesIn false a bs = (a ↦ₛ bs) := by
  simp [bytesIn]

theorem bytes_split (a : BitVec 64) (bs : List (BitVec 8)) (N : Nat) (hN : N ≤ bs.length) :
    (a ↦ₛ bs) = (a ↦ₛ bs.take N) ∗ ((a + BitVec.ofNat 64 N) ↦ₛ bs.drop N) := by
  rw [← bytesIn_false, bytesIn_split false a bs N hN, bytesIn_false, bytesIn_false]

theorem add_ofNat_zero (a : BitVec 64) : a + BitVec.ofNat 64 0 = a := by simp

theorem take_set_succ (l : List (BitVec 8)) (i : Nat) (hi : i < l.length) (b : BitVec 8) :
    (l.set i b).take (i + 1) = l.take i ++ [b] := by
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    simp only [List.length_take, List.length_set] at h1
    rw [List.getElem_take, List.getElem_set]
    by_cases hj : j < i
    · rw [List.getElem_append_left (by simp; omega), List.getElem_take]; simp; omega
    · have : j = i := by omega
      subst this
      rw [List.getElem_append_right (by simp)]
      simp only [if_true, List.length_take, Nat.min_eq_left (le_of_lt hi), Nat.sub_self]
      rfl

theorem ze8 (n : Nat) (h : n < 256) : (BitVec.ofNat 8 n).zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem tr8 (n : Nat) : (BitVec.ofNat 64 n).truncate 8 = BitVec.ofNat 8 n := by
  apply BitVec.eq_of_toNat_eq; simp

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)} {Rep : PolyRep}
  {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {ps : PState}
  {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}

end

end ChachaPoly2GlueOpenC

end
end

section
section
/-! # The two byte-copy loops into the input buffer (`0xb48` and `0xbac`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpenC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}

end

end ChachaPoly2GlueOpenC

end
end

section
section
/-! # The main loop's state at its head `0xab4`, and the dispatch at `0xaa8` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpenC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)} {Rep : PolyRep}

end

end ChachaPoly2GlueOpenC

end
end

section
section
/-! # The buffered blocks: the final gathered block (`0xca4`) and a full gathered block (`0xc00`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpenC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal

theorem and_ff (n : Nat) (h : n < 256) : BitVec.ofNat 64 n &&& 0x00000000000000ff#64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0x00000000000000ff#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  simp; omega

theorem lsr6 (n : Nat) (h : n < 2 ^ 64) : shift64 (BitVec.ofNat 64 n) .LSR 6 = BitVec.ofNat 64 (n / 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [shift64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [tn64 _ h, tn64 _ (by omega)]

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)} {Rep : PolyRep}

end

end ChachaPoly2GlueOpenC

end
end

section
section
/-! # The gather loop (`0xb1c`–`0xbdc`): the bytes of the iovecs from position `p0` into the input buffer -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpenC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)} {Rep : PolyRep}

end

end ChachaPoly2GlueOpenC

end
end

section
section
/-! # The main loop head `0xab4`: whole blocks of iovec `i` directly, then the gather or the next iovec -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpenC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal

theorem andHi (n : Nat) (h : n < 2 ^ 64) :
    BitVec.ofNat 64 n &&& 0xffffffffffffffc0#64 = BitVec.ofNat 64 (n - n % 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0xffffffffffffffc0#64 : BitVec 64).toNat = 2 ^ 64 - 2 ^ 6 from rfl]
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
    Nat.mod_eq_of_lt (by omega)]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, show n - n % 64 = 2 ^ 6 * (n / 2 ^ 6) by omega]
  rw [show 2 ^ 64 - 2 ^ 6 = (2 ^ 58 - 1) <<< 6 by rw [Nat.shiftLeft_eq]; rfl,
    Nat.mul_comm, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
    Nat.testBit_div_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases h1 : 6 ≤ j
  · by_cases h2 : j < 64
    · simp [h1, Nat.sub_add_cancel h1]; omega
    · have : n.testBit j = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h1, this]
  · simp [h1]

theorem and63 (n : Nat) (h : n < 2 ^ 64) :
    BitVec.ofNat 64 n &&& 0x000000000000003f#64 = BitVec.ofNat 64 (n % 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0x000000000000003f#64 : BitVec 64).toNat = 2 ^ 6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  simp; omega

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)} {Rep : PolyRep}

end

end ChachaPoly2GlueOpenC

end
end

section
section
/-! # The main loop by induction on its measure, the dispatch `0xa78`, and the whole C path from `0x980` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpenC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)} {Rep : PolyRep}

theorem neg_ofNat_eq_zero (n : Nat) (hn : n < 2 ^ 64) : 0#64 - BitVec.ofNat 64 n = 0#64 ↔ n = 0 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
    omega
  · intro h; subst h; rfl

end

end ChachaPoly2GlueOpenC

end
end

section
section
/-! # The whole C path from `0x980` to `0xd90`, for a context `c` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpenC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)} {Rep : PolyRep}

end

end ChachaPoly2GlueOpenC

end
end

section
section
/-! # The entry memory of the C path: `cPathPre' ∗ F` as `Mem c k 0` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpenC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal

theorem sat_swap {m : Memory} {A B C : SepProp} (h : m ⊨ A ∗ (B ∗ C)) : m ⊨ B ∗ (A ∗ C) :=
  Satisfies.of_eq h (by ac_rfl)

theorem sat_mv {m : Memory} {A B C D : SepProp} (h : m ⊨ A ∗ (B ∗ (C ∗ D))) : m ⊨ B ∗ ((A ∗ C) ∗ D) :=
  Satisfies.of_eq h (by ac_rfl)

theorem sat_al {m : Memory} {A B C : SepProp} (h : m ⊨ A ∗ (B ∗ C)) : m ⊨ (A ∗ B) ∗ C :=
  Satisfies.of_eq h (by ac_rfl)

theorem aadPre_eq (s0 : State) (rs : List (BitVec 64 × Nat)) :
    ∀ as : List AadChunk, (∀ a ∈ as, a.at_ ≠ .inside) → aadPre s0 rs as = aadPost as
  | [], _ => rfl
  | a :: as, h => by
    obtain ⟨ro, hro⟩ := own_of a (h a (List.mem_cons_self ..))
    have ih := aadPre_eq s0 rs as (fun b hb => h b (List.mem_cons_of_mem _ hb))
    unfold aadPre aadPost at ih ⊢
    rw [List.map_cons, List.map_cons, sepAll_cons', sepAll_cons', ih, hro]
    rfl

end ChachaPoly2GlueOpenC

end
end

section
section
/-! # `openvCPath'`: the statement of `ChachaPoly2GlueOpen.openvCPath`, with `cPathPre'`/`cPathPost'` (copies of
`cPathPre`/`cPathPost`, definitionally equal) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpenC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal

end ChachaPoly2GlueOpenC

end
end

section
section
/-! # The C path of `chacha20_poly1305_openv_detached` (stub)

`chacha20_poly1305_openv_detached` (text offset `0x820`) takes the assembly kernel for at most one
iovec and at most one AAD chunk; otherwise it runs its C path, from offset `0x980` (`0x210e80`) to the
common tail at offset `0xd90` (`0x211290`): `CRYPTO_chacha_20` makes the Poly1305 key in the 64 bytes
at `sp + 0x300`, `CRYPTO_poly1305_init` sets up the state at `sp + 0x80`, the AAD chunks are absorbed
and padded (`calc_tag_pre`), the iovecs are decrypted block by block with `CRYPTO_chacha_20` (counter
from 1) and absorbed, through the 64-byte gather buffers at `sp + 0x2c0` / `sp + 0x300` for the pieces
that straddle iovecs (`ForEachBlockRange<64>`), and `calc_tag_post` (`0x210c94`) absorbs the padding and
the two lengths and writes the 16-byte tag to `sp + 0x280`.

`openvCPath` states that run, from the state `s` the code reaches at `0x980` (after the prologue, the
three checks and `str x5, [sp, #0x78]`), for the resources the function owns there:

* registers: `x0` the key, `x1` the iovec array, `x2` the number of iovecs, `x3` the nonce, `x19` the AAD
  array, `x20` the number of AAD chunks; `sp` 16-byte aligned;
* the key, both arrays, the iovecs, the AAD chunks and the nonce (none of them inside written memory: the
  glue admits that only with one iovec and one AAD chunk, the assembly path), the library's lent data;
* the stack: `4256` bytes below `sp` (the deepest callee frame: `calc_tag_post`'s 64 bytes and
  `CRYPTO_poly1305_update`'s 4192), the frame's `[sp, sp + 0x78)`, the cell at `sp + 0x78` holding the
  `in_tag` pointer `tagp` (stored there before the C path), and `[sp + 0x80, sp + 0x360)`.

It reaches offset `0xd90` with `sp`, `x24` (the tag length, which the tail compares over) and `x29` (the
frame pointer the epilogue restores `sp` from) as on entry, the low halves of `v8`–`v15` kept, the
iovecs' outputs holding the decryption `chacha20Encrypt key 1 nonce (inputs vs)` cut like the inputs, the
tag `aeadTag key nonce (aadOf as) (inputs vs)` in the first 16 of the 48 bytes at `sp + 0x280`, the cell
at `sp + 0x78` kept, and everything else given back. The bounds check `bl abort` at `0x2112f8` lies on
this path; the statement implies it is never reached. -/

set_option autoImplicit false

namespace ChachaPoly2GlueOpen

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Fw

end ChachaPoly2GlueOpen

end
end

section
section
/-! # The resources of `chacha20_poly1305_openv_detached` between entry and return, and its
postcondition from them -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpen

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem pure_elim (φ : Prop) (P : SepProp) : (⌜φ⌝ ∗ P) ⊢ P := fun _ hh => (pure_sepConj_holds.mp hh).2

theorem io_pre_post (v : IoBuf) (hv : v.NoAlias) : v.pre ⊢ v.post v.o := by
  obtain ⟨mode, inp, out, base, x, o, buf, chk⟩ := v
  unfold IoBuf.NoAlias at hv
  cases mode with
  | inPlace => exact pure_elim _ _
  | separate ro => exact pure_elim _ _
  | overlap => exact absurd rfl hv

theorem iov_pre_post : ∀ (vs : List IoBuf), (∀ v ∈ vs, v.NoAlias) →
    iovecsPre vs ⊢ iovecsPost vs (vs.map (·.o))
  | [], _ => Entails.refl _
  | [v], h => by
    simp only [iovecsPre, iovecsPost, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
      sepAll]
    exact Entails.trans (pure_elim _ _) (io_pre_post v (h v (by simp)))
  | v :: w :: vs, h => by
    have ih := iov_pre_post (w :: vs) (fun x hx => h x (by simp at hx ⊢; tauto))
    simp only [iovecsPre, iovecsPost, List.map_cons, List.zip_cons_cons, sepAll] at ih ⊢
    exact sepConj_mono (Entails.trans (pure_elim _ _) (io_pre_post v (h v (by simp)))) ih

theorem arg_pre_post (at_ : ArgAt) (s0 : State) (rs : List (BitVec 64 × Nat)) (a : BitVec 64)
    (bs : List (BitVec 8)) : argPre at_ s0 rs a bs ⊢ argPost at_ a bs := by
  cases at_ with
  | own ro => exact Entails.refl _
  | inside =>
    intro h hh
    exact hh.1

theorem aad_pre_post (s0 : State) (rs : List (BitVec 64 × Nat)) :
    ∀ as : List AadChunk, aadPre s0 rs as ⊢ aadPost as
  | [] => Entails.refl _
  | [a] => by simp only [aadPre, aadPost, List.map_cons, List.map_nil, sepAll]; exact arg_pre_post _ _ _ _ _
  | a :: b :: as => by
    have ih := aad_pre_post s0 rs (b :: as)
    simp only [aadPre, aadPost, List.map_cons, sepAll] at ih ⊢
    exact sepConj_mono (arg_pre_post _ _ _ _ _) ih

end ChachaPoly2GlueOpen

end
end

section
section
/-! # The prologue of `chacha20_poly1305_openv_detached` (`0x820`–`0x840`)

`stp x29, x30, [sp, #-0x60]!; sub x9, sp, #0x360; stp x28, x27, [sp, #0x10]; mov x29, sp;
stp x26, x25 / x24, x23 / x22, x21 / x20, x19; and sp, x9, #~63`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpen

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

/-- Two 64-bit stores into two owned cells. -/
theorem two_write {m : Memory} {a b x y : BitVec 64} {F : SepProp} (h : m ⊨ (a ↦₆₄ x) ∗ (b ↦₆₄ y) ∗ F)
    (u w : BitVec 64) :
    m.canWrite a 8 = true ∧ m.canWrite b 8 = true ∧
      (m.write64 a u).write64 b w ⊨ (a ↦₆₄ u) ∗ (b ↦₆₄ w) ∗ F := by
  have ca := (sat64_read h).2.2
  have h' : m ⊨ (b ↦₆₄ y) ∗ ((a ↦₆₄ x) ∗ F) := Satisfies.of_eq h (by ac_rfl)
  have cb := (sat64_read h').2.2
  have w1 := sat64_write h u
  have w1' : m.write64 a u ⊨ (b ↦₆₄ y) ∗ ((a ↦₆₄ u) ∗ F) := Satisfies.of_eq w1 (by ac_rfl)
  have w2 := sat64_write w1' w
  exact ⟨ca, cb, Satisfies.of_eq w2 (by ac_rfl)⟩

/-- The `sp` after the prologue. -/
abbrev sp1Of (sp0 : BitVec 64) : BitVec 64 :=
  (sp0 + 0xffffffffffffffa0#64 - (0x360#12).zeroExtend 64) &&& 0xffffffffffffffc0#64

end ChachaPoly2GlueOpen

end
end

section
section
/-! # The resources of `chacha20_poly1305_openv_detached` after the prologue, and helpers -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpen

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen.W

/-! ## Helpers -/

theorem ex_mid {α : Type} {K M X : SepProp} {P : α → SepProp} {m : Memory}
    (h : m ⊨ (K ∗ ((∃∗ x, P x) ∗ M)) ∗ X) : ∃ x, m ⊨ (K ∗ (P x ∗ M)) ∗ X := by
  have h' : m ⊨ (∃∗ x, P x) ∗ (K ∗ M ∗ X) := Satisfies.of_eq h (by ac_rfl)
  rw [sepExists_sepConj, sat_sepExists] at h'
  obtain ⟨x, hx⟩ := h'
  exact ⟨x, Satisfies.of_eq hx (by ac_rfl)⟩

/-- Continue from a run reaching `M`. -/
theorem Run.seq {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    {s : State} {M Q : State → Prop} (h : Run cpu pl ex s M)
    (hm : ∀ s', M s' → Run cpu pl ex s' Q) : Run cpu pl ex s Q := by
  intro hCL
  obtain ⟨sf, hst, hM⟩ := h hCL
  exact Reach.steps hst (hm sf hM (Frozen.steps_cl hst _ hCL))

theorem chunk_slice {β : Type} (f : β → List (BitVec 8)) (c : Nat) (hf : ∀ b, (f b).length = c) :
    ∀ (l : List β) (i : Nat) (hi : i < l.length), ((l.flatMap f).drop (c * i)).take c = f l[i]
  | b :: l, 0, _ => by
    simp only [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
    exact List.take_left' (hf b)
  | b :: l, i + 1, hi => by
    rw [List.flatMap_cons, show c * (i + 1) = c + c * i by rw [Nat.mul_succ]; omega, ← List.drop_drop,
      List.drop_left' (hf b)]
    exact chunk_slice f c hf l i (by simp at hi; omega)

theorem chunk_length {β : Type} (f : β → List (BitVec 8)) (c : Nat) (hf : ∀ b, (f b).length = c) :
    ∀ l : List β, (l.flatMap f).length = c * l.length
  | [] => by simp
  | b :: l => by
    rw [List.flatMap_cons, List.length_append, hf, chunk_length f c hf l, List.length_cons, Nat.mul_succ]; omega

/-- Word `i` of `wordsAt`. -/
theorem wordsAt_read {m : Memory} {a : BitVec 64} {ws : List (BitVec 64)} {F : SepProp}
    (h : m ⊨ wordsAt a ws ∗ F) (i : Nat) (hi : i < ws.length) :
    m.read64 (a + BitVec.ofNat 64 (8 * i)) = ws[i] ∧ m.canRead (a + BitVec.ofNat 64 (8 * i)) 8 = true := by
  unfold wordsAt at h
  have hr := readable_of_rw h
  have hl := chunk_length (fun v : BitVec 64 => leN 8 v.toNat) 8 (fun b => leN8_length _) ws
  refine ⟨read64_leN hr (8 * i) ws[i] (by rw [hl]; omega)
    (chunk_slice (fun v : BitVec 64 => leN 8 v.toNat) 8 (fun b => leN8_length _) ws i hi), ?_⟩
  exact canRead_slice hr (8 * i) 8 (by rw [hl]; omega)

theorem iovecBytes_length (v : IoBuf) : v.iovecBytes.length = 24 := by
  simp [IoBuf.iovecBytes, leN8_length]

theorem ivecBytes_length (a : AadChunk) : a.ivecBytes.length = 16 := by
  simp [AadChunk.ivecBytes, leN8_length]

/-! ## Lengths of the RFC functions (as in `Solutions/ChachaPolyPubfam/PartCMath.lean`) -/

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

theorem aeadTag_length (key nonce aad ct : List (BitVec 8)) : (aeadTag key nonce aad ct).length = 16 := by
  simp [aeadTag, Poly1305Boringssl.poly1305Mac, Poly1305Boringssl.numTo16LeBytes]

/-! ## Ranges from the entry's `within` -/

theorem rng_iov {m : Memory} {v : IoBuf} {F : SepProp} (hna : v.NoAlias)
    (h : m ⊨ UserSpace.within v.pre ∗ F) :
    (0 < v.o.length → UserSpace.Range v.out v.o.length) ∧
    (∀ ro, v.mode = .separate ro → 0 < v.x.length → UserSpace.Range v.inp v.x.length) := by
  obtain ⟨mode, inp, out, base, x, o, buf, chk⟩ := v
  unfold IoBuf.pre at h
  obtain ⟨F1, h1⟩ := wr h
  cases mode with
  | inPlace => exact ⟨fun hn => rng_bytes h1 hn, fun ro h => by cases h⟩
  | separate ro =>
    refine ⟨fun hn => ?_, fun ro' _ hn => ?_⟩
    · obtain ⟨F2, h2⟩ := wr h1; exact rng_bytes h2 hn
    · obtain ⟨F2, h2⟩ := wl h1; exact rng_bytesIn h2 hn
  | overlap => exact absurd rfl hna

theorem bnd_lent {pl : Placement} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (Lent pl) ∗ F) : Bnd (Lent pl) := by
  unfold Lent at h ⊢
  obtain ⟨F1, h1⟩ := wl h
  obtain ⟨F2, h2⟩ := wr h
  refine Bnd_sep (bnd_roData h1) ?_
  unfold weakGot at h2 ⊢
  obtain ⟨F3, h3⟩ := wl h2
  obtain ⟨F4, h4⟩ := wr h2
  exact Bnd_sep (Bnd_bytesRO _ _ (rng_bytesRO h3 (by simp [zeros])))
    (Bnd_bytesRO _ _ (rng_bytesRO h4 (by simp [zeros])))

/-! ## Picking pieces -/

theorem drop1 {m : Memory} {A X : SepProp} (h : m ⊨ A ∗ X) : m ⊨ X := by
  rw [← emp_sepConj X] at h
  exact (sat_pure_sep.mp (satisfies_true_sepConj_frame h)).2

theorem words_get {m : Memory} {a : BitVec 64} {ws : List (BitVec 64)}
    (hr : Readable m a (ws.flatMap fun v => leN 8 v.toNat)) (i : Nat) (hi : i < ws.length) :
    m.read64 (a + BitVec.ofNat 64 (8 * i)) = ws[i] ∧ m.canRead (a + BitVec.ofNat 64 (8 * i)) 8 = true := by
  have hl := chunk_length (fun v : BitVec 64 => leN 8 v.toNat) 8 (fun b => leN8_length _) ws
  refine ⟨read64_leN hr (8 * i) ws[i] (by rw [hl]; omega)
    (chunk_slice (fun v : BitVec 64 => leN 8 v.toNat) 8 (fun b => leN8_length _) ws i hi), ?_⟩
  exact canRead_slice hr (8 * i) 8 (by rw [hl]; omega)

theorem rd_iov {m : Memory} {v : IoBuf} {F : SepProp} (hna : v.NoAlias) (h : m ⊨ iovecsPre [v] ∗ F) :
    Readable m v.out v.o := by
  simp only [iovecsPre, List.map_cons, List.map_nil, sepAll] at h
  have h1 := drop1 (sat_left h)
  obtain ⟨mode, inp, out, base, x, o, buf, chk⟩ := v
  unfold IoBuf.pre at h1
  have h2 := drop1 (sat_left h1)
  cases mode with
  | inPlace => exact readable_of_rw h2
  | separate ro => exact readable_of_rw (drop1 (sat_left h2))
  | overlap => exact absurd rfl hna

end ChachaPoly2GlueOpen

end
end

section
section
/-! # The paths' common ends: the early errors, the tail, the C path -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpen

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen.W

theorem al16_add {a : BitVec 64} (hal : a &&& 0b1111#64 = 0#64) (c : BitVec 64) (hc : c.toNat % 16 = 0) :
    (a + c) &&& 0b1111#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  have e : (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 := rfl
  rw [BitVec.toNat_and, e, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add]
  have := congrArg BitVec.toNat hal
  rw [BitVec.toNat_and, e, Nat.and_two_pow_sub_one_eq_mod] at this
  simp only [BitVec.toNat_ofNat] at this ⊢
  omega

theorem fp_al {s0 : State} (hal : s0.sp &&& 0b1111#64 = 0#64) :
    (s0.sp + 0xffffffffffffffa0#64) &&& 0b1111#64 = 0#64 := al16_add hal _ (by decide)

theorem fp_sp (sp : BitVec 64) : sp + 0xffffffffffffffa0#64 + 0x60#64 = sp := by bv_omega

theorem readReg32_of {s : State} {w : BitVec 64} {w' : BitVec 32} (h : s.readReg64 .x0 = w)
    (hw : w.truncate 32 = w' := by decide) : s.readReg32 .x0 = w' := by
  show (s.readReg64 .x0).truncate 32 = _; rw [h, hw]

end ChachaPoly2GlueOpen

end
end

section
section
/-! # Lemmas for the assembly path: arguments inside the output region, the kernel's arguments -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpen

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen.W

/-! ## Bytes read inside a region -/

theorem readBytes_length' (m : Memory) : ∀ (n : Nat) (a : BitVec 64), (m.readBytes a n).length = n
  | 0, _ => rfl
  | n + 1, a => by simp [Memory.readBytes, readBytes_length' m n]

theorem readBytes_getElem' (m : Memory) : ∀ (n : Nat) (a : BitVec 64) (i : Nat) (hi : i < n),
    (m.readBytes a n)[i]'(by rw [readBytes_length']; exact hi) = m.read8 (a + BitVec.ofNat 64 i)
  | n + 1, a, 0, _ => by simp [Memory.readBytes]
  | n + 1, a, i + 1, hi => by
    simp only [Memory.readBytes, List.getElem_cons_succ]
    rw [readBytes_getElem' m n (a + 1#64) i (by omega), add_add_ofNat, Nat.add_comm 1 i]

theorem readBytes_ext {m1 m2 : Memory} (n : Nat) (a : BitVec 64)
    (h : ∀ i, i < n → m1.read8 (a + BitVec.ofNat 64 i) = m2.read8 (a + BitVec.ofNat 64 i)) :
    m1.readBytes a n = m2.readBytes a n := by
  apply List.ext_getElem (by rw [readBytes_length', readBytes_length'])
  intro i h1 h2
  rw [readBytes_length'] at h1
  rw [readBytes_getElem' m1 n a i h1, readBytes_getElem' m2 n a i h1]
  exact h i h1

theorem off_eq (out b : BitVec 64) : out + BitVec.ofNat 64 (b - out).toNat = b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub]
  have := out.isLt; have := b.isLt
  rw [Nat.mod_mod_of_dvd _ (by norm_num)]
  omega

theorem read8_region {m1 m2 : Memory} {out : BitVec 64} {o : List (BitVec 8)} (h1 : Readable m1 out o)
    (h2 : Readable m2 out o) {b : BitVec 64} (hb : InRegion out o.length b) : m1.read8 b = m2.read8 b := by
  unfold InRegion at hb
  rw [← off_eq out b, (h1 _ hb).1, (h2 _ hb).1]

theorem readInside_move {s s' : State} {a out : BitVec 64} {bs o : List (BitVec 8)} {n : Nat}
    (h : ReadInside s a bs [(out, n)]) (hn : o.length = n) (h1 : Readable s.mem out o)
    (h2 : Readable s'.mem out o) : ReadInside s' a bs [(out, n)] := by
  refine ⟨Eq.trans (readBytes_ext _ _ fun i hi => ?_) h.1, h.2⟩
  obtain ⟨rg, hr, hin⟩ := h.2 i hi
  simp only [List.mem_singleton] at hr
  subst hr
  rw [← hn] at hin
  exact read8_region h2 h1 hin

/-- An argument read inside one region: its bytes are a slice of the region's. -/
theorem carve {s : State} {a out : BitVec 64} {bs o : List (BitVec 8)}
    (h : ReadInside s a bs [(out, o.length)]) (h1 : Readable s.mem out o)
    (hr : 0 < o.length → UserSpace.Range out o.length) (hpos : 0 < bs.length) (hbs : bs.length < 2 ^ 63) :
    ∃ j, j + bs.length ≤ o.length ∧ a = out + BitVec.ofNat 64 j ∧ (o.drop j).take bs.length = bs := by
  have hin : ∀ i, i < bs.length → ((a + BitVec.ofNat 64 i) - out).toNat < o.length := by
    intro i hi
    obtain ⟨rg, hrg, hh⟩ := h.2 i hi
    simp only [List.mem_singleton] at hrg
    subst hrg; exact hh
  have h0 := hin 0 hpos
  rw [show a + BitVec.ofNat 64 0 = a by simp] at h0
  have hR := hr (by omega)
  unfold UserSpace.Range at hR
  obtain ⟨j, hjdef⟩ : ∃ j, (a - out).toNat = j := ⟨_, rfl⟩
  rw [hjdef] at h0
  have hj : ∀ i, i < bs.length → ((a + BitVec.ofNat 64 i) - out).toNat = j + i := by
    intro i hi
    rw [show a + BitVec.ofNat 64 i - out = (a - out) + BitVec.ofNat 64 i by bv_omega,
      BitVec.toNat_add, BitVec.toNat_ofNat, hjdef, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hlen : (bs.length - 1) + j < o.length := by
    have := hin (bs.length - 1) (by omega)
    rw [hj _ (by omega)] at this
    omega
  refine ⟨j, by omega, by rw [← hjdef, off_eq], ?_⟩
  apply List.ext_getElem (by simp; omega)
  intro i hi1 hi2
  simp only [List.getElem_take, List.getElem_drop]
  have e1 := (h1 (j + i) (by omega)).1
  have e3 : out + BitVec.ofNat 64 j = a := by rw [← hjdef, off_eq]
  rw [← add_add_ofNat, e3] at e1
  rw [← e1]
  have e2 := readBytes_getElem' s.mem bs.length a i hi2
  simp only [h.1] at e2
  exact e2.symm

/-! ## The stack ranges -/

/-! ## The kernel's arguments -/

/-- The empty buffer the kernel gets for no iovec. -/
def io0 : IoBuf := ⟨.inPlace, 0#64, 0#64, 0#64, [], [], [], 0⟩

theorem io0_ok : io0.Ok := ⟨rfl, Nat.le_refl 0, rfl⟩

theorem io0_pre : io0.pre = ⌜io0.Ok⌝ ∗ emp := rfl

theorem bnd_io0 : Bnd io0.pre := Bnd_pure_sep fun _ => Bnd_emp

theorem bnd_iopre (v : IoBuf) (hna : v.NoAlias) (ho : 0 < v.o.length → UserSpace.Range v.out v.o.length)
    (hi : ∀ ro, v.mode = .separate ro → 0 < v.x.length → UserSpace.Range v.inp v.x.length) : Bnd v.pre := by
  obtain ⟨mode, inp, out, base, x, o, buf, chk⟩ := v
  unfold IoBuf.pre
  refine Bnd_pure_sep fun _ => ?_
  cases mode with
  | inPlace => exact Bnd_bytes' o out ho
  | separate ro => exact Bnd_sep (Bnd_bytesIn' ro inp x (hi ro rfl)) (Bnd_bytes' o out ho)
  | overlap => exact absurd rfl hna

theorem iovPre1 (v : IoBuf) : iovecsPre [v] = ⌜v.o.length = v.x.length ∧ v.chk = v.x.length⌝ ∗ v.pre := rfl
theorem aadPre1 (s : State) (rs : List (BitVec 64 × Nat)) (a : AadChunk) :
    aadPre s rs [a] = argPre a.at_ s rs a.addr a.bytes := rfl
theorem iovPost1 (v : IoBuf) (y : List (BitVec 8)) : iovecsPost [v] [y] = v.post y := rfl
theorem aadPost1 (a : AadChunk) : aadPost [a] = argPost a.at_ a.addr a.bytes := rfl
theorem cut1 (v : IoBuf) (xs : List (BitVec 8)) : cutLike [v] xs = [xs.take v.x.length] := by
  simp [cutLike]
theorem inputs1 (v : IoBuf) : inputs [v] = v.x := by simp [inputs]
theorem outRegions1 (v : IoBuf) : outRegions [v] = [(v.out, v.o.length)] := rfl

theorem post_io1 (key nonce : List (BitVec 8)) (v : IoBuf) (hol : v.o.length = v.x.length) :
    v.post (chacha20Encrypt key 1#32 nonce v.x ++ v.o.drop v.x.length) =
      iovecsPost [v] (cutLike [v] (chacha20Encrypt key 1#32 nonce (inputs [v]))) := by
  rw [cut1, inputs1, iovPost1, List.drop_of_length_le (by omega), List.append_nil,
    List.take_of_length_le (by rw [chacha20Encrypt_length'])]

theorem post_io0 (key nonce : List (BitVec 8)) :
    io0.post (chacha20Encrypt key 1#32 nonce io0.x ++ io0.o.drop io0.x.length) =
      iovecsPost [] (cutLike [] (chacha20Encrypt key 1#32 nonce (inputs []))) := by
  show ((0#64) ↦ₛ (chacha20Encrypt key 1#32 nonce [] ++ [])) = emp
  rw [chacha20Encrypt_nil']; rfl

theorem bnd_arg {s : State} {rs : List (BitVec 64 × Nat)} (at_ : ArgAt) (a : BitVec 64)
    (bs : List (BitVec 8)) (h : ∀ ro, at_ = .own ro → 0 < bs.length → UserSpace.Range a bs.length) :
    Bnd (argPre at_ s rs a bs) := by
  cases at_ with
  | own ro => exact Bnd_bytesIn' ro a bs (h ro rfl)
  | inside => exact Bnd_pure _

theorem vs_cases {g : VecG} (h : g.vs.length ≤ 1) : g.vs = [] ∨ ∃ v, g.vs = [v] := by
  rcases hl : g.vs with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨v, rfl⟩
  · rw [hl] at h; simp at h

theorem as_cases {g : VecG} (h : g.as.length ≤ 1) : g.as = [] ∨ ∃ a, g.as = [a] := by
  rcases hl : g.as with _ | ⟨v, _ | ⟨w, ws⟩⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨v, rfl⟩
  · rw [hl] at h; simp at h

end ChachaPoly2GlueOpen

end
end

section
section
/-! # The kernel call of the assembly path (`0x920`–`0x97c`): the AAD registers, `add x5, sp, #0x280`,
`bl chacha20_poly1305_open`, `b` to the tail -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpen

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen.W

theorem ex_post {α : Type} {A B D L F : SepProp} {P : α → SepProp} {m : Memory}
    (h : m ⊨ ((A ∗ B ∗ (∃∗ x, P x) ∗ D) ∗ L) ∗ F) : ∃ x, m ⊨ P x ∗ (A ∗ B ∗ D ∗ L ∗ F) := by
  have h' : m ⊨ (∃∗ x, P x) ∗ (A ∗ B ∗ D ∗ L ∗ F) := Satisfies.of_eq h (by ac_rfl)
  rw [sepExists_sepConj, sat_sepExists] at h'
  exact h'

theorem aad_read {m : Memory} {av : BitVec 64} {a : AadChunk}
    (hrd : Readable m av ([a].flatMap (·.ivecBytes))) (hl : a.bytes.length < 2 ^ 64) :
    m.canRead (av + 0#64) 8 = true ∧ m.canRead (av + 0#64 + 8#64) 8 = true ∧
      m.read64 (av + 0#64) = a.addr ∧ m.read64 (av + 0#64 + 8#64) = BitVec.ofNat 64 a.bytes.length := by
  have hb : [a].flatMap (·.ivecBytes) = leN 8 a.addr.toNat ++ leN 8 a.bytes.length := by
    simp [AadChunk.ivecBytes]
  rw [hb] at hrd
  have e8 : av + 0#64 + 8#64 = av + BitVec.ofNat 64 8 := by rw [BitVec.add_zero]
  have hlen : (leN 8 a.addr.toNat ++ leN 8 a.bytes.length).length = 16 := by
    simp only [List.length_append, leN8_length]
  rw [e8]
  refine ⟨canRead_slice hrd 0 8 (by omega), canRead_slice hrd 8 8 (by omega),
    read64_leN hrd 0 _ (by omega) ?_, read64_leN hrd 8 _ (by omega) ?_⟩
  · rw [List.drop_zero, List.take_left' (leN8_length _)]
  · rw [List.drop_left' (leN8_length _), List.take_of_length_le (by rw [leN8_length]),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]

end ChachaPoly2GlueOpen

end
end

section
section
/-! # The data block of the assembly path: the key and the counter (`str`, `stp`), the nonce
(`bl memmove`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpen

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen.W ProofLib VerifiedLibraries.Musl

theorem bytesIn_true (a : BitVec 64) (bs : List (BitVec 8)) : bytesIn true a bs = (a ↦ᵣ bs) := rfl

theorem mr_split (a b : BitVec 64) (n k t : Nat) (ht : n + k = t) (hlt : t < 2 ^ 64)
    (hb : a + BitVec.ofNat 64 n = b) : memRegion a t = memRegion a n ∗ memRegion b k := by
  subst ht; rw [memRegion_eq a n k hlt, hb]

theorem low160 (sp1 : BitVec 64) :
    memRegion (sp1 - BitVec.ofNat 64 4256) 4256 =
      memRegion (sp1 - BitVec.ofNat 64 4256) 160 ∗ memRegion (sp1 - BitVec.ofNat 64 4096) 4096 :=
  mr_split _ _ 160 4096 4256 rfl (by norm_num) (by bv_omega)

/-! ## `str wzr`, `stp q0, q1`: the counter and the key -/

theorem splice2 {key b : List (BitVec 8)} (hk : key.length = 32) (hb : b.length = 32) :
    splice (splice b 0 (key.take 16)) 16 (key.drop 16) = key := by
  have h1 : (key.take 16).length = 16 := by simp [hk]
  have h2 : (key.drop 16).length = 16 := by simp [hk]
  simp only [splice, List.take_zero, List.nil_append, Nat.zero_add, h1, h2]
  have hd : List.drop (16 + 16) (List.take 16 key ++ List.drop 16 b) = [] :=
    List.drop_eq_nil_of_le (by simp only [List.length_append, List.length_drop, h1, hb]; omega)
  rw [hd, List.append_nil, List.take_append_of_le_length (by rw [h1]), List.take_of_length_le (by rw [h1]),
    List.take_append_drop]

theorem blk_core {m : Memory} {a : BitVec 64} {key : List (BitVec 8)} {X : SepProp}
    (hk : key.length = 32) (hm : m ⊨ memRegion (a + 0x20#64) 4 ∗ (memRegion a 32 ∗ X))
    (w0 w1 : BitVec 128) (hw0 : leBytes 16 w0 = key.take 16) (hw1 : leBytes 16 w1 = key.drop 16) :
    m.canWrite (a + 0x20#64) 4 = true ∧ (m.write32 (a + 0x20#64) 0#32).canWrite a 16 = true ∧
      (m.write32 (a + 0x20#64) 0#32).canWrite (a + 16#64) 16 = true ∧
      ((m.write32 (a + 0x20#64) 0#32).write128 a w0).write128 (a + 16#64) w1 ⊨
        (a ↦ₛ (key ++ zeros 4)) ∗ X := by
  obtain ⟨b4, hb4, h1⟩ := region_bytes (by norm_num) hm
  obtain ⟨cw, h2⟩ := sat_write32_zero h1 hb4
  have h3 : m.write32 (a + 0x20#64) 0#32 ⊨ memRegion a 32 ∗ (((a + 0x20#64) ↦ₛ zeros 4) ∗ X) :=
    Satisfies.of_eq h2 (by ac_rfl)
  obtain ⟨b32, hb32, h4⟩ := region_bytes (by norm_num) h3
  obtain ⟨cw1, h5⟩ := sat_write128 h4 0 (by omega) w0
  have cw2 := (sat_write128 h4 16 (by omega) w1).1
  rw [BitVec.add_zero] at cw1 h5
  have hl : 16 + (leBytes 16 w1).length ≤ (splice b32 0 (leBytes 16 w0)).length := by
    rw [splice_length _ _ _ (by rw [leBytes_length]; omega), leBytes_length]; omega
  obtain ⟨-, h6⟩ := sat_write128 h5 16 hl w1
  rw [hw0, hw1, splice2 hk hb32] at h6
  refine ⟨cw, cw1, cw2, ?_⟩
  rw [pointsToBytes_append, hk]
  exact Satisfies.of_eq h6 (by ac_rfl)

/-! ## `bl memmove`: the nonce -/

theorem out_split (out : BitVec 64) (o : List (BitVec 8)) (j n : Nat) (h : j + n ≤ o.length) :
    (out ↦ₛ o) = ((out + BitVec.ofNat 64 j) ↦ₛ (o.drop j).take n) ∗
      ((out ↦ₛ o.take j) ∗ ((out + BitVec.ofNat 64 (j + n)) ↦ₛ o.drop (j + n))) := by
  rw [pointsToBytes_split out o j (by omega),
    pointsToBytes_split (out + BitVec.ofNat 64 j) (o.drop j) n (by simp; omega),
    add_add_ofNat, List.drop_drop]
  ac_rfl

end ChachaPoly2GlueOpen

end
end

section
section
/-! # The code of `chacha20_poly1305_sealv` (text offsets `0xe8`–`0x794`), its fetches, and the
instruction shapes the framework lacks -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSeal

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPoly2GlueOpen.W

/-- The words at text offsets `0xe8`–`0x794` (unrelocated). -/
def SW : List (BitVec 32) :=
  [0xa9ba7bfd#32, 0xd10d83e9#32, 0xa9016ffc#32, 0x910003fd#32, 0xa90267fa#32, 0xa9035ff8#32, 0xa90457f6#32, 0xa9054ff4#32, 0x927ae53f#32, 0xf9403bb9#32, 0xeb19009f#32, 0x54000102#32, 0x90000003#32, 0x91000063#32, 0x528003c0#32, 0x2a1f03e1#32, 0x52800ce2#32, 0x52800f84#32, 0x1400001d#32, 0xf10030ff#32, 0x540002a1#32, 0xa94653b3#32, 0xb4000462#32, 0x8b020449#32, 0xaa1f03e8#32, 0x9100402a#32, 0xd37df129#32, 0xf841854b#32, 0xf1006129#32, 0x8b080168#32, 0x54ffffa1#32, 0xb27a7fe9#32, 0xeb09011f#32, 0x540003c3#32, 0x90000003#32, 0x91000063#32, 0x528003c0#32, 0x2a1f03e1#32, 0x52800ea2#32, 0x52801184#32, 0x14000007#32, 0x90000003#32, 0x91000063#32, 0x528003c0#32, 0x2a1f03e1#32, 0x52800f22#32, 0x52801004#32, 0x94000000#32, 0x2a1f03e0#32, 0x910003bf#32, 0xa9454ff4#32, 0xa94457f6#32, 0xa9435ff8#32, 0xa94267fa#32, 0xa9416ffc#32, 0xa8c67bfd#32, 0xd65f03c0#32, 0xaa0203f7#32, 0xaa0103f6#32, 0xf1000a9f#32, 0xa9060fe5#32, 0x54000123#32, 0x1400003a#32, 0xaa0103f6#32, 0xaa0203f7#32, 0xf100085f#32, 0xa9060fe5#32, 0x540006a8#32, 0xf100069f#32, 0x54000668#32, 0xad400400#32, 0x9109c3e8#32, 0xaa0003f5#32, 0x91009100#32, 0xaa0603e1#32, 0x52800182#32, 0xb90293ff#32, 0xaa0603fb#32, 0xad1387e0#32, 0x94000000#32, 0xaa1703f8#32, 0xf1000aff#32, 0x54000943#32, 0xf9400ac8#32, 0xaa1903fc#32, 0xd346fd17#32, 0xf2401519#32, 0x110006e5#32, 0x54001e40#32, 0x6f00e400#32, 0x9101c3e0#32, 0x9101c3e1#32, 0x52800802#32, 0xaa1503e3#32, 0xaa1b03e4#32, 0xf9002ff8#32, 0x5280081a#32, 0x9101c3f8#32, 0xad0383e0#32, 0xad0483e0#32, 0x94000000#32, 0xaa1f03e8#32, 0xcb190349#32, 0x8b19030a#32, 0xf94016cb#32, 0xeb0b011f#32, 0x54000162#32, 0xa941aecc#32, 0x3868694d#32, 0x3868696b#32, 0x4a0b01ab#32, 0x3828698b#32, 0x91000508#32, 0x8b08032b#32, 0xf101017f#32, 0x54fffea1#32, 0xaa0903e8#32, 0xf9402ff8#32, 0x11000ae5#32, 0x140000d4#32, 0x6f00e400#32, 0xaa0003e3#32, 0x910c03e0#32, 0x910c03e1#32, 0x52800402#32, 0xaa0603e4#32, 0x2a1f03e5#32, 0xf9002fe3#32, 0xaa0603f8#32, 0xad1803e0#32, 0x94000000#32, 0x9101c3e0#32, 0x910c03e1#32, 0x94000000#32, 0xb40003d4#32, 0x8b141274#32, 0xaa1f03f5#32, 0xa9400a61#32, 0x9101c3e0#32, 0x94000000#32, 0xf9400668#32, 0x91004273#32, 0xeb14027f#32, 0x8b150115#32, 0x54ffff21#32, 0xf2400ea8#32, 0x540000e0#32, 0x52800209#32, 0x90000001#32, 0x91000021#32, 0xcb080122#32, 0x9101c3e0#32, 0x94000000#32, 0xaa1803e4#32, 0xb50001b7#32, 0x14000017#32, 0xf90157ff#32, 0xf90153ff#32, 0xb4001798#32, 0xa94006c0#32, 0xf9400ac2#32, 0xb40017b4#32, 0xa9401263#32, 0x140000bd#32, 0xaa1f03f5#32, 0xaa1803e4#32, 0xb4000197#32, 0x52800308#32, 0x928000e9#32, 0x9b0826e9#32, 0x52800028#32, 0xcb170108#32, 0xf8696aca#32, 0xb500022a#32, 0x91000508#32, 0xd1006129#32, 0xf100051f#32, 0x54ffff61#32, 0xf9402fe3#32, 0xaa1f03e0#32, 0xaa1f03e1#32, 0xaa1f03e2#32, 0x52800025#32, 0x94000000#32, 0x9101c3e0#32, 0xaa1f03e1#32, 0xaa1f03e2#32, 0x94000000#32, 0xaa1f03f3#32, 0x140000da#32, 0xa94062c9#32, 0xf9400ada#32, 0xf9002be9#32, 0xb4001928#32, 0xf90013f9#32, 0xaa1f03f7#32, 0xcb0803e9#32, 0x910062d9#32, 0x52800036#32, 0xf90023e4#32, 0x14000007#32, 0xa942dff6#32, 0xf9401ffa#32, 0xf94023e4#32, 0xaa1403e9#32, 0xaa1303f9#32, 0xb4001b54#32, 0xf27ae75b#32, 0xf90027e9#32, 0x54000240#32, 0xa9450ff3#32, 0xaa1803e1#32, 0xaa1b03e2#32, 0x2a1603e5#32, 0xaa1303e0#32, 0x94000000#32, 0x9101c3e0#32, 0xaa1303e1#32, 0xaa1b03e2#32, 0x94000000#32, 0xf94027e9#32, 0x8b5a1ad6#32, 0x8b170377#32, 0x8b1b0318#32, 0x8b1b027c#32, 0x9240175a#32, 0x14000002#32, 0xf9402bfc#32, 0x5280080e#32, 0x910c03ef#32, 0xb400065a#32, 0x2a1f03e8#32, 0xaa1f03ed#32, 0xaa1903f3#32, 0xaa0903f4#32, 0xaa1a03f1#32, 0x390d03ff#32, 0xaa1103e9#32, 0x2a0803ec#32, 0xb4000111#32, 0x8b0d01e8#32, 0xaa0903ea#32, 0x3840170b#32, 0xf100054a#32, 0x3800150b#32, 0x54ffffa1#32, 0x394d03ec#32, 0x0b090188#32, 0x390d03e8#32, 0xb4000d54#32, 0xa9406270#32, 0x12001d0a#32, 0xf9400a71#32, 0x7101055f#32, 0x91006273#32, 0xd1000694#32, 0x540003c2#32, 0x92401d0d#32, 0xcb0d01cb#32, 0xeb0b022a#32, 0x54fffd29#32, 0x12001d08#32, 0x7101011f#32, 0x54000140#32, 0x0b090188#32, 0xaa1803e9#32, 0x92401d08#32, 0x3840152c#32, 0x382869ec#32, 0x91000508#32, 0xf101011f#32, 0x54ffff81#32, 0x394d03e8#32, 0x0b0b0108#32, 0x8b0b0210#32, 0x8b0b0318#32, 0x390d03e8#32, 0xf9002bf0#32, 0xf9001fea#32, 0x14000009#32, 0xa940eb38#32, 0x91006333#32, 0xf9400328#32, 0xd1000534#32, 0xf9002be8#32, 0x17ffffae#32, 0xf9001ff1#32, 0xf9002bf0#32, 0x92401d1b#32, 0xf9402fe3#32, 0xf94023e4#32, 0x910b03e0#32, 0x910c03e1#32, 0xaa1b03e2#32, 0x2a1603e5#32, 0x94000000#32, 0x9101c3e0#32, 0x910b03e1#32, 0xaa1b03e2#32, 0x94000000#32, 0xaa1603e8#32, 0x394d03f6#32, 0xf10106df#32, 0x54000f62#32, 0x8b5b1908#32, 0x8b1b02f7#32, 0xf94027e9#32, 0x910b03fb#32, 0xf9015bfc#32, 0xa902dfe8#32, 0x91004337#32, 0x910ac3e8#32, 0xeb1a02df#32, 0x9a9a32dc#32, 0xb40000fc#32, 0xf9400100#32, 0xaa1b03e1#32, 0xaa1c03e2#32, 0xaa0903fa#32, 0x94000000#32, 0xaa1a03e9#32, 0xeb1c02d6#32, 0x54fff0e0#32, 0xb4000ce9#32, 0xf84186fa#32, 0xaa1903e8#32, 0x91006339#32, 0x8b1c037b#32, 0xd1000529#32, 0x17ffffef#32, 0xaa1f03e8#32, 0xf94016c9#32, 0xaa1c03f9#32, 0xeb080122#32, 0x54000109#32, 0xa941aac9#32, 0xaa1503e3#32, 0xaa1b03e4#32, 0x8b080120#32, 0x8b080141#32, 0x94000000#32, 0xf94016c9#32, 0xf9400ec8#32, 0xf90157e9#32, 0xf90153e8#32, 0xb5ffe8d8#32, 0xaa1f03e1#32, 0xaa1f03e0#32, 0xaa1f03e2#32, 0xb5ffe8b4#32, 0xaa1f03e3#32, 0xaa1f03e4#32, 0x9109c3e5#32, 0x94000000#32, 0x1400003a#32, 0x12001d09#32, 0x7101053f#32, 0x540008a2#32, 0x92401d18#32, 0xf9402fe3#32, 0xf94023e4#32, 0x910b03e0#32, 0x910c03e1#32, 0xaa1803e2#32, 0x2a1603e5#32, 0x910b03f6#32, 0x94000000#32, 0x9101c3e0#32, 0x910b03e1#32, 0xaa1803e2#32, 0x94000000#32, 0xf9015ffc#32, 0xf94027fc#32, 0x8b1802f3#32, 0x91004334#32, 0x910ae3e8#32, 0xeb1a031f#32, 0x9a9a3317#32, 0xb40000b7#32, 0xf9400100#32, 0xaa1603e1#32, 0xaa1703e2#32, 0x94000000#32, 0xeb170318#32, 0x54000100#32, 0xb400053c#32, 0xf841869a#32, 0xaa1903e8#32, 0x91006339#32, 0x8b1702d6#32, 0xd100079c#32, 0x17fffff1#32, 0xf94013f9#32, 0x1400000e#32, 0xaa1f03f7#32, 0x52800036#32, 0xa9450ff3#32, 0xaa1803e1#32, 0xaa1a03e2#32, 0x2a1603e5#32, 0xaa1303e0#32, 0x94000000#32, 0x9101c3e0#32, 0xaa1303e1#32, 0xaa1a03e2#32, 0x94000000#32, 0x8b170353#32, 0x9101c3e0#32, 0x9109c3e1#32, 0xaa1303e2#32, 0xaa1503e3#32, 0x94000000#32, 0xa94603e8#32, 0xf100473f#32, 0x54000182#32, 0xb40000d9#32, 0x9109c3e1#32, 0xaa1903e2#32, 0xaa0803f3#32, 0x94000000#32, 0xaa1303e8#32, 0x52800020#32, 0xf9000119#32, 0x17fffe8a#32, 0xf94013f9#32, 0x17ffffe3#32, 0x94000000#32]

theorem ssl : Slice 0xe8 SW := by
  unfold Slice SW
  decide +kernel

theorem SW_length : SW.length = 427 := by unfold SW; rfl

/-- Fetch of an unrelocated instruction of the function at text offset `off`. -/
theorem sfw {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl)
    {m : Memory} (off : Nat) (ins : Instr)
    (hd : (SW[(off - 0xe8) / 4]?).bind decode = some ins := by decide +kernel)
    (hoff : off % 4 = 0 ∧ 0xe8 ≤ off ∧ off < 0x794 := by decide)
    (hr : bsslAeadText.relocAt? off = none := by decide +kernel) :
    (P pl ex).CodeLoaded m → (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  intro hC
  have hk : (off - 0xe8) / 4 < SW.length := by rw [SW_length]; omega
  have hw : SW[(off - 0xe8) / 4]? = some SW[(off - 0xe8) / 4] := List.getElem?_eq_getElem hk
  rw [hw] at hd
  exact fetch_slice hP hC ssl ((off - 0xe8) / 4) off hw ⟨by omega, hoff.1, by omega⟩ hr hd

section
variable {pl : Placement} {ex : String → Option (State → State)}

theorem wordAt_SW (off : Nat) (hoff : off % 4 = 0 ∧ 0xe8 ≤ off ∧ off < 0x794 := by decide) :
    bsslAeadText.wordAt off = SW.getD ((off - 0xe8) / 4) 0#32 := by
  have hl : (off - 0xe8) / 4 < SW.length := by rw [SW_length]; omega
  have := wordAt_of_slice ssl ((off - 0xe8) / 4) hl
  rw [show 0xe8 + 4 * ((off - 0xe8) / 4) = off by omega] at this
  rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; rfl

/-- `bl memmove` at `0x224` (the nonce) or `0x774` (the tag). -/
theorem sf_memmove (hP : bsslAeadLib.Placeable pl) {m : Memory} (off : Nat)
    (hoff : off = 0x224 ∨ off = 0x774) :
    (P pl ex).CodeLoaded m → (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (.bl (pl.ρ "memmove" - (pl.base + BitVec.ofNat 64 off))) := by
  intro hC
  rcases hoff with rfl | rfl
  · have hr : bsslAeadText.relocAt? 0x224 = some ⟨0x224, .call26, "memmove", 0, false⟩ := by
      decide +kernel
    rw [fetch_bl hP hC hr rfl (by decide +kernel) (by decide +kernel) (by rw [wordAt_SW 0x224]; rfl),
      target_extern rfl rfl (by decide +kernel)]
  · have hr : bsslAeadText.relocAt? 0x774 = some ⟨0x774, .call26, "memmove", 0, false⟩ := by
      decide +kernel
    rw [fetch_bl hP hC hr rfl (by decide +kernel) (by decide +kernel) (by rw [wordAt_SW 0x774]; rfl),
      target_extern rfl rfl (by decide +kernel)]

/-- `bl CRYPTO_chacha_20` at `0x278` (the keystream block) or `0x638` (the extra input's rest). -/
theorem sf_chacha (hP : bsslAeadLib.Placeable pl) {m : Memory} (off : Nat)
    (hoff : off = 0x278 ∨ off = 0x638) :
    (P pl ex).CodeLoaded m → (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (.bl (pl.base + BitVec.ofNat 64 4496 - (pl.base + BitVec.ofNat 64 off))) := by
  intro hC
  rcases hoff with rfl | rfl
  · have hr : bsslAeadText.relocAt? 0x278 = some ⟨0x278, .call26, "CRYPTO_chacha_20", 0, false⟩ := by
      decide +kernel
    rw [fetch_bl hP hC hr rfl (by decide +kernel) (by decide +kernel) (by rw [wordAt_SW 0x278]; rfl),
      target_symbol (o := 4496) rfl rfl (by decide +kernel)]
  · have hr : bsslAeadText.relocAt? 0x638 = some ⟨0x638, .call26, "CRYPTO_chacha_20", 0, false⟩ := by
      decide +kernel
    rw [fetch_bl hP hC hr rfl (by decide +kernel) (by decide +kernel) (by rw [wordAt_SW 0x638]; rfl),
      target_symbol (o := 4496) rfl rfl (by decide +kernel)]

/-- `bl chacha20_poly1305_seal` at `0x66c`. -/
theorem sf_kernel (hP : bsslAeadLib.Placeable pl) {m : Memory} :
    (P pl ex).CodeLoaded m → (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x66c) =
      some (.bl (pl.base + BitVec.ofNat 64 12224 - (pl.base + BitVec.ofNat 64 0x66c))) := by
  intro hC
  have hr : bsslAeadText.relocAt? 0x66c = some ⟨0x66c, .call26, "chacha20_poly1305_seal", 0, false⟩ := by
    decide +kernel
  rw [fetch_bl hP hC hr rfl (by decide +kernel) (by decide +kernel) (by rw [wordAt_SW 0x66c]; rfl),
    target_symbol (o := 12224) rfl rfl (by decide +kernel)]

/-- `bl ERR_put_error` at `0x1a4`. -/
theorem sf_puterr (hP : bsslAeadLib.Placeable pl) {m : Memory} :
    (P pl ex).CodeLoaded m → (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x1a4) =
      some (.bl (pl.base + BitVec.ofNat 64 5308 - (pl.base + BitVec.ofNat 64 0x1a4))) := by
  intro hC
  have hr : bsslAeadText.relocAt? 0x1a4 = some ⟨0x1a4, .call26, "ERR_put_error", 0, false⟩ := by
    decide +kernel
  rw [fetch_bl hP hC hr rfl (by decide +kernel) (by decide +kernel) (by rw [wordAt_SW 0x1a4]; rfl),
    target_symbol (o := 5308) rfl rfl (by decide +kernel)]

/-- `adrp x3, file; add x3, x3, :lo12:file` at `off` (the three error sites). -/
theorem sf_adrp {cpu : V2.Cpu} (hP : bsslAeadLib.Placeable pl) (off : Nat)
    (hoff : off = 0x118 ∨ off = 0x170 ∨ off = 0x18c)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (h : ∀ x : BitVec 64, Run cpu pl ex (mkS s0 (pl.base + BitVec.ofNat 64 (off + 8)) (upd r 3#5 x) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  intro hC
  have hr : bsslAeadText.relocAt? off =
      some ⟨off, .adrpHi21, "crypto_cipher_e_chacha20poly1305_cc:.rodata.str1.1+0x0", 0, false⟩ := by
    rcases hoff with rfl | rfl | rfl <;> decide +kernel
  have hr2 : bsslAeadText.relocAt? (off + 4) =
      some ⟨off + 4, .addLo12, "crypto_cipher_e_chacha20poly1305_cc:.rodata.str1.1+0x0", 0, false⟩ := by
    rcases hoff with rfl | rfl | rfl <;> decide +kernel
  have hg : bsslAeadText.relaxableAt off = true := by
    rcases hoff with rfl | rfl | rfl <;> decide +kernel
  have h4 : off % 4 = 0 ∧ 0xe8 ≤ off ∧ off < 0x794 := by
    rcases hoff with rfl | rfl | rfl <;> decide
  have h4' : (off + 4) % 4 = 0 ∧ 0xe8 ≤ off + 4 ∧ off + 4 < 0x794 := by
    rcases hoff with rfl | rfl | rfl <;> decide
  exact adrp_add hP hr hr2 hg (wordAt_SW off h4) (wordAt_SW (off + 4) h4')
    (by rcases hoff with rfl | rfl | rfl <;> decide +kernel) hrun hC (h _ (by exact hC))

end

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_ldr64_post (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n) 8 = true) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr t) (.PostIndex (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r n (r n + off)) t (m.read64 (r n))) sp ps m v := by
  simp [execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_ands_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .ANDS (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n &&& mask))
        sp { n := (r n &&& mask).msb, z := (r n &&& mask) == 0#64, c := false, v := false } m v := by
  simp [execInstWithSvc, execLogicalImm, evalLogical, State.readReg, State.writeReg, hd, hn]

theorem ex_add_imm32 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W32 .ADD (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32 + imm.zeroExtend 32).zeroExtend 64))
        sp ps m v := by
  simp [execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg, hd, State.readReg32,
    AddWithCarry32, mkS_readGpr, hn]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
  have := imm.isLt
  omega

theorem ex_lsr6 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 6 63) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n >>> 6)) sp ps m v := by
  rw [ex_bitfield _ _ _ hd hn]
  have e : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
  simp [evalBitfield, e]

theorem ex_eor32 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .EOR (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((r n ^^^ r k).truncate 32 |>.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal, shift32,
    State.readReg32, hd, hn, hk]

theorem ex_subs_reg (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUBS (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - r k)) sp (AddWithCarry64 (r n) (~~~(r k)) true).2 m v := by
  simp [execInstWithSvc, execAddSubShift, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64,
    awc_sub, hd, hn, hk]

theorem ex_movi0 :
    execInstWithSvc svc (.simdImmShift true true 0x0#4 0x0#3 0x1c#5 0x00#5 0x00#5)
        (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m (upd v 0#5 0#128) := by
  rw [← mkS_advancePC, ← mkS_writeV]; rfl

end exec

end ChachaPoly2GlueSeal

end
end

section
section
/-! # The prologue (`0xe8`–`0x108`) and the epilogue (`0x1ac`–`0x1c8`) of `chacha20_poly1305_sealv`

As `chacha20_poly1305_openv_detached`'s: `stp x29, x30, [sp, #-0x60]!; sub x9, sp, #0x360; …;
and sp, x9, #~63`, and `mov sp, x29`, six `ldp`, `ret`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSeal

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPoly2GlueOpen.W

theorem sprologue {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    (hal0 : s0.sp &&& 0b1111#64 = 0#64) {X : SepProp}
    (hm : s0.mem ⊨ memRegion (s0.sp + 0xffffffffffffffa0#64) 96 ∗ X) {Q : State → Prop}
    (K : ∀ (r : BitVec 5 → BitVec 64) (m : Memory), r 29#5 = s0.sp + 0xffffffffffffffa0#64 →
      (∀ k : BitVec 5, k ≠ 9#5 → k ≠ 29#5 → r k = s0.regs.regs k) →
      m ⊨ Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ X →
      Run cpu pl ex (mkS s0 (pl.base + BitVec.ofNat 64 0x10c) r (sp1Of s0.sp) s0.pstate m s0.vregs.regs) Q) :
    Run cpu pl ex (mkS s0 (pl.base + BitVec.ofNat 64 0xe8) s0.regs.regs s0.sp s0.pstate s0.mem
      s0.vregs.regs) Q := by
  generalize hfp : s0.sp + 0xffffffffffffffa0#64 = fp at hm K
  have halfp : fp &&& 0b1111#64 = 0#64 := by
    rw [← hfp]
    apply BitVec.eq_of_toNat_eq
    have e : (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 := rfl
    rw [BitVec.toNat_and, e, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add]
    have := congrArg BitVec.toNat hal0
    rw [BitVec.toNat_and, e, Nat.and_two_pow_sub_one_eq_mod] at this
    simp only [BitVec.toNat_ofNat] at this ⊢
    omega
  generalize hr0 : s0.regs.regs = r0 at K ⊢
  -- the twelve cells
  have sw : ∀ {A B F : SepProp} {m : Memory}, m ⊨ A ∗ (B ∗ F) → m ⊨ B ∗ (A ∗ F) := fun h => by
    rwa [sepConj_left_comm] at h
  obtain ⟨w0, h⟩ := peel (n := 88) hm (fp + 8#64) rfl (by norm_num)
  obtain ⟨w1, h⟩ := peel (n := 80) (sw h) (fp + 0x10#64) (by bv_omega) (by norm_num)
  obtain ⟨w2, h⟩ := peel (n := 72) (sw h) (fp + 0x10#64 + 8#64) rfl (by norm_num)
  obtain ⟨w3, h⟩ := peel (n := 64) (sw h) (fp + 0x20#64) (by bv_omega) (by norm_num)
  obtain ⟨w4, h⟩ := peel (n := 56) (sw h) (fp + 0x20#64 + 8#64) rfl (by norm_num)
  obtain ⟨w5, h⟩ := peel (n := 48) (sw h) (fp + 0x30#64) (by bv_omega) (by norm_num)
  obtain ⟨w6, h⟩ := peel (n := 40) (sw h) (fp + 0x30#64 + 8#64) rfl (by norm_num)
  obtain ⟨w7, h⟩ := peel (n := 32) (sw h) (fp + 0x40#64) (by bv_omega) (by norm_num)
  obtain ⟨w8, h⟩ := peel (n := 24) (sw h) (fp + 0x40#64 + 8#64) rfl (by norm_num)
  obtain ⟨w9, h⟩ := peel (n := 16) (sw h) (fp + 0x50#64) (by bv_omega) (by norm_num)
  obtain ⟨w10, h⟩ := peel (n := 8) (sw h) (fp + 0x50#64 + 8#64) rfl (by norm_num)
  obtain ⟨w11, h⟩ := region8_cell (sw h)
  -- the stores
  have hw01 := two_write (Satisfies.of_eq h (Q := (fp ↦₆₄ w0) ∗ ((fp + 8#64) ↦₆₄ w1) ∗
    (((fp + 0x10#64) ↦₆₄ w2) ∗ ((fp + 0x10#64 + 8#64) ↦₆₄ w3) ∗ ((fp + 0x20#64) ↦₆₄ w4) ∗
      ((fp + 0x20#64 + 8#64) ↦₆₄ w5) ∗ ((fp + 0x30#64) ↦₆₄ w6) ∗ ((fp + 0x30#64 + 8#64) ↦₆₄ w7) ∗
      ((fp + 0x40#64) ↦₆₄ w8) ∗ ((fp + 0x40#64 + 8#64) ↦₆₄ w9) ∗ ((fp + 0x50#64) ↦₆₄ w10) ∗
      ((fp + 0x50#64 + 8#64) ↦₆₄ w11) ∗ X)) (by ac_rfl)) (r0 29#5) (r0 30#5)
  obtain ⟨c0, c1, h⟩ := hw01
  refine Run.step hrun (sfw hP 0xe8 _) (ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) 0xffffffffffffffa0#64 hal0
    (by rw [hfp]; exact c0) (by rw [hfp]; exact c1)) ?_
  rw [pc4, hfp]
  generalize (s0.mem.write64 fp (r0 29#5)).write64 (fp + 8#64) (r0 30#5) = m1 at h
  refine Run.step hrun (sfw hP 0xec _) (ex_sub_sp 9#5 (by decide) 0x360#12) ?_
  rw [pc4]
  have hw23 := two_write (Satisfies.of_eq h (Q := ((fp + 0x10#64) ↦₆₄ w2) ∗ ((fp + 0x10#64 + 8#64) ↦₆₄ w3) ∗
    ((fp ↦₆₄ r0 29#5) ∗ ((fp + 8#64) ↦₆₄ r0 30#5) ∗ ((fp + 0x20#64) ↦₆₄ w4) ∗
      ((fp + 0x20#64 + 8#64) ↦₆₄ w5) ∗ ((fp + 0x30#64) ↦₆₄ w6) ∗ ((fp + 0x30#64 + 8#64) ↦₆₄ w7) ∗
      ((fp + 0x40#64) ↦₆₄ w8) ∗ ((fp + 0x40#64 + 8#64) ↦₆₄ w9) ∗ ((fp + 0x50#64) ↦₆₄ w10) ∗
      ((fp + 0x50#64 + 8#64) ↦₆₄ w11) ∗ X)) (by ac_rfl)) (r0 28#5) (r0 27#5)
  obtain ⟨c2, c3, h⟩ := hw23
  refine Run.step hrun (sfw hP 0xf0 _) (ex_stp64_sp 28#5 27#5 (by decide) (by decide) 0x10#64 halfp c2 c3) ?_
  rw [pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false]
  generalize (m1.write64 (fp + 0x10#64) (r0 28#5)).write64 (fp + 0x10#64 + 8#64) (r0 27#5) = m2 at h
  refine Run.step hrun (sfw hP 0xf4 _) (ex_add_gpr_sp 29#5 (by decide) 0#12) ?_
  rw [pc4, show (0#12 : BitVec 12).zeroExtend 64 = 0#64 from rfl, BitVec.add_zero]
  have hw45 := two_write (Satisfies.of_eq h (Q := ((fp + 0x20#64) ↦₆₄ w4) ∗ ((fp + 0x20#64 + 8#64) ↦₆₄ w5) ∗
    ((fp ↦₆₄ r0 29#5) ∗ ((fp + 8#64) ↦₆₄ r0 30#5) ∗ ((fp + 0x10#64) ↦₆₄ r0 28#5) ∗
      ((fp + 0x10#64 + 8#64) ↦₆₄ r0 27#5) ∗ ((fp + 0x30#64) ↦₆₄ w6) ∗ ((fp + 0x30#64 + 8#64) ↦₆₄ w7) ∗
      ((fp + 0x40#64) ↦₆₄ w8) ∗ ((fp + 0x40#64 + 8#64) ↦₆₄ w9) ∗ ((fp + 0x50#64) ↦₆₄ w10) ∗
      ((fp + 0x50#64 + 8#64) ↦₆₄ w11) ∗ X)) (by ac_rfl)) (r0 26#5) (r0 25#5)
  obtain ⟨c4, c5, h⟩ := hw45
  refine Run.step hrun (sfw hP 0xf8 _) (ex_stp64_sp 26#5 25#5 (by decide) (by decide) 0x20#64 halfp c4 c5) ?_
  rw [pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false]
  generalize (m2.write64 (fp + 0x20#64) (r0 26#5)).write64 (fp + 0x20#64 + 8#64) (r0 25#5) = m3 at h
  have hw67 := two_write (Satisfies.of_eq h (Q := ((fp + 0x30#64) ↦₆₄ w6) ∗ ((fp + 0x30#64 + 8#64) ↦₆₄ w7) ∗
    ((fp ↦₆₄ r0 29#5) ∗ ((fp + 8#64) ↦₆₄ r0 30#5) ∗ ((fp + 0x10#64) ↦₆₄ r0 28#5) ∗
      ((fp + 0x10#64 + 8#64) ↦₆₄ r0 27#5) ∗ ((fp + 0x20#64) ↦₆₄ r0 26#5) ∗
      ((fp + 0x20#64 + 8#64) ↦₆₄ r0 25#5) ∗
      ((fp + 0x40#64) ↦₆₄ w8) ∗ ((fp + 0x40#64 + 8#64) ↦₆₄ w9) ∗ ((fp + 0x50#64) ↦₆₄ w10) ∗
      ((fp + 0x50#64 + 8#64) ↦₆₄ w11) ∗ X)) (by ac_rfl)) (r0 24#5) (r0 23#5)
  obtain ⟨c6, c7, h⟩ := hw67
  refine Run.step hrun (sfw hP 0xfc _) (ex_stp64_sp 24#5 23#5 (by decide) (by decide) 0x30#64 halfp c6 c7) ?_
  rw [pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false]
  generalize (m3.write64 (fp + 0x30#64) (r0 24#5)).write64 (fp + 0x30#64 + 8#64) (r0 23#5) = m4 at h
  have hw89 := two_write (Satisfies.of_eq h (Q := ((fp + 0x40#64) ↦₆₄ w8) ∗ ((fp + 0x40#64 + 8#64) ↦₆₄ w9) ∗
    ((fp ↦₆₄ r0 29#5) ∗ ((fp + 8#64) ↦₆₄ r0 30#5) ∗ ((fp + 0x10#64) ↦₆₄ r0 28#5) ∗
      ((fp + 0x10#64 + 8#64) ↦₆₄ r0 27#5) ∗ ((fp + 0x20#64) ↦₆₄ r0 26#5) ∗
      ((fp + 0x20#64 + 8#64) ↦₆₄ r0 25#5) ∗ ((fp + 0x30#64) ↦₆₄ r0 24#5) ∗
      ((fp + 0x30#64 + 8#64) ↦₆₄ r0 23#5) ∗ ((fp + 0x50#64) ↦₆₄ w10) ∗
      ((fp + 0x50#64 + 8#64) ↦₆₄ w11) ∗ X)) (by ac_rfl)) (r0 22#5) (r0 21#5)
  obtain ⟨c8, c9, h⟩ := hw89
  refine Run.step hrun (sfw hP 0x100 _) (ex_stp64_sp 22#5 21#5 (by decide) (by decide) 0x40#64 halfp c8 c9) ?_
  rw [pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false]
  generalize (m4.write64 (fp + 0x40#64) (r0 22#5)).write64 (fp + 0x40#64 + 8#64) (r0 21#5) = m5 at h
  have hw1011 := two_write (Satisfies.of_eq h (Q := ((fp + 0x50#64) ↦₆₄ w10) ∗ ((fp + 0x50#64 + 8#64) ↦₆₄ w11) ∗
    ((fp ↦₆₄ r0 29#5) ∗ ((fp + 8#64) ↦₆₄ r0 30#5) ∗ ((fp + 0x10#64) ↦₆₄ r0 28#5) ∗
      ((fp + 0x10#64 + 8#64) ↦₆₄ r0 27#5) ∗ ((fp + 0x20#64) ↦₆₄ r0 26#5) ∗
      ((fp + 0x20#64 + 8#64) ↦₆₄ r0 25#5) ∗ ((fp + 0x30#64) ↦₆₄ r0 24#5) ∗
      ((fp + 0x30#64 + 8#64) ↦₆₄ r0 23#5) ∗ ((fp + 0x40#64) ↦₆₄ r0 22#5) ∗
      ((fp + 0x40#64 + 8#64) ↦₆₄ r0 21#5) ∗ X)) (by ac_rfl)) (r0 20#5) (r0 19#5)
  obtain ⟨c10, c11, h⟩ := hw1011
  refine Run.step hrun (sfw hP 0x104 _) (ex_stp64_sp 20#5 19#5 (by decide) (by decide) 0x50#64 halfp c10 c11) ?_
  rw [pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false]
  generalize (m5.write64 (fp + 0x50#64) (r0 20#5)).write64 (fp + 0x50#64 + 8#64) (r0 19#5) = m6 at h
  refine Run.step hrun (sfw hP 0x108 _) (ex_and_sp 9#5 (by decide) 0xffffffffffffffc0#64) ?_
  rw [pc4]
  have esp : upd (upd r0 9#5 (fp - (0x360#12).zeroExtend 64)) 29#5 fp 9#5 &&& 0xffffffffffffffc0#64 =
      sp1Of s0.sp := by
    simp only [upd_apply, BitVec.reduceEq, if_false, if_true, sp1Of, hfp]
  rw [esp]
  refine K _ _ (by simp) (fun k h9 h29 => by simp [upd_apply, h9, h29]) ?_
  unfold Saves
  exact Satisfies.of_eq h (by ac_rfl)

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

/-- The epilogue at `0x1ac`: `mov sp, x29`, the five `ldp`, `ldp x29, x30, [sp], #0x60`, `ret`. -/
theorem sepi (hP : bsslAeadLib.Placeable pl) {sb : State} (hrun : sb.status = .Running)
    {r r0 : BitVec 5 → BitVec 64} {sp fp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {X : SepProp} {Q : State → Prop}
    (hfp : r 29#5 = fp) (hal : fp &&& 0b1111#64 = 0#64) (hm : m ⊨ Saves fp r0 ∗ X)
    (hQ : ∀ r' : BitVec 5 → BitVec 64, (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r' k = r0 k) →
      r' 30#5 = r0 30#5 → r' 0#5 = r 0#5 →
      Q (mkS sb (r0 30#5) r' (fp + 0x60#64) ps m v)) :
    Run cpu pl ex (mkS sb (pl.base + BitVec.ofNat 64 0x1ac) r sp ps m v) Q := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := saves_read hm
  refine Run.step hrun (sfw hP 0x1ac _) (ex_mov_sp 29#5 (by decide)) ?_
  rw [pc4, hfp]
  refine Run.step hrun (sfw hP 0x1b0 _) (ex_ldp64_sp 20#5 19#5 (by decide) (by decide) 0x50#64 hal
    c10.2 c11.2) ?_
  rw [pc4, c10.1, c11.1]
  refine Run.step hrun (sfw hP 0x1b4 _) (ex_ldp64_sp 22#5 21#5 (by decide) (by decide) 0x40#64 hal
    c8.2 c9.2) ?_
  rw [pc4, c8.1, c9.1]
  refine Run.step hrun (sfw hP 0x1b8 _) (ex_ldp64_sp 24#5 23#5 (by decide) (by decide) 0x30#64 hal
    c6.2 c7.2) ?_
  rw [pc4, c6.1, c7.1]
  refine Run.step hrun (sfw hP 0x1bc _) (ex_ldp64_sp 26#5 25#5 (by decide) (by decide) 0x20#64 hal
    c4.2 c5.2) ?_
  rw [pc4, c4.1, c5.1]
  refine Run.step hrun (sfw hP 0x1c0 _) (ex_ldp64_sp 28#5 27#5 (by decide) (by decide) 0x10#64 hal
    c2.2 c3.2) ?_
  rw [pc4, c2.1, c3.1]
  refine Run.step hrun (sfw hP 0x1c4 _) (ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) 0x60#64 hal
    c0.2 c1.2) ?_
  rw [pc4, c0.1, c1.1]
  refine Run.step hrun (sfw hP 0x1c8 _) ex_ret ?_
  refine Run.done ?_
  have h30 : upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd r 20#5 (r0 20#5)) 19#5 (r0 19#5))
      22#5 (r0 22#5)) 21#5 (r0 21#5)) 24#5 (r0 24#5)) 23#5 (r0 23#5)) 26#5 (r0 26#5)) 25#5 (r0 25#5))
      28#5 (r0 28#5)) 27#5 (r0 27#5)) 29#5 (r0 29#5)) 30#5 (r0 30#5) 30#5 = r0 30#5 := by
    simp [upd_apply]
  rw [h30]
  refine hQ _ (regs19_29 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (by simp [upd_apply]) (by simp [upd_apply])
    <;> simp [upd_apply]

end

end ChachaPoly2GlueSeal

end
end

section
section
/-! # The resources of `chacha20_poly1305_sealv` between entry and return, and its postcondition
from them -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSeal

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPoly2GlueOpen.W

theorem fr_sealv : fr "chacha20_poly1305_sealv" = 5264 := by decide
theorem fr_seal : fr "chacha20_poly1305_seal" = 80 := by decide
theorem fr_chacha : fr "CRYPTO_chacha_20" = 400 := by decide

/-- The goal of a run of `chacha20_poly1305_sealv` from the entry state `s0`. -/
abbrev SGoal (cpu : V2.Cpu) (env : LibEnv) (x : List (BitVec 8) × Bool × Nat × VecG) (R : SepProp)
    (s0 : State) : State → Prop :=
  Outcome env.pl (gSealvSpec (fr "chacha20_poly1305_sealv") repC cpu env) x R s0

/-- The regions where the seal admits the nonce and the AAD. -/
abbrev sRs (g : VecG) (s0 : State) : List (BitVec 64 × Nat) :=
  g.sealRegions (s0.readReg64 .x3, g.tagBuf.length)

/-- The caller's resources the function owns besides the library state and the frame. -/
def SBody (key : List (BitVec 8)) (roK : Bool) (tl : Nat) (g : VecG) (s0 : State) (av : BitVec 64) :
    SepProp :=
  bytesIn roK (s0.readReg64 .x0) key ∗
    wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 tl] ∗
    arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as ∗
    g.iovecsPreAt s0 ∗ aadPre s0 (sRs g s0) g.as ∗
    (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗ (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗
    argPre g.nonceAt s0 (sRs g s0) (s0.readReg64 .x6) g.nonce

/-- The caller's resources given back in every outcome. -/
def SUPost (key : List (BitVec 8)) (roK : Bool) (tl : Nat) (g : VecG) (s0 : State) (av : BitVec 64) :
    SepProp :=
  bytesIn roK (s0.readReg64 .x0) key ∗
    wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 tl] ∗
    arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as ∗
    aadPost g.as ∗ argPost g.nonceAt (s0.readReg64 .x6) g.nonce

/-- Everything but the saves after the prologue. -/
def SRest (env : LibEnv) (key : List (BitVec 8)) (roK : Bool) (tl : Nat) (g : VecG) (R : SepProp)
    (s0 : State) (av : BitVec 64) (d : Nat) : SepProp :=
  Junk s0.sp (sp1Of s0.sp) d ∗ memRegion (sp1Of s0.sp - BitVec.ofNat 64 4256) 4256 ∗
    memRegion (sp1Of s0.sp) 0x360 ∗
    SBody key roK tl g s0 av ∗ libState repC env g.q ∗ Lent env.pl ∗ R

/-- The pure facts of the precondition. -/
def SPreFacts (key : List (BitVec 8)) (tl : Nat) (g : VecG) (s0 : State) : Prop :=
  key.length = 32 ∧ 1 ≤ tl ∧ tl ≤ 16 ∧ (∀ v ∈ g.vs, v.NoAlias) ∧ g.SealInsideShape ∧ g.Sized ∧
    (s0.readReg64 .x2).toNat = g.vs.length ∧ (s0.readReg64 .x4).toNat = g.tagBuf.length ∧
    g.lenCell.length = 8 ∧ (s0.readReg64 .x7).toNat = g.nonce.length

/-- The address ranges the entry's `within` gives. -/
def SRngs (env : LibEnv) (g : VecG) (s0 : State) : Prop :=
  UserSpace.Range (s0.sp - BitVec.ofNat 64 5264) 5264 ∧
  (0 < g.vs.length → UserSpace.Range (s0.readReg64 .x1) (24 * g.vs.length)) ∧
  (∀ v, g.vs.head? = some v → (0 < v.o.length → UserSpace.Range v.out v.o.length) ∧
     (∀ ro, v.mode = .separate ro → 0 < v.x.length → UserSpace.Range v.inp v.x.length)) ∧
  (∀ v, g.vs[1]? = some v → 0 < v.o.length → UserSpace.Range v.out v.o.length) ∧
  (∀ a, g.as = [a] → ∀ ro, a.at_ = .own ro → 0 < a.bytes.length →
     UserSpace.Range a.addr a.bytes.length) ∧
  (0 < g.tagBuf.length → UserSpace.Range (s0.readReg64 .x3) g.tagBuf.length) ∧
  Bnd (Lent env.pl) ∧ g.as.length < 2 ^ 64

/-! ## The frame -/

/-- The frame of `5264` bytes, cut at the 64-aligned `sp1 = sp0 - 960 - d`. -/
theorem sframe_eq (sp0 sp1 : BitVec 64) (d : Nat) (hd : d ≤ 48)
    (hsp1 : sp1 + BitVec.ofNat 64 (960 + d) = sp0) :
    memRegion (sp0 - BitVec.ofNat 64 5264) 5264 =
      Junk sp0 sp1 d ∗ memRegion (sp1 - BitVec.ofNat 64 4256) 4256 ∗ memRegion sp1 0x360 ∗
        memRegion (sp0 + 0xffffffffffffffa0#64) 96 := by
  rw [frame_eq sp0 sp1 d hd hsp1]
  have e : memRegion sp1 0x360 = memRegion sp1 0x78 ∗ memRegion (sp1 + 0x78#64) 8 ∗
      memRegion (sp1 + 0x80#64) 0x2e0 := by
    rw [show (0x360 : Nat) = 0x78 + (8 + 0x2e0) from rfl, memRegion_eq _ _ _ (by norm_num),
      memRegion_eq _ _ _ (by norm_num), add_add_ofNat]
  rw [e]
  ac_rfl

/-- A region cut in two. -/
theorem mr2 (a : BitVec 64) (n k : Nat) (b : BitVec 64) (hb : a + BitVec.ofNat 64 n = b)
    (hnk : n + k < 2 ^ 64) : memRegion a (n + k) = memRegion a n ∗ memRegion b k := by
  rw [memRegion_eq a n k hnk, hb]

/-- The locals `[sp1, sp1 + 0x360)`: below the cells, the two cells, above them. -/
theorem loc_eq (sp1 : BitVec 64) :
    memRegion sp1 0x360 =
      memRegion sp1 0x60 ∗ memRegion (sp1 + 0x60#64) 8 ∗ memRegion (sp1 + 0x68#64) 8 ∗
        memRegion (sp1 + 0x70#64) 0x2f0 := by
  rw [show (0x360 : Nat) = 0x60 + (8 + (8 + 0x2f0)) from rfl, mr2 sp1 0x60 _ (sp1 + 0x60#64) rfl (by norm_num),
    mr2 (sp1 + 0x60#64) 8 _ (sp1 + 0x68#64) (by bv_omega) (by norm_num),
    mr2 (sp1 + 0x68#64) 8 _ (sp1 + 0x70#64) (by bv_omega) (by norm_num)]

/-- The upper locals `[sp1 + 0x70, sp1 + 0x360)`: the Poly1305 state / keystream area, the data
block, the rest. -/
theorem up_eq (sp1 : BitVec 64) :
    memRegion (sp1 + 0x70#64) 0x2f0 =
      memRegion (sp1 + 0x70#64) 0x200 ∗ memRegion (sp1 + 0x270#64) 0x40 ∗ memRegion (sp1 + 0x2b0#64) 0xb0 := by
  rw [show (0x2f0 : Nat) = 0x200 + (0x40 + 0xb0) from rfl,
    mr2 (sp1 + 0x70#64) 0x200 _ (sp1 + 0x270#64) (by bv_omega) (by norm_num),
    mr2 (sp1 + 0x270#64) 0x40 _ (sp1 + 0x2b0#64) (by bv_omega) (by norm_num)]

/-! ## Pre to post -/

theorem iovAt_pre_post (g : VecG) (s0 : State) (hna : ∀ v ∈ g.vs, v.NoAlias) :
    g.iovecsPreAt s0 ⊢ g.iovecsPostAt (g.vs.map (·.o)) := by
  unfold VecG.iovecsPreAt VecG.iovecsPostAt
  rcases hv : g.vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, vs⟩⟩⟩
  · exact iov_pre_post [] (by simp)
  · exact iov_pre_post [v0] (by rw [← hv]; exact hna)
  · simp only [List.map_cons, List.map_nil]
    by_cases hi : g.in2Inside
    · simp only [hi, if_true]
      have h0 := hna v0 (by rw [hv]; simp)
      refine sepConj_mono ?_ (pure_elim _ _)
      simp only [iovecsPre, List.map_cons, List.map_nil, sepAll]
      exact Entails.trans (pure_elim _ _) (io_pre_post v0 h0)
    · simp only [hi, if_false, Bool.false_eq_true]
      exact iov_pre_post [v0, v1] (by rw [← hv]; exact hna)
  · exact iov_pre_post _ (by rw [← hv]; exact hna)

/-- The caller's resources when an error is pushed before anything is written. -/
theorem sbody_post (key : List (BitVec 8)) (roK : Bool) (tl : Nat) (g : VecG) (s0 : State)
    (av : BitVec 64) (hna : ∀ v ∈ g.vs, v.NoAlias) :
    SBody key roK tl g s0 av ⊢ SUPost key roK tl g s0 av ∗ g.iovecsPostAt (g.vs.map (·.o)) ∗
      (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗ (s0.readReg64 .x5 ↦ₛ g.lenCell) := by
  have h := sepConj_mono (Entails.refl (bytesIn roK (s0.readReg64 .x0) key))
    (sepConj_mono (Entails.refl (wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 tl]))
    (sepConj_mono (Entails.refl (arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as))
    (sepConj_mono (iovAt_pre_post g s0 hna)
    (sepConj_mono (aad_pre_post s0 (sRs g s0) g.as)
    (sepConj_mono (Entails.refl (s0.readReg64 .x3 ↦ₛ g.tagBuf))
    (sepConj_mono (Entails.refl (s0.readReg64 .x5 ↦ₛ g.lenCell))
      (arg_pre_post g.nonceAt s0 (sRs g s0) (s0.readReg64 .x6) g.nonce)))))))
  unfold SBody SUPost
  refine Entails.trans h (Entails.of_eq ?_)
  ac_rfl

/-- The postcondition when an error is pushed before anything is written. -/
theorem spost_some {cpu : V2.Cpu} {env : LibEnv} {key : List (BitVec 8)} {roK : Bool} {tl : Nat}
    {g : VecG} {R : SepProp} {s0 sf : State} {av : BitVec 64} {m : Memory} {c : BitVec 32}
    (hc : sealErrChacha g.tagBuf.length tl g.nonce.length (inputs g.vs).length = some c)
    (h0 : sf.readReg32 .x0 = 0#32) (hav : s0.mem.read64 s0.sp = av)
    (h : m ⊨ SUPost key roK tl g s0 av ∗ g.iovecsPostAt (g.vs.map (·.o)) ∗
      (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗ (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗
      memRegion (s0.sp - BitVec.ofNat 64 5264) 5264 ∗ libPushed repC env g.q c ∗ Lent env.pl ∗ R) :
    m ⊨ (gSealvSpec (fr "chacha20_poly1305_sealv") repC cpu env).post (key, roK, tl, g) s0 sf ∗
      Lent env.pl ∗ R := by
  simp only [gSealvSpec, Spec.allowOomWhen, hc, hav, fr_sealv]
  rw [show frame s0 5264 = memRegion (s0.sp - BitVec.ofNat 64 5264) 5264 from rfl]
  unfold SUPost at h
  exact Satisfies.of_eq (sat_pure_intro h0 h) (by ac_rfl)

/-- The postcondition with the ciphertext in the outputs and the tag at `out_tag`. -/
theorem spost_ok {cpu : V2.Cpu} {env : LibEnv} {key : List (BitVec 8)} {roK : Bool} {tl : Nat}
    {g : VecG} {R : SepProp} {s0 sf : State} {av : BitVec 64} {m : Memory}
    (hc : sealErrChacha g.tagBuf.length tl g.nonce.length (inputs g.vs).length = none)
    (h1 : sf.readReg32 .x0 = 1#32) (hav : s0.mem.read64 s0.sp = av)
    (h : m ⊨ SUPost key roK tl g s0 av ∗
      g.iovecsPostAt (cutLike g.vs (chacha20Encrypt key 1#32 g.nonce (inputs g.vs))) ∗
      (s0.readReg64 .x3 ↦ₛ ((aeadTag key g.nonce (aadOf g.as)
        (chacha20Encrypt key 1#32 g.nonce (inputs g.vs))).take tl ++ g.tagBuf.drop tl)) ∗
      (s0.readReg64 .x5 ↦ₛ leN 8 tl) ∗
      memRegion (s0.sp - BitVec.ofNat 64 5264) 5264 ∗ libState repC env g.q ∗ Lent env.pl ∗ R) :
    m ⊨ (gSealvSpec (fr "chacha20_poly1305_sealv") repC cpu env).post (key, roK, tl, g) s0 sf ∗
      Lent env.pl ∗ R := by
  simp only [gSealvSpec, Spec.allowOomWhen, hc, hav, fr_sealv]
  rw [show frame s0 5264 = memRegion (s0.sp - BitVec.ofNat 64 5264) 5264 from rfl]
  unfold SUPost at h
  exact Satisfies.of_eq (sat_pure_intro h1 h) (by ac_rfl)

theorem serr_none {tl : Nat} {g : VecG} (hroom : tl ≤ g.tagBuf.length) (hnl : g.nonce.length = 12)
    (htot : (inputs g.vs).length < 2 ^ 38 - 64) :
    sealErrChacha g.tagBuf.length tl g.nonce.length (inputs g.vs).length = none := by
  unfold sealErrChacha
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

end ChachaPoly2GlueSeal

end
end

section
section
/-! # The error tail of `chacha20_poly1305_sealv`

`serrTail`: `bl ERR_put_error` at `0x1a4`, `mov w0, wzr`, the epilogue. `serrSeq`: the three error
sites (`adrp x3; add x3; mov w0, #30; mov w1, wzr; mov w2, #reason; mov w4, #line`, then `b 0x1a4` or
falling through to it). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSeal

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPoly2GlueOpen.W

/-- The return through the epilogue, from the `mov sp, x29` at `0x1ac`, with `w0 = w`. -/
theorem sretTo {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable env.pl) {x : List (BitVec 8) × Bool × Nat × VecG} {R : SepProp}
    {s0 sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {sp fp : BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {X : SepProp}
    (hfp : r 29#5 = fp) (hal : fp &&& 0b1111#64 = 0#64) (hspfp : fp + 0x60#64 = s0.sp)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hm : m ⊨ Saves fp s0.regs.regs ∗ X)
    (hpost : ∀ sf : State, sf.readReg64 .x0 = r 0#5 → m ⊨ memRegion fp 96 ∗ X →
      m ⊨ (gSealvSpec (fr "chacha20_poly1305_sealv") repC cpu env).post x s0 sf ∗
        Lent env.pl ∗ R) :
    Run cpu env.pl ex (mkS sb (env.pl.base + BitVec.ofNat 64 0x1ac) r sp ps m v) (SGoal cpu env x R s0) := by
  refine sepi hP hrun hfp hal hm fun r' hk h30 h0 => ?_
  refine outcome_of_done (done_of_mkS hrun rfl hspfp hk hv ?_)
  refine hpost _ ?_ (sat_sep_mono hm (saves_mem fp _))
  simp [State.readReg64, mkS, RegFile.read, h0]

/-- `bl ERR_put_error` at `0x1a4` (error code `c`), `mov w0, wzr`, return. -/
theorem serrTail (he : internalOkAll "ERR_put_error" (putErrorSpec (fr "ERR_put_error") repC))
    {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)} (hE : EnvOk cpu env ex)
    {key : List (BitVec 8)} {roK : Bool} {tl : Nat} {g : VecG} {R : SepProp}
    {s0 sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {sp fp : BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} (c : BitVec 32)
    (hφ : (r 0#5).truncate 32 ≠ 2#32)
    (hpack : ((r 0#5).truncate 32 <<< 24) ||| ((r 2#5).truncate 32 &&& 0xfff#32) = c)
    (hfp : r 29#5 = fp) (hal : sp &&& 0b1111#64 = 0#64) (halfp : fp &&& 0b1111#64 = 0#64)
    (hspfp : fp + 0x60#64 = s0.sp)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (Y : SepProp)
    (hm : m ⊨ libState repC env g.q ∗ memRegion (sp - BitVec.ofNat 64 4256) 4256 ∗ Lent env.pl ∗
      Saves fp s0.regs.regs ∗ Y ∗ R)
    (hfail : (sealErrChacha g.tagBuf.length tl g.nonce.length (inputs g.vs).length).isSome)
    (hpost : ∀ (sf : State) (m' : Memory), sf.readReg64 .x0 = 0#64 →
      m' ⊨ libPushed repC env g.q c ∗ memRegion (sp - BitVec.ofNat 64 4256) 4256 ∗ Lent env.pl ∗
        memRegion fp 96 ∗ Y ∗ R →
      m' ⊨ (gSealvSpec (fr "chacha20_poly1305_sealv") repC cpu env).post (key, roK, tl, g) s0 sf ∗
        Lent env.pl ∗ R) :
    Run cpu env.pl ex (mkS sb (env.pl.base + BitVec.ofNat 64 0x1a4) r sp ps m v)
      (SGoal cpu env (key, roK, tl, g) R s0) := by
  have hP := placeable hE
  have hOk := okAll_at he (off := 5308) (by decide +kernel) hE
  unfold Lent at hm hpost
  refine Run.callGen _ g.q hOk (Saves fp s0.regs.regs ∗ Y ∗ R) hrun (sf_puterr hP) hal ?_ ?_ ?_
  · have hφ' : (mkS sb (env.pl.base + BitVec.ofNat 64 5308)
          (upd r 30#5 (env.pl.base + BitVec.ofNat 64 0x1a4 + 4#64)) sp ps m v).readReg32 .x0 ≠ 2#32 ∨
        (mkS sb (env.pl.base + BitVec.ofNat 64 5308)
          (upd r 30#5 (env.pl.base + BitVec.ofNat 64 0x1a4 + 4#64)) sp ps m v).readReg32 .x2 ≠ 0#32 :=
      Or.inl (by show (r 0#5).truncate 32 ≠ 2#32; exact hφ)
    simp only [withData, putErrorSpec, Spec.allowOomWhen, fr_puterr, frame, stackFrame, mkS_sp]
    exact Satisfies.of_eq (sat_pure_intro hφ' hm) (by ac_rfl)
  · intro sf hA hsf
    refine Run.ofAfter hA ?_
    rw [pc4]
    refine Run.step hA.running (sfw hP 0x1a8 _) (ex_mov_wzr 0#5 (by decide)) ?_
    rw [pc4]
    have hsf' : sf.mem ⊨ ((libPushed repC env g.q c ∗ memRegion (sp - BitVec.ofNat 64 4256) 4256) ∗
        roData env.pl ∗ weakGot env.pl) ∗ (Saves fp s0.regs.regs ∗ Y ∗ R) := by
      have e : packOf (mkS sb (env.pl.base + BitVec.ofNat 64 5308)
          (upd r 30#5 (env.pl.base + BitVec.ofNat 64 0x1a4 + 4#64)) sp ps m v) = c := by
        rw [← hpack]; rfl
      have := hsf
      simp only [withData, putErrorSpec, Spec.allowOomWhen, stackFrame, mkS_sp, e, fr_puterr] at this
      exact this
    refine sretTo hP hA.running (X := (libPushed repC env g.q c ∗ memRegion (sp - BitVec.ofNat 64 4256) 4256 ∗
        roData env.pl ∗ weakGot env.pl) ∗ Y ∗ R) ?_ halfp hspfp ?_ (Satisfies.of_eq hsf' (by ac_rfl)) ?_
    · rw [upd_ne _ _ (by decide), hA.kept 29#5 (by decide) (by decide), hfp]
    · intro k h1 h2; rw [hA.vkept k h1 h2, hv k h1 h2]
    · intro sf' h0 hm'
      refine hpost sf' _ (by rw [h0]; simp) (Satisfies.of_eq hm' (by ac_rfl))
  · intro sf ho hs
    rcases ho with ⟨⟨_, _, h⟩, _⟩ | ⟨_, hp⟩ | ⟨_, _, hx⟩ | ⟨hoom, hm'⟩
    · exact absurd h hs
    · exact (sat_false hp).elim
    · exact (sat_false hx).elim
    · have hq : g.q = none ∧ sf.mem ⊨ Saves fp s0.regs.regs ∗ Y ∗ R := sat_pure_sep.mp hm'
      refine Or.inr (Or.inr (Or.inr ⟨hoom, ?_⟩))
      exact sat_pure_intro ⟨hq.1, hfail⟩ (sat_last hq.2)

/-- An error site from its `adrp` at `off`: `x3` the file name, `w0 = 30`, `w1 = 0`, `w2 = reason`,
`w4 = line`, at `off + 24`. -/
theorem serrSeq {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (off : Nat)
    (hoff : off = 0x118 ∨ off = 0x170 ∨ off = 0x18c) (reason line : BitVec 16)
    (h0 : ∀ m : Memory, (P pl ex).CodeLoaded m → (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (off + 8)) =
      some (.moveWide .W32 .MOVZ (.gpr 0#5) 30#16 0))
    (h1 : ∀ m : Memory, (P pl ex).CodeLoaded m → (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (off + 12)) =
      some (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0))
    (h2 : ∀ m : Memory, (P pl ex).CodeLoaded m → (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (off + 16)) =
      some (.moveWide .W32 .MOVZ (.gpr 2#5) reason 0))
    (h3 : ∀ m : Memory, (P pl ex).CodeLoaded m → (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (off + 20)) =
      some (.moveWide .W32 .MOVZ (.gpr 4#5) line 0))
    {sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    (h : ∀ x3 : BitVec 64, Run cpu pl ex (mkS sb (pl.base + BitVec.ofNat 64 (off + 24))
      (upd (upd (upd (upd (upd r 3#5 x3) 0#5 30#64) 1#5 0#64) 2#5 (reason.zeroExtend 64)) 4#5
        (line.zeroExtend 64)) sp ps m v) Q) :
    Run cpu pl ex (mkS sb (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  refine sf_adrp hP off hoff hrun fun x3 => ?_
  refine Run.step hrun (h0 m) (ex_movz32 0#5 (by decide) 30#16) ?_
  rw [pc4, movz_val]
  refine Run.step hrun (h1 m) (ex_mov_wzr 1#5 (by decide)) ?_
  rw [pc4]
  refine Run.step hrun (h2 m) (ex_movz32 2#5 (by decide) reason) ?_
  rw [pc4, movz_val]
  refine Run.step hrun (h3 m) (ex_movz32 4#5 (by decide) line) ?_
  rw [pc4, movz_val]
  exact h x3

/-- The three early error sites (`b 0x1a4` after the register setup). -/
theorem serrEarly (he : internalOkAll "ERR_put_error" (putErrorSpec (fr "ERR_put_error") repC))
    {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)} (hE : EnvOk cpu env ex)
    {key : List (BitVec 8)} {roK : Bool} {tl : Nat} {g : VecG} {R : SepProp}
    {s0 sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {sp fp : BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} (off : Nat) (c : BitVec 32)
    (hc : (off = 0x118 ∧ c = eBufferTooSmall) ∨ (off = 0x170 ∧ c = eTooLarge) ∨
      (off = 0x18c ∧ c = eUnsupportedNonceSize))
    (hfp : r 29#5 = fp) (hal : sp &&& 0b1111#64 = 0#64) (halfp : fp &&& 0b1111#64 = 0#64)
    (hspfp : fp + 0x60#64 = s0.sp)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (Y : SepProp)
    (hm : m ⊨ libState repC env g.q ∗ memRegion (sp - BitVec.ofNat 64 4256) 4256 ∗ Lent env.pl ∗
      Saves fp s0.regs.regs ∗ Y ∗ R)
    (hfail : (sealErrChacha g.tagBuf.length tl g.nonce.length (inputs g.vs).length).isSome)
    (hpost : ∀ (sf : State) (m' : Memory), sf.readReg64 .x0 = 0#64 →
      m' ⊨ libPushed repC env g.q c ∗ memRegion (sp - BitVec.ofNat 64 4256) 4256 ∗ Lent env.pl ∗
        memRegion fp 96 ∗ Y ∗ R →
      m' ⊨ (gSealvSpec (fr "chacha20_poly1305_sealv") repC cpu env).post (key, roK, tl, g) s0 sf ∗
        Lent env.pl ∗ R) :
    Run cpu env.pl ex (mkS sb (env.pl.base + BitVec.ofNat 64 off) r sp ps m v)
      (SGoal cpu env (key, roK, tl, g) R s0) := by
  have hP := placeable hE
  have fin : ∀ (r' : BitVec 5 → BitVec 64) (reason : BitVec 16), r' 29#5 = fp → r' 0#5 = 30#64 →
      r' 2#5 = reason.zeroExtend 64 → ((30#32 <<< 24) ||| ((reason.zeroExtend 64 : BitVec 64).truncate 32 &&& 0xfff#32)) = c →
      Run cpu env.pl ex (mkS sb (env.pl.base + BitVec.ofNat 64 0x1a4) r' sp ps m v)
        (SGoal cpu env (key, roK, tl, g) R s0) := by
    intro r' reason h29 h0 h2 hpk
    refine serrTail he hE hrun c (by rw [h0]; decide) (by rw [h0, h2]; exact hpk) h29 hal halfp hspfp hv Y
      hm hfail hpost
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine serrSeq hP 0x118 (by simp) 0x67#16 0x7c#16 (fun _ => sfw hP _ _) (fun _ => sfw hP _ _)
      (fun _ => sfw hP _ _) (fun _ => sfw hP _ _) hrun fun x3 => ?_
    refine Run.step hrun (sfw hP (0x118 + 24) (.b 0x74#64)) (ex_b _) ?_
    rw [BitVec.add_assoc]
    exact fin _ 0x67#16 (by simp [upd_apply, hfp]) (by simp [upd_apply]) (by simp [upd_apply]) (by decide)
  · refine serrSeq hP 0x170 (by simp) 0x75#16 0x8c#16 (fun _ => sfw hP _ _) (fun _ => sfw hP _ _)
      (fun _ => sfw hP _ _) (fun _ => sfw hP _ _) hrun fun x3 => ?_
    refine Run.step hrun (sfw hP (0x170 + 24) (.b 0x1c#64)) (ex_b _) ?_
    rw [BitVec.add_assoc]
    exact fin _ 0x75#16 (by simp [upd_apply, hfp]) (by simp [upd_apply]) (by simp [upd_apply]) (by decide)
  · refine serrSeq hP 0x18c (by simp) 0x79#16 0x80#16 (fun _ => sfw hP _ _) (fun _ => sfw hP _ _)
      (fun _ => sfw hP _ _) (fun _ => sfw hP _ _) hrun fun x3 => ?_
    exact fin _ 0x79#16 (by simp [upd_apply, hfp]) (by simp [upd_apply]) (by simp [upd_apply]) (by decide)

end ChachaPoly2GlueSeal

end
end

section
section
/-! # The contract of `CRYPTO_chacha_20` with the nonce read from lent memory (q755)

The statement `ChachaPolyBoringssl.internalOkAll_CRYPTO_chacha_20_v2_nonce_lent` is
`internalOkAll "CRYPTO_chacha_20" (fun _ _ => lentSpec (fr "CRYPTO_chacha_20"))`. -/

set_option autoImplicit false

namespace ChachaPoly2GlueGap

open Arm64 ChachaPolyBoringssl ChachaPolyBoringsslV2

abbrev LentG : Type :=
  IoBuf × Bool × List (BitVec 8) × BitVec 32 × List (BitVec 8) × BitVec 64 × List (BitVec 8) × BitVec 64 ×
    List (BitVec 8)

/-- The statement's contract, verbatim: ghost `(io, roK, key, ctr, nonce, a1, b1, a2, b2)`. -/
def lentSpec (frb : Nat) : Spec LentG where
  pre G s0 :=
    let io := G.1
    let nonce := G.2.2.2.2.1
    let a1 := G.2.2.2.2.2.1
    let b1 := G.2.2.2.2.2.2.1
    let a2 := G.2.2.2.2.2.2.2.1
    let b2 := G.2.2.2.2.2.2.2.2
    ⌜io.NoAlias ∧ G.2.2.1.length = 32 ∧ nonce.length = 12 ∧ io.o.length = io.x.length ∧
        (s0.readReg64 .x2).toNat = io.x.length ∧ s0.readReg32 .x5 = G.2.2.2.1 ∧
        io.inp = s0.readReg64 .x1 ∧ io.out = s0.readReg64 .x0 ∧
        ReadInside s0 (s0.readReg64 .x4) nonce
          [(io.inp, io.x.length), (io.out, io.o.length), (a1, b1.length), (a2, b2.length)]⌝ ∗
      io.pre ∗ bytesIn G.2.1 (s0.readReg64 .x3) G.2.2.1 ∗ (a1 ↦ₛ b1) ∗ (a2 ↦ₛ b2) ∗ frame s0 frb
  post G s0 _ :=
    let io := G.1
    io.post (chacha20Encrypt G.2.2.1 G.2.2.2.1 G.2.2.2.2.1 io.x) ∗ bytesIn G.2.1 (s0.readReg64 .x3) G.2.2.1 ∗
      (G.2.2.2.2.2.1 ↦ₛ G.2.2.2.2.2.2.1) ∗ (G.2.2.2.2.2.2.2.1 ↦ₛ G.2.2.2.2.2.2.2.2) ∗ frame s0 frb

end ChachaPoly2GlueGap

end
end

section
section
/-! # The context of the run, the early errors, `memmove`, and the common tail (`0x758`): the tag
to `out_tag`, `tl` to `*out_tag_len`, return 1 -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSeal

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPoly2GlueOpen.W
open ProofLib VerifiedLibraries.Musl

/-- The sibling contracts. -/
structure SSibs : Prop where
  hk : internalOk "chacha20_poly1305_seal" (fun _ _ => kernelSealSpec (fr "chacha20_poly1305_seal"))
  he : internalOkAll "ERR_put_error" (putErrorSpec (fr "ERR_put_error") repC)
  hc : internalOkAll "CRYPTO_chacha_20" (fun _ _ => chacha20Spec (fr "CRYPTO_chacha_20"))
  hl : internalOkAll "CRYPTO_chacha_20" (fun _ _ => ChachaPoly2GlueGap.lentSpec (fr "CRYPTO_chacha_20"))
  hp : ∃ Rep : PolyRep,
    internalOkAll "CRYPTO_poly1305_init" (fun _ _ => polyInitSpec 0 Rep) ∧
    internalOkAll "CRYPTO_poly1305_update" (fun _ _ => polyUpdateSpec (fr "CRYPTO_poly1305_update") Rep) ∧
    internalOkAll "CRYPTO_poly1305_finish" (fun _ _ => polyFinishSpec (fr "CRYPTO_poly1305_finish") Rep)

/-- Some nonce byte lies at the address of a byte of the second input (two iovecs, the second input and the
nonce both inside the first output): the shape the sibling contracts cannot take, the hypothesis of the
published leaf `ChachaPolyBoringssl.internalOk_chacha20_poly1305_sealv_v2_nonce_overlaps_in2` (q750). -/
def NMeets (g : VecG) (s0 : State) : Prop :=
  ∃ w0 w1, g.vs = [w0, w1] ∧ g.in2Inside = true ∧ g.nonceAt = .inside ∧
    ∃ i t, i < g.nonce.length ∧ t < w1.x.length ∧
      s0.readReg64 .x6 + BitVec.ofNat 64 i = w1.inp + BitVec.ofNat 64 t

/-- The facts of the entry that hold throughout. -/
structure SCtx (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State))
    (key : List (BitVec 8)) (tl : Nat) (g : VecG) (s0 : State) (av : BitVec 64) (d : Nat) : Prop where
  hE : EnvOk cpu env ex
  run : s0.status = .Running
  al0 : s0.sp &&& 0b1111#64 = 0#64
  hd : d ≤ 48
  sp1 : sp1Of s0.sp + BitVec.ofNat 64 (960 + d) = s0.sp
  al1 : sp1Of s0.sp &&& 0b1111#64 = 0#64
  pre : SPreFacts key tl g s0
  rng : SRngs env g s0
  av : s0.mem.read64 s0.sp = av
  rd0 : ∀ v, g.vs.head? = some v → Readable s0.mem v.out v.o
  rdT : Readable s0.mem (s0.readReg64 .x3) g.tagBuf

/-- An early error site (`0x118`, `0x170`, `0x18c`) with the resources after the prologue. -/
theorem serrAt (S : SSibs) {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    {key : List (BitVec 8)} {roK : Bool} {tl : Nat} {g : VecG} {R : SepProp} {s0 : State}
    {av : BitVec 64} {d : Nat} (C : SCtx cpu env ex key tl g s0 av d)
    {sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (off : Nat) (c : BitVec 32)
    (hc : (off = 0x118 ∧ c = eBufferTooSmall) ∨ (off = 0x170 ∧ c = eTooLarge) ∨
      (off = 0x18c ∧ c = eUnsupportedNonceSize))
    (hcode : sealErrChacha g.tagBuf.length tl g.nonce.length (inputs g.vs).length = some c)
    (h29 : r 29#5 = s0.sp + 0xffffffffffffffa0#64)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hm : m ⊨ Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ SRest env key roK tl g R s0 av d) :
    Run cpu env.pl ex (mkS sb (env.pl.base + BitVec.ofNat 64 off) r (sp1Of s0.sp) ps m v)
      (SGoal cpu env (key, roK, tl, g) R s0) := by
  refine serrEarly S.he C.hE hrun off c hc h29 C.al1 (fp_al C.al0) (fp_sp _) hv
    (Junk s0.sp (sp1Of s0.sp) d ∗ memRegion (sp1Of s0.sp) 0x360 ∗ SBody key roK tl g s0 av)
    (Satisfies.of_eq hm (by unfold SRest; ac_rfl)) (by rw [hcode]; rfl) ?_
  intro sf m' h0 hm'
  refine spost_some hcode (readReg32_of h0) C.av ?_
  rw [sframe_eq s0.sp (sp1Of s0.sp) d C.hd C.sp1]
  have h1 : m' ⊨ SBody key roK tl g s0 av ∗ (libPushed repC env g.q c ∗
      memRegion (sp1Of s0.sp - BitVec.ofNat 64 4256) 4256 ∗ Lent env.pl ∗
      memRegion (s0.sp + 0xffffffffffffffa0#64) 96 ∗ (Junk s0.sp (sp1Of s0.sp) d ∗
      memRegion (sp1Of s0.sp) 0x360) ∗ R) := Satisfies.of_eq hm' (by ac_rfl)
  have h2 := sat_sep_mono h1 (sbody_post key roK tl g s0 av C.pre.2.2.2.1)
  exact Satisfies.of_eq h2 (by ac_rfl)

/-- `bl memmove` at `off` copying `bs` from `src` (owned or read-only) to `dst`. -/
theorem smemcpy {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    (hE : EnvOk cpu env ex) {sb : State} (hrun : sb.status = .Running)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (hal : sp &&& 0b1111#64 = 0#64)
    {Q : State → Prop} (off : Nat) (hoff : off = 0x224 ∨ off = 0x774) {dst src : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} (hn : bs.length = n) (ro : Bool)
    (h0 : r 0#5 = dst) (h1 : r 1#5 = src) (h2 : r 2#5 = BitVec.ofNat 64 n) (F : SepProp)
    (hm : m ⊨ memRegion dst n ∗ bytesIn ro src bs ∗ memRegion (sp - BitVec.ofNat 64 4096) 4096 ∗ F)
    (K : ∀ sf : State, After r (env.pl.base + BitVec.ofNat 64 off) sp v sf →
      sf.mem ⊨ (dst ↦ₛ bs) ∗ bytesIn ro src bs ∗ memRegion (sp - BitVec.ofNat 64 4096) 4096 ∗ F →
      Run cpu env.pl ex sf Q) :
    Run cpu env.pl ex (mkS sb (env.pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  have hP := placeable hE
  subst hn
  cases ro
  · rw [bytesIn_false] at hm
    refine Run.hook (linkOk hE) extern_memmove cryptoMemcpySpec (dst, src, bs)
      (memmove_hook (hooksOk hE)) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) F hrun
      (sf_memmove hP off hoff) hal ?_ ?_
    · simp only [cryptoMemcpySpec, cExtern, stackAt, externStack, mkS_readGpr, mkS_sp, upd_apply,
        BitVec.reduceEq, if_false]
      rw [sepConj_assoc, sat_pure_sep]
      exact ⟨⟨h0, h1, h2⟩, Satisfies.of_eq hm (by ac_rfl)⟩
    · intro sf hA hsf
      simp only [cryptoMemcpySpec, cExtern, stackAt, externStack] at hsf
      rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at hsf
      refine K sf hA ?_
      rw [bytesIn_false]
      exact Satisfies.of_eq hsf.2 (by ac_rfl)
  · rw [bytesIn_true] at hm
    refine Run.hook (linkOk hE) extern_memmove cryptoMemcpyROSpec (dst, src, bs)
      (memmoveRO_hook (hooksOk hE)) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) F hrun
      (sf_memmove hP off hoff) hal ?_ ?_
    · simp only [cryptoMemcpyROSpec, cExtern, stackAt, externStack, mkS_readGpr, mkS_sp, upd_apply,
        BitVec.reduceEq, if_false]
      rw [sepConj_assoc, sat_pure_sep]
      exact ⟨⟨h0, h1, h2⟩, Satisfies.of_eq hm (by ac_rfl)⟩
    · intro sf hA hsf
      simp only [cryptoMemcpyROSpec, cExtern, stackAt, externStack] at hsf
      rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at hsf
      refine K sf hA ?_
      rw [bytesIn_true]
      exact Satisfies.of_eq hsf.2 (by ac_rfl)

/-- The tag of a successful seal. -/
abbrev sTag (key : List (BitVec 8)) (g : VecG) : List (BitVec 8) :=
  aeadTag key g.nonce (aadOf g.as) (chacha20Encrypt key 1#32 g.nonce (inputs g.vs))

/-- What the tail at `0x758` needs besides the cells, the data block and the saves. -/
def TailRest (env : LibEnv) (key : List (BitVec 8)) (roK : Bool) (tl : Nat) (g : VecG) (R : SepProp)
    (s0 : State) (av : BitVec 64) (d : Nat) : SepProp :=
  Junk s0.sp (sp1Of s0.sp) d ∗ memRegion (sp1Of s0.sp - BitVec.ofNat 64 4256) 160 ∗
    memRegion (sp1Of s0.sp) 0x60 ∗ memRegion (sp1Of s0.sp + 0x70#64) 0x200 ∗
    memRegion (sp1Of s0.sp + 0x2b0#64) 0xb0 ∗ SUPost key roK tl g s0 av ∗
    g.iovecsPostAt (cutLike g.vs (chacha20Encrypt key 1#32 g.nonce (inputs g.vs))) ∗
    libState repC env g.q ∗ Lent env.pl ∗ R

theorem leN8_toNat {w : BitVec 64} {F : SepProp} {m : Memory} {a : BitVec 64}
    (h : m ⊨ (a ↦ₛ leN 8 w.toNat) ∗ F) : m.read64 a = w ∧ m.canRead a 8 = true := by
  rw [← cell_bytes] at h
  exact ⟨(sat64_read h).1, (sat64_read h).2.1⟩

/-- The tail from `0x758` with the tag in the data block and the ciphertext in the outputs. -/
theorem stail {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    {key : List (BitVec 8)} {roK : Bool} {tl : Nat} {g : VecG} {R : SepProp} {s0 : State}
    {av : BitVec 64} {d : Nat} (C : SCtx cpu env ex key tl g s0 av d)
    {sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128}
    (h25 : r 25#5 = BitVec.ofNat 64 tl) (h29 : r 29#5 = s0.sp + 0xffffffffffffffa0#64)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hroom : tl ≤ g.tagBuf.length)
    (hcode : sealErrChacha g.tagBuf.length tl g.nonce.length (inputs g.vs).length = none)
    (rest : List (BitVec 8)) (hrest : rest.length = 48)
    (hm : m ⊨ ((sp1Of s0.sp + 0x60#64) ↦ₛ leN 8 (s0.readReg64 .x5).toNat) ∗
      ((sp1Of s0.sp + 0x68#64) ↦ₛ leN 8 (s0.readReg64 .x3).toNat) ∗
      ((sp1Of s0.sp + 0x270#64) ↦ₛ (sTag key g ++ rest)) ∗
      (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗ (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗
      memRegion (sp1Of s0.sp - BitVec.ofNat 64 4096) 4096 ∗
      Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ TailRest env key roK tl g R s0 av d) :
    Run cpu env.pl ex (mkS sb (env.pl.base + BitVec.ofNat 64 0x758) r (sp1Of s0.sp) ps m v)
      (SGoal cpu env (key, roK, tl, g) R s0) := by
  have hP := placeable C.hE
  obtain ⟨hkey, htl1, htl16, hna, hshape, hsz, hx2, hx4, hlc, hx7⟩ := C.pre
  generalize hsp : sp1Of s0.sp = sp at hm ⊢
  have hal : sp &&& 0b1111#64 = 0#64 := by rw [← hsp]; exact C.al1
  have hal48 := (leN8_toNat hm)
  have h68 := leN8_toNat (Satisfies.of_eq hm (Q := ((sp + 0x68#64) ↦ₛ leN 8 (s0.readReg64 .x3).toNat) ∗
    ((sp + 0x60#64) ↦ₛ leN 8 (s0.readReg64 .x5).toNat) ∗
      ((sp + 0x270#64) ↦ₛ (sTag key g ++ rest)) ∗
      (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗ (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗
      memRegion (sp - BitVec.ofNat 64 4096) 4096 ∗
      Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ TailRest env key roK tl g R s0 av d) (by ac_rfl))
  refine Run.step hrun (sfw hP 0x758 _) (ex_ldp64_sp 8#5 0#5 (by decide) (by decide) 0x60#64 hal
    hal48.2 (by rw [show sp + 0x60#64 + 8#64 = sp + 0x68#64 by bv_omega]; exact h68.2)) ?_
  rw [pc4, hal48.1, show sp + 0x60#64 + 8#64 = sp + 0x68#64 by bv_omega, h68.1]
  refine Run.step hrun (sfw hP 0x75c _) (ex_cmp_imm 25#5 (by decide) 0x11#12) ?_
  rw [pc4]
  have htlb : (BitVec.ofNat 64 tl : BitVec 64).toNat = tl := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine Run.step hrun (sfw hP 0x760 (.bCond .CS 0x30#64)) (ex_bcond _ _) ?_
  have hcs : ConditionHolds .CS (AddWithCarry64 (upd (upd r 8#5 (s0.readReg64 .x5)) 0#5
      (s0.readReg64 .x3) 25#5) (~~~((0x11#12).zeroExtend 64)) true).2 = false := by
    simp only [ConditionHolds, c_eq, upd_apply, BitVec.reduceEq, if_false, h25, htlb]
    simp only [decide_eq_false_iff_not, not_le]
    show tl < 17
    omega
  rw [hcs, pc4]
  simp only [Bool.false_eq_true, if_false]
  refine Run.step hrun (sfw hP 0x764 (.cbz .W64 false (.gpr 25#5) 0x18#64)) (ex_cbz _ (by decide) _) ?_
  have hnz : upd (upd r 8#5 (s0.readReg64 .x5)) 0#5 (s0.readReg64 .x3) 25#5 ≠ 0#64 := by
    simp only [upd_apply, BitVec.reduceEq, if_false, h25]
    intro h; have := congrArg BitVec.toNat h; rw [htlb] at this; simp at this; omega
  rw [if_neg hnz, pc4]
  refine Run.step hrun (sfw hP 0x768 _) (ex_add_gpr_sp 1#5 (by decide) 0x270#12) ?_
  rw [pc4]
  refine Run.step hrun (sfw hP 0x76c _) (ex_mov 2#5 25#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step hrun (sfw hP 0x770 _) (ex_mov 19#5 8#5 (by decide) (by decide)) ?_
  rw [pc4]
  -- `*out_tag_len` as a cell
  obtain ⟨wl, hwl⟩ := bytes8_word g.lenCell hlc
  rw [← hwl, ← pointsTo64_eq_bytes] at hm
  -- split the data block and `out_tag` at `tl`
  have ht16 : (sTag key g).length = 16 := aeadTag_length _ _ _ _
  rw [pointsToBytes_split (sp + 0x270#64) (sTag key g ++ rest) tl (by simp [ht16, hrest]; omega),
    List.take_append_of_le_length (by omega),
    pointsToBytes_split (s0.readReg64 .x3) g.tagBuf tl hroom] at hm
  have hreg := bytes_entails_memRegion (s0.readReg64 .x3) (g.tagBuf.take tl)
  rw [List.length_take_of_le hroom] at hreg
  have hm1 : m ⊨ (s0.readReg64 .x3 ↦ₛ g.tagBuf.take tl) ∗
      (((sp + 0x270#64) ↦ₛ (sTag key g).take tl) ∗ memRegion (sp - BitVec.ofNat 64 4096) 4096 ∗
        (((sp + 0x60#64) ↦ₛ leN 8 (s0.readReg64 .x5).toNat) ∗
        ((sp + 0x68#64) ↦ₛ leN 8 (s0.readReg64 .x3).toNat) ∗
        ((sp + 0x270#64 + BitVec.ofNat 64 tl) ↦ₛ (sTag key g ++ rest).drop tl) ∗
        ((s0.readReg64 .x3 + BitVec.ofNat 64 tl) ↦ₛ g.tagBuf.drop tl) ∗ ((s0.readReg64 .x5) ↦₆₄ wl) ∗
        Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ TailRest env key roK tl g R s0 av d)) :=
    Satisfies.of_eq hm (by ac_rfl)
  have hm2 := sat_sep_mono hm1 hreg
  have e270 : (0x270#12).zeroExtend 64 = (0x270#64 : BitVec 64) := rfl
  refine smemcpy C.hE hrun hal 0x774 (Or.inr rfl) (dst := s0.readReg64 .x3) (src := sp + 0x270#64) (bs := (sTag key g).take tl) (n := tl)
    (by simp [ht16]; omega) false (by simp [upd_apply]) (by simp [upd_apply, e270])
    (by simp [upd_apply, h25]) _
    (by rw [bytesIn_false]; exact hm2) fun sf hA hsf => ?_
  refine Run.ofAfter hA ?_
  rw [pc4]
  have k19 : sf.regs.regs 19#5 = s0.readReg64 .x5 := by
    rw [hA.kept 19#5 (by decide) (by decide)]; simp [upd_apply]
  have k25 : sf.regs.regs 25#5 = BitVec.ofNat 64 tl := by
    rw [hA.kept 25#5 (by decide) (by decide)]; simp [upd_apply, h25]
  have k29 : sf.regs.regs 29#5 = s0.sp + 0xffffffffffffffa0#64 := by
    rw [hA.kept 29#5 (by decide) (by decide)]; simp [upd_apply, h29]
  refine Run.step hA.running (sfw hP 0x778 _) (ex_mov 8#5 19#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step hA.running (sfw hP 0x77c _) (ex_movz32 0#5 (by decide) 1#16) ?_
  rw [pc4]
  -- `str x25, [x8]`: `tl` to `*out_tag_len`
  have hsf2 : sf.mem ⊨ ((s0.readReg64 .x5) ↦₆₄ wl) ∗
      ((s0.readReg64 .x3 ↦ₛ (sTag key g).take tl) ∗ ((sp + 0x270#64) ↦ₛ (sTag key g).take tl) ∗
        memRegion (sp - BitVec.ofNat 64 4096) 4096 ∗
        ((sp + 0x60#64) ↦ₛ leN 8 (s0.readReg64 .x5).toNat) ∗
        ((sp + 0x68#64) ↦ₛ leN 8 (s0.readReg64 .x3).toNat) ∗
        ((sp + 0x270#64 + BitVec.ofNat 64 tl) ↦ₛ (sTag key g ++ rest).drop tl) ∗
        ((s0.readReg64 .x3 + BitVec.ofNat 64 tl) ↦ₛ g.tagBuf.drop tl) ∗
        Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ TailRest env key roK tl g R s0 av d) := by
    rw [bytesIn_false] at hsf
    exact Satisfies.of_eq hsf (by ac_rfl)
  have c5 := sat64_read hsf2
  refine Run.step hA.running (sfw hP 0x780 _) (ex_str64_gpr 25#5 8#5 (by decide) (by decide) 0#64 ?_) ?_
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, k19, BitVec.add_zero]; exact c5.2.2
  rw [pc4]
  have hw := sat64_write hsf2 (BitVec.ofNat 64 tl)
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, k19, k25, BitVec.add_zero]
  refine Run.step hA.running (sfw hP 0x784 (.b 0xfffffffffffffa28#64)) (ex_b _) ?_
  rw [show env.pl.base + BitVec.ofNat 64 (0x780 + 4) + 0xfffffffffffffa28#64 =
    env.pl.base + BitVec.ofNat 64 0x1ac by rw [BitVec.add_assoc]; rfl]
  have hv' : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (sf.vregs.regs k).truncate 64 = (s0.vregs.regs k).truncate 64 := by
    intro k a b; rw [hA.vkept k a b]; exact hv k a b
  generalize sf.mem.write64 (s0.readReg64 .x5) (BitVec.ofNat 64 tl) = mw at hw ⊢
  refine sretTo hP hA.running (X := ((s0.readReg64 .x5) ↦₆₄ BitVec.ofNat 64 tl) ∗
      (s0.readReg64 .x3 ↦ₛ (sTag key g).take tl) ∗ ((sp + 0x270#64) ↦ₛ (sTag key g).take tl) ∗
        memRegion (sp - BitVec.ofNat 64 4096) 4096 ∗
        ((sp + 0x60#64) ↦ₛ leN 8 (s0.readReg64 .x5).toNat) ∗
        ((sp + 0x68#64) ↦ₛ leN 8 (s0.readReg64 .x3).toNat) ∗
        ((sp + 0x270#64 + BitVec.ofNat 64 tl) ↦ₛ (sTag key g ++ rest).drop tl) ∗
        ((s0.readReg64 .x3 + BitVec.ofNat 64 tl) ↦ₛ g.tagBuf.drop tl) ∗
        TailRest env key roK tl g R s0 av d)
    (by simp [k29]) (fp_al C.al0) (fp_sp _) hv' (Satisfies.of_eq hw (by ac_rfl)) ?_
  intro sf' h1 hm'
  have h1' : sf'.readReg32 .x0 = 1#32 := by
    show (sf'.readReg64 .x0).truncate 32 = _
    rw [h1]; simp
  refine spost_ok hcode h1' C.av ?_
  rw [sframe_eq s0.sp (sp1Of s0.sp) d C.hd C.sp1, hsp, loc_eq, up_eq]
  -- the data block, `out_tag`, `*out_tag_len`, the cells, the low stack
  have hl48 : (sTag key g ++ rest).length = 64 := by simp [ht16, hrest]
  have eD : ((sp + 0x270#64) ↦ₛ (sTag key g).take tl) ∗
      ((sp + 0x270#64 + BitVec.ofNat 64 tl) ↦ₛ (sTag key g ++ rest).drop tl) =
      ((sp + 0x270#64) ↦ₛ (sTag key g ++ rest)) := by
    rw [pointsToBytes_split (sp + 0x270#64) (sTag key g ++ rest) tl (by omega),
      List.take_append_of_le_length (by omega)]
  have eT : (s0.readReg64 .x3 ↦ₛ (sTag key g).take tl) ∗
      ((s0.readReg64 .x3 + BitVec.ofNat 64 tl) ↦ₛ g.tagBuf.drop tl) =
      (s0.readReg64 .x3 ↦ₛ ((sTag key g).take tl ++ g.tagBuf.drop tl)) := by
    rw [pointsToBytes_append, List.length_take_of_le (by omega)]
  have eL : ((s0.readReg64 .x5) ↦₆₄ BitVec.ofNat 64 tl) = (s0.readReg64 .x5 ↦ₛ leN 8 tl) := by
    rw [cell_bytes, htlb]
  have m60 := bytes_entails_memRegion (sp + 0x60#64) (leN 8 (s0.readReg64 .x5).toNat)
  have m68 := bytes_entails_memRegion (sp + 0x68#64) (leN 8 (s0.readReg64 .x3).toNat)
  have m270 := bytes_entails_memRegion (sp + 0x270#64) (sTag key g ++ rest)
  rw [leN8_length] at m60 m68
  rw [hl48] at m270
  have hA1 : mw ⊨ ((sp + 0x60#64) ↦ₛ leN 8 (s0.readReg64 .x5).toNat) ∗
      ((sp + 0x68#64) ↦ₛ leN 8 (s0.readReg64 .x3).toNat) ∗ ((sp + 0x270#64) ↦ₛ (sTag key g ++ rest)) ∗
      (memRegion (s0.sp + 0xffffffffffffffa0#64) 96 ∗
        (s0.readReg64 .x3 ↦ₛ ((sTag key g).take tl ++ g.tagBuf.drop tl)) ∗ (s0.readReg64 .x5 ↦ₛ leN 8 tl) ∗
        memRegion (sp - BitVec.ofNat 64 4096) 4096 ∗ TailRest env key roK tl g R s0 av d) := by
    rw [← eD, ← eT, ← eL]
    exact Satisfies.of_eq hm' (by ac_rfl)
  have hA2 := Satisfies.mono (sepConj_mono m60 (sepConj_mono m68 (sepConj_mono m270 (Entails.refl _)))) hA1
  unfold TailRest at hA2
  rw [← hsp, low160 (sp1Of s0.sp)]
  rw [← hsp] at hA2
  exact Satisfies.of_eq hA2 (by ac_rfl)

end ChachaPoly2GlueSeal

end
end

section
section
/-! # The C path of `chacha20_poly1305_sealv`: context, stack cells, memory invariant

The generic pieces (iovec positions `IoS`, the calls, the arrays, `calc_tag_post`'s frame) come from the
`openv_detached` C path (`Solutions.ChachaPoly2GlueOpenC`), imported through `ChachaPoly2GlueSeal.Code`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSealC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPoly2GlueOpenC

/-- `sCPathPre`, copied (the stub cannot be imported). -/
def sCPathPre' (env : LibEnv) (key : List (BitVec 8)) (roK : Bool) (g : VecG) (s0 : State)
    (rs : List (BitVec 64 × Nat)) (s : State) (lenp tagp : BitVec 64) : SepProp :=
  bytesIn roK (s.readReg64 .x0) key ∗
    arraysPre g.roI g.roA (s.readReg64 .x22) (s.readReg64 .x19) g.vs g.as ∗
    iovecsPre g.vs ∗ aadPre s0 rs g.as ∗ argPre g.nonceAt s0 rs (s.readReg64 .x6) g.nonce ∗
    memRegion (s.sp - BitVec.ofNat 64 4256) (4256 + 0x60) ∗
    ((s.sp + 0x60#64) ↦ₛ leN 8 lenp.toNat) ∗ ((s.sp + 0x68#64) ↦ₛ leN 8 tagp.toNat) ∗
    memRegion (s.sp + 0x70#64) 0x2f0 ∗ Lent env.pl

/-- `sCPathPost`, copied. -/
def sCPathPost' (env : LibEnv) (key : List (BitVec 8)) (roK : Bool) (g : VecG) (s : State)
    (lenp tagp : BitVec 64) (rest : List (BitVec 8)) : SepProp :=
  bytesIn roK (s.readReg64 .x0) key ∗
    arraysPre g.roI g.roA (s.readReg64 .x22) (s.readReg64 .x19) g.vs g.as ∗
    iovecsPost g.vs (cutLike g.vs (chacha20Encrypt key 1#32 g.nonce (inputs g.vs))) ∗
    aadPost g.as ∗ argPost g.nonceAt (s.readReg64 .x6) g.nonce ∗
    memRegion (s.sp - BitVec.ofNat 64 4256) (4256 + 0x60) ∗
    ((s.sp + 0x60#64) ↦ₛ leN 8 lenp.toNat) ∗ ((s.sp + 0x68#64) ↦ₛ leN 8 tagp.toNat) ∗
    memRegion (s.sp + 0x70#64) 0x200 ∗
    ((s.sp + 0x270#64) ↦ₛ (aeadTag key g.nonce (aadOf g.as)
      (chacha20Encrypt key 1#32 g.nonce (inputs g.vs)) ++ rest)) ∗
    memRegion (s.sp + 0x2b0#64) 0xb0 ∗ Lent env.pl

/-- The fixed context of the C path. -/
structure Cx where
  env : LibEnv
  key : List (BitVec 8)
  roK : Bool
  g : VecG
  roN : Bool
  sp : BitVec 64
  ka : BitVec 64
  na : BitVec 64
  iv : BitVec 64
  av : BitVec 64
  lenp : BitVec 64
  tagp : BitVec 64
  F : SepProp

namespace Cx

/-- The ciphertext: the encryption of the concatenated inputs. -/
def R (c : Cx) : List (BitVec 8) := chacha20Encrypt c.key 1#32 c.g.nonce (inputs c.g.vs)

/-- The Poly1305 key. -/
def pk (c : Cx) : List (BitVec 8) := poly1305KeyGen c.key c.g.nonce

/-- The AAD. -/
def ad (c : Cx) : List (BitVec 8) := aadOf c.g.as

/-- The AAD with its padding. -/
def A (c : Cx) : List (BitVec 8) := c.ad ++ pad16 c.ad

/-- The plaintext (the concatenated inputs). -/
def ct (c : Cx) : List (BitVec 8) := inputs c.g.vs

/-- What the C path never touches. -/
def Oth (c : Cx) : SepProp :=
  memRegion c.sp 0x20 ∗ ((c.sp + 0x60#64) ↦ₛ leN 8 c.lenp.toNat) ∗ ((c.sp + 0x68#64) ↦ₛ leN 8 c.tagp.toNat) ∗
    memRegion (c.sp + 0x270#64) 64 ∗ memRegion (c.sp + 0x341#64) 31 ∗ c.F

/-- What the C path only reads or lends. -/
def Fix (c : Cx) : SepProp :=
  bytesIn c.roK c.ka c.key ∗ bytesIn c.roN c.na c.g.nonce ∗
    arraysPre c.g.roI c.g.roA c.iv c.av c.g.vs c.g.as ∗ aadPost c.g.as ∗
    memRegion (c.sp - BitVec.ofNat 64 4256) 4256 ∗ Lent c.env.pl ∗ c.Oth

/-- The pure facts of the context. -/
structure Ok (c : Cx) : Prop where
  good : ∀ v ∈ c.g.vs, Good v
  hk : c.key.length = 32
  hn : c.g.nonce.length = 12
  tot : (inputs c.g.vs).length < 2 ^ 38 - 64
  nv : 24 * c.g.vs.length < 2 ^ 64
  nA : 16 * c.g.as.length < 2 ^ 64
  adl : (aadOf c.g.as).length < 2 ^ 64
  al : c.sp &&& 0b1111#64 = 0#64
  own : ∀ a ∈ c.g.as, a.at_ ≠ .inside
  nat : c.g.nonceAt = .own c.roN

end Cx

/-! Names in both `ChachaPoly2GlueOpen` and `ChachaPoly2GlueOpenC`, fixed here. -/

abbrev Sibs := ChachaPoly2GlueOpenC.Sibs

theorem bytesIn_false (a : BitVec 64) (bs : List (BitVec 8)) : bytesIn false a bs = (a ↦ₛ bs) :=
  ChachaPoly2GlueOpenC.bytesIn_false a bs

theorem low_split (sp : BitVec 64) (N : Nat) (hN : N ≤ 4256) :
    memRegion (sp - BitVec.ofNat 64 4256) 4256 =
      memRegion (sp - BitVec.ofNat 64 N) N ∗ memRegion (sp - BitVec.ofNat 64 4256) (4256 - N) :=
  ChachaPoly2GlueOpenC.low_split sp N hN

theorem mr_split (a b : BitVec 64) (n k : Nat) (hb : a + BitVec.ofNat 64 n = b) (h : n + k < 2 ^ 64) :
    memRegion a (n + k) = memRegion a n ∗ memRegion b k :=
  ChachaPoly2GlueOpenC.mr_split a b n k hb h

/-- Fetch of an unrelocated instruction of `chacha20_poly1305_sealv` (`ChachaPoly2GlueSeal.sfw`). -/
theorem fw {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl)
    {m : Memory} (off : Nat) (ins : Instr)
    (hd : (ChachaPoly2GlueSeal.SW[(off - 0xe8) / 4]?).bind decode = some ins := by decide +kernel)
    (hoff : off % 4 = 0 ∧ 0xe8 ≤ off ∧ off < 0x794 := by decide)
    (hr : bsslAeadText.relocAt? off = none := by decide +kernel) :
    (P pl ex).CodeLoaded m → (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins :=
  ChachaPoly2GlueSeal.sfw hP off ins hd hoff hr

/-- The stack cells and buffers. -/
structure Stk where
  c20 : BitVec 64
  c28 : BitVec 64
  c30 : BitVec 64
  c38 : BitVec 64
  c40 : BitVec 64
  c48 : BitVec 64
  c50 : BitVec 64
  c58 : BitVec 64
  st : List (BitVec 8)
  c2b0 : BitVec 64
  c2b8 : BitVec 64
  ob : List (BitVec 8)
  ib : List (BitVec 8)
  cnt : BitVec 8

/-- The lengths of the buffers. -/
def Stk.Ok (k : Stk) : Prop := k.st.length = 512 ∧ k.ob.length = 64 ∧ k.ib.length = 64

/-- The stack cells and buffers of the C path. -/
def StkP (sp : BitVec 64) (k : Stk) : SepProp :=
  ((sp + 0x20#64) ↦₆₄ k.c20) ∗
    ((sp + 0x28#64) ↦₆₄ k.c28) ∗
    ((sp + 0x30#64) ↦₆₄ k.c30) ∗
    ((sp + 0x38#64) ↦₆₄ k.c38) ∗
    ((sp + 0x40#64) ↦₆₄ k.c40) ∗
    ((sp + 0x48#64) ↦₆₄ k.c48) ∗
    ((sp + 0x50#64) ↦₆₄ k.c50) ∗
    ((sp + 0x58#64) ↦₆₄ k.c58) ∗
    ((sp + 0x70#64) ↦ₛ k.st) ∗
    ((sp + 0x2b0#64) ↦₆₄ k.c2b0) ∗
    ((sp + 0x2b8#64) ↦₆₄ k.c2b8) ∗
    ((sp + 0x2c0#64) ↦ₛ k.ob) ∗
    ((sp + 0x300#64) ↦ₛ k.ib) ∗
    ((sp + 0x340#64) ↦ₛ [k.cnt])

/-- `StkP` without `st`. -/
def StkP_st (sp : BitVec 64) (k : Stk) : SepProp :=
  ((sp + 0x20#64) ↦₆₄ k.c20) ∗
    ((sp + 0x28#64) ↦₆₄ k.c28) ∗
    ((sp + 0x30#64) ↦₆₄ k.c30) ∗
    ((sp + 0x38#64) ↦₆₄ k.c38) ∗
    ((sp + 0x40#64) ↦₆₄ k.c40) ∗
    ((sp + 0x48#64) ↦₆₄ k.c48) ∗
    ((sp + 0x50#64) ↦₆₄ k.c50) ∗
    ((sp + 0x58#64) ↦₆₄ k.c58) ∗
    ((sp + 0x2b0#64) ↦₆₄ k.c2b0) ∗
    ((sp + 0x2b8#64) ↦₆₄ k.c2b8) ∗
    ((sp + 0x2c0#64) ↦ₛ k.ob) ∗
    ((sp + 0x300#64) ↦ₛ k.ib) ∗
    ((sp + 0x340#64) ↦ₛ [k.cnt])

theorem StkP_st_eq (sp : BitVec 64) (k : Stk) : StkP sp k = ((sp + 0x70#64) ↦ₛ k.st) ∗ StkP_st sp k := by
  unfold StkP StkP_st; ac_rfl

/-- `StkP` without `ob`. -/
def StkP_ob (sp : BitVec 64) (k : Stk) : SepProp :=
  ((sp + 0x20#64) ↦₆₄ k.c20) ∗
    ((sp + 0x28#64) ↦₆₄ k.c28) ∗
    ((sp + 0x30#64) ↦₆₄ k.c30) ∗
    ((sp + 0x38#64) ↦₆₄ k.c38) ∗
    ((sp + 0x40#64) ↦₆₄ k.c40) ∗
    ((sp + 0x48#64) ↦₆₄ k.c48) ∗
    ((sp + 0x50#64) ↦₆₄ k.c50) ∗
    ((sp + 0x58#64) ↦₆₄ k.c58) ∗
    ((sp + 0x70#64) ↦ₛ k.st) ∗
    ((sp + 0x2b0#64) ↦₆₄ k.c2b0) ∗
    ((sp + 0x2b8#64) ↦₆₄ k.c2b8) ∗
    ((sp + 0x300#64) ↦ₛ k.ib) ∗
    ((sp + 0x340#64) ↦ₛ [k.cnt])

theorem StkP_ob_eq (sp : BitVec 64) (k : Stk) : StkP sp k = ((sp + 0x2c0#64) ↦ₛ k.ob) ∗ StkP_ob sp k := by
  unfold StkP StkP_ob; ac_rfl

/-- `StkP` without `ib`. -/
def StkP_ib (sp : BitVec 64) (k : Stk) : SepProp :=
  ((sp + 0x20#64) ↦₆₄ k.c20) ∗
    ((sp + 0x28#64) ↦₆₄ k.c28) ∗
    ((sp + 0x30#64) ↦₆₄ k.c30) ∗
    ((sp + 0x38#64) ↦₆₄ k.c38) ∗
    ((sp + 0x40#64) ↦₆₄ k.c40) ∗
    ((sp + 0x48#64) ↦₆₄ k.c48) ∗
    ((sp + 0x50#64) ↦₆₄ k.c50) ∗
    ((sp + 0x58#64) ↦₆₄ k.c58) ∗
    ((sp + 0x70#64) ↦ₛ k.st) ∗
    ((sp + 0x2b0#64) ↦₆₄ k.c2b0) ∗
    ((sp + 0x2b8#64) ↦₆₄ k.c2b8) ∗
    ((sp + 0x2c0#64) ↦ₛ k.ob) ∗
    ((sp + 0x340#64) ↦ₛ [k.cnt])

theorem StkP_ib_eq (sp : BitVec 64) (k : Stk) : StkP sp k = ((sp + 0x300#64) ↦ₛ k.ib) ∗ StkP_ib sp k := by
  unfold StkP StkP_ib; ac_rfl

/-- `StkP` without `cnt`. -/
def StkP_cnt (sp : BitVec 64) (k : Stk) : SepProp :=
  ((sp + 0x20#64) ↦₆₄ k.c20) ∗
    ((sp + 0x28#64) ↦₆₄ k.c28) ∗
    ((sp + 0x30#64) ↦₆₄ k.c30) ∗
    ((sp + 0x38#64) ↦₆₄ k.c38) ∗
    ((sp + 0x40#64) ↦₆₄ k.c40) ∗
    ((sp + 0x48#64) ↦₆₄ k.c48) ∗
    ((sp + 0x50#64) ↦₆₄ k.c50) ∗
    ((sp + 0x58#64) ↦₆₄ k.c58) ∗
    ((sp + 0x70#64) ↦ₛ k.st) ∗
    ((sp + 0x2b0#64) ↦₆₄ k.c2b0) ∗
    ((sp + 0x2b8#64) ↦₆₄ k.c2b8) ∗
    ((sp + 0x2c0#64) ↦ₛ k.ob) ∗
    ((sp + 0x300#64) ↦ₛ k.ib)

theorem StkP_cnt_eq (sp : BitVec 64) (k : Stk) : StkP sp k = ((sp + 0x340#64) ↦ₛ [k.cnt]) ∗ StkP_cnt sp k := by
  unfold StkP StkP_cnt; ac_rfl

/-- `StkP` without `c20`. -/
def StkP_c20 (sp : BitVec 64) (k : Stk) : SepProp :=
  ((sp + 0x28#64) ↦₆₄ k.c28) ∗
    ((sp + 0x30#64) ↦₆₄ k.c30) ∗
    ((sp + 0x38#64) ↦₆₄ k.c38) ∗
    ((sp + 0x40#64) ↦₆₄ k.c40) ∗
    ((sp + 0x48#64) ↦₆₄ k.c48) ∗
    ((sp + 0x50#64) ↦₆₄ k.c50) ∗
    ((sp + 0x58#64) ↦₆₄ k.c58) ∗
    ((sp + 0x70#64) ↦ₛ k.st) ∗
    ((sp + 0x2b0#64) ↦₆₄ k.c2b0) ∗
    ((sp + 0x2b8#64) ↦₆₄ k.c2b8) ∗
    ((sp + 0x2c0#64) ↦ₛ k.ob) ∗
    ((sp + 0x300#64) ↦ₛ k.ib) ∗
    ((sp + 0x340#64) ↦ₛ [k.cnt])

theorem StkP_c20_eq (sp : BitVec 64) (k : Stk) : StkP sp k = ((sp + 0x20#64) ↦₆₄ k.c20) ∗ StkP_c20 sp k := by
  unfold StkP StkP_c20; ac_rfl

/-- `StkP` without `c28`. -/
def StkP_c28 (sp : BitVec 64) (k : Stk) : SepProp :=
  ((sp + 0x20#64) ↦₆₄ k.c20) ∗
    ((sp + 0x30#64) ↦₆₄ k.c30) ∗
    ((sp + 0x38#64) ↦₆₄ k.c38) ∗
    ((sp + 0x40#64) ↦₆₄ k.c40) ∗
    ((sp + 0x48#64) ↦₆₄ k.c48) ∗
    ((sp + 0x50#64) ↦₆₄ k.c50) ∗
    ((sp + 0x58#64) ↦₆₄ k.c58) ∗
    ((sp + 0x70#64) ↦ₛ k.st) ∗
    ((sp + 0x2b0#64) ↦₆₄ k.c2b0) ∗
    ((sp + 0x2b8#64) ↦₆₄ k.c2b8) ∗
    ((sp + 0x2c0#64) ↦ₛ k.ob) ∗
    ((sp + 0x300#64) ↦ₛ k.ib) ∗
    ((sp + 0x340#64) ↦ₛ [k.cnt])

theorem StkP_c28_eq (sp : BitVec 64) (k : Stk) : StkP sp k = ((sp + 0x28#64) ↦₆₄ k.c28) ∗ StkP_c28 sp k := by
  unfold StkP StkP_c28; ac_rfl

/-- `StkP` without `c30`. -/
def StkP_c30 (sp : BitVec 64) (k : Stk) : SepProp :=
  ((sp + 0x20#64) ↦₆₄ k.c20) ∗
    ((sp + 0x28#64) ↦₆₄ k.c28) ∗
    ((sp + 0x38#64) ↦₆₄ k.c38) ∗
    ((sp + 0x40#64) ↦₆₄ k.c40) ∗
    ((sp + 0x48#64) ↦₆₄ k.c48) ∗
    ((sp + 0x50#64) ↦₆₄ k.c50) ∗
    ((sp + 0x58#64) ↦₆₄ k.c58) ∗
    ((sp + 0x70#64) ↦ₛ k.st) ∗
    ((sp + 0x2b0#64) ↦₆₄ k.c2b0) ∗
    ((sp + 0x2b8#64) ↦₆₄ k.c2b8) ∗
    ((sp + 0x2c0#64) ↦ₛ k.ob) ∗
    ((sp + 0x300#64) ↦ₛ k.ib) ∗
    ((sp + 0x340#64) ↦ₛ [k.cnt])

theorem StkP_c30_eq (sp : BitVec 64) (k : Stk) : StkP sp k = ((sp + 0x30#64) ↦₆₄ k.c30) ∗ StkP_c30 sp k := by
  unfold StkP StkP_c30; ac_rfl

/-- `StkP` without `c38`. -/
def StkP_c38 (sp : BitVec 64) (k : Stk) : SepProp :=
  ((sp + 0x20#64) ↦₆₄ k.c20) ∗
    ((sp + 0x28#64) ↦₆₄ k.c28) ∗
    ((sp + 0x30#64) ↦₆₄ k.c30) ∗
    ((sp + 0x40#64) ↦₆₄ k.c40) ∗
    ((sp + 0x48#64) ↦₆₄ k.c48) ∗
    ((sp + 0x50#64) ↦₆₄ k.c50) ∗
    ((sp + 0x58#64) ↦₆₄ k.c58) ∗
    ((sp + 0x70#64) ↦ₛ k.st) ∗
    ((sp + 0x2b0#64) ↦₆₄ k.c2b0) ∗
    ((sp + 0x2b8#64) ↦₆₄ k.c2b8) ∗
    ((sp + 0x2c0#64) ↦ₛ k.ob) ∗
    ((sp + 0x300#64) ↦ₛ k.ib) ∗
    ((sp + 0x340#64) ↦ₛ [k.cnt])

theorem StkP_c38_eq (sp : BitVec 64) (k : Stk) : StkP sp k = ((sp + 0x38#64) ↦₆₄ k.c38) ∗ StkP_c38 sp k := by
  unfold StkP StkP_c38; ac_rfl

/-- `StkP` without `c40`. -/
def StkP_c40 (sp : BitVec 64) (k : Stk) : SepProp :=
  ((sp + 0x20#64) ↦₆₄ k.c20) ∗
    ((sp + 0x28#64) ↦₆₄ k.c28) ∗
    ((sp + 0x30#64) ↦₆₄ k.c30) ∗
    ((sp + 0x38#64) ↦₆₄ k.c38) ∗
    ((sp + 0x48#64) ↦₆₄ k.c48) ∗
    ((sp + 0x50#64) ↦₆₄ k.c50) ∗
    ((sp + 0x58#64) ↦₆₄ k.c58) ∗
    ((sp + 0x70#64) ↦ₛ k.st) ∗
    ((sp + 0x2b0#64) ↦₆₄ k.c2b0) ∗
    ((sp + 0x2b8#64) ↦₆₄ k.c2b8) ∗
    ((sp + 0x2c0#64) ↦ₛ k.ob) ∗
    ((sp + 0x300#64) ↦ₛ k.ib) ∗
    ((sp + 0x340#64) ↦ₛ [k.cnt])

theorem StkP_c40_eq (sp : BitVec 64) (k : Stk) : StkP sp k = ((sp + 0x40#64) ↦₆₄ k.c40) ∗ StkP_c40 sp k := by
  unfold StkP StkP_c40; ac_rfl

/-- `StkP` without `c48`. -/
def StkP_c48 (sp : BitVec 64) (k : Stk) : SepProp :=
  ((sp + 0x20#64) ↦₆₄ k.c20) ∗
    ((sp + 0x28#64) ↦₆₄ k.c28) ∗
    ((sp + 0x30#64) ↦₆₄ k.c30) ∗
    ((sp + 0x38#64) ↦₆₄ k.c38) ∗
    ((sp + 0x40#64) ↦₆₄ k.c40) ∗
    ((sp + 0x50#64) ↦₆₄ k.c50) ∗
    ((sp + 0x58#64) ↦₆₄ k.c58) ∗
    ((sp + 0x70#64) ↦ₛ k.st) ∗
    ((sp + 0x2b0#64) ↦₆₄ k.c2b0) ∗
    ((sp + 0x2b8#64) ↦₆₄ k.c2b8) ∗
    ((sp + 0x2c0#64) ↦ₛ k.ob) ∗
    ((sp + 0x300#64) ↦ₛ k.ib) ∗
    ((sp + 0x340#64) ↦ₛ [k.cnt])

theorem StkP_c48_eq (sp : BitVec 64) (k : Stk) : StkP sp k = ((sp + 0x48#64) ↦₆₄ k.c48) ∗ StkP_c48 sp k := by
  unfold StkP StkP_c48; ac_rfl

/-- `StkP` without `c50`. -/
def StkP_c50 (sp : BitVec 64) (k : Stk) : SepProp :=
  ((sp + 0x20#64) ↦₆₄ k.c20) ∗
    ((sp + 0x28#64) ↦₆₄ k.c28) ∗
    ((sp + 0x30#64) ↦₆₄ k.c30) ∗
    ((sp + 0x38#64) ↦₆₄ k.c38) ∗
    ((sp + 0x40#64) ↦₆₄ k.c40) ∗
    ((sp + 0x48#64) ↦₆₄ k.c48) ∗
    ((sp + 0x58#64) ↦₆₄ k.c58) ∗
    ((sp + 0x70#64) ↦ₛ k.st) ∗
    ((sp + 0x2b0#64) ↦₆₄ k.c2b0) ∗
    ((sp + 0x2b8#64) ↦₆₄ k.c2b8) ∗
    ((sp + 0x2c0#64) ↦ₛ k.ob) ∗
    ((sp + 0x300#64) ↦ₛ k.ib) ∗
    ((sp + 0x340#64) ↦ₛ [k.cnt])

theorem StkP_c50_eq (sp : BitVec 64) (k : Stk) : StkP sp k = ((sp + 0x50#64) ↦₆₄ k.c50) ∗ StkP_c50 sp k := by
  unfold StkP StkP_c50; ac_rfl

/-- `StkP` without `c58`. -/
def StkP_c58 (sp : BitVec 64) (k : Stk) : SepProp :=
  ((sp + 0x20#64) ↦₆₄ k.c20) ∗
    ((sp + 0x28#64) ↦₆₄ k.c28) ∗
    ((sp + 0x30#64) ↦₆₄ k.c30) ∗
    ((sp + 0x38#64) ↦₆₄ k.c38) ∗
    ((sp + 0x40#64) ↦₆₄ k.c40) ∗
    ((sp + 0x48#64) ↦₆₄ k.c48) ∗
    ((sp + 0x50#64) ↦₆₄ k.c50) ∗
    ((sp + 0x70#64) ↦ₛ k.st) ∗
    ((sp + 0x2b0#64) ↦₆₄ k.c2b0) ∗
    ((sp + 0x2b8#64) ↦₆₄ k.c2b8) ∗
    ((sp + 0x2c0#64) ↦ₛ k.ob) ∗
    ((sp + 0x300#64) ↦ₛ k.ib) ∗
    ((sp + 0x340#64) ↦ₛ [k.cnt])

theorem StkP_c58_eq (sp : BitVec 64) (k : Stk) : StkP sp k = ((sp + 0x58#64) ↦₆₄ k.c58) ∗ StkP_c58 sp k := by
  unfold StkP StkP_c58; ac_rfl

/-- `StkP` without `c2b0`. -/
def StkP_c2b0 (sp : BitVec 64) (k : Stk) : SepProp :=
  ((sp + 0x20#64) ↦₆₄ k.c20) ∗
    ((sp + 0x28#64) ↦₆₄ k.c28) ∗
    ((sp + 0x30#64) ↦₆₄ k.c30) ∗
    ((sp + 0x38#64) ↦₆₄ k.c38) ∗
    ((sp + 0x40#64) ↦₆₄ k.c40) ∗
    ((sp + 0x48#64) ↦₆₄ k.c48) ∗
    ((sp + 0x50#64) ↦₆₄ k.c50) ∗
    ((sp + 0x58#64) ↦₆₄ k.c58) ∗
    ((sp + 0x70#64) ↦ₛ k.st) ∗
    ((sp + 0x2b8#64) ↦₆₄ k.c2b8) ∗
    ((sp + 0x2c0#64) ↦ₛ k.ob) ∗
    ((sp + 0x300#64) ↦ₛ k.ib) ∗
    ((sp + 0x340#64) ↦ₛ [k.cnt])

theorem StkP_c2b0_eq (sp : BitVec 64) (k : Stk) : StkP sp k = ((sp + 0x2b0#64) ↦₆₄ k.c2b0) ∗ StkP_c2b0 sp k := by
  unfold StkP StkP_c2b0; ac_rfl

/-- `StkP` without `c2b8`. -/
def StkP_c2b8 (sp : BitVec 64) (k : Stk) : SepProp :=
  ((sp + 0x20#64) ↦₆₄ k.c20) ∗
    ((sp + 0x28#64) ↦₆₄ k.c28) ∗
    ((sp + 0x30#64) ↦₆₄ k.c30) ∗
    ((sp + 0x38#64) ↦₆₄ k.c38) ∗
    ((sp + 0x40#64) ↦₆₄ k.c40) ∗
    ((sp + 0x48#64) ↦₆₄ k.c48) ∗
    ((sp + 0x50#64) ↦₆₄ k.c50) ∗
    ((sp + 0x58#64) ↦₆₄ k.c58) ∗
    ((sp + 0x70#64) ↦ₛ k.st) ∗
    ((sp + 0x2b0#64) ↦₆₄ k.c2b0) ∗
    ((sp + 0x2c0#64) ↦ₛ k.ob) ∗
    ((sp + 0x300#64) ↦ₛ k.ib) ∗
    ((sp + 0x340#64) ↦ₛ [k.cnt])

theorem StkP_c2b8_eq (sp : BitVec 64) (k : Stk) : StkP sp k = ((sp + 0x2b8#64) ↦₆₄ k.c2b8) ∗ StkP_c2b8 sp k := by
  unfold StkP StkP_c2b8; ac_rfl

theorem rd_c20 {m : Memory} {sp : BitVec 64} {k : Stk} {X : SepProp} (h : m ⊨ StkP sp k ∗ X) :
    m.read64 (sp + 0x20#64) = k.c20 ∧ m.canRead (sp + 0x20#64) 8 = true ∧ m.canWrite (sp + 0x20#64) 8 = true := by
  rw [StkP_c20_eq, sepConj_assoc] at h; exact sat64_read h

theorem wr_c20 {m : Memory} {sp : BitVec 64} {k : Stk} {X : SepProp} (h : m ⊨ StkP sp k ∗ X) (w : BitVec 64) :
    m.write64 (sp + 0x20#64) w ⊨ StkP sp { k with c20 := w } ∗ X := by
  rw [StkP_c20_eq, sepConj_assoc] at h
  have h2 := sat64_write h w
  rw [StkP_c20_eq, sepConj_assoc]
  exact h2

theorem rd_c28 {m : Memory} {sp : BitVec 64} {k : Stk} {X : SepProp} (h : m ⊨ StkP sp k ∗ X) :
    m.read64 (sp + 0x28#64) = k.c28 ∧ m.canRead (sp + 0x28#64) 8 = true ∧ m.canWrite (sp + 0x28#64) 8 = true := by
  rw [StkP_c28_eq, sepConj_assoc] at h; exact sat64_read h

theorem wr_c28 {m : Memory} {sp : BitVec 64} {k : Stk} {X : SepProp} (h : m ⊨ StkP sp k ∗ X) (w : BitVec 64) :
    m.write64 (sp + 0x28#64) w ⊨ StkP sp { k with c28 := w } ∗ X := by
  rw [StkP_c28_eq, sepConj_assoc] at h
  have h2 := sat64_write h w
  rw [StkP_c28_eq, sepConj_assoc]
  exact h2

theorem rd_c30 {m : Memory} {sp : BitVec 64} {k : Stk} {X : SepProp} (h : m ⊨ StkP sp k ∗ X) :
    m.read64 (sp + 0x30#64) = k.c30 ∧ m.canRead (sp + 0x30#64) 8 = true ∧ m.canWrite (sp + 0x30#64) 8 = true := by
  rw [StkP_c30_eq, sepConj_assoc] at h; exact sat64_read h

theorem wr_c30 {m : Memory} {sp : BitVec 64} {k : Stk} {X : SepProp} (h : m ⊨ StkP sp k ∗ X) (w : BitVec 64) :
    m.write64 (sp + 0x30#64) w ⊨ StkP sp { k with c30 := w } ∗ X := by
  rw [StkP_c30_eq, sepConj_assoc] at h
  have h2 := sat64_write h w
  rw [StkP_c30_eq, sepConj_assoc]
  exact h2

theorem rd_c38 {m : Memory} {sp : BitVec 64} {k : Stk} {X : SepProp} (h : m ⊨ StkP sp k ∗ X) :
    m.read64 (sp + 0x38#64) = k.c38 ∧ m.canRead (sp + 0x38#64) 8 = true ∧ m.canWrite (sp + 0x38#64) 8 = true := by
  rw [StkP_c38_eq, sepConj_assoc] at h; exact sat64_read h

theorem wr_c38 {m : Memory} {sp : BitVec 64} {k : Stk} {X : SepProp} (h : m ⊨ StkP sp k ∗ X) (w : BitVec 64) :
    m.write64 (sp + 0x38#64) w ⊨ StkP sp { k with c38 := w } ∗ X := by
  rw [StkP_c38_eq, sepConj_assoc] at h
  have h2 := sat64_write h w
  rw [StkP_c38_eq, sepConj_assoc]
  exact h2

theorem rd_c40 {m : Memory} {sp : BitVec 64} {k : Stk} {X : SepProp} (h : m ⊨ StkP sp k ∗ X) :
    m.read64 (sp + 0x40#64) = k.c40 ∧ m.canRead (sp + 0x40#64) 8 = true ∧ m.canWrite (sp + 0x40#64) 8 = true := by
  rw [StkP_c40_eq, sepConj_assoc] at h; exact sat64_read h

theorem wr_c40 {m : Memory} {sp : BitVec 64} {k : Stk} {X : SepProp} (h : m ⊨ StkP sp k ∗ X) (w : BitVec 64) :
    m.write64 (sp + 0x40#64) w ⊨ StkP sp { k with c40 := w } ∗ X := by
  rw [StkP_c40_eq, sepConj_assoc] at h
  have h2 := sat64_write h w
  rw [StkP_c40_eq, sepConj_assoc]
  exact h2

theorem rd_c48 {m : Memory} {sp : BitVec 64} {k : Stk} {X : SepProp} (h : m ⊨ StkP sp k ∗ X) :
    m.read64 (sp + 0x48#64) = k.c48 ∧ m.canRead (sp + 0x48#64) 8 = true ∧ m.canWrite (sp + 0x48#64) 8 = true := by
  rw [StkP_c48_eq, sepConj_assoc] at h; exact sat64_read h

theorem wr_c48 {m : Memory} {sp : BitVec 64} {k : Stk} {X : SepProp} (h : m ⊨ StkP sp k ∗ X) (w : BitVec 64) :
    m.write64 (sp + 0x48#64) w ⊨ StkP sp { k with c48 := w } ∗ X := by
  rw [StkP_c48_eq, sepConj_assoc] at h
  have h2 := sat64_write h w
  rw [StkP_c48_eq, sepConj_assoc]
  exact h2

theorem rd_c50 {m : Memory} {sp : BitVec 64} {k : Stk} {X : SepProp} (h : m ⊨ StkP sp k ∗ X) :
    m.read64 (sp + 0x50#64) = k.c50 ∧ m.canRead (sp + 0x50#64) 8 = true ∧ m.canWrite (sp + 0x50#64) 8 = true := by
  rw [StkP_c50_eq, sepConj_assoc] at h; exact sat64_read h

theorem wr_c50 {m : Memory} {sp : BitVec 64} {k : Stk} {X : SepProp} (h : m ⊨ StkP sp k ∗ X) (w : BitVec 64) :
    m.write64 (sp + 0x50#64) w ⊨ StkP sp { k with c50 := w } ∗ X := by
  rw [StkP_c50_eq, sepConj_assoc] at h
  have h2 := sat64_write h w
  rw [StkP_c50_eq, sepConj_assoc]
  exact h2

theorem rd_c58 {m : Memory} {sp : BitVec 64} {k : Stk} {X : SepProp} (h : m ⊨ StkP sp k ∗ X) :
    m.read64 (sp + 0x58#64) = k.c58 ∧ m.canRead (sp + 0x58#64) 8 = true ∧ m.canWrite (sp + 0x58#64) 8 = true := by
  rw [StkP_c58_eq, sepConj_assoc] at h; exact sat64_read h

theorem wr_c58 {m : Memory} {sp : BitVec 64} {k : Stk} {X : SepProp} (h : m ⊨ StkP sp k ∗ X) (w : BitVec 64) :
    m.write64 (sp + 0x58#64) w ⊨ StkP sp { k with c58 := w } ∗ X := by
  rw [StkP_c58_eq, sepConj_assoc] at h
  have h2 := sat64_write h w
  rw [StkP_c58_eq, sepConj_assoc]
  exact h2

theorem rd_c2b0 {m : Memory} {sp : BitVec 64} {k : Stk} {X : SepProp} (h : m ⊨ StkP sp k ∗ X) :
    m.read64 (sp + 0x2b0#64) = k.c2b0 ∧ m.canRead (sp + 0x2b0#64) 8 = true ∧ m.canWrite (sp + 0x2b0#64) 8 = true := by
  rw [StkP_c2b0_eq, sepConj_assoc] at h; exact sat64_read h

theorem wr_c2b0 {m : Memory} {sp : BitVec 64} {k : Stk} {X : SepProp} (h : m ⊨ StkP sp k ∗ X) (w : BitVec 64) :
    m.write64 (sp + 0x2b0#64) w ⊨ StkP sp { k with c2b0 := w } ∗ X := by
  rw [StkP_c2b0_eq, sepConj_assoc] at h
  have h2 := sat64_write h w
  rw [StkP_c2b0_eq, sepConj_assoc]
  exact h2

theorem rd_c2b8 {m : Memory} {sp : BitVec 64} {k : Stk} {X : SepProp} (h : m ⊨ StkP sp k ∗ X) :
    m.read64 (sp + 0x2b8#64) = k.c2b8 ∧ m.canRead (sp + 0x2b8#64) 8 = true ∧ m.canWrite (sp + 0x2b8#64) 8 = true := by
  rw [StkP_c2b8_eq, sepConj_assoc] at h; exact sat64_read h

theorem wr_c2b8 {m : Memory} {sp : BitVec 64} {k : Stk} {X : SepProp} (h : m ⊨ StkP sp k ∗ X) (w : BitVec 64) :
    m.write64 (sp + 0x2b8#64) w ⊨ StkP sp { k with c2b8 := w } ∗ X := by
  rw [StkP_c2b8_eq, sepConj_assoc] at h
  have h2 := sat64_write h w
  rw [StkP_c2b8_eq, sepConj_assoc]
  exact h2

/-- `StkP` without `st` and `ib`. -/
def StkP_st_ib (sp : BitVec 64) (k : Stk) : SepProp :=
  ((sp + 0x20#64) ↦₆₄ k.c20) ∗
    ((sp + 0x28#64) ↦₆₄ k.c28) ∗
    ((sp + 0x30#64) ↦₆₄ k.c30) ∗
    ((sp + 0x38#64) ↦₆₄ k.c38) ∗
    ((sp + 0x40#64) ↦₆₄ k.c40) ∗
    ((sp + 0x48#64) ↦₆₄ k.c48) ∗
    ((sp + 0x50#64) ↦₆₄ k.c50) ∗
    ((sp + 0x58#64) ↦₆₄ k.c58) ∗
    ((sp + 0x2b0#64) ↦₆₄ k.c2b0) ∗
    ((sp + 0x2b8#64) ↦₆₄ k.c2b8) ∗
    ((sp + 0x2c0#64) ↦ₛ k.ob) ∗
    ((sp + 0x340#64) ↦ₛ [k.cnt])

theorem StkP_st_ib_eq (sp : BitVec 64) (k : Stk) : StkP sp k = ((sp + 0x70#64) ↦ₛ k.st) ∗ ((sp + 0x300#64) ↦ₛ k.ib) ∗ StkP_st_ib sp k := by
  unfold StkP StkP_st_ib; ac_rfl

/-- `StkP` without `ob` and `ib`. -/
def StkP_ob_ib (sp : BitVec 64) (k : Stk) : SepProp :=
  ((sp + 0x20#64) ↦₆₄ k.c20) ∗
    ((sp + 0x28#64) ↦₆₄ k.c28) ∗
    ((sp + 0x30#64) ↦₆₄ k.c30) ∗
    ((sp + 0x38#64) ↦₆₄ k.c38) ∗
    ((sp + 0x40#64) ↦₆₄ k.c40) ∗
    ((sp + 0x48#64) ↦₆₄ k.c48) ∗
    ((sp + 0x50#64) ↦₆₄ k.c50) ∗
    ((sp + 0x58#64) ↦₆₄ k.c58) ∗
    ((sp + 0x70#64) ↦ₛ k.st) ∗
    ((sp + 0x2b0#64) ↦₆₄ k.c2b0) ∗
    ((sp + 0x2b8#64) ↦₆₄ k.c2b8) ∗
    ((sp + 0x340#64) ↦ₛ [k.cnt])

theorem StkP_ob_ib_eq (sp : BitVec 64) (k : Stk) : StkP sp k = ((sp + 0x2c0#64) ↦ₛ k.ob) ∗ ((sp + 0x300#64) ↦ₛ k.ib) ∗ StkP_ob_ib sp k := by
  unfold StkP StkP_ob_ib; ac_rfl

/-- `StkP` without `st` and `ob`. -/
def StkP_st_ob (sp : BitVec 64) (k : Stk) : SepProp :=
  ((sp + 0x20#64) ↦₆₄ k.c20) ∗
    ((sp + 0x28#64) ↦₆₄ k.c28) ∗
    ((sp + 0x30#64) ↦₆₄ k.c30) ∗
    ((sp + 0x38#64) ↦₆₄ k.c38) ∗
    ((sp + 0x40#64) ↦₆₄ k.c40) ∗
    ((sp + 0x48#64) ↦₆₄ k.c48) ∗
    ((sp + 0x50#64) ↦₆₄ k.c50) ∗
    ((sp + 0x58#64) ↦₆₄ k.c58) ∗
    ((sp + 0x2b0#64) ↦₆₄ k.c2b0) ∗
    ((sp + 0x2b8#64) ↦₆₄ k.c2b8) ∗
    ((sp + 0x300#64) ↦ₛ k.ib) ∗
    ((sp + 0x340#64) ↦ₛ [k.cnt])

theorem StkP_st_ob_eq (sp : BitVec 64) (k : Stk) : StkP sp k = ((sp + 0x70#64) ↦ₛ k.st) ∗ ((sp + 0x2c0#64) ↦ₛ k.ob) ∗ StkP_st_ob sp k := by
  unfold StkP StkP_st_ob; ac_rfl


/-- The memory of the C path at stream position `p`. -/
def Mem (c : Cx) (k : Stk) (p : Nat) : SepProp := StkP c.sp k ∗ IoS c.g.vs 0 p c.R ∗ c.Fix

/-- `sCPathPost` in terms of the context. -/
def PostM (c : Cx) (rest : List (BitVec 8)) : SepProp :=
  bytesIn c.roK c.ka c.key ∗
    arraysPre c.g.roI c.g.roA c.iv c.av c.g.vs c.g.as ∗
    iovecsPost c.g.vs (cutLike c.g.vs (chacha20Encrypt c.key 1#32 c.g.nonce (inputs c.g.vs))) ∗
    aadPost c.g.as ∗ argPost c.g.nonceAt c.na c.g.nonce ∗
    memRegion (c.sp - BitVec.ofNat 64 4256) (4256 + 0x60) ∗
    ((c.sp + 0x60#64) ↦ₛ leN 8 c.lenp.toNat) ∗ ((c.sp + 0x68#64) ↦ₛ leN 8 c.tagp.toNat) ∗
    memRegion (c.sp + 0x70#64) 0x200 ∗
    ((c.sp + 0x270#64) ↦ₛ (aeadTag c.key c.g.nonce (aadOf c.g.as)
      (chacha20Encrypt c.key 1#32 c.g.nonce (inputs c.g.vs)) ++ rest)) ∗
    memRegion (c.sp + 0x2b0#64) 0xb0 ∗ Lent c.env.pl

/-- The postcondition at `0x758`, for the entry `x25 = tl`, `x29 = fp`, vector registers `v0`. -/
def QF (c : Cx) (tl fp : BitVec 64) (v0 : BitVec 5 → BitVec 128) (sf : State) : Prop :=
  sf.status = .Running ∧ sf.pc = c.env.pl.base + BitVec.ofNat 64 0x758 ∧ sf.sp = c.sp ∧
    sf.regs.regs 25#5 = tl ∧ sf.regs.regs 29#5 = fp ∧
    (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (sf.vregs.regs k).truncate 64 = (v0 k).truncate 64) ∧
    ∃ rest : List (BitVec 8), rest.length = 48 ∧ sf.mem ⊨ PostM c rest ∗ c.F

end ChachaPoly2GlueSealC

end
end

section
section
/-! # The C path from `0x2c8` to `0x300`: the Poly1305 key and `CRYPTO_poly1305_init` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSealC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal ChachaPoly2GlueOpenC

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)} {Rep : PolyRep}

theorem seg_pro (c : Cx) (hE : EnvOk cpu c.env ex) (S : Sibs cpu c.env ex Rep) (hc : c.Ok)
    {s0 : State} (hrun : s0.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    (k : Stk) (hk : k.Ok) (h0 : r 0#5 = c.ka) (h6 : r 6#5 = c.na) (hm : m ⊨ Mem c k 0)
    (K : ∀ (s1 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
      (v' : BitVec 5 → BitVec 128) (k' : Stk), s1.status = .Running → k'.Ok → k'.c58 = c.ka →
      Rep (c.sp + 0x70#64) k'.st c.pk [] →
      CS r' (upd r 24#5 (r 6#5)) → VK v' v → (m' ⊨ Mem c k' 0) →
      Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x300) r' c.sp ps' m' v') Q) :
    Run cpu c.env.pl ex (mkS s0 (c.env.pl.base + BitVec.ofNat 64 0x2c8) r c.sp ps m v) Q := by
  have hal := hc.al
  have hP := placeable hE
  have hcpu : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    exacts [(cpuOk hE).1, (cpuOk hE).2]
  refine Run.step hrun (fw hP 0x2c8 _) ex_movi0 ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x2cc _) (ex_mov 3#5 0#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x2d0 _) (ex_add_gpr_sp 0#5 (by decide) 0x300#12) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x2d4 _) (ex_add_gpr_sp 1#5 (by decide) 0x300#12) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x2d8 _) (ex_movz32 2#5 (by decide) 0x20#16) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x2dc _) (ex_mov 4#5 6#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x2e0 _) (ex_mov_wzr 5#5 (by decide)) ?_
  rw [pc4]
  generalize hr1 : upd _ 5#5 (0#64) = r1
  have e3 : r1 3#5 = c.ka := by rw [← hr1]; simp [upd_apply, h0]
  have e4 : r1 4#5 = c.na := by rw [← hr1]; simp [upd_apply, h6]
  have hm' : m ⊨ StkP c.sp k ∗ (IoS c.g.vs 0 0 c.R ∗ c.Fix) := hm
  obtain ⟨_, _, w1⟩ := rd_c58 hm'
  have hm2 := wr_c58 hm' (r1 3#5)
  refine Run.step hrun (fw hP 0x2e4 _) (ex_str64_sp 3#5 (by decide) 0x58#64 hal w1) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x2e8 _) (ex_mov 24#5 6#5 (by decide) (by decide)) ?_
  rw [pc4]
  generalize hr2 : upd r1 24#5 (r1 6#5) = r2
  have f3 : r2 3#5 = c.ka := by rw [← hr2]; simp [upd_apply, e3]
  have f4 : r2 4#5 = c.na := by rw [← hr2]; simp [upd_apply, e4]
  generalize hm2e : m.write64 (c.sp + 0x58#64) (r1 3#5) = m2 at hm2 ⊢
  -- zero the first 32 bytes at sp + 0x300
  generalize hk2 : ({ k with c58 := r1 3#5 } : Stk) = k2 at hm2
  have k2ib : k2.ib = k.ib := by rw [← hk2]
  have k2st : k2.st = k.st := by rw [← hk2]
  have k2ob : k2.ob = k.ob := by rw [← hk2]
  have k2c58 : k2.c58 = r1 3#5 := by rw [← hk2]
  have hm3 : m2 ⊨ ((c.sp + 0x300#64) ↦ₛ k.ib) ∗ (StkP_ib c.sp k2 ∗ (IoS c.g.vs 0 0 c.R ∗ c.Fix)) := by
    rw [StkP_ib_eq, sepConj_assoc, k2ib] at hm2; exact hm2
  have q1 := sat_write128 hm3 0 (by rw [hk.2.2]; omega) 0#128
  have l1 : (splice k.ib 0 (leBytes 16 0#128)).length = 64 := by
    unfold splice; simp [leBytes, hk.2.2]
  have q2 := sat_write128 q1.2 16 (by rw [l1]; omega) 0#128
  have ez : c.sp + 0x300#64 + BitVec.ofNat 64 0 = c.sp + 0x300#64 := by simp
  have ez16 : c.sp + 0x300#64 + BitVec.ofNat 64 16 = c.sp + 0x300#64 + 16#64 := rfl
  rw [ez] at q1
  rw [ez16, ez] at q2
  have v00 : (upd v 0#5 0#128) 0#5 = 0#128 := by simp
  have q0 := (sat_write128 hm3 16 (by rw [hk.2.2]; omega) 0#128).1
  rw [ez16] at q0
  refine Run.step hrun (fw hP 0x2ec _) (ex_stpq_sp 0#5 0#5 0x300#64 hal q1.1 q0) ?_
  rw [pc4, v00]
  generalize hm4e : ((m2.write128 (c.sp + 0x300#64) 0#128).write128 (c.sp + 0x300#64 + 16#64) 0#128) = m4 at q2 ⊢
  rw [ib_zero k.ib hk.2.2, pointsToBytes_append, sepConj_assoc] at q2
  -- CRYPTO_chacha_20(sp + 0x300, sp + 0x300, 32, key, nonce, 0)
  have e300 : c.sp + (0x300#12).zeroExtend 64 = c.sp + 0x300#64 := rfl
  let io : IoBuf := ⟨.inPlace, c.sp + 0x300#64, c.sp + 0x300#64, 0, zeros 32, zeros 32, [], 32⟩
  have hio : io.Ok := ⟨rfl, le_refl _, by simp [io, zeros]⟩
  have hpre : m4 ⊨ io.pre ∗ bytesIn c.roK (r2 3#5) c.key ∗ bytesIn c.roN (r2 4#5) c.g.nonce ∗
      memRegion (c.sp - BitVec.ofNat 64 400) 400 ∗ Lent c.env.pl ∗
      ((((c.sp + 0x300#64) + BitVec.ofNat 64 (zeros 32).length) ↦ₛ k.ib.drop 32) ∗ StkP_ib c.sp k2 ∗
        IoS c.g.vs 0 0 c.R ∗ arraysPre c.g.roI c.g.roA c.iv c.av c.g.vs c.g.as ∗ aadPost c.g.as ∗
        memRegion (c.sp - BitVec.ofNat 64 4256) (4256 - 400) ∗ c.Oth) := by
    rw [f3, f4]
    simp only [io, IoBuf.pre]
    rw [sepConj_assoc]
    refine sat_pure_intro hio ?_
    unfold Cx.Fix at q2
    rw [low_split c.sp 400 (by omega)] at q2
    exact Satisfies.of_eq q2.2 (by ac_rfl)
  refine callChacha S hrun (f_call hP 0x2f0 "CRYPTO_chacha_20" 4496) hal io c.roK c.roN c.key c.g.nonce 0#32
    (by simp [io, IoBuf.NoAlias]) hc.hk hc.hn rfl
    (by rw [← hr2, ← hr1]; simp [upd_apply]; rfl) (by rw [← hr2, ← hr1]; simp [upd_apply])
    (by rw [← hr2, ← hr1]; simp [upd_apply]; rfl) (by rw [← hr2, ← hr1]; simp [upd_apply]; rfl) _ hpre ?_
  intro sf hA hsf
  refine Run.ofAfter hA ?_
  rw [pc4]
  have hrun2 := hA.running
  have e0 : chacha20Encrypt c.key 0#32 c.g.nonce io.x = c.pk := chacha_zeros_key c.key c.g.nonce
  rw [e0] at hsf
  simp only [io, IoBuf.post] at hsf
  refine Run.step hrun2 (fw hP 0x2f4 _) (ex_add_gpr_sp 0#5 (by decide) 0x070#12) ?_
  rw [pc4]
  refine Run.step hrun2 (fw hP 0x2f8 _) (ex_add_gpr_sp 1#5 (by decide) 0x300#12) ?_
  rw [pc4]
  have hpre2 : sf.mem ⊨ ((upd (upd sf.regs.regs 0#5 (c.sp + (0x070#12).zeroExtend 64)) 1#5
      (c.sp + (0x300#12).zeroExtend 64)) 0#5 ↦ₛ k2.st) ∗
      bytesIn false ((upd (upd sf.regs.regs 0#5 (c.sp + (0x070#12).zeroExtend 64)) 1#5
        (c.sp + (0x300#12).zeroExtend 64)) 1#5) c.pk ∗ Lent c.env.pl ∗
      (((((c.sp + 0x300#64) + BitVec.ofNat 64 (zeros 32).length) ↦ₛ k.ib.drop 32) ∗ StkP_st_ib c.sp k2 ∗
        bytesIn c.roK c.ka c.key ∗ bytesIn c.roN c.na c.g.nonce ∗ memRegion (c.sp - BitVec.ofNat 64 400) 400 ∗
        IoS c.g.vs 0 0 c.R ∗ arraysPre c.g.roI c.g.roA c.iv c.av c.g.vs c.g.as ∗ aadPost c.g.as ∗
        memRegion (c.sp - BitVec.ofNat 64 4256) (4256 - 400) ∗ c.Oth)) := by
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
    rw [show c.sp + (0x070#12).zeroExtend 64 = c.sp + 0x70#64 from rfl, e300]
    rw [f3, f4] at hsf
    have hst : StkP_ib c.sp k2 = ((c.sp + 0x70#64) ↦ₛ k2.st) ∗ StkP_st_ib c.sp k2 := by
      unfold StkP_ib StkP_st_ib; ac_rfl
    rw [hst] at hsf
    rw [bytesIn_false]
    exact Satisfies.of_eq hsf (by ac_rfl)
  refine callInit S hrun2 (f_call hP 0x2fc "CRYPTO_poly1305_init" 10144) hal false k2.st c.pk (by rw [k2st]; exact hk.1)
    (by rw [Cx.pk, poly1305KeyGen]; simp [chacha20Block_length]) _ hpre2 ?_
  intro sf2 hA2 st' hst' hrep hsf2
  refine Run.ofAfter hA2 ?_
  rw [pc4]
  have er0 : (upd (upd sf.regs.regs 0#5 (c.sp + (0x070#12).zeroExtend 64)) 1#5
      (c.sp + (0x300#12).zeroExtend 64)) 0#5 = c.sp + 0x70#64 := rfl
  have er1 : (upd (upd sf.regs.regs 0#5 (c.sp + (0x070#12).zeroExtend 64)) 1#5
      (c.sp + (0x300#12).zeroExtend 64)) 1#5 = c.sp + 0x300#64 := rfl
  rw [er0] at hrep
  rw [er0, er1, bytesIn_false] at hsf2
  have hpkl : c.pk.length = 32 := by rw [Cx.pk, poly1305KeyGen]; simp [chacha20Block_length]
  refine K sf2 _ _ _ _ { k2 with st := st', ib := c.pk ++ k.ib.drop 32 } hA2.running
    ⟨hst', by show k2.ob.length = 64; rw [k2ob]; exact hk.2.1, by simp [hpkl, hk.2.2]⟩
    (by show k2.c58 = c.ka; rw [k2c58, e3]) hrep ?_ ?_ ?_
  · intro i h1 h2
    rw [hA2.kept i h1 h2]
    simp only [upd_apply]
    have n0 : i ≠ 0#5 := by intro e; subst e; simp at h1
    have n1 : i ≠ 1#5 := by intro e; subst e; simp at h1
    simp only [n0, n1, if_false]
    rw [hA.kept i h1 h2, ← hr2, ← hr1]
    simp only [upd_apply]
    have n2 : i ≠ 2#5 := by intro e; subst e; simp at h1
    have n3 : i ≠ 3#5 := by intro e; subst e; simp at h1
    have n4 : i ≠ 4#5 := by intro e; subst e; simp at h1
    have n5 : i ≠ 5#5 := by intro e; subst e; simp at h1
    simp only [n0, n1, n2, n3, n4, n5, if_false]
    by_cases h24 : i = 24#5
    · subst h24; simp
    · simp [h24]
  · intro i h1 h2
    rw [hA2.vkept i h1 h2, hA.vkept i h1 h2]
    have n0 : i ≠ 0#5 := by intro e; subst e; simp at h1
    simp only [upd_apply, n0, if_false]
  · show sf2.mem ⊨ StkP c.sp { k2 with st := st', ib := c.pk ++ k.ib.drop 32 } ∗ (IoS c.g.vs 0 0 c.R ∗ c.Fix)
    rw [StkP_st_ib_eq, pointsToBytes_append, hpkl]
    rw [show (zeros 32).length = 32 from rfl] at hsf2
    have es : StkP_st_ib c.sp { k2 with st := st', ib := c.pk ++ k.ib.drop 32 } = StkP_st_ib c.sp k2 := rfl
    rw [es]
    unfold Cx.Fix
    rw [low_split c.sp 400 (by omega)]
    dsimp only
    exact Satisfies.of_eq hsf2 (by ac_rfl)
end

end ChachaPoly2GlueSealC

end
end

section
section
/-! # Generic pieces of the C path: the `CRYPTO_poly1305_update` call on the state at `sp + 0x70`, the
two arrays -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSealC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal ChachaPoly2GlueOpenC

theorem R_length (c : Cx) : c.R.length = (inputs c.g.vs).length := by
  rw [Cx.R, chacha20Encrypt_length]

section
variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)} {Rep : PolyRep}
  {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
  {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}

/-- `bl CRYPTO_poly1305_update` on the state at `sp + 0x70`, the input `inp` at `a` in `X`. -/
theorem callUpdK (S : Sibs cpu env ex Rep) (hrun : s0.status = .Running)
    (hf : (P env.pl ex).CodeLoaded m → (P env.pl ex).fetchMem m pc =
      some (.bl (env.pl.base + BitVec.ofNat 64 10272 - pc)))
    (hal : sp &&& 0b1111#64 = 0#64) (k : Stk) (hst : k.st.length = 512) (X Y : SepProp) (ro : Bool)
    (a : BitVec 64) (inp key msg : List (BitVec 8))
    (hX : X = bytesIn ro a inp ∗ memRegion (sp - BitVec.ofNat 64 4192) 4192 ∗ Lent env.pl ∗ Y)
    (h0 : r 0#5 = sp + 0x70#64) (h1 : r 1#5 = a) (h2 : (r 2#5).toNat = inp.length)
    (hrep : Rep (sp + 0x70#64) k.st key msg) (hm : m ⊨ StkP sp k ∗ X)
    (K : ∀ sf : State, After r pc sp v sf → ∀ st' : List (BitVec 8), st'.length = 512 →
      Rep (sp + 0x70#64) st' key (msg ++ inp) → (sf.mem ⊨ StkP sp { k with st := st' } ∗ X) →
      Run cpu env.pl ex sf Q) :
    Run cpu env.pl ex (mkS s0 pc r sp ps m v) Q := by
  rw [StkP_st_eq, hX] at hm
  have hm' : m ⊨ (r 0#5 ↦ₛ k.st) ∗ bytesIn ro (r 1#5) inp ∗ memRegion (sp - BitVec.ofNat 64 4192) 4192 ∗
      Lent env.pl ∗ (StkP_st sp k ∗ Y) := by
    rw [h0, h1]; exact Satisfies.of_eq hm (by ac_rfl)
  refine callUpdate S hrun hf hal ro k.st key msg inp hst (by rw [h0]; exact hrep) h2 _ hm' ?_
  intro sf hA st' hl hrep' hsf
  rw [h0, h1] at hsf
  rw [h0] at hrep'
  refine K sf hA st' hl hrep' ?_
  rw [StkP_st_eq, hX]
  have e : StkP_st sp { k with st := st' } = StkP_st sp k := rfl
  rw [e]
  dsimp only
  exact Satisfies.of_eq hsf (by ac_rfl)

end

theorem rd_arrays {m : Memory} {c : Cx} {k : Stk} {p : Nat} (h : m ⊨ Mem c k p) :
    Readable m c.iv (c.g.vs.flatMap (·.iovecBytes)) ∧ Readable m c.av (c.g.as.flatMap (·.ivecBytes)) := by
  unfold Mem Cx.Fix arraysPre at h
  constructor
  · have h' : m ⊨ bytesIn c.g.roI c.iv (c.g.vs.flatMap (·.iovecBytes)) ∗
        (bytesIn c.g.roA c.av (c.g.as.flatMap (·.ivecBytes)) ∗ StkP c.sp k ∗ IoS c.g.vs 0 p c.R ∗
          bytesIn c.roK c.ka c.key ∗ bytesIn c.roN c.na c.g.nonce ∗ aadPost c.g.as ∗
          memRegion (c.sp - BitVec.ofNat 64 4256) 4256 ∗ Lent c.env.pl ∗ c.Oth) :=
      Satisfies.of_eq h (by ac_rfl)
    exact readable_of_bytesIn h'
  · have h' : m ⊨ bytesIn c.g.roA c.av (c.g.as.flatMap (·.ivecBytes)) ∗
        (bytesIn c.g.roI c.iv (c.g.vs.flatMap (·.iovecBytes)) ∗ StkP c.sp k ∗ IoS c.g.vs 0 p c.R ∗
          bytesIn c.roK c.ka c.key ∗ bytesIn c.roN c.na c.g.nonce ∗ aadPost c.g.as ∗
          memRegion (c.sp - BitVec.ofNat 64 4256) 4256 ∗ Lent c.env.pl ∗ c.Oth) :=
      Satisfies.of_eq h (by ac_rfl)
    exact readable_of_bytesIn h'

end ChachaPoly2GlueSealC

end
end

section
section
/-! # The AAD of the C path (`calc_tag_pre`): `0x300`–`0x384` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSealC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal ChachaPoly2GlueOpenC



section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)} {Rep : PolyRep}

theorem aadLoop (c : Cx) (hE : EnvOk cpu c.env ex) (S : Sibs cpu c.env ex Rep) (hc : c.Ok) {Q : State → Prop}
    (kb : Stk) (rb : BitVec 5 → BitVec 64) (vb : BitVec 5 → BitVec 128)
    (K : ∀ (s1 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
      (v' : BitVec 5 → BitVec 128) (st' : List (BitVec 8)), s1.status = .Running → st'.length = 512 →
      Rep (c.sp + 0x70#64) st' c.pk c.ad → r' 21#5 = BitVec.ofNat 64 c.ad.length →
      Others r' rb [19#5, 20#5, 21#5] → VK v' vb → (m' ⊨ Mem c { kb with st := st' } 0) →
      Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x32c) r' c.sp ps' m' v') Q) :
    ∀ (d j : Nat), j + d = c.g.as.length → 0 < d →
      ∀ (s1 : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128)
        (st : List (BitVec 8)), s1.status = .Running → st.length = 512 →
        Rep (c.sp + 0x70#64) st c.pk (aadOf (c.g.as.take j)) →
        r 19#5 = c.av + BitVec.ofNat 64 (16 * j) → r 20#5 = c.av + BitVec.ofNat 64 (16 * c.g.as.length) →
        r 21#5 = BitVec.ofNat 64 (aadOf (c.g.as.take j)).length →
        Others r rb [19#5, 20#5, 21#5] → VK v vb → (m ⊨ Mem c { kb with st := st } 0) →
        Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x30c) r c.sp ps m v) Q := by
  have hP := placeable hE
  have hal := hc.al
  intro d
  induction d with
  | zero => intro j _ h; omega
  | succ d ih =>
    intro j hjd _ s1 r ps m v st hrun hst hrep h19 h20 h21 hO hv hm
    have hj : j < c.g.as.length := by omega
    have hadl := hc.adl
    have hjl : (c.g.as)[j].bytes.length < 2 ^ 64 := by
      have h1 := aadOf_take_succ c.g.as j hj
      have h2 := aadOf_take_le c.g.as (j + 1)
      rw [h1, List.length_append] at h2
      omega
    obtain ⟨ra, rl, ca, cl⟩ := read_aad (rd_arrays hm).2 j hj hjl
    have ea0 : r 19#5 + 0#64 = c.av + BitVec.ofNat 64 (16 * j) := by rw [h19, BitVec.add_zero]
    have ea8 : r 19#5 + 0#64 + 8#64 = c.av + BitVec.ofNat 64 (16 * j + 8) := by
      rw [ea0, add_add_ofNat]
    refine Run.step hrun (fw hP 0x30c _) (ex_ldp64_gpr 1#5 2#5 19#5 (by decide) (by decide) (by decide) 0#64
      (by rw [ea0]; exact ca) (by rw [ea8]; exact cl)) ?_
    rw [pc4, ea8, ea0, ra, rl]
    refine Run.step hrun (fw hP 0x310 _) (ex_add_gpr_sp 0#5 (by decide) 0x070#12) ?_
    rw [pc4]
    obtain ⟨ro, hro⟩ := own_of (c.g.as)[j] (hc.own _ (List.getElem_mem hj))
    have hX : IoS c.g.vs 0 0 c.R ∗ c.Fix = bytesIn ro (c.g.as)[j].addr (c.g.as)[j].bytes ∗
        memRegion (c.sp - BitVec.ofNat 64 4192) 4192 ∗ Lent c.env.pl ∗
        (IoS c.g.vs 0 0 c.R ∗ bytesIn c.roK c.ka c.key ∗ bytesIn c.roN c.na c.g.nonce ∗
          arraysPre c.g.roI c.g.roA c.iv c.av c.g.vs c.g.as ∗
          sepAll ((c.g.as.take j ++ c.g.as.drop (j + 1)).map fun a => argPost a.at_ a.addr a.bytes) ∗
          memRegion (c.sp - BitVec.ofNat 64 4256) (4256 - 4192) ∗ c.Oth) := by
      unfold Cx.Fix
      rw [aadPost_focus c.g.as j hj ro hro, low_split c.sp 4192 (by omega)]
      ac_rfl
    refine callUpdK S hrun (f_call hP 0x314 "CRYPTO_poly1305_update" 10272) hal { kb with st := st } hst _ _ ro
      (c.g.as)[j].addr (c.g.as)[j].bytes c.pk (aadOf (c.g.as.take j)) hX (by simp) (by simp)
      (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hjl])
      hrep hm ?_
    intro sf hA st' hst' hrep' hsf
    refine Run.ofAfter hA ?_
    rw [pc4]
    have hrun2 := hA.running
    have k19 : sf.regs.regs 19#5 = r 19#5 := by rw [hA.kept 19#5 (by decide) (by decide)]; simp
    obtain ⟨ra2, rl2, ca2, cl2⟩ := read_aad (rd_arrays hsf).2 j hj hjl
    have ea8' : sf.regs.regs 19#5 + 8#64 = c.av + BitVec.ofNat 64 (16 * j + 8) := by
      rw [k19, h19, add_add_ofNat]
    refine Run.step hrun2 (fw hP 0x318 _) (ex_ldr64_gpr 8#5 19#5 (by decide) (by decide) 8#64
      (by rw [ea8']; exact cl2)) ?_
    rw [pc4, ea8', rl2]
    refine Run.step hrun2 (fw hP 0x31c _) (ex_add_imm 19#5 19#5 (by decide) (by decide) 0x010#12) ?_
    rw [pc4]
    refine Run.step hrun2 (fw hP 0x320 _) (ex_cmp_reg 19#5 20#5 (by decide) (by decide)) ?_
    rw [pc4]
    refine Run.step hrun2 (fw hP 0x324 _) (ex_add_shift0 21#5 8#5 21#5 (by decide) (by decide) (by decide)) ?_
    rw [pc4]
    refine Run.step hrun2 (fw hP 0x328 (.bCond .NE 0xffffffffffffffe4#64)) (ex_bcond _ _) ?_
    have k20 : sf.regs.regs 20#5 = r 20#5 := by rw [hA.kept 20#5 (by decide) (by decide)]; simp
    have k21 : sf.regs.regs 21#5 = r 21#5 := by rw [hA.kept 21#5 (by decide) (by decide)]; simp
    have e19 : sf.regs.regs 19#5 + (0x010#12).zeroExtend 64 = c.av + BitVec.ofNat 64 (16 * (j + 1)) := by
      rw [k19, h19, show (0x010#12).zeroExtend 64 = BitVec.ofNat 64 16 from rfl, add_add_ofNat, Nat.mul_succ]
    rw [← aadOf_take_succ c.g.as j hj] at hrep'
    simp only [upd_apply, BitVec.reduceEq, if_false, if_true, k20, k21, h20, h21, e19]
    rw [ne_cmp, ofNat_add_ofNat]
    have hlen : BitVec.ofNat 64 (c.g.as[j].bytes.length + (aadOf (List.take j c.g.as)).length) =
        BitVec.ofNat 64 (aadOf (c.g.as.take (j + 1))).length := by
      rw [aadOf_take_succ c.g.as j hj, List.length_append, Nat.add_comm]
    rw [hlen]
    have hnA := hc.nA
    by_cases hd : d = 0
    · subst hd
      have hj1 : j + 1 = c.g.as.length := by omega
      have heq : c.av + BitVec.ofNat 64 (16 * (j + 1)) = c.av + BitVec.ofNat 64 (16 * c.g.as.length) := by
        rw [hj1]
      simp only [heq, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
      rw [pc4]
      have htk : c.g.as.take (j + 1) = c.g.as := by rw [hj1, List.take_length]
      rw [htk] at hrep' ⊢
      refine K _ _ _ _ _ st' hrun2 hst' ?_ (by simp [Cx.ad]) ?_ (VK.trans hA.vkept hv) hsf
      · exact hrep'
      · intro i h1 h2 hn
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
        simp only [upd_apply, hn.1, hn.2.1, hn.2.2, if_false]
        have n8 : i ≠ 8#5 := by intro e; subst e; simp at h1
        simp only [n8, if_false]
        rw [hA.kept i h1 h2]
        have n0 : i ≠ 0#5 := by intro e; subst e; simp at h1
        have n1 : i ≠ 1#5 := by intro e; subst e; simp at h1
        have n2 : i ≠ 2#5 := by intro e; subst e; simp at h1
        simp only [upd_apply, n0, n1, n2, if_false]
        exact hO i h1 h2 (by simp [hn.1, hn.2.1, hn.2.2])
    · have hne : c.av + BitVec.ofNat 64 (16 * (j + 1)) ≠ c.av + BitVec.ofNat 64 (16 * c.g.as.length) := by
        rw [Ne, add_ofNat_inj _ _ _ (by omega) (by omega)]; omega
      simp only [hne, ne_eq, not_false_eq_true, decide_true, if_true]
      rw [show c.env.pl.base + BitVec.ofNat 64 (0x30c + 4 + 4 + 4 + 4 + 4 + 4 + 4) + 0xffffffffffffffe4#64 =
        c.env.pl.base + BitVec.ofNat 64 0x30c by rw [BitVec.add_assoc]; rfl]
      refine ih (j + 1) (by omega) (by omega) _ _ _ _ _ st' hrun2 hst' hrep' ?_ ?_ ?_ ?_ ?_ hsf
      · simp
      · simp [k20, h20]
      · simp
      · intro i h1 h2 hn
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
        simp only [upd_apply, hn.1, hn.2.1, hn.2.2, if_false]
        have n8 : i ≠ 8#5 := by intro e; subst e; simp at h1
        simp only [n8, if_false]
        rw [hA.kept i h1 h2]
        have n0 : i ≠ 0#5 := by intro e; subst e; simp at h1
        have n1 : i ≠ 1#5 := by intro e; subst e; simp at h1
        have n2 : i ≠ 2#5 := by intro e; subst e; simp at h1
        simp only [upd_apply, n0, n1, n2, if_false]
        exact hO i h1 h2 (by simp [hn.1, hn.2.1, hn.2.2])
      · exact VK.trans hA.vkept hv


theorem cA_eq (c : Cx) : c.A = c.ad ++ pad16 c.ad := rfl

/-- `0x34c`: the nonce pointer to `x4`, on to the trim loop or to the empty case. -/
theorem at_84c (c : Cx) (hE : EnvOk cpu c.env ex) {Q : State → Prop} {s1 : State} (hrun : s1.status = .Running)
    {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (K0 : r 23#5 = 0#64 → Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x3b0)
      (upd r 4#5 (r 24#5)) c.sp ps m v) Q)
    (K1 : r 23#5 ≠ 0#64 → Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x384)
      (upd r 4#5 (r 24#5)) c.sp ps m v) Q) :
    Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x34c) r c.sp ps m v) Q := by
  have hP := placeable hE
  refine Run.step hrun (fw hP 0x34c _) (ex_mov 4#5 24#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x350 _) (ex_cbnz 23#5 (by decide) 0x34#64) ?_
  have e23 : (upd r 4#5 (r 24#5)) 23#5 = r 23#5 := by simp [upd_apply]
  rw [e23]
  by_cases h : r 23#5 = 0#64
  · simp only [h, if_true]
    rw [pc4]
    refine Run.step hrun (fw hP 0x354 _) (ex_b 0x5c#64) ?_
    rw [show c.env.pl.base + BitVec.ofNat 64 (0x350 + 4) + 0x5c#64 = c.env.pl.base + BitVec.ofNat 64 0x3b0 by
      rw [BitVec.add_assoc]; rfl]
    exact K0 h
  · simp only [h, if_false]
    rw [show c.env.pl.base + BitVec.ofNat 64 (0x34c + 4) + 0x34#64 = c.env.pl.base + BitVec.ofNat 64 0x384 by
      rw [BitVec.add_assoc]; rfl]
    exact K1 h

theorem seg_aad (c : Cx) (hE : EnvOk cpu c.env ex) (S : Sibs cpu c.env ex Rep) (hc : c.Ok)
    {s0 : State} (hrun : s0.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (k : Stk) (hk : k.Ok)
    (h19 : r 19#5 = c.av) (h20 : (r 20#5).toNat = c.g.as.length) (h24 : r 24#5 = c.na)
    (hrep : Rep (c.sp + 0x70#64) k.st c.pk [])
    (hm : m ⊨ Mem c k 0)
    (K : ∀ (s1 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
      (v' : BitVec 5 → BitVec 128) (st' : List (BitVec 8)), s1.status = .Running → st'.length = 512 →
      Rep (c.sp + 0x70#64) st' c.pk c.A → r' 21#5 = BitVec.ofNat 64 c.ad.length → r' 4#5 = c.na →
      Others r' r [19#5, 20#5, 21#5] → VK v' v → (m' ⊨ Mem c { k with st := st' } 0) →
      (r 23#5 = 0#64 → Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x3b0) r' c.sp ps' m' v') Q) ∧
      (r 23#5 ≠ 0#64 → Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x384) r' c.sp ps' m' v') Q)) :
    Run cpu c.env.pl ex (mkS s0 (c.env.pl.base + BitVec.ofNat 64 0x300) r c.sp ps m v) Q := by
  have hP := placeable hE
  have hal := hc.al
  have hnA := hc.nA
  refine Run.step hrun (fw hP 0x300 _) (ex_cbz 20#5 (by decide) 0x78#64) ?_
  by_cases h0 : r 20#5 = 0#64
  · -- no AAD
    simp only [h0, if_true]
    have has : c.g.as = [] := by
      rw [h0] at h20; simp at h20; exact List.eq_nil_of_length_eq_zero h20.symm
    rw [show c.env.pl.base + BitVec.ofNat 64 0x300 + 0x78#64 = c.env.pl.base + BitVec.ofNat 64 0x378 by
      rw [BitVec.add_assoc]; rfl]
    refine Run.step hrun (fw hP 0x378 _) (ex_mov_xzr 21#5 (by decide)) ?_
    rw [pc4]
    refine Run.step hrun (fw hP 0x37c _) (ex_mov 4#5 24#5 (by decide) (by decide)) ?_
    rw [pc4]
    refine Run.step hrun (fw hP 0x380 _) (ex_cbz 23#5 (by decide) 0x30#64) ?_
    have hA : c.A = [] := by simp [Cx.A, Cx.ad, has, aadOf_nil, pad16]
    have hK := K s0 (upd (upd r 21#5 0#64) 4#5 ((upd r 21#5 0#64) 24#5)) ps m v k.st hrun hk.1
      (by rw [hA]; exact hrep)
      (by simp [Cx.ad, has, aadOf_nil]) (by simp [upd_apply, h24]) (by
        intro i h1 h2 hn
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
        have n4 : i ≠ 4#5 := by intro e; subst e; simp at h1
        simp [upd_apply, hn.2.2, n4]) (VK.refl v) (by simpa using hm)
    by_cases h23 : r 23#5 = 0#64
    · have e23 : (upd (upd r 21#5 0#64) 4#5 ((upd r 21#5 0#64) 24#5)) 23#5 = 0#64 := by simp [h23]
      simp only [e23, if_true]
      rw [show c.env.pl.base + BitVec.ofNat 64 (0x37c + 4) + 0x30#64 = c.env.pl.base + BitVec.ofNat 64 0x3b0 by
        rw [BitVec.add_assoc]; rfl]
      exact hK.1 h23
    · have e23 : (upd (upd r 21#5 0#64) 4#5 ((upd r 21#5 0#64) 24#5)) 23#5 ≠ 0#64 := by simp [h23]
      simp only [e23, if_false]
      rw [pc4]
      exact hK.2 h23
  · simp only [h0, if_false]
    rw [pc4]
    refine Run.step hrun (fw hP 0x304 _) (ex_add_shift 20#5 19#5 20#5 (by decide) (by decide) (by decide) .LSL 4) ?_
    rw [pc4]
    refine Run.step hrun (fw hP 0x308 _) (ex_mov_xzr 21#5 (by decide)) ?_
    rw [pc4]
    have hpos : 0 < c.g.as.length := by
      rcases Nat.eq_zero_or_pos c.g.as.length with h | h
      · exfalso; apply h0; apply BitVec.eq_of_toNat_eq; rw [h20, h]; rfl
      · exact h
    refine aadLoop c hE S hc k r v ?_ c.g.as.length 0 (by omega) hpos s0 _ ps m v k.st hrun hk.1
      (by rw [List.take_zero, aadOf_nil]; exact hrep) (by simp [h19]) ?_ (by simp [aadOf_nil]) ?_ (VK.refl v)
      (by simpa using hm)
    rotate_left
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h19]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [shift64, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, h20]
      rw [Nat.shiftLeft_eq, show (2:Nat) ^ (4 % 64) = 16 from rfl, Nat.mul_comm]
    · intro i h1 h2 hn
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
      simp [upd_apply, hn.2.1, hn.2.2]
    -- after the loop: the pad
    intro s1 r1 ps1 m1 v1 st1 hrun1 hst1 hrep1 h21 hO hv hm1
    refine Run.step hrun1 (fw hP 0x32c _) (ex_ands_imm 8#5 21#5 (by decide) (by decide) 0x000000000000000f#64) ?_
    rw [pc4]
    refine Run.step hrun1 (fw hP 0x330 (.bCond .EQ 0x1c#64)) (ex_bcond _ _) ?_
    by_cases hz : c.ad.length % 16 = 0
    · have hz' : (r1 21#5 &&& 0x000000000000000f#64) = 0#64 := by
        apply BitVec.eq_of_toNat_eq; rw [and15, h21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c.ad.length < 2 ^ 64 from hc.adl)]; simpa using hz
      simp only [ConditionHolds, hz', beq_self_eq_true, if_true]
      rw [show c.env.pl.base + BitVec.ofNat 64 (0x32c + 4) + 0x1c#64 = c.env.pl.base + BitVec.ofNat 64 0x34c by
        rw [BitVec.add_assoc]; rfl]
      have hA : c.A = c.ad := by rw [cA_eq, pad16_zero _ hz, List.append_nil]
      have hO' : Others (upd r1 8#5 0#64) r [19#5, 20#5, 21#5] := by
        intro i h1 h2 hn
        have n8 : i ≠ 8#5 := by intro e; subst e; simp at h1
        simp only [upd_apply, n8, if_false]; exact hO i h1 h2 hn
      have e23 : (upd r1 8#5 0#64) 23#5 = r 23#5 :=
        hO' 23#5 (by decide) (by decide) (by decide)
      have e24 : (upd r1 8#5 0#64) 24#5 = c.na := by
        rw [hO' 24#5 (by decide) (by decide) (by decide)]; exact h24
      have hO2 : Others (upd (upd r1 8#5 0#64) 4#5 ((upd r1 8#5 0#64) 24#5)) r [19#5, 20#5, 21#5] := by
        intro i h1 h2 hn
        have n4 : i ≠ 4#5 := by intro e; subst e; simp at h1
        simp only [upd_apply, n4, if_false]; exact hO' i h1 h2 hn
      refine at_84c c hE hrun1 (fun h => (K s1 _ _ m1 v1 st1 hrun1 hst1 (by rw [hA]; exact hrep1)
        (by simp [h21]) (by simp [upd_apply]; rw [hO 24#5 (by decide) (by decide) (by decide)]; exact h24) hO2 hv hm1).1 (by rwa [e23] at h))
        (fun h => (K s1 _ _ m1 v1 st1 hrun1 hst1 (by rw [hA]; exact hrep1)
        (by simp [h21]) (by simp [upd_apply]; rw [hO 24#5 (by decide) (by decide) (by decide)]; exact h24) hO2 hv hm1).2 (by rwa [e23] at h))
    · have hz' : (r1 21#5 &&& 0x000000000000000f#64) ≠ 0#64 := by
        intro e; apply hz
        have := congrArg BitVec.toNat e
        rw [and15, h21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c.ad.length < 2 ^ 64 from hc.adl)] at this
        exact this
      have hzb : ((r1 21#5 &&& 0x000000000000000f#64) == 0#64) = false := by simpa using hz'
      simp only [ConditionHolds, hzb, Bool.false_eq_true, if_false]
      rw [pc4]
      refine Run.step hrun1 (fw hP 0x334 _) (ex_movz32 9#5 (by decide) 0x10#16) ?_
      rw [pc4]
      refine f_adrpd hP 0x338 padPre 1#5 (hrun := hrun1) (h := ?_)
      refine Run.step hrun1 (fw hP 0x340 _) (ex_sub_shift0 2#5 9#5 8#5 (by decide) (by decide) (by decide)) ?_
      rw [pc4]
      refine Run.step hrun1 (fw hP 0x344 _) (ex_add_gpr_sp 0#5 (by decide) 0x070#12) ?_
      rw [pc4]
      have hr16 : c.ad.length % 16 < 16 := Nat.mod_lt _ (by decide)
      have hm2 : m1 ⊨ StkP c.sp { k with st := st1 } ∗ (bytesIn true (c.env.pl.ρ padPre) (zeros (16 - c.ad.length % 16)) ∗
          (IoS c.g.vs 0 0 c.R ∗ c.Fix)) := by
        unfold Mem Cx.Fix at hm1
        have h' : m1 ⊨ Lent c.env.pl ∗ (StkP c.sp { k with st := st1 } ∗ IoS c.g.vs 0 0 c.R ∗
            bytesIn c.roK c.ka c.key ∗ bytesIn c.roN c.na c.g.nonce ∗
            arraysPre c.g.roI c.g.roA c.iv c.av c.g.vs c.g.as ∗ aadPost c.g.as ∗
            memRegion (c.sp - BitVec.ofNat 64 4256) 4256 ∗ c.Oth) := Satisfies.of_eq hm1 (by ac_rfl)
        have h2 := lent_pad (pd3 c.env.pl) h' (16 - c.ad.length % 16) (by omega)
        unfold Cx.Fix
        exact Satisfies.of_eq h2 (by ac_rfl)
      have hX : bytesIn true (c.env.pl.ρ padPre) (zeros (16 - c.ad.length % 16)) ∗ (IoS c.g.vs 0 0 c.R ∗ c.Fix) =
          bytesIn true (c.env.pl.ρ padPre) (zeros (16 - c.ad.length % 16)) ∗
          memRegion (c.sp - BitVec.ofNat 64 4192) 4192 ∗ Lent c.env.pl ∗
          (IoS c.g.vs 0 0 c.R ∗ bytesIn c.roK c.ka c.key ∗ bytesIn c.roN c.na c.g.nonce ∗
            arraysPre c.g.roI c.g.roA c.iv c.av c.g.vs c.g.as ∗ aadPost c.g.as ∗
            memRegion (c.sp - BitVec.ofNat 64 4256) (4256 - 4192) ∗ c.Oth) := by
        unfold Cx.Fix
        rw [low_split c.sp 4192 (by omega)]
        ac_rfl
      have hx2 : ((upd (upd (upd (upd r1 8#5 (r1 21#5 &&& 0x000000000000000f#64)) 9#5
          ((((0x10#16).zeroExtend 64).truncate 32).zeroExtend 64)) 1#5 (c.env.pl.ρ padPre)) 2#5
          ((((0x10#16).zeroExtend 64).truncate 32).zeroExtend 64 - (r1 21#5 &&& 0x000000000000000f#64))) 2#5).toNat =
          (zeros (16 - c.ad.length % 16)).length := by
        simp only [upd_apply, if_true, zeros, List.length_replicate]
        rw [BitVec.toNat_sub, and15, h21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c.ad.length < 2 ^ 64 from hc.adl)]
        simp only [BitVec.toNat_setWidth]
        norm_num
        omega
      refine callUpdK S hrun1 (f_call hP 0x348 "CRYPTO_poly1305_update" 10272) hal { k with st := st1 } hst1 _ _ true
        (c.env.pl.ρ padPre) (zeros (16 - c.ad.length % 16)) c.pk c.ad hX (by simp) (by simp) hx2 hrep1 hm2 ?_
      intro sf hA st2 hst2 hrep2 hsf
      refine Run.ofAfter hA ?_
      rw [pc4]
      have hA' : c.ad ++ zeros (16 - c.ad.length % 16) = c.A := by rw [cA_eq, pad16_eq _ hz]
      rw [hA'] at hrep2
      have hm3 : sf.mem ⊨ Mem c { k with st := st2 } 0 := by
        have := Satisfies.drop_mid hsf
        exact this
      have hO' : Others sf.regs.regs r [19#5, 20#5, 21#5] := by
        intro i h1 h2 hn
        rw [hA.kept i h1 h2]
        have n8 : i ≠ 8#5 := by intro e; subst e; simp at h1
        have n9 : i ≠ 9#5 := by intro e; subst e; simp at h1
        have n0 : i ≠ 0#5 := by intro e; subst e; simp at h1
        have n1 : i ≠ 1#5 := by intro e; subst e; simp at h1
        have n2 : i ≠ 2#5 := by intro e; subst e; simp at h1
        simp only [upd_apply, n8, n9, n0, n1, n2, if_false]
        exact hO i h1 h2 hn
      have h21' : sf.regs.regs 21#5 = BitVec.ofNat 64 c.ad.length := by
        rw [hA.kept 21#5 (by decide) (by decide)]; simp [h21]
      have e23 : sf.regs.regs 23#5 = r 23#5 := hO' 23#5 (by decide) (by decide) (by decide)
      have e24 : sf.regs.regs 24#5 = c.na := by rw [hO' 24#5 (by decide) (by decide) (by decide)]; exact h24
      have hO2 : Others (upd sf.regs.regs 4#5 (sf.regs.regs 24#5)) r [19#5, 20#5, 21#5] := by
        intro i h1 h2 hn
        have n4 : i ≠ 4#5 := by intro e; subst e; simp at h1
        simp only [upd_apply, n4, if_false]; exact hO' i h1 h2 hn
      refine at_84c c hE hA.running (fun h => (K sf _ _ _ _ st2 hA.running hst2 hrep2 (by simp [upd_apply, h21'])
        (by simp [upd_apply, e24]) hO2 (VK.trans hA.vkept hv) hm3).1 (by rwa [e23] at h))
        (fun h => (K sf _ _ _ _ st2 hA.running hst2 hrep2 (by simp [upd_apply, h21'])
        (by simp [upd_apply, e24]) hO2 (VK.trans hA.vkept hv) hm3).2 (by rwa [e23] at h))
end

end ChachaPoly2GlueSealC

end
end

section
section
/-! # The exit memory conversion of the C path -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSealC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal ChachaPoly2GlueOpenC

/-- The stack cells as regions. -/
theorem StkP_mem (sp : BitVec 64) (k : Stk) (hk : k.Ok) :
    StkP sp k ⊢ memRegion (sp + 0x20#64) 64 ∗ memRegion (sp + 0x70#64) 512 ∗ memRegion (sp + 0x2b0#64) 145 := by
  have e1 : memRegion (sp + 0x20#64) 64 = memRegion (sp + 0x20#64) 8 ∗ memRegion (sp + 0x28#64) 8 ∗
      memRegion (sp + 0x30#64) 8 ∗ memRegion (sp + 0x38#64) 8 ∗ memRegion (sp + 0x40#64) 8 ∗
      memRegion (sp + 0x48#64) 8 ∗ memRegion (sp + 0x50#64) 8 ∗ memRegion (sp + 0x58#64) 8 := by
    rw [mr_split (sp + 0x20#64) (sp + 0x28#64) 8 56 (by rw [BitVec.add_assoc]; rfl) (by norm_num),
      mr_split (sp + 0x28#64) (sp + 0x30#64) 8 48 (by rw [BitVec.add_assoc]; rfl) (by norm_num),
      mr_split (sp + 0x30#64) (sp + 0x38#64) 8 40 (by rw [BitVec.add_assoc]; rfl) (by norm_num),
      mr_split (sp + 0x38#64) (sp + 0x40#64) 8 32 (by rw [BitVec.add_assoc]; rfl) (by norm_num),
      mr_split (sp + 0x40#64) (sp + 0x48#64) 8 24 (by rw [BitVec.add_assoc]; rfl) (by norm_num),
      mr_split (sp + 0x48#64) (sp + 0x50#64) 8 16 (by rw [BitVec.add_assoc]; rfl) (by norm_num),
      mr_split (sp + 0x50#64) (sp + 0x58#64) 8 8 (by rw [BitVec.add_assoc]; rfl) (by norm_num)]
  have e2 : memRegion (sp + 0x2b0#64) 145 = memRegion (sp + 0x2b0#64) 8 ∗ memRegion (sp + 0x2b8#64) 8 ∗
      memRegion (sp + 0x2c0#64) 64 ∗ memRegion (sp + 0x300#64) 64 ∗ memRegion (sp + 0x340#64) 1 := by
    rw [mr_split (sp + 0x2b0#64) (sp + 0x2b8#64) 8 137 (by rw [BitVec.add_assoc]; rfl) (by norm_num),
      mr_split (sp + 0x2b8#64) (sp + 0x2c0#64) 8 129 (by rw [BitVec.add_assoc]; rfl) (by norm_num),
      mr_split (sp + 0x2c0#64) (sp + 0x300#64) 64 65 (by rw [BitVec.add_assoc]; rfl) (by norm_num),
      mr_split (sp + 0x300#64) (sp + 0x340#64) 64 1 (by rw [BitVec.add_assoc]; rfl) (by norm_num)]
  rw [e1, e2]
  obtain ⟨h1, h2, h3⟩ := hk
  have bst := bytes_entails_memRegion (sp + 0x70#64) k.st
  have bob := bytes_entails_memRegion (sp + 0x2c0#64) k.ob
  have bib := bytes_entails_memRegion (sp + 0x300#64) k.ib
  have bcn := bytes_entails_memRegion (sp + 0x340#64) [k.cnt]
  rw [h1] at bst; rw [h2] at bob; rw [h3] at bib
  simp only [List.length_singleton] at bcn
  unfold StkP
  have e3 : ((sp + 0x20#64) ↦₆₄ k.c20) ∗ ((sp + 0x28#64) ↦₆₄ k.c28) ∗ ((sp + 0x30#64) ↦₆₄ k.c30) ∗
      ((sp + 0x38#64) ↦₆₄ k.c38) ∗ ((sp + 0x40#64) ↦₆₄ k.c40) ∗ ((sp + 0x48#64) ↦₆₄ k.c48) ∗
      ((sp + 0x50#64) ↦₆₄ k.c50) ∗ ((sp + 0x58#64) ↦₆₄ k.c58) ∗ ((sp + 0x70#64) ↦ₛ k.st) ∗
      ((sp + 0x2b0#64) ↦₆₄ k.c2b0) ∗ ((sp + 0x2b8#64) ↦₆₄ k.c2b8) ∗ ((sp + 0x2c0#64) ↦ₛ k.ob) ∗
      ((sp + 0x300#64) ↦ₛ k.ib) ∗ ((sp + 0x340#64) ↦ₛ [k.cnt]) =
      (((sp + 0x20#64) ↦₆₄ k.c20) ∗ ((sp + 0x28#64) ↦₆₄ k.c28) ∗ ((sp + 0x30#64) ↦₆₄ k.c30) ∗
      ((sp + 0x38#64) ↦₆₄ k.c38) ∗ ((sp + 0x40#64) ↦₆₄ k.c40) ∗ ((sp + 0x48#64) ↦₆₄ k.c48) ∗
      ((sp + 0x50#64) ↦₆₄ k.c50) ∗ ((sp + 0x58#64) ↦₆₄ k.c58)) ∗ ((sp + 0x70#64) ↦ₛ k.st) ∗
      (((sp + 0x2b0#64) ↦₆₄ k.c2b0) ∗ ((sp + 0x2b8#64) ↦₆₄ k.c2b8) ∗ ((sp + 0x2c0#64) ↦ₛ k.ob) ∗
      ((sp + 0x300#64) ↦ₛ k.ib) ∗ ((sp + 0x340#64) ↦ₛ [k.cnt])) := by ac_rfl
  rw [e3]
  refine sepConj_mono ?_ (sepConj_mono bst ?_)
  · exact sepConj_mono (cell_mem _ _) (sepConj_mono (cell_mem _ _) (sepConj_mono (cell_mem _ _)
      (sepConj_mono (cell_mem _ _) (sepConj_mono (cell_mem _ _) (sepConj_mono (cell_mem _ _)
      (sepConj_mono (cell_mem _ _) (cell_mem _ _)))))))
  · exact sepConj_mono (cell_mem _ _) (sepConj_mono (cell_mem _ _) (sepConj_mono bob (sepConj_mono bib bcn)))

/-- The tag region after `CRYPTO_poly1305_finish`: what the C path does not touch, with the tag. -/
def Cx.OthT (c : Cx) (tag : List (BitVec 8)) : SepProp :=
  memRegion c.sp 0x20 ∗ ((c.sp + 0x60#64) ↦ₛ leN 8 c.lenp.toNat) ∗ ((c.sp + 0x68#64) ↦ₛ leN 8 c.tagp.toNat) ∗
    ((c.sp + 0x270#64) ↦ₛ tag) ∗ memRegion (c.sp + 0x280#64) 48 ∗ memRegion (c.sp + 0x341#64) 31 ∗ c.F

/-- The memory at the end. -/
theorem exit_mem (c : Cx) (hc : c.Ok) (k : Stk) (hk : k.Ok) {m : Memory}
    (h : m ⊨ StkP c.sp k ∗ IoS c.g.vs 0 (inputs c.g.vs).length c.R ∗
      (bytesIn c.roK c.ka c.key ∗ bytesIn c.roN c.na c.g.nonce ∗
        arraysPre c.g.roI c.g.roA c.iv c.av c.g.vs c.g.as ∗ aadPost c.g.as ∗
        memRegion (c.sp - BitVec.ofNat 64 4256) 4256 ∗ Lent c.env.pl ∗
        c.OthT (aeadTag c.key c.g.nonce (aadOf c.g.as) c.R))) :
    ∃ rest : List (BitVec 8), rest.length = 48 ∧ m ⊨ PostM c rest ∗ c.F := by
  unfold Cx.OthT at h
  have h1 : m ⊨ memRegion (c.sp + 0x280#64) 48 ∗ (StkP c.sp k ∗ IoS c.g.vs 0 (inputs c.g.vs).length c.R ∗
      bytesIn c.roK c.ka c.key ∗ bytesIn c.roN c.na c.g.nonce ∗
      arraysPre c.g.roI c.g.roA c.iv c.av c.g.vs c.g.as ∗ aadPost c.g.as ∗
      memRegion (c.sp - BitVec.ofNat 64 4256) 4256 ∗ Lent c.env.pl ∗ memRegion c.sp 0x20 ∗
      ((c.sp + 0x60#64) ↦ₛ leN 8 c.lenp.toNat) ∗ ((c.sp + 0x68#64) ↦ₛ leN 8 c.tagp.toNat) ∗
      ((c.sp + 0x270#64) ↦ₛ aeadTag c.key c.g.nonce (aadOf c.g.as) c.R) ∗
      memRegion (c.sp + 0x341#64) 31 ∗ c.F) := Satisfies.of_eq h (by ac_rfl)
  obtain ⟨rest, hrl, h2⟩ := region_bytes (by norm_num) h1
  refine ⟨rest, hrl, ?_⟩
  have h3 : m ⊨ IoS c.g.vs 0 (inputs c.g.vs).length c.R ∗ ((c.sp + 0x280#64) ↦ₛ rest) ∗ StkP c.sp k ∗
      bytesIn c.roK c.ka c.key ∗ bytesIn c.roN c.na c.g.nonce ∗
      arraysPre c.g.roI c.g.roA c.iv c.av c.g.vs c.g.as ∗ aadPost c.g.as ∗
      memRegion (c.sp - BitVec.ofNat 64 4256) 4256 ∗ Lent c.env.pl ∗ memRegion c.sp 0x20 ∗
      ((c.sp + 0x60#64) ↦ₛ leN 8 c.lenp.toNat) ∗ ((c.sp + 0x68#64) ↦ₛ leN 8 c.tagp.toNat) ∗
      ((c.sp + 0x270#64) ↦ₛ aeadTag c.key c.g.nonce (aadOf c.g.as) c.R) ∗
      memRegion (c.sp + 0x341#64) 31 ∗ c.F := Satisfies.of_eq h2 (by ac_rfl)
  have hRl : (inputs c.g.vs).length ≤ c.R.length := by rw [R_length]
  have h4 := IoS_post c.R c.g.vs 0 (inputs c.g.vs).length hc.good (by omega) (by omega) h3
  rw [← cutLike_eq] at h4
  have h5 : m ⊨ StkP c.sp k ∗ (iovecsPost c.g.vs (cutLike c.g.vs c.R) ∗ ((c.sp + 0x280#64) ↦ₛ rest) ∗
      bytesIn c.roK c.ka c.key ∗ bytesIn c.roN c.na c.g.nonce ∗
      arraysPre c.g.roI c.g.roA c.iv c.av c.g.vs c.g.as ∗ aadPost c.g.as ∗
      memRegion (c.sp - BitVec.ofNat 64 4256) 4256 ∗ Lent c.env.pl ∗ memRegion c.sp 0x20 ∗
      ((c.sp + 0x60#64) ↦ₛ leN 8 c.lenp.toNat) ∗ ((c.sp + 0x68#64) ↦ₛ leN 8 c.tagp.toNat) ∗
      ((c.sp + 0x270#64) ↦ₛ aeadTag c.key c.g.nonce (aadOf c.g.as) c.R) ∗
      memRegion (c.sp + 0x341#64) 31 ∗ c.F) := Satisfies.of_eq h4 (by ac_rfl)
  have h6 := sat_sep_mono h5 (StkP_mem c.sp k hk)
  have hlow : memRegion (c.sp - BitVec.ofNat 64 4256) (4256 + 0x60) =
      memRegion (c.sp - BitVec.ofNat 64 4256) 4256 ∗ memRegion c.sp 0x20 ∗ memRegion (c.sp + 0x20#64) 64 := by
    rw [show 4256 + 0x60 = 4256 + (0x20 + 64) from rfl,
      mr_split (c.sp - BitVec.ofNat 64 4256) c.sp 4256 (0x20 + 64) (by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        have := c.sp.isLt; omega) (by norm_num),
      mr_split c.sp (c.sp + 0x20#64) 0x20 64 rfl (by norm_num)]
  have hhigh : memRegion (c.sp + 0x2b0#64) 0xb0 = memRegion (c.sp + 0x2b0#64) 145 ∗ memRegion (c.sp + 0x341#64) 31 := by
    rw [show (0xb0 : Nat) = 145 + 31 from rfl,
      mr_split (c.sp + 0x2b0#64) (c.sp + 0x341#64) 145 31 (by rw [BitVec.add_assoc]; rfl) (by norm_num)]
  have htag : ((c.sp + 0x270#64) ↦ₛ (aeadTag c.key c.g.nonce (aadOf c.g.as) c.R ++ rest)) =
      ((c.sp + 0x270#64) ↦ₛ aeadTag c.key c.g.nonce (aadOf c.g.as) c.R) ∗
        ((c.sp + 0x280#64) ↦ₛ rest) := by
    rw [pointsToBytes_append]
    congr 2
    rw [show (aeadTag c.key c.g.nonce (aadOf c.g.as) c.R).length = 16 by
      simp [aeadTag, Poly1305Boringssl.poly1305Mac, Poly1305Boringssl.numTo16LeBytes]]
    rw [BitVec.add_assoc]; rfl
  have hnat : argPost c.g.nonceAt c.na c.g.nonce = bytesIn c.roN c.na c.g.nonce := by rw [hc.nat]; rfl
  unfold PostM
  rw [hlow, hhigh, ← Cx.R, htag, hnat, show (0x200 : Nat) = 512 from rfl]
  exact Satisfies.of_eq h6 (by ac_rfl)

end ChachaPoly2GlueSealC

end
end

section
section
/-! # `calc_tag_post` (text offsets `0x794`–`0x820`, shared with `openv_detached`), keeping `x25`; the call
at `0x744` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSealC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal ChachaPoly2GlueOpenC

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)} {Rep : PolyRep}

set_option maxHeartbeats 1000000 in
/-- `calc_tag_post` from `0x7d8`: the two lengths and `CRYPTO_poly1305_finish`, then the return. -/
theorem ctp_tail (env : LibEnv) (hE : EnvOk cpu env ex) (S : Sibs cpu env ex Rep)
    {s0 : State} (hrun : s0.status = .Running) {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hal : sp &&& 0b1111#64 = 0#64)
    (sa ta : BitVec 64) (st mac pk M : List (BitVec 8)) (nA nC : Nat) (Y : SepProp)
    (a0 a1 b0 b1 c0 c1 d0 d1 : BitVec 64)
    (hst : st.length = 512) (hmac : mac.length = 16) (hnA : nA < 2 ^ 64) (hnC : nC < 2 ^ 64)
    (hrep : Rep sa st pk M)
    (h19 : r 19#5 = ta) (h20 : r 20#5 = sa) (h21 : r 21#5 = BitVec.ofNat 64 nC)
    (h22 : r 22#5 = BitVec.ofNat 64 nA)
    (hm : m ⊨ (sa ↦ₛ st) ∗ (ta ↦ₛ mac) ∗ TF (sp - BitVec.ofNat 64 64) a0 a1 b0 b1 c0 c1 d0 d1 ∗
      memRegion (sp - BitVec.ofNat 64 4256) 4192 ∗ Lent env.pl ∗ Y)
    (K : ∀ (s1 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory) (v' : BitVec 5 → BitVec 128)
      (st' : List (BitVec 8)), s1.status = .Running → st'.length = 512 → r' 25#5 = r 25#5 → r' 29#5 = b0 →
      VK v' v →
      (m' ⊨ (sa ↦ₛ st') ∗
        (ta ↦ₛ Poly1305Boringssl.poly1305Mac ((M ++ numTo8LeBytes nA) ++ numTo8LeBytes nC) pk) ∗
        memRegion (sp - BitVec.ofNat 64 4256) 4256 ∗ Lent env.pl ∗ Y) →
      Run cpu env.pl ex (mkS s1 b1 r' sp ps' m' v') Q) :
    Run cpu env.pl ex (mkS s0 (env.pl.base + BitVec.ofNat 64 0x7d8) r (sp - BitVec.ofNat 64 64) ps m v) Q := by
  have hP := placeable hE
  have halq : (sp - BitVec.ofNat 64 64) &&& 0b1111#64 = 0#64 := al16_sub sp 64 (by norm_num) (by norm_num) hal
  have eU : sp - BitVec.ofNat 64 64 - BitVec.ofNat 64 4192 = sp - BitVec.ofNat 64 4256 :=
    sub_sub_ofNat sp 64 4192 (by norm_num)
  have eF := low_fin sp
  have eL : memRegion (sp - BitVec.ofNat 64 4256) 4256 =
      memRegion (sp - BitVec.ofNat 64 64) 64 ∗ memRegion (sp - BitVec.ofNat 64 4256) 4192 := low_split sp 64 (by norm_num)
  have eS : sp - BitVec.ofNat 64 64 + (0x040#12).zeroExtend 64 = sp := by
    rw [show (0x040#12).zeroExtend 64 = BitVec.ofNat 64 64 from rfl, BitVec.sub_add_cancel]
  generalize hq : sp - BitVec.ofNat 64 64 = q at hm halq eU eF eL eS ⊢
  have e8 : (0x008#12).zeroExtend 64 = 8#64 := rfl
  -- the AAD length
  refine Run.step hrun (fw2 hP 0x7d8 _) (ex_add_gpr_sp 1#5 (by decide) 0x008#12) ?_
  rw [pc4]
  refine Run.step hrun (fw2 hP 0x7dc _) (ex_mov 0#5 20#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step hrun (fw2 hP 0x7e0 _) (ex_movz32 2#5 (by decide) 0x0008#16) ?_
  rw [pc4]
  have hT : m ⊨ TF q a0 a1 b0 b1 c0 c1 d0 d1 ∗ ((sa ↦ₛ st) ∗ (ta ↦ₛ mac) ∗
      memRegion (sp - BitVec.ofNat 64 4256) 4192 ∗ Lent env.pl ∗ Y) := Satisfies.of_eq hm (by ac_rfl)
  obtain ⟨cw, hW⟩ := tf_w1 hT
  refine Run.step hrun (fw2 hP 0x7e4 _) (ex_str64_sp 22#5 (by decide) 0x0000000000000008#64 halq cw) ?_
  rw [pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h22]
  have hm1 := hW (BitVec.ofNat 64 nA)
  rw [tf_cell1, tn64 nA hnA, leN_eq_num8] at hm1
  refine callUpdate S hrun (f_call hP 0x7e8 "CRYPTO_poly1305_update" 10272) halq false st pk M (numTo8LeBytes nA)
    hst ?_ ?_ (TF1 q a0 b0 b1 c0 c1 d0 d1 ∗ (ta ↦ₛ mac) ∗ Y) ?_ ?_
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h20]; exact hrep
  · simp only [upd_apply, if_true, num8_length]; rfl
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h20]
    rw [e8, bytesIn_false, eU]
    exact Satisfies.of_eq hm1 (by ac_rfl)
  intro sf1 hA1 st1 hst1 hrep1 hsf1
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h20] at hsf1 hrep1
  rw [e8, bytesIn_false, eU] at hsf1
  have hT1 : sf1.mem ⊨ TF q a0 (BitVec.ofNat 64 nA) b0 b1 c0 c1 d0 d1 ∗ ((sa ↦ₛ st1) ∗ (ta ↦ₛ mac) ∗
      memRegion (sp - BitVec.ofNat 64 4256) 4192 ∗ Lent env.pl ∗ Y) := by
    rw [tf_cell1, tn64 nA hnA, leN_eq_num8]
    exact Satisfies.of_eq hsf1 (by ac_rfl)
  refine Run.ofAfter hA1 ?_
  rw [pc4]
  have hrun1 := hA1.running
  have k19 : sf1.regs.regs 19#5 = ta := by rw [hA1.kept 19#5 (by decide) (by decide)]; simp [h19]
  have k20 : sf1.regs.regs 20#5 = sa := by rw [hA1.kept 20#5 (by decide) (by decide)]; simp [h20]
  have k21 : sf1.regs.regs 21#5 = BitVec.ofNat 64 nC := by rw [hA1.kept 21#5 (by decide) (by decide)]; simp [h21]
  have k25 : sf1.regs.regs 25#5 = r 25#5 := by rw [hA1.kept 25#5 (by decide) (by decide)]; simp
  -- the ciphertext length
  refine Run.step hrun1 (fw2 hP 0x7ec _) (ex_add_gpr_sp 1#5 (by decide) 0x008#12) ?_
  rw [pc4]
  refine Run.step hrun1 (fw2 hP 0x7f0 _) (ex_mov 0#5 20#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step hrun1 (fw2 hP 0x7f4 _) (ex_movz32 2#5 (by decide) 0x0008#16) ?_
  rw [pc4]
  obtain ⟨cw2, hW2⟩ := tf_w1 hT1
  refine Run.step hrun1 (fw2 hP 0x7f8 _) (ex_str64_sp 21#5 (by decide) 0x0000000000000008#64 halq cw2) ?_
  rw [pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, k21]
  have hm2 := hW2 (BitVec.ofNat 64 nC)
  rw [tf_cell1, tn64 nC hnC, leN_eq_num8] at hm2
  refine callUpdate S hrun1 (f_call hP 0x7fc "CRYPTO_poly1305_update" 10272) halq false st1 pk
    (M ++ numTo8LeBytes nA) (numTo8LeBytes nC) hst1 ?_ ?_ (TF1 q a0 b0 b1 c0 c1 d0 d1 ∗ (ta ↦ₛ mac) ∗ Y) ?_ ?_
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, k20]; exact hrep1
  · simp only [upd_apply, if_true, num8_length]; rfl
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, k20]
    rw [e8, bytesIn_false, eU]
    exact Satisfies.of_eq hm2 (by ac_rfl)
  intro sf2 hA2 st2 hst2 hrep2 hsf2
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, k20] at hsf2 hrep2
  rw [e8, bytesIn_false, eU] at hsf2
  have hT2 : sf2.mem ⊨ TF q a0 (BitVec.ofNat 64 nC) b0 b1 c0 c1 d0 d1 ∗ ((sa ↦ₛ st2) ∗ (ta ↦ₛ mac) ∗
      memRegion (sp - BitVec.ofNat 64 4256) 4192 ∗ Lent env.pl ∗ Y) := by
    rw [tf_cell1, tn64 nC hnC, leN_eq_num8]
    exact Satisfies.of_eq hsf2 (by ac_rfl)
  refine Run.ofAfter hA2 ?_
  rw [pc4]
  have hrun2 := hA2.running
  have k19' : sf2.regs.regs 19#5 = ta := by rw [hA2.kept 19#5 (by decide) (by decide)]; simp [k19]
  have k20' : sf2.regs.regs 20#5 = sa := by rw [hA2.kept 20#5 (by decide) (by decide)]; simp [k20]
  have k25' : sf2.regs.regs 25#5 = r 25#5 := by rw [hA2.kept 25#5 (by decide) (by decide)]; simp [k25]
  -- the tag
  refine Run.step hrun2 (fw2 hP 0x800 _) (ex_mov 0#5 20#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step hrun2 (fw2 hP 0x804 _) (ex_mov 1#5 19#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine callFinish S hrun2 (f_call hP 0x808 "CRYPTO_poly1305_finish" 11024) halq st2 pk
    ((M ++ numTo8LeBytes nA) ++ numTo8LeBytes nC) mac hst2 ?_ hmac
    (TF q a0 (BitVec.ofNat 64 nC) b0 b1 c0 c1 d0 d1 ∗ memRegion (sp - BitVec.ofNat 64 4256) 16 ∗ Y) ?_ ?_
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, k20']; exact hrep2
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, k20', k19']
    rw [eF] at hT2
    exact Satisfies.of_eq hT2 (by ac_rfl)
  intro sf3 hA3 st3 hst3 hsf3
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, k20', k19'] at hsf3
  refine Run.ofAfter hA3 ?_
  rw [pc4]
  have hrun3 := hA3.running
  have hT3 : sf3.mem ⊨ TF q a0 (BitVec.ofNat 64 nC) b0 b1 c0 c1 d0 d1 ∗ ((sa ↦ₛ st3) ∗
      (ta ↦ₛ Poly1305Boringssl.poly1305Mac ((M ++ numTo8LeBytes nA) ++ numTo8LeBytes nC) pk) ∗
      memRegion (q - BitVec.ofNat 64 4176) 4176 ∗ Lent env.pl ∗ memRegion (sp - BitVec.ofNat 64 4256) 16 ∗ Y) :=
    Satisfies.of_eq hsf3 (by ac_rfl)
  obtain ⟨_, _, rd1, rd2⟩ := tf_rd hT3
  obtain ⟨_, _, rc1, rc2⟩ := tf_rc hT3
  obtain ⟨vb0, vb1, rb1, rb2⟩ := tf_rb hT3
  refine Run.step hrun3 (fw2 hP 0x80c _) (ex_ldp64_sp 20#5 19#5 (by decide) (by decide) 0x0000000000000030#64
    halq rd1 rd2) ?_
  rw [pc4]
  refine Run.step hrun3 (fw2 hP 0x810 _) (ex_ldp64_sp 22#5 21#5 (by decide) (by decide) 0x0000000000000020#64
    halq rc1 rc2) ?_
  rw [pc4]
  refine Run.step hrun3 (fw2 hP 0x814 _) (ex_ldp64_sp 29#5 30#5 (by decide) (by decide) 0x0000000000000010#64
    halq rb1 rb2) ?_
  rw [pc4]
  refine Run.step hrun3 (fw2 hP 0x818 _) (ex_add_spsp 0x040#12) ?_
  rw [pc4, eS]
  refine Run.step hrun3 (fw2 hP 0x81c _) ex_ret ?_
  have e30 : (upd (upd (upd (upd (upd (upd sf3.regs.regs 20#5 (sf3.mem.read64 (q + 0x0000000000000030#64))) 19#5
      (sf3.mem.read64 (q + 0x0000000000000030#64 + 8#64))) 22#5 (sf3.mem.read64 (q + 0x0000000000000020#64))) 21#5
      (sf3.mem.read64 (q + 0x0000000000000020#64 + 8#64))) 29#5 (sf3.mem.read64 (q + 0x0000000000000010#64))) 30#5
      (sf3.mem.read64 (q + 0x0000000000000010#64 + 8#64))) 30#5 = b1 := by
    simp only [upd_apply, if_true]; exact vb1
  rw [e30]
  refine K _ _ _ _ _ st3 hrun3 hst3 ?_ ?_ ?_ ?_
  · simp only [upd_apply, BitVec.reduceEq, if_false]
    rw [hA3.kept 25#5 (by decide) (by decide)]
    simp [k25']
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; exact vb0
  · exact VK.trans hA3.vkept (VK.trans hA2.vkept hA1.vkept)
  · have h4 := sat_sep_mono hT3 (tf_mem _ _ _ _ _ _ _ _ _)
    rw [eL, eF]
    exact Satisfies.of_eq h4 (by ac_rfl)

set_option maxHeartbeats 1000000 in
/-- `calc_tag_post` (`0x794`): the frame, the padding of the ciphertext, then `ctp_tail`. -/
theorem ctp (env : LibEnv) (hE : EnvOk cpu env ex) (S : Sibs cpu env ex Rep)
    {s0 : State} (hrun : s0.status = .Running) {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hal : sp &&& 0b1111#64 = 0#64)
    (sa ta : BitVec 64) (st mac pk M ct : List (BitVec 8)) (nA : Nat) (Y : SepProp)
    (hst : st.length = 512) (hmac : mac.length = 16) (hnA : nA < 2 ^ 64) (hnC : ct.length < 2 ^ 64)
    (hrep : Rep sa st pk M)
    (h0 : r 0#5 = sa) (h1 : r 1#5 = ta) (h2 : r 2#5 = BitVec.ofNat 64 ct.length) (h3 : r 3#5 = BitVec.ofNat 64 nA)
    (hm : m ⊨ (sa ↦ₛ st) ∗ (ta ↦ₛ mac) ∗ memRegion (sp - BitVec.ofNat 64 4256) 4256 ∗ Lent env.pl ∗ Y)
    (K : ∀ (s1 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory) (v' : BitVec 5 → BitVec 128)
      (st' : List (BitVec 8)), s1.status = .Running → st'.length = 512 → r' 25#5 = r 25#5 → r' 29#5 = r 29#5 →
      VK v' v →
      (m' ⊨ (sa ↦ₛ st') ∗
        (ta ↦ₛ Poly1305Boringssl.poly1305Mac (((M ++ pad16 ct) ++ numTo8LeBytes nA) ++ numTo8LeBytes ct.length) pk) ∗
        memRegion (sp - BitVec.ofNat 64 4256) 4256 ∗ Lent env.pl ∗ Y) →
      Run cpu env.pl ex (mkS s1 (r 30#5) r' sp ps' m' v') Q) :
    Run cpu env.pl ex (mkS s0 (env.pl.base + BitVec.ofNat 64 0x794) r sp ps m v) Q := by
  have hP := placeable hE
  have halq : (sp - BitVec.ofNat 64 64) &&& 0b1111#64 = 0#64 := al16_sub sp 64 (by norm_num) (by norm_num) hal
  have eL : memRegion (sp - BitVec.ofNat 64 4256) 4256 =
      memRegion (sp - BitVec.ofNat 64 64) 64 ∗ memRegion (sp - BitVec.ofNat 64 4256) 4192 := low_split sp 64 (by norm_num)
  have eU : sp - BitVec.ofNat 64 64 - BitVec.ofNat 64 4192 = sp - BitVec.ofNat 64 4256 :=
    sub_sub_ofNat sp 64 4192 (by norm_num)
  refine Run.step hrun (fw2 hP 0x794 _) (ex_sub_spsp 0x040#12) ?_
  rw [pc4, show sp - (0x040#12).zeroExtend 64 = sp - BitVec.ofNat 64 64 from rfl]
  rw [eL] at hm
  have hm0 : m ⊨ memRegion (sp - BitVec.ofNat 64 64) 64 ∗ ((sa ↦ₛ st) ∗ (ta ↦ₛ mac) ∗
      memRegion (sp - BitVec.ofNat 64 4256) 4192 ∗ Lent env.pl ∗ Y) := Satisfies.of_eq hm (by ac_rfl)
  obtain ⟨a0, a1, b0, b1, c0, c1, d0, d1, hT⟩ := tf_intro hm0
  generalize hq : sp - BitVec.ofNat 64 64 = q at hT halq eU ⊢
  -- the saves
  obtain ⟨cw1, cw2, hWc⟩ := tf_wc hT
  refine Run.step hrun (fw2 hP 0x798 _) (ex_stp64_sp 22#5 21#5 (by decide) (by decide) 0x0000000000000020#64
    halq cw1 cw2) ?_
  rw [pc4]
  have hT1 := hWc (r 22#5) (r 21#5)
  refine Run.step hrun (fw2 hP 0x79c _) (ex_mov 22#5 3#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step hrun (fw2 hP 0x7a0 _) (ex_mov 21#5 2#5 (by decide) (by decide)) ?_
  rw [pc4]
  obtain ⟨dw1, dw2, hWd⟩ := tf_wd hT1
  refine Run.step hrun (fw2 hP 0x7a4 _) (ex_stp64_sp 20#5 19#5 (by decide) (by decide) 0x0000000000000030#64
    halq dw1 dw2) ?_
  rw [pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false]
  have hT2 := hWd (r 20#5) (r 19#5)
  refine Run.step hrun (fw2 hP 0x7a8 _) (ex_mov 19#5 1#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step hrun (fw2 hP 0x7ac _) (ex_ands_imm 8#5 2#5 (by decide) (by decide) 0x000000000000000f#64) ?_
  rw [pc4]
  refine Run.step hrun (fw2 hP 0x7b0 _) (ex_mov 20#5 0#5 (by decide) (by decide)) ?_
  rw [pc4]
  obtain ⟨bw1, bw2, hWb⟩ := tf_wb hT2
  refine Run.step hrun (fw2 hP 0x7b4 _) (ex_stp64_sp 29#5 30#5 (by decide) (by decide) 0x0000000000000010#64
    halq bw1 bw2) ?_
  rw [pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false]
  have hT3 := hWb (r 29#5) (r 30#5)
  refine Run.step hrun (fw2 hP 0x7b8 _) (ex_add_gpr_sp 29#5 (by decide) 0x010#12) ?_
  rw [pc4]
  refine Run.step hrun (fw2 hP 0x7bc (.bCond .EQ 0x1c#64)) (ex_bcond _ _) ?_
  simp only [h2]
  have hT3' : ((((((m.write64 (q + 0x0000000000000020#64) (r 22#5)).write64 (q + 0x0000000000000020#64 + 8#64)
      (r 21#5)).write64 (q + 0x0000000000000030#64) (r 20#5)).write64 (q + 0x0000000000000030#64 + 8#64)
      (r 19#5)).write64 (q + 0x0000000000000010#64) (r 29#5)).write64 (q + 0x0000000000000010#64 + 8#64) (r 30#5)) ⊨
      (sa ↦ₛ st) ∗ (ta ↦ₛ mac) ∗ TF q a0 a1 (r 29#5) (r 30#5) (r 22#5) (r 21#5) (r 20#5) (r 19#5) ∗
        memRegion (sp - BitVec.ofNat 64 4256) 4192 ∗ Lent env.pl ∗ Y := Satisfies.of_eq hT3 (by ac_rfl)
  generalize hM6 : ((((((m.write64 (q + 0x0000000000000020#64) (r 22#5)).write64 (q + 0x0000000000000020#64 + 8#64)
      (r 21#5)).write64 (q + 0x0000000000000030#64) (r 20#5)).write64 (q + 0x0000000000000030#64 + 8#64)
      (r 19#5)).write64 (q + 0x0000000000000010#64) (r 29#5)).write64 (q + 0x0000000000000010#64 + 8#64) (r 30#5)) = m6 at hT3' ⊢
  by_cases hz : ct.length % 16 = 0
  · have hz' : (BitVec.ofNat 64 ct.length &&& 0x000000000000000f#64) = 0#64 := by
      apply BitVec.eq_of_toNat_eq; rw [and15, tn64 _ hnC]; simpa using hz
    simp only [ConditionHolds, hz', beq_self_eq_true, if_true]
    rw [show env.pl.base + BitVec.ofNat 64 (0x7b8 + 4) + 0x1c#64 = env.pl.base + BitVec.ofNat 64 0x7d8 by
      rw [BitVec.add_assoc]; rfl]
    subst hq
    refine ctp_tail env hE S hrun hal sa ta st mac pk (M ++ pad16 ct) nA ct.length Y a0 a1 (r 29#5) (r 30#5)
      (r 22#5) (r 21#5) (r 20#5) (r 19#5) hst hmac hnA hnC (by rw [pad16_zero _ hz, List.append_nil]; exact hrep)
      (by simp [h1]) (by simp [h0]) (by simp [h2]) (by simp [h3]) hT3' ?_
    intro s1 r' ps' m' v' st' hr1 hst' h25 h29 hv hm'
    exact K s1 r' ps' m' v' st' hr1 hst' (by rw [h25]; simp) h29 hv hm'
  · have hz' : (BitVec.ofNat 64 ct.length &&& 0x000000000000000f#64) ≠ 0#64 := by
      intro e; apply hz
      have := congrArg BitVec.toNat e
      rw [and15, tn64 _ hnC] at this
      exact this
    have hzb : ((BitVec.ofNat 64 ct.length &&& 0x000000000000000f#64) == 0#64) = false := by simpa using hz'
    simp only [ConditionHolds, hzb, Bool.false_eq_true, if_false]
    rw [pc4]
    refine Run.step hrun (fw2 hP 0x7c0 _) (ex_movz32 9#5 (by decide) 0x10#16) ?_
    rw [pc4]
    refine f_adrpd hP 0x7c4 padPost 1#5 (hrun := hrun) (h := ?_)
    refine Run.step hrun (fw2 hP 0x7cc _) (ex_sub_shift0 2#5 9#5 8#5 (by decide) (by decide) (by decide)) ?_
    rw [pc4]
    refine Run.step hrun (fw2 hP 0x7d0 _) (ex_mov 0#5 20#5 (by decide) (by decide)) ?_
    rw [pc4]
    have hr16 : ct.length % 16 < 16 := Nat.mod_lt _ (by decide)
    have hm2 : m6 ⊨ (sa ↦ₛ st) ∗ bytesIn true (env.pl.ρ padPost) (zeros (16 - ct.length % 16)) ∗
        memRegion (q - BitVec.ofNat 64 4192) 4192 ∗ Lent env.pl ∗
        (TF q a0 a1 (r 29#5) (r 30#5) (r 22#5) (r 21#5) (r 20#5) (r 19#5) ∗ (ta ↦ₛ mac) ∗ Y) := by
      have h' : m6 ⊨ Lent env.pl ∗ ((sa ↦ₛ st) ∗ (ta ↦ₛ mac) ∗
          TF q a0 a1 (r 29#5) (r 30#5) (r 22#5) (r 21#5) (r 20#5) (r 19#5) ∗
          memRegion (sp - BitVec.ofNat 64 4256) 4192 ∗ Y) := Satisfies.of_eq hT3' (by ac_rfl)
      have h2' := lent_pad (pd4 env.pl) h' (16 - ct.length % 16) (by omega)
      rw [eU]
      exact Satisfies.of_eq h2' (by ac_rfl)
    refine callUpdate S hrun (f_call hP 0x7d4 "CRYPTO_poly1305_update" 10272) halq true st pk M
      (zeros (16 - ct.length % 16)) hst ?_ ?_
      (TF q a0 a1 (r 29#5) (r 30#5) (r 22#5) (r 21#5) (r 20#5) (r 19#5) ∗ (ta ↦ₛ mac) ∗ Y) ?_ ?_
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h0]; exact hrep
    · simp only [upd_apply, if_true, zeros, List.length_replicate, BitVec.reduceEq, if_false, h2]
      rw [BitVec.toNat_sub, and15, tn64 _ hnC]
      simp only [BitVec.toNat_setWidth]
      norm_num
      omega
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h0]
      exact hm2
    intro sf hA st1 hst1 hrep1 hsf
    simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h0] at hsf hrep1
    rw [← pad16_eq _ hz] at hrep1
    refine Run.ofAfter hA ?_
    rw [pc4]
    have hsf' : sf.mem ⊨ (sa ↦ₛ st1) ∗ (bytesIn true (env.pl.ρ padPost) (zeros (16 - ct.length % 16)) ∗
        ((ta ↦ₛ mac) ∗ TF q a0 a1 (r 29#5) (r 30#5) (r 22#5) (r 21#5) (r 20#5) (r 19#5) ∗
          memRegion (q - BitVec.ofNat 64 4192) 4192 ∗ Lent env.pl ∗ Y)) := Satisfies.of_eq hsf (by ac_rfl)
    have hsf2 := Satisfies.drop_mid hsf'
    rw [eU] at hsf2
    subst hq
    refine ctp_tail env hE S hA.running hal sa ta st1 mac pk (M ++ pad16 ct) nA ct.length Y a0 a1 (r 29#5) (r 30#5)
      (r 22#5) (r 21#5) (r 20#5) (r 19#5) hst1 hmac hnA hnC hrep1
      (by rw [hA.kept 19#5 (by decide) (by decide)]; simp [h1])
      (by rw [hA.kept 20#5 (by decide) (by decide)]; simp [h0])
      (by rw [hA.kept 21#5 (by decide) (by decide)]; simp [h2])
      (by rw [hA.kept 22#5 (by decide) (by decide)]; simp [h3]) hsf2 ?_
    intro s1 r' ps' m' v' st' hr1 hst' h25 h29 hv hm'
    refine K s1 r' ps' m' v' st' hr1 hst' ?_ h29 (VK.trans hv hA.vkept) hm'
    rw [h25, hA.kept 25#5 (by decide) (by decide)]; simp

theorem low_tag (sp : BitVec 64) : memRegion (sp + 0x270#64) 64 =
    memRegion (sp + 0x270#64) 16 ∗ memRegion (sp + 0x280#64) 48 :=
  mr_split _ _ 16 48 (by rw [BitVec.add_assoc]; rfl) (by norm_num)

set_option maxHeartbeats 1000000 in
/-- `0x744`–`0x754`: `calc_tag_post(state, tag, ct_len, ad_len)`, to the tail at `0x758`. -/
theorem seg_tag (c : Cx) (hE : EnvOk cpu c.env ex) (S : Sibs cpu c.env ex Rep) (hc : c.Ok)
    {s0 : State} (hrun : s0.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (k : Stk) (hk : k.Ok) (tl fp : BitVec 64) (v0 : BitVec 5 → BitVec 128)
    (hrep : Rep (c.sp + 0x70#64) k.st c.pk (c.A ++ c.R))
    (h21 : r 21#5 = BitVec.ofNat 64 c.ad.length) (h19 : r 19#5 = BitVec.ofNat 64 c.ct.length)
    (h25 : r 25#5 = tl) (h29 : r 29#5 = fp) (hv : VK v v0)
    (hm : m ⊨ Mem c k c.ct.length) :
    Run cpu c.env.pl ex (mkS s0 (c.env.pl.base + BitVec.ofNat 64 0x744) r c.sp ps m v) (QF c tl fp v0) := by
  have hP := placeable hE
  have hal := hc.al
  have hRl : c.R.length = c.ct.length := R_length c
  have hnC : c.R.length < 2 ^ 64 := by have := hc.tot; unfold Cx.ct at hRl; omega
  refine Run.step hrun (fw hP 0x744 _) (ex_add_gpr_sp 0#5 (by decide) 0x070#12) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x748 _) (ex_add_gpr_sp 1#5 (by decide) 0x270#12) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x74c _) (ex_mov 2#5 19#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x750 _) (ex_mov 3#5 21#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step hrun
    (f_call hP 0x754 "_ZL13calc_tag_postPA512_hPhmm [crypto_cipher_e_chacha20poly1305_cc]" 1940) (ex_bl _) ?_
  rw [show c.env.pl.base + BitVec.ofNat 64 (0x750 + 4) + (c.env.pl.base + BitVec.ofNat 64 1940 -
      (c.env.pl.base + BitVec.ofNat 64 0x754)) = c.env.pl.base + BitVec.ofNat 64 0x794 by
    rw [BitVec.add_comm, BitVec.sub_add_cancel]]
  -- the memory
  unfold Mem Cx.Fix Cx.Oth at hm
  rw [low_tag, StkP_st_eq] at hm
  have hm1 : m ⊨ memRegion (c.sp + 0x270#64) 16 ∗ (((c.sp + 0x70#64) ↦ₛ k.st) ∗ memRegion (c.sp - BitVec.ofNat 64 4256) 4256 ∗
      Lent c.env.pl ∗ (StkP_st c.sp k ∗ IoS c.g.vs 0 c.ct.length c.R ∗ bytesIn c.roK c.ka c.key ∗
        bytesIn c.roN c.na c.g.nonce ∗ arraysPre c.g.roI c.g.roA c.iv c.av c.g.vs c.g.as ∗ aadPost c.g.as ∗
        memRegion c.sp 0x20 ∗ ((c.sp + 0x60#64) ↦ₛ leN 8 c.lenp.toNat) ∗ ((c.sp + 0x68#64) ↦ₛ leN 8 c.tagp.toNat) ∗
        memRegion (c.sp + 0x280#64) 48 ∗ memRegion (c.sp + 0x341#64) 31 ∗ c.F)) := Satisfies.of_eq hm (by ac_rfl)
  obtain ⟨mac, hmac, hm2⟩ := region_bytes (by norm_num) hm1
  have hm3 : m ⊨ ((c.sp + 0x70#64) ↦ₛ k.st) ∗ ((c.sp + 0x270#64) ↦ₛ mac) ∗
      memRegion (c.sp - BitVec.ofNat 64 4256) 4256 ∗ Lent c.env.pl ∗
      (StkP_st c.sp k ∗ IoS c.g.vs 0 c.ct.length c.R ∗ bytesIn c.roK c.ka c.key ∗
        bytesIn c.roN c.na c.g.nonce ∗ arraysPre c.g.roI c.g.roA c.iv c.av c.g.vs c.g.as ∗ aadPost c.g.as ∗
        memRegion c.sp 0x20 ∗ ((c.sp + 0x60#64) ↦ₛ leN 8 c.lenp.toNat) ∗ ((c.sp + 0x68#64) ↦ₛ leN 8 c.tagp.toNat) ∗
        memRegion (c.sp + 0x280#64) 48 ∗ memRegion (c.sp + 0x341#64) 31 ∗ c.F) := Satisfies.of_eq hm2 (by ac_rfl)
  refine ctp c.env hE S hrun hal (c.sp + 0x70#64) (c.sp + 0x270#64) k.st mac c.pk (c.A ++ c.R) c.R c.ad.length _
    hk.1 hmac hc.adl hnC hrep (by simp) (by simp) (by simp [h19, hRl]) (by simp [h21]) hm3 ?_
  intro s1 r' ps' m' v' st' hr1 hst' e25 e29 hv' hm'
  simp only [upd_apply, if_true]
  rw [show c.env.pl.base + BitVec.ofNat 64 (0x744 + 4 + 4 + 4 + 4) + 4#64 = c.env.pl.base + BitVec.ofNat 64 0x758 from
    pc4 _ _]
  refine Run.done ⟨hr1, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · show r' 25#5 = tl
    rw [e25]; simp [h25]
  · show r' 29#5 = fp
    rw [e29]; simp [h29]
  · exact VK.trans hv' hv
  · have hmsg : (((c.A ++ c.R) ++ pad16 c.R) ++ numTo8LeBytes c.ad.length) ++ numTo8LeBytes c.R.length =
        macData c.ad c.R := tag_msg c.ad c.R
    rw [Cx.pk, hmsg] at hm'
    simp only [Cx.ad] at hm'
    have hk' : Stk.Ok { k with st := st' } := ⟨hst', hk.2.1, hk.2.2⟩
    refine exit_mem c hc { k with st := st' } hk' ?_
    unfold Cx.OthT
    rw [show aeadTag c.key c.g.nonce (aadOf c.g.as) c.R = Poly1305Boringssl.poly1305Mac
      (macData (aadOf c.g.as) c.R) (poly1305KeyGen c.key c.g.nonce) from rfl]
    rw [StkP_st_eq]
    have e : StkP_st c.sp { k with st := st' } = StkP_st c.sp k := rfl
    rw [e]
    exact Satisfies.of_eq hm' (by ac_rfl)

end

end ChachaPoly2GlueSealC

end
end

section
section
/-! # Direct calls on a window of one iovec (`CRYPTO_chacha_20` into the output, then
`CRYPTO_poly1305_update` over the ciphertext just written); the final direct piece (`0x718`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSealC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal ChachaPoly2GlueOpenC

/-- The ciphertext window of a direct call at a block boundary `p`. -/
theorem dir_win (c : Cx) (j : Nat) (hj : j < c.g.vs.length) (p L : Nat) (h1 : stOf c.g.vs j ≤ p)
    (h2 : p + L ≤ stOf c.g.vs (j + 1)) (hp : p % 64 = 0) :
    chacha20Encrypt c.key (1#32 + BitVec.ofNat 32 (p / 64)) c.g.nonce ((c.ct.drop p).take L) =
      (c.R.drop p).take L := by
  have hle := stOf_le c.g.vs (j + 1)
  rw [Cx.R, chacha_window c.key 1#32 c.g.nonce (inputs c.g.vs) p L hp (by omega)]
  rfl

/-- The memory around a direct `CRYPTO_chacha_20` on `L` bytes of iovec `j` at position `p`, and the
ciphertext window afterwards, for the update. -/
theorem dir_pre (c : Cx) (hc : c.Ok) {m : Memory} {k : Stk} {p : Nat} (j : Nat) (hj : j < c.g.vs.length)
    (L : Nat) (h1 : stOf c.g.vs j ≤ p) (h2 : p + L ≤ stOf c.g.vs (j + 1)) (hp : p % 64 = 0)
    (hm : m ⊨ Mem c k p) :
    ∃ (io : IoBuf) (O : SepProp), io.NoAlias ∧
      io.inp = c.g.vs[j].inp + BitVec.ofNat 64 (p - stOf c.g.vs j) ∧
      io.out = c.g.vs[j].out + BitVec.ofNat 64 (p - stOf c.g.vs j) ∧
      io.x = (c.ct.drop p).take L ∧ io.o.length = L ∧
      (m ⊨ StkP c.sp k ∗ (io.pre ∗ (O ∗ c.Fix))) ∧
      ∀ (m' : Memory) (k' : Stk), (m' ⊨ StkP c.sp k' ∗ (((io.out ↦ₛ (c.R.drop p).take L) ∗ ioIn io) ∗
        (O ∗ c.Fix))) → m' ⊨ Mem c k' (p + L) := by
  have hm' : m ⊨ IoS c.g.vs 0 p c.R ∗ (StkP c.sp k ∗ c.Fix) := by
    unfold Mem at hm; exact Satisfies.of_eq hm (by ac_rfl)
  obtain ⟨O, ow, hol, _, hpre, hpost⟩ := IoS_sub hc.good c.key c.g.nonce rfl j hj p L h1 h2 hp hm'
  have hna : c.g.vs[j].NoAlias := (hc.good _ (List.getElem_mem hj)).1
  have hs := stOf_succ c.g.vs j hj
  have hx : (subIo c.g.vs[j] (p - stOf c.g.vs j) L ow).x = (c.ct.drop p).take L := by
    show (c.g.vs[j].x.drop (p - stOf c.g.vs j)).take L = ((inputs c.g.vs).drop p).take L
    rw [← inputs_slice c.g.vs j hj _ L (by omega), show stOf c.g.vs j + (p - stOf c.g.vs j) = p by omega]
  have hna' : (subIo c.g.vs[j] (p - stOf c.g.vs j) L ow).NoAlias := hna
  refine ⟨subIo c.g.vs[j] (p - stOf c.g.vs j) L ow, O, hna', rfl, rfl, hx, hol, ?_, ?_⟩
  · exact Satisfies.of_eq hpre (by ac_rfl)
  · intro m' k' h'
    have hw := dir_win c j hj p L h1 h2 hp
    rw [← hx] at hw
    have h'' : m' ⊨ (subIo c.g.vs[j] (p - stOf c.g.vs j) L ow).post
        (chacha20Encrypt c.key (1#32 + BitVec.ofNat 32 (p / 64)) c.g.nonce
          (c.g.vs[j].x.drop (p - stOf c.g.vs j) |>.take L)) ∗ (O ∗ (StkP c.sp k' ∗ c.Fix)) := by
      have e : (c.g.vs[j].x.drop (p - stOf c.g.vs j)).take L = (subIo c.g.vs[j] (p - stOf c.g.vs j) L ow).x := rfl
      rw [e, hw, post_eq _ hna']
      exact Satisfies.of_eq h' (by ac_rfl)
    have := hpost m' (StkP c.sp k' ∗ c.Fix) h''
    unfold Mem; exact Satisfies.of_eq this (by ac_rfl)

theorem fix_upd (c : Cx) (X Y : SepProp) :
    X ∗ (Y ∗ c.Fix) = X ∗ memRegion (c.sp - BitVec.ofNat 64 4192) 4192 ∗ Lent c.env.pl ∗
      (Y ∗ bytesIn c.roK c.ka c.key ∗ bytesIn c.roN c.na c.g.nonce ∗
        arraysPre c.g.roI c.g.roA c.iv c.av c.g.vs c.g.as ∗ aadPost c.g.as ∗
        memRegion (c.sp - BitVec.ofNat 64 4256) (4256 - 4192) ∗ c.Oth) := by
  unfold Cx.Fix
  rw [low_split c.sp 4192 (by omega)]
  ac_rfl

theorem fix_cha (c : Cx) (X Y : SepProp) :
    X ∗ (Y ∗ c.Fix) = X ∗ bytesIn c.roK c.ka c.key ∗ bytesIn c.roN c.na c.g.nonce ∗
      memRegion (c.sp - BitVec.ofNat 64 400) 400 ∗ Lent c.env.pl ∗
      (Y ∗ arraysPre c.g.roI c.g.roA c.iv c.av c.g.vs c.g.as ∗ aadPost c.g.as ∗
        memRegion (c.sp - BitVec.ofNat 64 4256) (4256 - 400) ∗ c.Oth) := by
  unfold Cx.Fix
  rw [low_split c.sp 400 (by omega)]
  ac_rfl

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)} {Rep : PolyRep}

set_option maxHeartbeats 4000000 in
/-- `0x718`: the rest of the last nonempty iovec directly (`CRYPTO_chacha_20`, then
`CRYPTO_poly1305_update` over the ciphertext written), then `calc_tag_post`. -/
theorem seg_direct (c : Cx) (hE : EnvOk cpu c.env ex) (S : Sibs cpu c.env ex Rep) (hc : c.Ok)
    {s0 : State} (hrun : s0.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (k : Stk) (hk : k.Ok) (tl fp : BitVec 64) (v0 : BitVec 5 → BitVec 128)
    (j : Nat) (hj : j < c.g.vs.length) (hend : stOf c.g.vs (j + 1) = c.ct.length)
    (p : Nat) (hp : p % 64 = 0) (h1 : stOf c.g.vs j ≤ p) (h2 : p ≤ stOf c.g.vs (j + 1))
    (h24 : r 24#5 = c.g.vs[j].inp + BitVec.ofNat 64 (p - stOf c.g.vs j))
    (h26 : r 26#5 = BitVec.ofNat 64 (c.ct.length - p))
    (h23 : r 23#5 = BitVec.ofNat 64 p) (h22 : r 22#5 = BitVec.ofNat 64 (1 + p / 64))
    (h4 : r 4#5 = c.na)
    (h21 : r 21#5 = BitVec.ofNat 64 c.ad.length) (h25 : r 25#5 = tl) (h29 : r 29#5 = fp) (hv : VK v v0)
    (c50 : k.c50 = c.g.vs[j].out + BitVec.ofNat 64 (p - stOf c.g.vs j)) (c58 : k.c58 = c.ka)
    (hrep : Rep (c.sp + 0x70#64) k.st c.pk (c.A ++ c.R.take p)) (hm : m ⊨ Mem c k p) :
    Run cpu c.env.pl ex (mkS s0 (c.env.pl.base + BitVec.ofNat 64 0x718) r c.sp ps m v) (QF c tl fp v0) := by
  have hP := placeable hE
  have hal := hc.al
  have htot : c.ct.length < 2 ^ 38 - 64 := hc.tot
  have hRl : c.R.length = c.ct.length := R_length c
  obtain ⟨io, O, hna, hinp, hout, hx, hol, hpre, hpost⟩ :=
    dir_pre c hc j hj (c.ct.length - p) h1 (by omega) hp hm
  have hm0 : m ⊨ StkP c.sp k ∗ (IoS c.g.vs 0 p c.R ∗ c.Fix) := hm
  obtain ⟨e50, r50, _⟩ := rd_c50 hm0
  obtain ⟨e58, r58, _⟩ := rd_c58 hm0
  have hxl : io.x.length = c.ct.length - p := by rw [hx]; simp only [List.length_take, List.length_drop]; omega
  have ea : c.sp + 0x50#64 + 8#64 = c.sp + 0x58#64 := by rw [BitVec.add_assoc]; rfl
  refine Run.step hrun (fw hP 0x718 _) (ex_ldp64_sp 19#5 3#5 (by decide) (by decide) 0x0000000000000050#64 hal
    r50 (by rw [ea]; exact r58)) ?_
  rw [pc4, ea, e50, e58, c50, c58]
  refine Run.step hrun (fw hP 0x71c _) (ex_mov 1#5 24#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x720 _) (ex_mov 2#5 26#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x724 _) (ex_mov32 5#5 22#5 (by decide) (by decide) (by
    simp only [upd_apply, BitVec.reduceEq, if_false, h22]; rw [tn64 _ (by omega)]; omega)) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x728 _) (ex_mov 0#5 19#5 (by decide) (by decide)) ?_
  rw [pc4]
  have hpre2 : m ⊨ io.pre ∗ bytesIn c.roK c.ka c.key ∗ bytesIn c.roN c.na c.g.nonce ∗
      memRegion (c.sp - BitVec.ofNat 64 400) 400 ∗ Lent c.env.pl ∗
      (StkP c.sp k ∗ O ∗ arraysPre c.g.roI c.g.roA c.iv c.av c.g.vs c.g.as ∗
        aadPost c.g.as ∗ memRegion (c.sp - BitVec.ofNat 64 4256) (4256 - 400) ∗ c.Oth) := by
    rw [sepConj_left_comm, fix_cha] at hpre
    exact Satisfies.of_eq hpre (by ac_rfl)
  refine callChacha S hrun (f_call hP 0x72c "CRYPTO_chacha_20" 4496) hal io c.roK c.roN c.key c.g.nonce
    (1#32 + BitVec.ofNat 32 (p / 64)) hna hc.hk hc.hn (by rw [hol, hxl])
    (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h26]; rw [hxl, tn64 _ (by omega)])
    (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h22]; exact ctr_trunc p (by omega))
    (by simp [h24, hinp]) (by simp [hout]) _
    (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h4]; exact hpre2) ?_
  intro sf hA hsf
  refine Run.ofAfter hA ?_
  rw [pc4]
  have hrun2 := hA.running
  have k19 : sf.regs.regs 19#5 = io.out := by rw [hA.kept 19#5 (by decide) (by decide)]; simp [hout]
  have k21 : sf.regs.regs 21#5 = BitVec.ofNat 64 c.ad.length := by
    rw [hA.kept 21#5 (by decide) (by decide)]; simp [h21]
  have k23 : sf.regs.regs 23#5 = BitVec.ofNat 64 p := by rw [hA.kept 23#5 (by decide) (by decide)]; simp [h23]
  have k25 : sf.regs.regs 25#5 = tl := by rw [hA.kept 25#5 (by decide) (by decide)]; simp [h25]
  have k26 : sf.regs.regs 26#5 = BitVec.ofNat 64 (c.ct.length - p) := by
    rw [hA.kept 26#5 (by decide) (by decide)]; simp [h26]
  have k29 : sf.regs.regs 29#5 = fp := by rw [hA.kept 29#5 (by decide) (by decide)]; simp [h29]
  have hW : chacha20Encrypt c.key (1#32 + BitVec.ofNat 32 (p / 64)) c.g.nonce io.x = (c.R.drop p).take (c.ct.length - p) := by
    rw [hx]; exact dir_win c j hj p _ h1 (by omega) hp
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h4] at hsf
  rw [hW, post_eq io hna] at hsf
  refine Run.step hrun2 (fw hP 0x730 _) (ex_add_gpr_sp 0#5 (by decide) 0x070#12) ?_
  rw [pc4]
  refine Run.step hrun2 (fw hP 0x734 _) (ex_mov 1#5 19#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step hrun2 (fw hP 0x738 _) (ex_mov 2#5 26#5 (by decide) (by decide)) ?_
  rw [pc4]
  have hWl : ((c.R.drop p).take (c.ct.length - p)).length = c.ct.length - p := by simp; omega
  have hsf2 : sf.mem ⊨ StkP c.sp k ∗ (bytesIn false io.out ((c.R.drop p).take (c.ct.length - p)) ∗
      ((ioIn io ∗ O) ∗ c.Fix)) := by
    rw [bytesIn_false, fix_cha]
    exact Satisfies.of_eq hsf (by ac_rfl)
  refine callUpdK S hrun2 (f_call hP 0x73c "CRYPTO_poly1305_update" 10272) hal k hk.1 _ _ false io.out
    ((c.R.drop p).take (c.ct.length - p)) c.pk (c.A ++ c.R.take p) (fix_upd c _ _) (by simp) (by simp [k19])
    (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true, k26]; rw [hWl, tn64 _ (by omega)]) hrep
    hsf2 ?_
  intro sf2 hA2 st' hst' hrep' hsf3
  refine Run.ofAfter hA2 ?_
  rw [pc4]
  have hrun3 := hA2.running
  refine Run.step hrun3 (fw hP 0x740 _) (ex_add_shift0 19#5 26#5 23#5 (by decide) (by decide) (by decide)) ?_
  rw [pc4]
  have hk' : Stk.Ok { k with st := st' } := ⟨hst', hk.2.1, hk.2.2⟩
  have hm3 : sf2.mem ⊨ Mem c { k with st := st' } (p + (c.ct.length - p)) := by
    refine hpost sf2.mem { k with st := st' } ?_
    rw [bytesIn_false] at hsf3
    exact Satisfies.of_eq hsf3 (by ac_rfl)
  rw [show p + (c.ct.length - p) = c.ct.length by omega] at hm3
  have hrep2 : Rep (c.sp + 0x70#64) st' c.pk (c.A ++ c.R) := by
    rw [List.append_assoc, take_win, show p + (c.ct.length - p) = c.R.length by omega,
      List.take_length] at hrep'
    exact hrep'
  refine seg_tag c hE S hc hrun3 { k with st := st' } hk' tl fp v0 hrep2 ?_ ?_ ?_ ?_
    (VK.trans hA2.vkept (VK.trans hA.vkept hv)) hm3
  · simp only [upd_apply, BitVec.reduceEq, if_false]
    rw [hA2.kept 21#5 (by decide) (by decide)]; simp [k21]
  · simp only [upd_apply, if_true]
    rw [hA2.kept 26#5 (by decide) (by decide), hA2.kept 23#5 (by decide) (by decide)]
    simp only [upd_apply, BitVec.reduceEq, if_false, k26, k23]
    rw [ofNat_add_ofNat]; congr 1; omega
  · simp only [upd_apply, BitVec.reduceEq, if_false]
    rw [hA2.kept 25#5 (by decide) (by decide)]; simp [k25]
  · simp only [upd_apply, BitVec.reduceEq, if_false]
    rw [hA2.kept 29#5 (by decide) (by decide)]; simp [k29]

end

end ChachaPoly2GlueSealC

end
end

section
section
/-! # The trailing empty iovecs (`0x384`–`0x3ac`) and the all-empty case (`0x3b0`–`0x3dc`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSealC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal ChachaPoly2GlueOpenC



theorem len_lt (c : Cx) (hc : c.Ok) (j : Nat) (hj : j < c.g.vs.length) : c.g.vs[j].x.length < 2 ^ 38 := by
  have h1 := stOf_succ c.g.vs j hj
  have h2 := stOf_le c.g.vs (j + 1)
  have h3 := hc.tot
  omega


section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)} {Rep : PolyRep}

set_option maxHeartbeats 1000000 in
/-- `0x3b0`: no input bytes at all. -/
theorem seg_empty (c : Cx) (hE : EnvOk cpu c.env ex) (S : Sibs cpu c.env ex Rep) (hc : c.Ok)
    {s0 : State} (hrun : s0.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (k : Stk) (hk : k.Ok) (tl fp : BitVec 64) (v0 : BitVec 5 → BitVec 128)
    (hct : c.ct = []) (hrep : Rep (c.sp + 0x70#64) k.st c.pk c.A)
    (h21 : r 21#5 = BitVec.ofNat 64 c.ad.length) (h25 : r 25#5 = tl) (h29 : r 29#5 = fp) (hv : VK v v0)
    (h4 : r 4#5 = c.na) (c58 : k.c58 = c.ka) (hm : m ⊨ Mem c k 0) :
    Run cpu c.env.pl ex (mkS s0 (c.env.pl.base + BitVec.ofNat 64 0x3b0) r c.sp ps m v) (QF c tl fp v0) := by
  have hP := placeable hE
  have hal := hc.al
  have hm0 : m ⊨ StkP c.sp k ∗ (IoS c.g.vs 0 0 c.R ∗ c.Fix) := hm
  obtain ⟨e58, r58, _⟩ := rd_c58 hm0
  refine Run.step hrun (fw hP 0x3b0 _) (ex_ldr64_sp 3#5 (by decide) 0x0000000000000058#64 hal r58) ?_
  rw [pc4, e58, c58]
  refine Run.step hrun (fw hP 0x3b4 _) (ex_mov_xzr 0#5 (by decide)) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x3b8 _) (ex_mov_xzr 1#5 (by decide)) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x3bc _) (ex_mov_xzr 2#5 (by decide)) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x3c0 _) (ex_movz32 5#5 (by decide) 0x0001#16) ?_
  rw [pc4]
  let io : IoBuf := ⟨.inPlace, 0#64, 0#64, 0#64, [], [], [], 0⟩
  have hio : io.Ok := ⟨rfl, le_refl _, rfl⟩
  have hpre : m ⊨ io.pre ∗ bytesIn c.roK c.ka c.key ∗ bytesIn c.roN c.na c.g.nonce ∗
      memRegion (c.sp - BitVec.ofNat 64 400) 400 ∗ Lent c.env.pl ∗
      (StkP c.sp k ∗ IoS c.g.vs 0 0 c.R ∗ arraysPre c.g.roI c.g.roA c.iv c.av c.g.vs c.g.as ∗
        aadPost c.g.as ∗ memRegion (c.sp - BitVec.ofNat 64 4256) (4256 - 400) ∗ c.Oth) := by
    simp only [io, IoBuf.pre]
    rw [sepConj_assoc]
    refine sat_pure_intro hio ?_
    rw [show ((0#64 : BitVec 64) ↦ₛ ([] : List (BitVec 8))) = SepProp.emp from rfl, emp_sepConj]
    unfold Mem Cx.Fix at hm
    rw [low_split c.sp 400 (by omega)] at hm
    exact Satisfies.of_eq hm (by ac_rfl)
  refine callChacha S hrun (f_call hP 0x3c4 "CRYPTO_chacha_20" 4496) hal io c.roK c.roN c.key c.g.nonce
    _ (by simp [io, IoBuf.NoAlias]) hc.hk hc.hn rfl (by simp [io]) rfl (by simp [io]) (by simp [io]) _
    (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h4]; exact hpre) ?_
  intro sf hA hsf
  refine Run.ofAfter hA ?_
  rw [pc4]
  have hrun2 := hA.running
  simp only [io, IoBuf.post, upd_apply, BitVec.reduceEq, if_false, if_true, h4] at hsf
  have hnil : ∀ (key : List (BitVec 8)) (ctr : BitVec 32) (nonce : List (BitVec 8)),
      chacha20Encrypt key ctr nonce [] = [] := fun _ _ _ =>
    List.eq_nil_of_length_eq_zero (chacha20Encrypt_length _ _ _ _)
  rw [hnil, show ((0#64 : BitVec 64) ↦ₛ ([] : List (BitVec 8))) = SepProp.emp from rfl, emp_sepConj] at hsf
  refine Run.step hrun2 (fw hP 0x3c8 _) (ex_add_gpr_sp 0#5 (by decide) 0x070#12) ?_
  rw [pc4]
  refine Run.step hrun2 (fw hP 0x3cc _) (ex_mov_xzr 1#5 (by decide)) ?_
  rw [pc4]
  refine Run.step hrun2 (fw hP 0x3d0 _) (ex_mov_xzr 2#5 (by decide)) ?_
  rw [pc4]
  have hm1 : sf.mem ⊨ StkP c.sp k ∗ (bytesIn false 0#64 [] ∗ (IoS c.g.vs 0 0 c.R ∗ c.Fix)) := by
    rw [show bytesIn false 0#64 [] = SepProp.emp from rfl, emp_sepConj]
    unfold Cx.Fix
    rw [low_split c.sp 400 (by omega)]
    exact Satisfies.of_eq hsf (by ac_rfl)
  refine callUpdK S hrun2 (f_call hP 0x3d4 "CRYPTO_poly1305_update" 10272) hal k hk.1 _ _ false 0#64 [] c.pk
    c.A (fix_upd c _ _) (by simp) (by simp) (by simp) hrep hm1 ?_
  intro sf2 hA2 st' hst' hrep' hsf2
  refine Run.ofAfter hA2 ?_
  rw [pc4]
  have hrun3 := hA2.running
  refine Run.step hrun3 (fw hP 0x3d8 _) (ex_mov_xzr 19#5 (by decide)) ?_
  rw [pc4]
  refine Run.step hrun3 (fw hP 0x3dc _) (ex_b 0x0000000000000368#64) ?_
  rw [show c.env.pl.base + BitVec.ofNat 64 (0x3d8 + 4) + 0x0000000000000368#64 =
    c.env.pl.base + BitVec.ofNat 64 0x744 by rw [BitVec.add_assoc]; rfl]
  have hk' : Stk.Ok { k with st := st' } := ⟨hst', hk.2.1, hk.2.2⟩
  have hct0 : c.ct.length = 0 := by rw [hct]; rfl
  have hR0 : c.R = [] := List.eq_nil_of_length_eq_zero (by rw [R_length]; exact hct0)
  refine seg_tag c hE S hc hrun3 { k with st := st' } hk' tl fp v0 ?_ ?_ ?_ ?_ ?_
    (VK.trans hA2.vkept (VK.trans hA.vkept hv)) ?_
  · rw [hR0]; simpa using hrep'
  · simp only [upd_apply, BitVec.reduceEq, if_false]; rw [hA2.kept 21#5 (by decide) (by decide)]
    simp only [upd_apply, BitVec.reduceEq, if_false]
    rw [hA.kept 21#5 (by decide) (by decide)]; simp [h21]
  · simp [hct0]
  · simp only [upd_apply, BitVec.reduceEq, if_false]; rw [hA2.kept 25#5 (by decide) (by decide)]
    simp only [upd_apply, BitVec.reduceEq, if_false]
    rw [hA.kept 25#5 (by decide) (by decide)]; simp [h25]
  · simp only [upd_apply, BitVec.reduceEq, if_false]; rw [hA2.kept 29#5 (by decide) (by decide)]
    simp only [upd_apply, BitVec.reduceEq, if_false]
    rw [hA.kept 29#5 (by decide) (by decide)]; simp [h29]
  · rw [hct0]
    rw [show bytesIn false 0#64 [] = SepProp.emp from rfl, emp_sepConj] at hsf2
    exact hsf2


/-- The trim loop at `0x398`, at index `j`. -/
theorem trimLoop (c : Cx) (hE : EnvOk cpu c.env ex) (hc : c.Ok) {Q : State → Prop} (k : Stk) (p : Nat)
    (vb : BitVec 5 → BitVec 128) (r0 : BitVec 5 → BitVec 64)
    (K0 : ∀ (s1 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory), s1.status = .Running →
      c.ct = [] → (∀ j : BitVec 5, j ≠ 8#5 → j ≠ 9#5 → j ≠ 10#5 → r' j = r0 j) → (m' ⊨ Mem c k p) →
      Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x3b0) r' c.sp ps' m' vb) Q)
    (K1 : ∀ (s1 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory) (kk : Nat)
      (hkk : kk < c.g.vs.length), s1.status = .Running → c.g.vs[kk].x.length ≠ 0 →
      stOf c.g.vs (kk + 1) = c.ct.length → r' 8#5 = 0#64 - BitVec.ofNat 64 kk →
      (∀ j : BitVec 5, j ≠ 8#5 → j ≠ 9#5 → j ≠ 10#5 → r' j = r0 j) → (m' ⊨ Mem c k p) →
      Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x3e0) r' c.sp ps' m' vb) Q) :
    ∀ (j : Nat) (hj : j < c.g.vs.length) (s1 : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory),
      s1.status = .Running → (∀ t (ht : t < c.g.vs.length), j < t → c.g.vs[t].x.length = 0) →
      r 22#5 = c.iv → r 9#5 = BitVec.ofNat 64 (24 * j + 16) → r 8#5 = 0#64 - BitVec.ofNat 64 j →
      (∀ j : BitVec 5, j ≠ 8#5 → j ≠ 9#5 → j ≠ 10#5 → r j = r0 j) → (m ⊨ Mem c k p) →
      Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x398) r c.sp ps m vb) Q := by
  have hP := placeable hE
  have hnv := hc.nv
  intro j
  induction j with
  | zero =>
    intro hj s1 r ps m hrun hemp h22 h9 h8 hO hm
    have hl := len_lt c hc 0 hj
    obtain ⟨_, _, rl, _, _, cl⟩ := read_iov (rd_arrays hm).1 0 hj (by omega)
    have ea : r 22#5 + r 9#5 = c.iv + BitVec.ofNat 64 (24 * 0 + 16) := by rw [h22, h9]
    refine Run.step hrun (fw hP 0x398 _) (ex_ldr_reg 10#5 22#5 9#5 (by decide) (by decide) (by decide)
      (by rw [ea]; exact cl)) ?_
    rw [pc4, ea, rl]
    refine Run.step hrun (fw hP 0x39c _) (ex_cbnz 10#5 (by decide) 0x0000000000000044#64) ?_
    by_cases hz : c.g.vs[0].x.length = 0
    · have e : (upd r 10#5 (BitVec.ofNat 64 c.g.vs[0].x.length)) 10#5 = 0#64 := by simp [hz]
      rw [if_pos e, pc4]
      refine Run.step hrun (fw hP 0x3a0 _) (ex_add_imm 8#5 8#5 (by decide) (by decide) 0x001#12) ?_
      rw [pc4]
      refine Run.step hrun (fw hP 0x3a4 _) (ex_sub_imm 9#5 9#5 (by decide) (by decide) 0x018#12) ?_
      rw [pc4]
      refine Run.step hrun (fw hP 0x3a8 _) (ex_cmp_imm 8#5 (by decide) 0x001#12) ?_
      rw [pc4]
      refine Run.step hrun (fw hP 0x3ac (.bCond .NE 0xffffffffffffffec#64)) (ex_bcond _ _) ?_
      have e8 : (upd (upd r 10#5 (BitVec.ofNat 64 c.g.vs[0].x.length)) 8#5
          ((upd r 10#5 (BitVec.ofNat 64 c.g.vs[0].x.length)) 8#5 + (0x001#12).zeroExtend 64)) 8#5 =
          (0x001#12).zeroExtend 64 := by
        simp [h8]
      simp only [upd_apply, BitVec.reduceEq, if_false, if_true] at e8 ⊢
      rw [e8, ne_cmp]
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
      rw [pc4]
      refine K0 _ _ _ _ hrun ?_ (fun j a b d => ?_) hm
      · apply List.eq_nil_of_length_eq_zero
        rw [Cx.ct, ← stOf_end c.g.vs 0 hj (fun t ht h => hemp t ht h), stOf_succ c.g.vs 0 hj, stOf_zero, hz]
      · simp only [upd_apply, a, b, d, if_false]; exact hO j a b d
    · have e : (upd r 10#5 (BitVec.ofNat 64 c.g.vs[0].x.length)) 10#5 ≠ 0#64 := by
        simp only [upd_apply, if_true]; rw [Ne, ofNat_ne_zero _ (by omega)]; exact hz
      rw [if_neg e]
      rw [show c.env.pl.base + BitVec.ofNat 64 (0x398 + 4) + 0x0000000000000044#64 =
        c.env.pl.base + BitVec.ofNat 64 0x3e0 by rw [BitVec.add_assoc]; rfl]
      exact K1 _ _ _ _ 0 hj hrun hz (stOf_end c.g.vs 0 hj (fun t ht h => hemp t ht h)) (by simp [h8])
        (fun j a b d => by simp only [upd_apply, a, b, d, if_false]; exact hO j a b d) hm
  | succ j ih =>
    intro hj s1 r ps m hrun hemp h22 h9 h8 hO hm
    have hl := len_lt c hc (j + 1) hj
    obtain ⟨_, _, rl, _, _, cl⟩ := read_iov (rd_arrays hm).1 (j + 1) hj (by omega)
    have ea : r 22#5 + r 9#5 = c.iv + BitVec.ofNat 64 (24 * (j + 1) + 16) := by rw [h22, h9]
    refine Run.step hrun (fw hP 0x398 _) (ex_ldr_reg 10#5 22#5 9#5 (by decide) (by decide) (by decide)
      (by rw [ea]; exact cl)) ?_
    rw [pc4, ea, rl]
    refine Run.step hrun (fw hP 0x39c _) (ex_cbnz 10#5 (by decide) 0x0000000000000044#64) ?_
    by_cases hz : c.g.vs[j + 1].x.length = 0
    · have e : (upd r 10#5 (BitVec.ofNat 64 c.g.vs[j + 1].x.length)) 10#5 = 0#64 := by simp [hz]
      rw [if_pos e, pc4]
      refine Run.step hrun (fw hP 0x3a0 _) (ex_add_imm 8#5 8#5 (by decide) (by decide) 0x001#12) ?_
      rw [pc4]
      refine Run.step hrun (fw hP 0x3a4 _) (ex_sub_imm 9#5 9#5 (by decide) (by decide) 0x018#12) ?_
      rw [pc4]
      refine Run.step hrun (fw hP 0x3a8 _) (ex_cmp_imm 8#5 (by decide) 0x001#12) ?_
      rw [pc4]
      refine Run.step hrun (fw hP 0x3ac (.bCond .NE 0xffffffffffffffec#64)) (ex_bcond _ _) ?_
      have e8 : 0#64 - BitVec.ofNat 64 (j + 1) + (0x001#12).zeroExtend 64 = 0#64 - BitVec.ofNat 64 j := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
          BitVec.truncate_eq_setWidth]
        omega
      have hne : 0#64 - BitVec.ofNat 64 j ≠ (0x001#12).zeroExtend 64 := by
        intro e
        have := congrArg BitVec.toNat e
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_setWidth] at this
        omega
      simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h8, e8]
      rw [ne_cmp]
      simp only [ne_eq, hne, not_false_eq_true, decide_true, if_true]
      rw [show c.env.pl.base + BitVec.ofNat 64 (0x398 + 4 + 4 + 4 + 4 + 4) + 0xffffffffffffffec#64 =
        c.env.pl.base + BitVec.ofNat 64 0x398 by rw [BitVec.add_assoc]; rfl]
      refine ih (by omega) s1 _ _ m hrun ?_ ?_ ?_ ?_
        (fun j a b d => by simp only [upd_apply, a, b, d, if_false]; exact hO j a b d) hm
      rotate_left
      · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; exact h22
      rotate_left
      · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
      · intro t ht h
        by_cases e : t = j + 1
        · subst e; exact hz
        · exact hemp t ht (by omega)
      · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h9]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
        omega
    · have e : (upd r 10#5 (BitVec.ofNat 64 c.g.vs[j + 1].x.length)) 10#5 ≠ 0#64 := by
        simp only [upd_apply, if_true]; rw [Ne, ofNat_ne_zero _ (by omega)]; exact hz
      rw [if_neg e]
      rw [show c.env.pl.base + BitVec.ofNat 64 (0x398 + 4) + 0x0000000000000044#64 =
        c.env.pl.base + BitVec.ofNat 64 0x3e0 by rw [BitVec.add_assoc]; rfl]
      exact K1 _ _ _ _ (j + 1) hj hrun hz (stOf_end c.g.vs (j + 1) hj (fun t ht h => hemp t ht h))
        (by simp [h8])
        (fun j a b d => by simp only [upd_apply, a, b, d, if_false]; exact hO j a b d) hm

end

end ChachaPoly2GlueSealC

end
end

section
section
/-! # Scattering a decrypted block from the buffer at `sp + 0x2c0` (`0x5c8`–`0x60c`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSealC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal ChachaPoly2GlueOpenC

/-- The output pointer of iovec `u`. -/
def outAt (vs : List IoBuf) (u : Nat) : BitVec 64 := (vs.map (·.out)).getD u 0

/-- The input pointer of iovec `u`. -/
def inAt (vs : List IoBuf) (u : Nat) : BitVec 64 := (vs.map (·.inp)).getD u 0

theorem outAt_eq (vs : List IoBuf) (u : Nat) (hu : u < vs.length) : outAt vs u = vs[u].out := by
  simp [outAt, hu]

theorem inAt_eq (vs : List IoBuf) (u : Nat) (hu : u < vs.length) : inAt vs u = vs[u].inp := by
  simp [inAt, hu]

theorem ob_win (ob R : List (BitVec 8)) (p0 N q L : Nat) (hob : ob.take N = (R.drop p0).take N)
    (h1 : p0 ≤ q) (h2 : q + L ≤ p0 + N) : (ob.drop (q - p0)).take L = (R.drop q).take L := by
  have e1 : (ob.drop (q - p0)).take L = ((ob.take N).drop (q - p0)).take L := by
    rw [List.drop_take, List.take_take]; congr 1; omega
  rw [e1, hob, List.drop_take, List.take_take, List.drop_drop, show p0 + (q - p0) = q by omega,
    show min L (N - (q - p0)) = L by omega]

/-- One `memmove` of the scatter: `L` bytes of the stream at `q` from offset `o` of the buffer at
`sp + 0x2c0` to iovec `j`. -/
theorem scat_mem (c : Cx) (hc : c.Ok) {m : Memory} {k : Stk} (hk : k.Ok) (q o L j : Nat)
    (hj : j < c.g.vs.length) (h1 : stOf c.g.vs j ≤ q) (h2 : q + L ≤ stOf c.g.vs (j + 1)) (ho : o + L ≤ 64)
    (hob : (k.ob.drop o).take L = (c.R.drop q).take L) (hm : m ⊨ Mem c k q) :
    ∃ F : SepProp,
      (m ⊨ memRegion (outAt c.g.vs j + BitVec.ofNat 64 (q - stOf c.g.vs j)) ((c.R.drop q).take L).length ∗
        ((c.sp + 0x2c0#64 + BitVec.ofNat 64 o) ↦ₛ (c.R.drop q).take L) ∗
        memRegion (c.sp - BitVec.ofNat 64 4096) 4096 ∗ F) ∧
      ∀ m' : Memory, (m' ⊨ ((outAt c.g.vs j + BitVec.ofNat 64 (q - stOf c.g.vs j)) ↦ₛ (c.R.drop q).take L) ∗
        ((c.sp + 0x2c0#64 + BitVec.ofNat 64 o) ↦ₛ (c.R.drop q).take L) ∗
        memRegion (c.sp - BitVec.ofNat 64 4096) 4096 ∗ F) → m' ⊨ Mem c k (q + L) := by
  have hRl : (inputs c.g.vs).length ≤ c.R.length := by rw [R_length]
  have hm' : m ⊨ IoS c.g.vs 0 q c.R ∗ (StkP c.sp k ∗ c.Fix) := by
    unfold Mem at hm; exact Satisfies.of_eq hm (by ac_rfl)
  obtain ⟨O, W, hW, hpre, hpost⟩ := IoS_out hc.good hRl j hj q L h1 h2 hm'
  rw [← outAt_eq c.g.vs j hj] at hpre hpost
  have hle := stOf_le c.g.vs (j + 1)
  have hbl : ((c.R.drop q).take L).length = L := by
    simp only [List.length_take, List.length_drop, R_length]; omega
  have ewin := bytes_win (c.sp + 0x2c0#64) k.ob o L (by rw [hk.2.1]; omega)
  rw [hob] at ewin
  set Rest : SepProp := O ∗ ((c.sp + 0x2c0#64) ↦ₛ k.ob.take o) ∗
    ((c.sp + 0x2c0#64 + BitVec.ofNat 64 (o + L)) ↦ₛ k.ob.drop (o + L)) ∗ StkP_ob c.sp k ∗
    bytesIn c.roK c.ka c.key ∗ bytesIn c.roN c.na c.g.nonce ∗
    arraysPre c.g.roI c.g.roA c.iv c.av c.g.vs c.g.as ∗ aadPost c.g.as ∗
    memRegion (c.sp - BitVec.ofNat 64 4256) (4256 - 4096) ∗ Lent c.env.pl ∗ c.Oth with hRest
  refine ⟨Rest, ?_, ?_⟩
  · rw [StkP_ob_eq, ewin] at hpre
    unfold Cx.Fix at hpre
    rw [low_split c.sp 4096 (by omega)] at hpre
    have h3 : m ⊨ ((outAt c.g.vs j + BitVec.ofNat 64 (q - stOf c.g.vs j)) ↦ₛ W) ∗
        (((c.sp + 0x2c0#64 + BitVec.ofNat 64 o) ↦ₛ (c.R.drop q).take L) ∗
          memRegion (c.sp - BitVec.ofNat 64 4096) 4096 ∗ Rest) := Satisfies.of_eq hpre (by rw [hRest]; ac_rfl)
    have h4 := sat_sep_mono h3 (bytes_entails_memRegion _ W)
    have e : ((c.R.drop q).take L).length = W.length := by rw [hbl, hW]
    rw [e]; exact h4
  · intro m' h'
    have := hpost m' (StkP c.sp k ∗ c.Fix) (by
      rw [StkP_ob_eq, ewin]
      unfold Cx.Fix
      rw [low_split c.sp 4096 (by omega)]
      rw [hRest] at h'
      exact Satisfies.of_eq h' (by ac_rfl))
    unfold Mem; exact Satisfies.of_eq this (by ac_rfl)

/-- The registers the scatter keeps for later. -/
def Pres (r rb : BitVec 5 → BitVec 64) : Prop :=
  r 19#5 = rb 19#5 ∧ r 20#5 = rb 20#5 ∧ r 21#5 = rb 21#5 ∧ r 24#5 = rb 24#5 ∧ r 29#5 = rb 29#5

theorem stOf_lt (vs : List IoBuf) {u kk : Nat} (h : stOf vs (u + 1) < stOf vs (kk + 1)) : u < kk := by
  by_contra hc
  have := stOf_mono vs (show kk + 1 ≤ u + 1 by omega)
  omega

/-- The state of the block scatter at `0x5c8`, in iovec `u` at stream position `q`. -/
structure SB (c : Cx) (kk p0 N : Nat) (rb : BitVec 5 → BitVec 64) (vb : BitVec 5 → BitVec 128) (k : Stk)
    (u q : Nat) (r : BitVec 5 → BitVec 64) (m : Memory) (v : BitVec 5 → BitVec 128) : Prop where
  hu : u ≤ kk
  q1 : stOf c.g.vs u ≤ q
  q2 : q ≤ stOf c.g.vs (u + 1)
  q3 : p0 ≤ q
  q4 : q < p0 + N
  r22 : r 22#5 = BitVec.ofNat 64 (p0 + N - q)
  r26 : r 26#5 = BitVec.ofNat 64 (stOf c.g.vs (u + 1) - q)
  r27 : r 27#5 = c.sp + 0x2c0#64 + BitVec.ofNat 64 (q - p0)
  r8 : m.read64 (r 8#5) = outAt c.g.vs u + BitVec.ofNat 64 (q - stOf c.g.vs u)
  c8 : m.canRead (r 8#5) 8 = true
  r9 : r 9#5 = BitVec.ofNat 64 (kk - u)
  r23 : r 23#5 = c.iv + BitVec.ofNat 64 (24 * (u + 1) + 16)
  r25 : r 25#5 = c.iv + BitVec.ofNat 64 (24 * (u + 1))
  pres : Pres r rb
  vk : VK v vb
  mem : m ⊨ Mem c k q

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}

set_option maxHeartbeats 1000000 in
/-- `0x5ec`: after the piece of iovec `u`, `[q, q + L)`. -/
theorem scatB_tail (c : Cx) (hE : EnvOk cpu c.env ex) (hc : c.Ok) {Q : State → Prop} (k : Stk) (hk : k.Ok)
    (kk : Nat) (hkk : kk < c.g.vs.length) (hend : stOf c.g.vs (kk + 1) = c.ct.length) (p0 N : Nat)
    (hpN : p0 + N ≤ c.ct.length) (rb : BitVec 5 → BitVec 64) (vb : BitVec 5 → BitVec 128)
    (u q L : Nat) (hu : u ≤ kk) (hq1 : stOf c.g.vs u ≤ q) (hq2' : q ≤ stOf c.g.vs (u + 1)) (hq3 : p0 ≤ q)
    (hL : L = min (p0 + N - q) (stOf c.g.vs (u + 1) - q)) (hq4 : q < p0 + N)
    {s1 : State} {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (hrun : s1.status = .Running)
    (h28 : r 28#5 = BitVec.ofNat 64 L) (h22 : r 22#5 = BitVec.ofNat 64 (p0 + N - q))
    (h27 : r 27#5 = c.sp + 0x2c0#64 + BitVec.ofNat 64 (q - p0))
    (h9 : r 9#5 = BitVec.ofNat 64 (kk - u)) (h23 : r 23#5 = c.iv + BitVec.ofNat 64 (24 * (u + 1) + 16))
    (h25 : r 25#5 = c.iv + BitVec.ofNat 64 (24 * (u + 1))) (hpres : Pres r rb)
    (hv : VK v vb) (hm : m ⊨ Mem c k (q + L))
    (Kx : ∀ (s2 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory) (v' : BitVec 5 → BitVec 128),
      s2.status = .Running → Pres r' rb → VK v' vb → (m' ⊨ Mem c k (p0 + N)) →
      Run cpu c.env.pl ex (mkS s2 (c.env.pl.base + BitVec.ofNat 64 0x40c) r' c.sp ps' m' v') Q)
    (Kn : u < kk → ∀ (s2 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
      (v' : BitVec 5 → BitVec 128), s2.status = .Running → SB c kk p0 N rb vb k (u + 1) (stOf c.g.vs (u + 1)) r' m' v' →
      Run cpu c.env.pl ex (mkS s2 (c.env.pl.base + BitVec.ofNat 64 0x5c8) r' c.sp ps' m' v') Q) :
    Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x5ec) r c.sp ps m v) Q := by
  have hP := placeable hE
  have htot : c.ct.length < 2 ^ 38 - 64 := hc.tot
  have hnv := hc.nv
  refine Run.step hrun (fw hP 0x5ec _) (ex_subs_reg 22#5 22#5 28#5 (by decide) (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x5f0 (.bCond .EQ 0xfffffffffffffe1c#64)) (ex_bcond _ _) ?_
  have hres : ConditionHolds .EQ (AddWithCarry64 (r 22#5) (~~~(r 28#5)) true).2 = decide (L = p0 + N - q) := by
    simp only [ConditionHolds, res_eq, h22, h28]
    apply decide_eq_decide.mpr
    constructor
    · intro e; have := congrArg BitVec.toNat e; rw [tn64 _ (by omega), tn64 _ (by omega)] at this; omega
    · intro e; rw [e]
  rw [hres]
  by_cases hex : L = p0 + N - q
  · simp only [hex, decide_true, if_true]
    rw [show c.env.pl.base + BitVec.ofNat 64 (0x5ec + 4) + 0xfffffffffffffe1c#64 =
      c.env.pl.base + BitVec.ofNat 64 0x40c by rw [BitVec.add_assoc]; rfl]
    refine Kx _ _ _ _ _ hrun ?_ hv (by rw [show p0 + N = q + L by omega]; exact hm)
    obtain ⟨e19, e20, e21, e24, e29⟩ := hpres
    simp only [Pres, upd_apply, BitVec.reduceEq, if_false]
    exact ⟨e19, e20, e21, e24, e29⟩
  · simp only [hex, decide_false, Bool.false_eq_true, if_false]
    rw [pc4]
    have hLp : L = stOf c.g.vs (u + 1) - q := by omega
    have hq2 : q + L = stOf c.g.vs (u + 1) := by
      have := stOf_mono c.g.vs (show u ≤ u + 1 by omega); omega
    have huk : u < kk := stOf_lt c.g.vs (by omega)
    refine Run.step hrun (fw hP 0x5f4 _) (ex_cbz 9#5 (by decide) 0x000000000000019c#64) ?_
    have h9' : (upd r 22#5 (r 22#5 - r 28#5)) 9#5 ≠ 0#64 := by
      simp only [upd_apply, BitVec.reduceEq, if_false, h9]
      rw [Ne, ofNat_ne_zero _ (by omega)]; omega
    rw [if_neg h9', pc4]
    have hu1 : u + 1 < c.g.vs.length := by omega
    have hl1 := len_lt c hc (u + 1) hu1
    obtain ⟨ro, _, rl, co, _, cl⟩ := read_iov (rd_arrays hm).1 (u + 1) hu1 (by omega)
    have ea : (upd r 22#5 (r 22#5 - r 28#5)) 23#5 = c.iv + BitVec.ofNat 64 (24 * (u + 1) + 16) := by
      simp [h23]
    refine Run.step hrun (fw hP 0x5f8 _) (ex_ldr64_post 26#5 23#5 (by decide) (by decide) (by decide)
      0x0000000000000018#64 (by rw [ea]; exact cl)) ?_
    rw [pc4, ea, rl]
    refine Run.step hrun (fw hP 0x5fc _) (ex_mov 8#5 25#5 (by decide) (by decide)) ?_
    rw [pc4]
    refine Run.step hrun (fw hP 0x600 _) (ex_add_imm 25#5 25#5 (by decide) (by decide) 0x018#12) ?_
    rw [pc4]
    refine Run.step hrun (fw hP 0x604 _) (ex_add_shift0 27#5 27#5 28#5 (by decide) (by decide) (by decide)) ?_
    rw [pc4]
    refine Run.step hrun (fw hP 0x608 _) (ex_sub_imm 9#5 9#5 (by decide) (by decide) 0x001#12) ?_
    rw [pc4]
    refine Run.step hrun (fw hP 0x60c _) (ex_b 0xffffffffffffffbc#64) ?_
    rw [show c.env.pl.base + BitVec.ofNat 64 (0x5f4 + 4 + 4 + 4 + 4 + 4 + 4) + 0xffffffffffffffbc#64 =
      c.env.pl.base + BitVec.ofNat 64 0x5c8 by rw [BitVec.add_assoc]; rfl]
    have hs1 := stOf_succ c.g.vs (u + 1) hu1
    refine Kn huk _ _ _ _ _ hrun ⟨by omega, le_refl _, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, hv, by rw [hq2] at hm; exact hm⟩
    · have := stOf_mono c.g.vs (show u + 1 ≤ u + 1 + 1 by omega); omega
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h22, h28]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, tn64 _ (by omega), tn64 _ (by omega), tn64 _ (by omega)]
      omega
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
      congr 1; omega
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h27, h28]
      rw [BitVec.add_assoc, ofNat_add_ofNat]; congr 2; omega
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h25]
      rw [ro, Nat.sub_self, outAt_eq c.g.vs _ hu1]; simp
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h25]; exact co
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h9]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
      omega
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
      rw [add_add_ofNat]; congr 2 <;> omega
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h25]
      rw [show (0x018#12).zeroExtend 64 = BitVec.ofNat 64 24 from rfl, add_add_ofNat]; congr 2 <;> omega
    · obtain ⟨e19, e20, e21, e24, e29⟩ := hpres
      simp only [Pres, upd_apply, BitVec.reduceEq, if_false]
      exact ⟨e19, e20, e21, e24, e29⟩

theorem sel_min (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if ConditionHolds .CC (AddWithCarry64 (BitVec.ofNat 64 a) (~~~(BitVec.ofNat 64 b)) true).2 = true then
      BitVec.ofNat 64 a else BitVec.ofNat 64 b) = BitVec.ofNat 64 (min a b) := by
  rw [lo_cmp, tn64 a ha, tn64 b hb]
  by_cases h : a < b
  · simp only [h, decide_true, if_true]; congr 1; omega
  · simp only [h, decide_false, Bool.false_eq_true, if_false]; congr 1; omega

set_option maxHeartbeats 1000000 in
/-- `0x5c8`: one piece of the block scatter. -/
theorem scatB_step (c : Cx) (hE : EnvOk cpu c.env ex) (hc : c.Ok) {Q : State → Prop} (k : Stk) (hk : k.Ok)
    (kk : Nat) (hkk : kk < c.g.vs.length) (hend : stOf c.g.vs (kk + 1) = c.ct.length) (p0 N : Nat)
    (hN : N ≤ 64) (hpN : p0 + N ≤ c.ct.length) (hob : k.ob.take N = (c.R.drop p0).take N)
    (rb : BitVec 5 → BitVec 64) (vb : BitVec 5 → BitVec 128) (u q : Nat)
    {s1 : State} {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (hrun : s1.status = .Running) (H : SB c kk p0 N rb vb k u q r m v)
    (Kx : ∀ (s2 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory) (v' : BitVec 5 → BitVec 128),
      s2.status = .Running → Pres r' rb → VK v' vb → (m' ⊨ Mem c k (p0 + N)) →
      Run cpu c.env.pl ex (mkS s2 (c.env.pl.base + BitVec.ofNat 64 0x40c) r' c.sp ps' m' v') Q)
    (Kn : u < kk → ∀ (s2 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
      (v' : BitVec 5 → BitVec 128), s2.status = .Running → SB c kk p0 N rb vb k (u + 1) (stOf c.g.vs (u + 1)) r' m' v' →
      Run cpu c.env.pl ex (mkS s2 (c.env.pl.base + BitVec.ofNat 64 0x5c8) r' c.sp ps' m' v') Q) :
    Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x5c8) r c.sp ps m v) Q := by
  have hP := placeable hE
  have hal := hc.al
  have htot : c.ct.length < 2 ^ 38 - 64 := hc.tot
  obtain ⟨hu, q1, q2, q3, q4, r22, r26, r27, r8, c8, r9, r23, r25, pres, vk, mem⟩ := H
  have hu' : u < c.g.vs.length := by omega
  have hle := stOf_mono c.g.vs (show u + 1 ≤ kk + 1 by omega)
  refine Run.step hrun (fw hP 0x5c8 _) (ex_cmp_reg 22#5 26#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x5cc _) (ex_csel .CC 28#5 22#5 26#5 (by decide) (by decide) (by decide)) ?_
  rw [pc4, r22, r26, sel_min _ _ (by omega) (by omega)]
  generalize hL : min (p0 + N - q) (stOf c.g.vs (u + 1) - q) = L
  refine Run.step hrun (fw hP 0x5d0 _) (ex_cbz 28#5 (by decide) 0x000000000000001c#64) ?_
  by_cases hL0 : L = 0
  · have e : (upd r 28#5 (BitVec.ofNat 64 L)) 28#5 = 0#64 := by simp [hL0]
    rw [if_pos e]
    rw [show c.env.pl.base + BitVec.ofNat 64 (0x5c8 + 4 + 4) + 0x000000000000001c#64 =
      c.env.pl.base + BitVec.ofNat 64 0x5ec by rw [BitVec.add_assoc]; rfl]
    refine scatB_tail c hE hc k hk kk hkk hend p0 N hpN rb vb u q L hu q1 q2 q3 hL.symm q4 hrun
      (by simp) (by simp [r22]) (by simp [r27]) (by simp [r9]) (by simp [r23]) (by simp [r25]) ?_ vk
      (by rw [hL0, Nat.add_zero]; exact mem) Kx Kn
    obtain ⟨e19, e20, e21, e24, e29⟩ := pres
    simp only [Pres, upd_apply, BitVec.reduceEq, if_false]
    exact ⟨e19, e20, e21, e24, e29⟩
  · have e : (upd r 28#5 (BitVec.ofNat 64 L)) 28#5 ≠ 0#64 := by
      simp only [upd_apply, if_true]; rw [Ne, ofNat_ne_zero _ (by omega)]; exact hL0
    rw [if_neg e, pc4]
    have c8' : m.canRead ((upd r 28#5 (BitVec.ofNat 64 L)) 8#5 + 0x0000000000000000#64) 8 = true := by
      simp [c8]
    refine Run.step hrun (fw hP 0x5d4 _) (ex_ldr64_gpr 0#5 8#5 (by decide) (by decide) 0x0000000000000000#64 c8') ?_
    rw [pc4]
    refine Run.step hrun (fw hP 0x5d8 _) (ex_mov 1#5 27#5 (by decide) (by decide)) ?_
    rw [pc4]
    refine Run.step hrun (fw hP 0x5dc _) (ex_mov 2#5 28#5 (by decide) (by decide)) ?_
    rw [pc4]
    refine Run.step hrun (fw hP 0x5e0 _) (ex_mov 26#5 9#5 (by decide) (by decide)) ?_
    rw [pc4]
    obtain ⟨F, hpre, hpost⟩ := scat_mem c hc hk q (q - p0) L u hu' q1 (by omega) (by omega)
      (ob_win k.ob c.R p0 N q L hob q3 (by omega)) mem
    have hbl : ((c.R.drop q).take L).length = L := by
      have : (inputs c.g.vs).length = c.ct.length := rfl
      simp only [List.length_take, List.length_drop, R_length]; omega
    refine callMemmove hE hrun (f_ext hP 0x5e4 "memmove") hal
      (outAt c.g.vs u + BitVec.ofNat 64 (q - stOf c.g.vs u)) (c.sp + 0x2c0#64 + BitVec.ofNat 64 (q - p0))
      ((c.R.drop q).take L) (by simp [r8]) (by simp [r27]) (by simp [hbl]) F hpre ?_
    intro sf hA hsf
    refine Run.ofAfter hA ?_
    rw [pc4]
    have hrun2 := hA.running
    refine Run.step hrun2 (fw hP 0x5e8 _) (ex_mov 9#5 26#5 (by decide) (by decide)) ?_
    rw [pc4]
    have kr : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat < 30 →
        (upd sf.regs.regs 9#5 (sf.regs.regs 26#5)) i = sf.regs.regs i := by
      intro i h1 h2
      have n9 : i ≠ 9#5 := by intro e; subst e; simp at h1
      simp [upd_apply, n9]
    refine scatB_tail c hE hc k hk kk hkk hend p0 N hpN rb vb u q L hu q1 q2 q3 hL.symm q4 hrun2 ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (VK.trans hA.vkept vk) (hpost sf.mem hsf) Kx Kn
    · rw [kr 28#5 (by decide) (by decide), hA.kept 28#5 (by decide) (by decide)]; simp
    · rw [kr 22#5 (by decide) (by decide), hA.kept 22#5 (by decide) (by decide)]; simp [r22]
    · rw [kr 27#5 (by decide) (by decide), hA.kept 27#5 (by decide) (by decide)]; simp [r27]
    · simp only [upd_apply, if_true]
      rw [hA.kept 26#5 (by decide) (by decide)]; simp [r9]
    · rw [kr 23#5 (by decide) (by decide), hA.kept 23#5 (by decide) (by decide)]; simp [r23]
    · rw [kr 25#5 (by decide) (by decide), hA.kept 25#5 (by decide) (by decide)]; simp [r25]
    · obtain ⟨e19, e20, e21, e24, e29⟩ := pres
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [kr 19#5 (by decide) (by decide), hA.kept 19#5 (by decide) (by decide)]; simp [e19]
      · rw [kr 20#5 (by decide) (by decide), hA.kept 20#5 (by decide) (by decide)]; simp [e20]
      · rw [kr 21#5 (by decide) (by decide), hA.kept 21#5 (by decide) (by decide)]; simp [e21]
      · rw [kr 24#5 (by decide) (by decide), hA.kept 24#5 (by decide) (by decide)]; simp [e24]
      · rw [kr 29#5 (by decide) (by decide), hA.kept 29#5 (by decide) (by decide)]; simp [e29]

/-- The block scatter loop. -/
theorem scatB (c : Cx) (hE : EnvOk cpu c.env ex) (hc : c.Ok) {Q : State → Prop} (k : Stk) (hk : k.Ok)
    (kk : Nat) (hkk : kk < c.g.vs.length) (hend : stOf c.g.vs (kk + 1) = c.ct.length) (p0 N : Nat)
    (hN : N ≤ 64) (hpN : p0 + N ≤ c.ct.length) (hob : k.ob.take N = (c.R.drop p0).take N)
    (rb : BitVec 5 → BitVec 64) (vb : BitVec 5 → BitVec 128)
    (Kx : ∀ (s2 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory) (v' : BitVec 5 → BitVec 128),
      s2.status = .Running → Pres r' rb → VK v' vb → (m' ⊨ Mem c k (p0 + N)) →
      Run cpu c.env.pl ex (mkS s2 (c.env.pl.base + BitVec.ofNat 64 0x40c) r' c.sp ps' m' v') Q) :
    ∀ (d u : Nat), u + d = kk → ∀ (q : Nat) (s1 : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
      (v : BitVec 5 → BitVec 128), s1.status = .Running → SB c kk p0 N rb vb k u q r m v →
      Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x5c8) r c.sp ps m v) Q := by
  intro d
  induction d with
  | zero =>
    intro u hu q s1 r ps m v hrun H
    exact scatB_step c hE hc k hk kk hkk hend p0 N hN hpN hob rb vb u q hrun H Kx (fun h => absurd h (by omega))
  | succ d ih =>
    intro u hu q s1 r ps m v hrun H
    exact scatB_step c hE hc k hk kk hkk hend p0 N hN hpN hob rb vb u q hrun H Kx
      (fun _ s2 r' ps' m' v' hr2 H' => ih (u + 1) (by omega) _ s2 r' ps' m' v' hr2 H')

end

end ChachaPoly2GlueSealC

end
end

section
section
/-! # The final scatter (`0x6c8`–`0x704`), a renaming of the block scatter -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSealC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal ChachaPoly2GlueOpenC

/-- The registers the final scatter keeps. -/
def PresF (r rb : BitVec 5 → BitVec 64) : Prop :=
  r 21#5 = rb 21#5 ∧ r 19#5 = rb 19#5 ∧ r 29#5 = rb 29#5

/-- The state of the final scatter at `0x6c8`, in iovec `u` at stream position `q`. -/
structure SF (c : Cx) (kk p0 N : Nat) (rb : BitVec 5 → BitVec 64) (vb : BitVec 5 → BitVec 128) (k : Stk)
    (u q : Nat) (r : BitVec 5 → BitVec 64) (m : Memory) (v : BitVec 5 → BitVec 128) : Prop where
  hu : u ≤ kk
  q1 : stOf c.g.vs u ≤ q
  q2 : q ≤ stOf c.g.vs (u + 1)
  q3 : p0 ≤ q
  q4 : q < p0 + N
  r24 : r 24#5 = BitVec.ofNat 64 (p0 + N - q)
  r26 : r 26#5 = BitVec.ofNat 64 (stOf c.g.vs (u + 1) - q)
  r22 : r 22#5 = c.sp + 0x2c0#64 + BitVec.ofNat 64 (q - p0)
  r8 : m.read64 (r 8#5) = outAt c.g.vs u + BitVec.ofNat 64 (q - stOf c.g.vs u)
  c8 : m.canRead (r 8#5) 8 = true
  r28 : r 28#5 = BitVec.ofNat 64 (kk - u)
  r20 : r 20#5 = c.iv + BitVec.ofNat 64 (24 * (u + 1) + 16)
  r25 : r 25#5 = c.iv + BitVec.ofNat 64 (24 * (u + 1))
  pres : PresF r rb
  vk : VK v vb
  mem : m ⊨ Mem c k q

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}

set_option maxHeartbeats 1000000 in
/-- `0x6e4`: after the piece of iovec `u`, `[q, q + L)`. -/
theorem scatF_tail (c : Cx) (hE : EnvOk cpu c.env ex) (hc : c.Ok) {Q : State → Prop} (k : Stk) (hk : k.Ok)
    (kk : Nat) (hkk : kk < c.g.vs.length) (hend : stOf c.g.vs (kk + 1) = c.ct.length) (p0 N : Nat)
    (hpN : p0 + N ≤ c.ct.length) (rb : BitVec 5 → BitVec 64) (vb : BitVec 5 → BitVec 128)
    (u q L : Nat) (hu : u ≤ kk) (hq1 : stOf c.g.vs u ≤ q) (hq2' : q ≤ stOf c.g.vs (u + 1)) (hq3 : p0 ≤ q)
    (hL : L = min (p0 + N - q) (stOf c.g.vs (u + 1) - q)) (hq4 : q < p0 + N)
    {s1 : State} {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (hrun : s1.status = .Running)
    (h23 : r 23#5 = BitVec.ofNat 64 L) (h24 : r 24#5 = BitVec.ofNat 64 (p0 + N - q))
    (h22 : r 22#5 = c.sp + 0x2c0#64 + BitVec.ofNat 64 (q - p0))
    (h28 : r 28#5 = BitVec.ofNat 64 (kk - u)) (h20 : r 20#5 = c.iv + BitVec.ofNat 64 (24 * (u + 1) + 16))
    (h25 : r 25#5 = c.iv + BitVec.ofNat 64 (24 * (u + 1))) (hpres : PresF r rb)
    (hv : VK v vb) (hm : m ⊨ Mem c k (q + L))
    (Kx : ∀ (s2 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory) (v' : BitVec 5 → BitVec 128),
      s2.status = .Running → PresF r' rb → VK v' vb → (m' ⊨ Mem c k (p0 + N)) →
      Run cpu c.env.pl ex (mkS s2 (c.env.pl.base + BitVec.ofNat 64 0x708) r' c.sp ps' m' v') Q)
    (Kn : u < kk → ∀ (s2 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
      (v' : BitVec 5 → BitVec 128), s2.status = .Running → SF c kk p0 N rb vb k (u + 1) (stOf c.g.vs (u + 1)) r' m' v' →
      Run cpu c.env.pl ex (mkS s2 (c.env.pl.base + BitVec.ofNat 64 0x6c8) r' c.sp ps' m' v') Q) :
    Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x6e4) r c.sp ps m v) Q := by
  have hP := placeable hE
  have htot : c.ct.length < 2 ^ 38 - 64 := hc.tot
  have hnv := hc.nv
  refine Run.step hrun (fw hP 0x6e4 _) (ex_subs_reg 24#5 24#5 23#5 (by decide) (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x6e8 (.bCond .EQ 0x0000000000000020#64)) (ex_bcond _ _) ?_
  have hres : ConditionHolds .EQ (AddWithCarry64 (r 24#5) (~~~(r 23#5)) true).2 = decide (L = p0 + N - q) := by
    simp only [ConditionHolds, res_eq, h24, h23]
    apply decide_eq_decide.mpr
    constructor
    · intro e; have := congrArg BitVec.toNat e; rw [tn64 _ (by omega), tn64 _ (by omega)] at this; omega
    · intro e; rw [e]
  rw [hres]
  by_cases hex : L = p0 + N - q
  · simp only [hex, decide_true, if_true]
    rw [show c.env.pl.base + BitVec.ofNat 64 (0x6e4 + 4) + 0x0000000000000020#64 =
      c.env.pl.base + BitVec.ofNat 64 0x708 by rw [BitVec.add_assoc]; rfl]
    refine Kx _ _ _ _ _ hrun ?_ hv (by rw [show p0 + N = q + L by omega]; exact hm)
    obtain ⟨e21, e19, e29⟩ := hpres
    simp only [PresF, upd_apply, BitVec.reduceEq, if_false]
    exact ⟨e21, e19, e29⟩
  · simp only [hex, decide_false, Bool.false_eq_true, if_false]
    rw [pc4]
    have hLp : L = stOf c.g.vs (u + 1) - q := by omega
    have hq2 : q + L = stOf c.g.vs (u + 1) := by
      have := stOf_mono c.g.vs (show u ≤ u + 1 by omega); omega
    have huk : u < kk := stOf_lt c.g.vs (by omega)
    refine Run.step hrun (fw hP 0x6ec _) (ex_cbz 28#5 (by decide) 0x00000000000000a4#64) ?_
    have h28' : (upd r 24#5 (r 24#5 - r 23#5)) 28#5 ≠ 0#64 := by
      simp only [upd_apply, BitVec.reduceEq, if_false, h28]
      rw [Ne, ofNat_ne_zero _ (by omega)]; omega
    rw [if_neg h28', pc4]
    have hu1 : u + 1 < c.g.vs.length := by omega
    have hl1 := len_lt c hc (u + 1) hu1
    obtain ⟨ro, _, rl, co, _, cl⟩ := read_iov (rd_arrays hm).1 (u + 1) hu1 (by omega)
    have ea : (upd r 24#5 (r 24#5 - r 23#5)) 20#5 = c.iv + BitVec.ofNat 64 (24 * (u + 1) + 16) := by
      simp [h20]
    refine Run.step hrun (fw hP 0x6f0 _) (ex_ldr64_post 26#5 20#5 (by decide) (by decide) (by decide)
      0x0000000000000018#64 (by rw [ea]; exact cl)) ?_
    rw [pc4, ea, rl]
    refine Run.step hrun (fw hP 0x6f4 _) (ex_mov 8#5 25#5 (by decide) (by decide)) ?_
    rw [pc4]
    refine Run.step hrun (fw hP 0x6f8 _) (ex_add_imm 25#5 25#5 (by decide) (by decide) 0x018#12) ?_
    rw [pc4]
    refine Run.step hrun (fw hP 0x6fc _) (ex_add_shift0 22#5 22#5 23#5 (by decide) (by decide) (by decide)) ?_
    rw [pc4]
    refine Run.step hrun (fw hP 0x700 _) (ex_sub_imm 28#5 28#5 (by decide) (by decide) 0x001#12) ?_
    rw [pc4]
    refine Run.step hrun (fw hP 0x704 _) (ex_b 0xffffffffffffffc4#64) ?_
    rw [show c.env.pl.base + BitVec.ofNat 64 (0x6ec + 4 + 4 + 4 + 4 + 4 + 4) + 0xffffffffffffffc4#64 =
      c.env.pl.base + BitVec.ofNat 64 0x6c8 by rw [BitVec.add_assoc]; rfl]
    have hs1 := stOf_succ c.g.vs (u + 1) hu1
    refine Kn huk _ _ _ _ _ hrun ⟨by omega, le_refl _, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, hv, by rw [hq2] at hm; exact hm⟩
    · have := stOf_mono c.g.vs (show u + 1 ≤ u + 1 + 1 by omega); omega
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h24, h23]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, tn64 _ (by omega), tn64 _ (by omega), tn64 _ (by omega)]
      omega
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
      congr 1; omega
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h22, h23]
      rw [BitVec.add_assoc, ofNat_add_ofNat]; congr 2; omega
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h25]
      rw [ro, Nat.sub_self, outAt_eq c.g.vs _ hu1]; simp
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h25]; exact co
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h28]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
      omega
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
      rw [add_add_ofNat]; congr 2 <;> omega
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h25]
      rw [show (0x018#12).zeroExtend 64 = BitVec.ofNat 64 24 from rfl, add_add_ofNat]; congr 2 <;> omega
    · obtain ⟨e21, e19, e29⟩ := hpres
      simp only [PresF, upd_apply, BitVec.reduceEq, if_false]
      exact ⟨e21, e19, e29⟩

set_option maxHeartbeats 1000000 in
/-- `0x6c8`: one piece of the final scatter. -/
theorem scatF_step (c : Cx) (hE : EnvOk cpu c.env ex) (hc : c.Ok) {Q : State → Prop} (k : Stk) (hk : k.Ok)
    (kk : Nat) (hkk : kk < c.g.vs.length) (hend : stOf c.g.vs (kk + 1) = c.ct.length) (p0 N : Nat)
    (hN : N ≤ 64) (hpN : p0 + N ≤ c.ct.length) (hob : k.ob.take N = (c.R.drop p0).take N)
    (rb : BitVec 5 → BitVec 64) (vb : BitVec 5 → BitVec 128) (u q : Nat)
    {s1 : State} {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (hrun : s1.status = .Running) (H : SF c kk p0 N rb vb k u q r m v)
    (Kx : ∀ (s2 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory) (v' : BitVec 5 → BitVec 128),
      s2.status = .Running → PresF r' rb → VK v' vb → (m' ⊨ Mem c k (p0 + N)) →
      Run cpu c.env.pl ex (mkS s2 (c.env.pl.base + BitVec.ofNat 64 0x708) r' c.sp ps' m' v') Q)
    (Kn : u < kk → ∀ (s2 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
      (v' : BitVec 5 → BitVec 128), s2.status = .Running → SF c kk p0 N rb vb k (u + 1) (stOf c.g.vs (u + 1)) r' m' v' →
      Run cpu c.env.pl ex (mkS s2 (c.env.pl.base + BitVec.ofNat 64 0x6c8) r' c.sp ps' m' v') Q) :
    Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x6c8) r c.sp ps m v) Q := by
  have hP := placeable hE
  have hal := hc.al
  have htot : c.ct.length < 2 ^ 38 - 64 := hc.tot
  obtain ⟨hu, q1, q2, q3, q4, r24, r26, r22, r8, c8, r28, r20, r25, pres, vk, mem⟩ := H
  have hu' : u < c.g.vs.length := by omega
  have hle := stOf_mono c.g.vs (show u + 1 ≤ kk + 1 by omega)
  refine Run.step hrun (fw hP 0x6c8 _) (ex_cmp_reg 24#5 26#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x6cc _) (ex_csel .CC 23#5 24#5 26#5 (by decide) (by decide) (by decide)) ?_
  rw [pc4, r24, r26, sel_min _ _ (by omega) (by omega)]
  generalize hL : min (p0 + N - q) (stOf c.g.vs (u + 1) - q) = L
  refine Run.step hrun (fw hP 0x6d0 _) (ex_cbz 23#5 (by decide) 0x0000000000000014#64) ?_
  by_cases hL0 : L = 0
  · have e : (upd r 23#5 (BitVec.ofNat 64 L)) 23#5 = 0#64 := by simp [hL0]
    rw [if_pos e]
    rw [show c.env.pl.base + BitVec.ofNat 64 (0x6c8 + 4 + 4) + 0x0000000000000014#64 =
      c.env.pl.base + BitVec.ofNat 64 0x6e4 by rw [BitVec.add_assoc]; rfl]
    refine scatF_tail c hE hc k hk kk hkk hend p0 N hpN rb vb u q L hu q1 q2 q3 hL.symm q4 hrun
      (by simp) (by simp [r24]) (by simp [r22]) (by simp [r28]) (by simp [r20]) (by simp [r25]) ?_ vk
      (by rw [hL0, Nat.add_zero]; exact mem) Kx Kn
    obtain ⟨e21, e19, e29⟩ := pres
    simp only [PresF, upd_apply, BitVec.reduceEq, if_false]
    exact ⟨e21, e19, e29⟩
  · have e : (upd r 23#5 (BitVec.ofNat 64 L)) 23#5 ≠ 0#64 := by
      simp only [upd_apply, if_true]; rw [Ne, ofNat_ne_zero _ (by omega)]; exact hL0
    rw [if_neg e, pc4]
    have c8' : m.canRead ((upd r 23#5 (BitVec.ofNat 64 L)) 8#5 + 0x0000000000000000#64) 8 = true := by
      simp [c8]
    refine Run.step hrun (fw hP 0x6d4 _) (ex_ldr64_gpr 0#5 8#5 (by decide) (by decide) 0x0000000000000000#64 c8') ?_
    rw [pc4]
    refine Run.step hrun (fw hP 0x6d8 _) (ex_mov 1#5 22#5 (by decide) (by decide)) ?_
    rw [pc4]
    refine Run.step hrun (fw hP 0x6dc _) (ex_mov 2#5 23#5 (by decide) (by decide)) ?_
    rw [pc4]
    obtain ⟨F, hpre, hpost⟩ := scat_mem c hc hk q (q - p0) L u hu' q1 (by omega) (by omega)
      (ob_win k.ob c.R p0 N q L hob q3 (by omega)) mem
    have hbl : ((c.R.drop q).take L).length = L := by
      have : (inputs c.g.vs).length = c.ct.length := rfl
      simp only [List.length_take, List.length_drop, R_length]; omega
    refine callMemmove hE hrun (f_ext hP 0x6e0 "memmove") hal
      (outAt c.g.vs u + BitVec.ofNat 64 (q - stOf c.g.vs u)) (c.sp + 0x2c0#64 + BitVec.ofNat 64 (q - p0))
      ((c.R.drop q).take L) (by simp [r8]) (by simp [r22]) (by simp [hbl]) F hpre ?_
    intro sf hA hsf
    refine Run.ofAfter hA ?_
    rw [pc4]
    have hrun2 := hA.running
    refine scatF_tail c hE hc k hk kk hkk hend p0 N hpN rb vb u q L hu q1 q2 q3 hL.symm q4 hrun2 ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (VK.trans hA.vkept vk) (hpost sf.mem hsf) Kx Kn
    · rw [hA.kept 23#5 (by decide) (by decide)]; simp
    · rw [hA.kept 24#5 (by decide) (by decide)]; simp [r24]
    · rw [hA.kept 22#5 (by decide) (by decide)]; simp [r22]
    · rw [hA.kept 28#5 (by decide) (by decide)]; simp [r28]
    · rw [hA.kept 20#5 (by decide) (by decide)]; simp [r20]
    · rw [hA.kept 25#5 (by decide) (by decide)]; simp [r25]
    · obtain ⟨e21, e19, e29⟩ := pres
      refine ⟨?_, ?_, ?_⟩
      · rw [hA.kept 21#5 (by decide) (by decide)]; simp [e21]
      · rw [hA.kept 19#5 (by decide) (by decide)]; simp [e19]
      · rw [hA.kept 29#5 (by decide) (by decide)]; simp [e29]

/-- The final scatter loop. -/
theorem scatF (c : Cx) (hE : EnvOk cpu c.env ex) (hc : c.Ok) {Q : State → Prop} (k : Stk) (hk : k.Ok)
    (kk : Nat) (hkk : kk < c.g.vs.length) (hend : stOf c.g.vs (kk + 1) = c.ct.length) (p0 N : Nat)
    (hN : N ≤ 64) (hpN : p0 + N ≤ c.ct.length) (hob : k.ob.take N = (c.R.drop p0).take N)
    (rb : BitVec 5 → BitVec 64) (vb : BitVec 5 → BitVec 128)
    (Kx : ∀ (s2 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory) (v' : BitVec 5 → BitVec 128),
      s2.status = .Running → PresF r' rb → VK v' vb → (m' ⊨ Mem c k (p0 + N)) →
      Run cpu c.env.pl ex (mkS s2 (c.env.pl.base + BitVec.ofNat 64 0x708) r' c.sp ps' m' v') Q) :
    ∀ (d u : Nat), u + d = kk → ∀ (q : Nat) (s1 : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
      (v : BitVec 5 → BitVec 128), s1.status = .Running → SF c kk p0 N rb vb k u q r m v →
      Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x6c8) r c.sp ps m v) Q := by
  intro d
  induction d with
  | zero =>
    intro u hu q s1 r ps m v hrun H
    exact scatF_step c hE hc k hk kk hkk hend p0 N hN hpN hob rb vb u q hrun H Kx (fun h => absurd h (by omega))
  | succ d ih =>
    intro u hu q s1 r ps m v hrun H
    exact scatF_step c hE hc k hk kk hkk hend p0 N hN hpN hob rb vb u q hrun H Kx
      (fun _ s2 r' ps' m' v' hr2 H' => ih (u + 1) (by omega) _ s2 r' ps' m' v' hr2 H')

end

end ChachaPoly2GlueSealC

end
end

section
section
/-! # The input buffer at `sp + 0x300`, the count byte at `sp + 0x340`, and the calls on the buffers -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSealC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal ChachaPoly2GlueOpenC









/-- A byte of the input buffer. -/
theorem ib_wr {m : Memory} {c : Cx} {k : Stk} {p : Nat} (hm : m ⊨ Mem c k p) (j : Nat) (hj : j < k.ib.length)
    (b : BitVec 8) :
    m.canWrite (c.sp + 0x300#64 + BitVec.ofNat 64 j) 1 = true ∧
      m.write8 (c.sp + 0x300#64 + BitVec.ofNat 64 j) b ⊨ Mem c { k with ib := k.ib.set j b } p := by
  unfold Mem at hm ⊢
  rw [StkP_ib_eq, sepConj_assoc] at hm
  refine ⟨canWrite_of (fun i hi => ?_), ?_⟩
  · have hi0 : i = 0 := by omega
    subst hi0
    rw [add_ofNat_zero]
    exact (sat_bytes_read hm j hj).2.1
  · have := sat_bytes_write hm j hj b
    rw [StkP_ib_eq, sepConj_assoc]
    exact this

theorem cnt_rd {m : Memory} {c : Cx} {k : Stk} {p : Nat} (hm : m ⊨ Mem c k p) :
    m.read8 (c.sp + 0x340#64) = k.cnt ∧ m.canRead (c.sp + 0x340#64) 1 = true ∧
      m.canWrite (c.sp + 0x340#64) 1 = true := by
  unfold Mem at hm
  rw [StkP_cnt_eq, sepConj_assoc] at hm
  have h := sat_bytes_read hm 0 (by simp)
  rw [add_ofNat_zero] at h
  refine ⟨h.1, canRead_of (fun i hi => ?_), canWrite_of (fun i hi => ?_)⟩
  · have hi0 : i = 0 := by omega
    subst hi0; rw [add_ofNat_zero, h.2.1, h.2.2]; exact ⟨rfl, rfl⟩
  · have hi0 : i = 0 := by omega
    subst hi0; rw [add_ofNat_zero]; exact h.2.1

theorem cnt_wr {m : Memory} {c : Cx} {k : Stk} {p : Nat} (hm : m ⊨ Mem c k p) (b : BitVec 8) :
    m.write8 (c.sp + 0x340#64) b ⊨ Mem c { k with cnt := b } p := by
  unfold Mem at hm ⊢
  rw [StkP_cnt_eq, sepConj_assoc] at hm
  have h := sat_bytes_write hm 0 (by simp) b
  rw [add_ofNat_zero] at h
  rw [StkP_cnt_eq, sepConj_assoc]
  exact h

/-- The input bytes of iovec `t` from stream position `q` on are readable under `Mem c k p`, `p ≤ q`. -/
theorem rd_in {m : Memory} {c : Cx} {k : Stk} {p : Nat} (hc : c.Ok) (hm : m ⊨ Mem c k p) (t : Nat)
    (ht : t < c.g.vs.length) (q : Nat) (hp : p ≤ q) (h1 : stOf c.g.vs t ≤ q) :
    Readable m (inAt c.g.vs t + BitVec.ofNat 64 (q - stOf c.g.vs t)) (c.g.vs[t].x.drop (q - stOf c.g.vs t)) := by
  have hm' : m ⊨ IoS c.g.vs 0 p c.R ∗ (StkP c.sp k ∗ c.Fix) := by
    unfold Mem at hm; exact Satisfies.of_eq hm (by ac_rfl)
  have hR : (inputs c.g.vs).length ≤ c.R.length := by rw [R_length]
  rw [inAt_eq c.g.vs t ht]
  exact readable_IoS hc.good hR hm' t ht _ (by omega)

/-- The bytes of iovec `t` from `q` are those of the stream. -/
theorem in_bytes (c : Cx) (t : Nat) (ht : t < c.g.vs.length) (q L : Nat) (h1 : stOf c.g.vs t ≤ q)
    (h2 : q + L ≤ stOf c.g.vs (t + 1)) :
    (c.g.vs[t].x.drop (q - stOf c.g.vs t)).take L = (c.ct.drop q).take L := by
  have hs := stOf_succ c.g.vs t ht
  have := inputs_slice c.g.vs t ht (q - stOf c.g.vs t) L (by omega)
  rw [show stOf c.g.vs t + (q - stOf c.g.vs t) = q by omega] at this
  exact this.symm

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)} {Rep : PolyRep}
  {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {ps : PState}
  {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}

/-- `bl CRYPTO_poly1305_update` on the first `N` bytes of the output buffer. -/
theorem callUpdBuf (c : Cx) (S : Sibs cpu c.env ex Rep) (hrun : s0.status = .Running)
    (hf : (P c.env.pl ex).CodeLoaded m → (P c.env.pl ex).fetchMem m pc =
      some (.bl (c.env.pl.base + BitVec.ofNat 64 10272 - pc)))
    (hal : c.sp &&& 0b1111#64 = 0#64) (k : Stk) (hk : k.Ok) (N : Nat) (hN : N ≤ 64) (p : Nat)
    (msg : List (BitVec 8))
    (h0 : r 0#5 = c.sp + 0x70#64) (h1 : r 1#5 = c.sp + 0x2c0#64) (h2 : (r 2#5).toNat = N)
    (hrep : Rep (c.sp + 0x70#64) k.st c.pk msg) (hm : m ⊨ Mem c k p)
    (K : ∀ sf : State, After r pc c.sp v sf → ∀ st' : List (BitVec 8), st'.length = 512 →
      Rep (c.sp + 0x70#64) st' c.pk (msg ++ k.ob.take N) → (sf.mem ⊨ Mem c { k with st := st' } p) →
      Run cpu c.env.pl ex sf Q) :
    Run cpu c.env.pl ex (mkS s0 pc r c.sp ps m v) Q := by
  have hob : N ≤ k.ob.length := by rw [hk.2.1]; exact hN
  unfold Mem at hm
  rw [StkP_st_ob_eq, bytes_split (c.sp + 0x2c0#64) k.ob N hob] at hm
  unfold Cx.Fix at hm
  rw [low_split c.sp 4192 (by omega)] at hm
  have hm' : m ⊨ (r 0#5 ↦ₛ k.st) ∗ bytesIn false (r 1#5) (k.ob.take N) ∗
      memRegion (c.sp - BitVec.ofNat 64 4192) 4192 ∗ Lent c.env.pl ∗
      (((c.sp + 0x2c0#64 + BitVec.ofNat 64 N) ↦ₛ k.ob.drop N) ∗ StkP_st_ob c.sp k ∗ IoS c.g.vs 0 p c.R ∗
        bytesIn c.roK c.ka c.key ∗ bytesIn c.roN c.na c.g.nonce ∗
        arraysPre c.g.roI c.g.roA c.iv c.av c.g.vs c.g.as ∗ aadPost c.g.as ∗
        memRegion (c.sp - BitVec.ofNat 64 4256) (4256 - 4192) ∗ c.Oth) := by
    rw [h0, h1, bytesIn_false]; exact Satisfies.of_eq hm (by ac_rfl)
  refine callUpdate S hrun hf hal false k.st c.pk msg (k.ob.take N) hk.1 (by rw [h0]; exact hrep)
    (by rw [h2]; simp; omega) _ hm' ?_
  intro sf hA st' hl hrep' hsf
  rw [h0] at hrep'
  refine K sf hA st' hl hrep' ?_
  rw [h0, h1, bytesIn_false] at hsf
  unfold Mem
  rw [StkP_st_ob_eq, bytes_split (c.sp + 0x2c0#64) k.ob N hob]
  unfold Cx.Fix
  rw [low_split c.sp 4192 (by omega)]
  have e : StkP_st_ob c.sp { k with st := st' } = StkP_st_ob c.sp k := rfl
  rw [e]
  exact Satisfies.of_eq hsf (by ac_rfl)

/-- The stack buffers as a separate `IoBuf`. -/
def bufIo (sp : BitVec 64) (k : Stk) (N : Nat) : IoBuf :=
  { mode := .separate false, inp := sp + 0x300#64, out := sp + 0x2c0#64, base := 0#64,
    x := k.ib.take N, o := k.ob.take N, buf := [], chk := 0 }

/-- `bl CRYPTO_chacha_20` from the first `N` bytes of the input buffer to the output buffer. -/
theorem callChachaBuf (c : Cx) (S : Sibs cpu c.env ex Rep) (hrun : s0.status = .Running)
    (hf : (P c.env.pl ex).CodeLoaded m → (P c.env.pl ex).fetchMem m pc =
      some (.bl (c.env.pl.base + BitVec.ofNat 64 4496 - pc)))
    (hc : c.Ok) (k : Stk) (hk : k.Ok) (N : Nat) (hN : N ≤ 64) (p : Nat) (ctr : BitVec 32)
    (h0 : r 0#5 = c.sp + 0x2c0#64) (h1 : r 1#5 = c.sp + 0x300#64) (h2 : (r 2#5).toNat = N)
    (h3 : r 3#5 = c.ka) (h4 : r 4#5 = c.na) (h5 : (r 5#5).truncate 32 = ctr) (hm : m ⊨ Mem c k p)
    (K : ∀ sf : State, After r pc c.sp v sf →
      (sf.mem ⊨ Mem c { k with ob := chacha20Encrypt c.key ctr c.g.nonce (k.ib.take N) ++ k.ob.drop N } p) →
      Run cpu c.env.pl ex sf Q) :
    Run cpu c.env.pl ex (mkS s0 pc r c.sp ps m v) Q := by
  have hal := hc.al
  have hob : N ≤ k.ob.length := by rw [hk.2.1]; exact hN
  have hib : N ≤ k.ib.length := by rw [hk.2.2]; exact hN
  have hxl : (bufIo c.sp k N).x.length = N := by simp [bufIo]; omega
  unfold Mem at hm
  rw [StkP_ob_ib_eq, bytes_split (c.sp + 0x2c0#64) k.ob N hob, bytes_split (c.sp + 0x300#64) k.ib N hib] at hm
  unfold Cx.Fix at hm
  rw [low_split c.sp 400 (by omega)] at hm
  have hm' : m ⊨ (bufIo c.sp k N).pre ∗ bytesIn c.roK (r 3#5) c.key ∗ bytesIn c.roN (r 4#5) c.g.nonce ∗
      memRegion (c.sp - BitVec.ofNat 64 400) 400 ∗ Lent c.env.pl ∗
      (((c.sp + 0x2c0#64 + BitVec.ofNat 64 N) ↦ₛ k.ob.drop N) ∗
        ((c.sp + 0x300#64 + BitVec.ofNat 64 N) ↦ₛ k.ib.drop N) ∗ StkP_ob_ib c.sp k ∗ IoS c.g.vs 0 p c.R ∗
        arraysPre c.g.roI c.g.roA c.iv c.av c.g.vs c.g.as ∗ aadPost c.g.as ∗
        memRegion (c.sp - BitVec.ofNat 64 4256) (4256 - 400) ∗ c.Oth) := by
    rw [h3, h4]
    simp only [IoBuf.pre, bufIo]
    rw [sepConj_assoc, sat_pure_sep]
    refine ⟨trivial, ?_⟩
    rw [bytesIn_false]
    exact Satisfies.of_eq hm (by ac_rfl)
  refine callChacha S hrun hf hal (bufIo c.sp k N) c.roK c.roN c.key c.g.nonce ctr (by simp [bufIo, IoBuf.NoAlias])
    hc.hk hc.hn (by simp [bufIo]; omega) (by rw [h2, hxl]) h5 (by simp [bufIo, h1]) (by simp [bufIo, h0]) _ hm' ?_
  intro sf hA hsf
  refine K sf hA ?_
  rw [h3, h4] at hsf
  simp only [IoBuf.post, bufIo] at hsf
  rw [bytesIn_false] at hsf
  have hyl : (chacha20Encrypt c.key ctr c.g.nonce (k.ib.take N)).length = N := by
    rw [chacha20Encrypt_length]; simp; omega
  unfold Mem
  rw [StkP_ob_ib_eq, pointsToBytes_append, hyl, bytes_split (c.sp + 0x300#64) k.ib N hib]
  unfold Cx.Fix
  rw [low_split c.sp 400 (by omega)]
  have e : StkP_ob_ib c.sp { k with ob := chacha20Encrypt c.key ctr c.g.nonce (k.ib.take N) ++ k.ob.drop N } =
    StkP_ob_ib c.sp k := rfl
  rw [e]
  exact Satisfies.of_eq hsf (by ac_rfl)

end

end ChachaPoly2GlueSealC

end
end

section
section
/-! # The two byte-copy loops into the input buffer (`0x4b0` and `0x514`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSealC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal ChachaPoly2GlueOpenC

/-- Registers other than `a`, `b`, `c`, `d` agree. -/
def Same4 (r rb : BitVec 5 → BitVec 64) (a b c d : BitVec 5) : Prop :=
  ∀ i : BitVec 5, i ≠ a → i ≠ b → i ≠ c → i ≠ d → r i = rb i

theorem ib_step (ib pre X : List (BitVec 8)) (n j : Nat) (hl : ib.length = 64) (hnj : n + j < 64)
    (hj : j < X.length) (hpre : pre.length = n) (h : ib.take (n + j) = pre ++ X.take j) :
    (ib.set (n + j) X[j]).take (n + (j + 1)) = pre ++ X.take (j + 1) := by
  rw [← Nat.add_assoc, take_set_succ ib (n + j) (by omega), h, List.take_succ, List.getElem?_eq_getElem hj]
  simp

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}

set_option maxHeartbeats 1000000 in
/-- One iteration of the loop at `0x4b0`. -/
theorem copy1_step (c : Cx) (hE : EnvOk cpu c.env ex) {Q : State → Prop} (kb : Stk) (p0 : Nat) (src : BitVec 64)
    (X pre : List (BitVec 8)) (n cc : Nat) (hnc : n + cc ≤ 64) (hX : cc ≤ X.length) (hpre : pre.length = n)
    (hR : ∀ (m' : Memory) (k' : Stk), (m' ⊨ Mem c k' p0) → Readable m' src X)
    (rb : BitVec 5 → BitVec 64) (vb : BitVec 5 → BitVec 128) (j : Nat) (hj : j < cc)
    (K : ∀ (ib : List (BitVec 8)) (s1 : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory),
      s1.status = .Running → ib.length = 64 → ib.take (n + (j + 1)) = pre ++ X.take (j + 1) →
      (m ⊨ Mem c { kb with ib := ib } p0) → r 24#5 = src + BitVec.ofNat 64 (j + 1) →
      r 8#5 = c.sp + 0x300#64 + BitVec.ofNat 64 (n + (j + 1)) → r 10#5 = BitVec.ofNat 64 (cc - (j + 1)) →
      Same4 r rb 8#5 10#5 11#5 24#5 →
      Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64
        (if cc - (j + 1) = 0 then 0x4c0 else 0x4b0)) r c.sp ps m vb) Q)
    (ib : List (BitVec 8)) (s1 : State) (r : BitVec 5 → BitVec 64)
    (ps : PState) (m : Memory) (hrun : s1.status = .Running) (hl : ib.length = 64)
    (hib : ib.take (n + j) = pre ++ X.take j)
    (hm : m ⊨ Mem c { kb with ib := ib } p0) (h24 : r 24#5 = src + BitVec.ofNat 64 j)
    (h8 : r 8#5 = c.sp + 0x300#64 + BitVec.ofNat 64 (n + j)) (h10 : r 10#5 = BitVec.ofNat 64 (cc - j))
    (hs : Same4 r rb 8#5 10#5 11#5 24#5) :
    Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x4b0) r c.sp ps m vb) Q := by
  have hP := placeable hE
  have hRd := hR m _ hm
  have hjX : j < X.length := by omega
  refine Run.step hrun (fw hP 0x4b0 _) (ex_ldrb_post 11#5 24#5 (by decide) (by decide) (by decide)
    (by rw [h24]; exact canRead_slice hRd j 1 (by omega))) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x4b4 _) (ex_subs_imm 10#5 10#5 (by decide) (by decide) 0x001#12) ?_
  rw [pc4]
  obtain ⟨hw, hwr⟩ := ib_wr hm (n + j) (by simp; omega) X[j]
  have e8 : (upd (upd (upd r 24#5 (r 24#5 + 1#64)) 11#5 ((m.read8 (r 24#5)).zeroExtend 64)) 10#5
      ((upd (upd r 24#5 (r 24#5 + 1#64)) 11#5 ((m.read8 (r 24#5)).zeroExtend 64)) 10#5 -
        (0x001#12).zeroExtend 64)) 8#5 = c.sp + 0x300#64 + BitVec.ofNat 64 (n + j) := by
    simp [h8]
  refine Run.step hrun (fw hP 0x4b8 _) (ex_strb_post 11#5 8#5 (by decide) (by decide) (by rw [e8]; exact hw)) ?_
  rw [pc4, e8]
  have e11 : ((upd (upd (upd r 24#5 (r 24#5 + 1#64)) 11#5 ((m.read8 (r 24#5)).zeroExtend 64)) 10#5
      ((upd (upd r 24#5 (r 24#5 + 1#64)) 11#5 ((m.read8 (r 24#5)).zeroExtend 64)) 10#5 -
        (0x001#12).zeroExtend 64)) 11#5).truncate 8 = X[j] := by
    simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
    rw [trunc_zext8, h24, read8_of hRd j hjX]
  rw [e11]
  refine Run.step hrun (fw hP 0x4bc (.bCond .NE 0xfffffffffffffff4#64)) (ex_bcond _ _) ?_
  rw [ne_cmp]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h10]
  have hne : decide (BitVec.ofNat 64 (cc - j) ≠ (0x001#12).zeroExtend 64) = decide (cc - (j + 1) ≠ 0) := by
    apply decide_eq_decide.mpr
    rw [show (0x001#12).zeroExtend 64 = BitVec.ofNat 64 1 from rfl]
    constructor
    · intro h e; apply h; congr 1; omega
    · intro h e; apply h; have := congrArg BitVec.toNat e; rw [tn64 _ (by omega), tn64 _ (by omega)] at this; omega
  rw [hne]
  have hpc : (if decide (cc - (j + 1) ≠ 0) = true then
      c.env.pl.base + BitVec.ofNat 64 (0x4b0 + 4 + 4 + 4) + 0xfffffffffffffff4#64 else
      c.env.pl.base + BitVec.ofNat 64 (0x4b0 + 4 + 4 + 4) + 4#64) =
      c.env.pl.base + BitVec.ofNat 64 (if cc - (j + 1) = 0 then 0x4c0 else 0x4b0) := by
    by_cases h0 : cc - (j + 1) = 0
    · simp only [h0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, if_true]
      rw [BitVec.add_assoc]; rfl
    · simp only [h0, ne_eq, not_false_eq_true, decide_true, if_true, if_false]
      rw [BitVec.add_assoc]; rfl
  rw [hpc]
  refine K _ _ _ _ _ hrun (by simp [hl]) (ib_step ib pre X n j hl (by omega) hjX hpre hib) hwr ?_ ?_ ?_ ?_
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h24]; rw [add_add_ofNat]
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; rw [add_add_ofNat]; rfl
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h10]
    apply BitVec.eq_of_toNat_eq
    rw [show (0x001#12).zeroExtend 64 = BitVec.ofNat 64 1 from rfl, BitVec.toNat_sub, tn64 _ (by omega),
      tn64 _ (by omega), tn64 _ (by omega)]
    omega
  · intro i a1 a2 a3 a4
    simp only [upd_apply, a1, a2, a3, a4, if_false]
    exact hs i a1 a2 a3 a4

/-- `0x4b0`–`0x4bc`: copy `cc` bytes from `src` to the input buffer at offset `n`. -/
theorem copy1 (c : Cx) (hE : EnvOk cpu c.env ex) {Q : State → Prop} (kb : Stk) (p0 : Nat) (src : BitVec 64)
    (X pre : List (BitVec 8)) (n cc : Nat) (hnc : n + cc ≤ 64) (hX : cc ≤ X.length) (hpre : pre.length = n)
    (hR : ∀ (m' : Memory) (k' : Stk), (m' ⊨ Mem c k' p0) → Readable m' src X)
    (rb : BitVec 5 → BitVec 64) (vb : BitVec 5 → BitVec 128)
    (K : ∀ (ib : List (BitVec 8)) (s1 : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory),
      s1.status = .Running → ib.length = 64 → ib.take (n + cc) = pre ++ X.take cc →
      (m ⊨ Mem c { kb with ib := ib } p0) → r 24#5 = src + BitVec.ofNat 64 cc →
      r 8#5 = c.sp + 0x300#64 + BitVec.ofNat 64 (n + cc) → Same4 r rb 8#5 10#5 11#5 24#5 →
      Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x4c0) r c.sp ps m vb) Q) :
    ∀ (d j : Nat), j + d + 1 = cc → ∀ (ib : List (BitVec 8)) (s1 : State) (r : BitVec 5 → BitVec 64)
      (ps : PState) (m : Memory), s1.status = .Running → ib.length = 64 → ib.take (n + j) = pre ++ X.take j →
      (m ⊨ Mem c { kb with ib := ib } p0) → r 24#5 = src + BitVec.ofNat 64 j →
      r 8#5 = c.sp + 0x300#64 + BitVec.ofNat 64 (n + j) → r 10#5 = BitVec.ofNat 64 (cc - j) →
      Same4 r rb 8#5 10#5 11#5 24#5 →
      Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x4b0) r c.sp ps m vb) Q := by
  intro d
  induction d with
  | zero =>
    intro j hj ib s1 r ps m hrun hl hib hm h24 h8 h10 hs
    refine copy1_step c hE kb p0 src X pre n cc hnc hX hpre hR rb vb j (by omega) ?_ ib s1 r ps m hrun hl hib hm
      h24 h8 h10 hs
    intro ib' s2 r' ps' m' hr2 hl' hib' hm' a25 a8 _ as
    rw [if_pos (by omega)]
    rw [show j + 1 = cc by omega] at hib' a25 a8
    exact K ib' s2 r' ps' m' hr2 hl' hib' hm' a25 a8 as
  | succ d ih =>
    intro j hj ib s1 r ps m hrun hl hib hm h24 h8 h10 hs
    refine copy1_step c hE kb p0 src X pre n cc hnc hX hpre hR rb vb j (by omega) ?_ ib s1 r ps m hrun hl hib hm
      h24 h8 h10 hs
    intro ib' s2 r' ps' m' hr2 hl' hib' hm' a25 a8 a10 as
    rw [if_neg (by omega)]
    exact ih (j + 1) (by omega) ib' s2 r' ps' m' hr2 hl' hib' hm' a25 a8 a10 as

set_option maxHeartbeats 1000000 in
/-- One iteration of the loop at `0x514` (fill the input buffer up to 64 bytes). -/
theorem copy2_step (c : Cx) (hE : EnvOk cpu c.env ex) {Q : State → Prop} (kb : Stk) (p0 : Nat) (src : BitVec 64)
    (X pre : List (BitVec 8)) (n : Nat) (hn : n < 64) (hX : 64 - n ≤ X.length) (hpre : pre.length = n)
    (hR : ∀ (m' : Memory) (k' : Stk), (m' ⊨ Mem c k' p0) → Readable m' src X)
    (rb : BitVec 5 → BitVec 64) (vb : BitVec 5 → BitVec 128) (j : Nat) (hj : n + j < 64)
    (K : ∀ (ib : List (BitVec 8)) (s1 : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory),
      s1.status = .Running → ib.length = 64 → ib.take (n + (j + 1)) = pre ++ X.take (j + 1) →
      (m ⊨ Mem c { kb with ib := ib } p0) → r 9#5 = src + BitVec.ofNat 64 (j + 1) →
      r 8#5 = BitVec.ofNat 64 (n + (j + 1)) → r 15#5 = c.sp + 0x300#64 →
      Same4 r rb 8#5 9#5 12#5 12#5 →
      Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64
        (if n + (j + 1) = 64 then 0x528 else 0x514)) r c.sp ps m vb) Q)
    (ib : List (BitVec 8)) (s1 : State) (r : BitVec 5 → BitVec 64)
    (ps : PState) (m : Memory) (hrun : s1.status = .Running) (hl : ib.length = 64)
    (hib : ib.take (n + j) = pre ++ X.take j)
    (hm : m ⊨ Mem c { kb with ib := ib } p0) (h9 : r 9#5 = src + BitVec.ofNat 64 j)
    (h8 : r 8#5 = BitVec.ofNat 64 (n + j)) (h15 : r 15#5 = c.sp + 0x300#64)
    (hs : Same4 r rb 8#5 9#5 12#5 12#5) :
    Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x514) r c.sp ps m vb) Q := by
  have hP := placeable hE
  have hRd := hR m _ hm
  have hjX : j < X.length := by omega
  refine Run.step hrun (fw hP 0x514 _) (ex_ldrb_post 12#5 9#5 (by decide) (by decide) (by decide)
    (by rw [h9]; exact canRead_slice hRd j 1 (by omega))) ?_
  rw [pc4]
  obtain ⟨hw, hwr⟩ := ib_wr hm (n + j) (by simp; omega) X[j]
  have e8 : (upd (upd r 9#5 (r 9#5 + 1#64)) 12#5 ((m.read8 (r 9#5)).zeroExtend 64)) 15#5 +
      (upd (upd r 9#5 (r 9#5 + 1#64)) 12#5 ((m.read8 (r 9#5)).zeroExtend 64)) 8#5 =
      c.sp + 0x300#64 + BitVec.ofNat 64 (n + j) := by
    simp [h8, h15]
  refine Run.step hrun (fw hP 0x518 _) (ex_strb_reg 12#5 15#5 8#5 (by decide) (by decide) (by decide)
    (by rw [e8]; exact hw)) ?_
  rw [pc4, e8]
  have e12 : ((upd (upd r 9#5 (r 9#5 + 1#64)) 12#5 ((m.read8 (r 9#5)).zeroExtend 64)) 12#5).truncate 8 = X[j] := by
    simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
    rw [trunc_zext8, h9, read8_of hRd j hjX]
  rw [e12]
  refine Run.step hrun (fw hP 0x51c _) (ex_add_imm 8#5 8#5 (by decide) (by decide) 0x001#12) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x520 _) (ex_cmp_imm 8#5 (by decide) 0x040#12) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x524 (.bCond .NE 0xfffffffffffffff0#64)) (ex_bcond _ _) ?_
  rw [ne_cmp]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h8]
  have hne : decide (BitVec.ofNat 64 (n + j) + (0x001#12).zeroExtend 64 ≠ (0x040#12).zeroExtend 64) =
      decide (n + (j + 1) ≠ 64) := by
    apply decide_eq_decide.mpr
    rw [show (0x001#12).zeroExtend 64 = BitVec.ofNat 64 1 from rfl,
      show (0x040#12).zeroExtend 64 = BitVec.ofNat 64 64 from rfl, ofNat_add_ofNat]
    constructor
    · intro h e; apply h; rw [show n + j + 1 = n + (j + 1) by omega, e]
    · intro h e; apply h; have := congrArg BitVec.toNat e; rw [tn64 _ (by omega), tn64 _ (by omega)] at this; omega
  rw [hne]
  have hpc : (if decide (n + (j + 1) ≠ 64) = true then
      c.env.pl.base + BitVec.ofNat 64 (0x514 + 4 + 4 + 4 + 4) + 0xfffffffffffffff0#64 else
      c.env.pl.base + BitVec.ofNat 64 (0x514 + 4 + 4 + 4 + 4) + 4#64) =
      c.env.pl.base + BitVec.ofNat 64 (if n + (j + 1) = 64 then 0x528 else 0x514) := by
    by_cases h0 : n + (j + 1) = 64
    · simp only [h0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, if_true]
      rw [BitVec.add_assoc]; rfl
    · simp only [h0, ne_eq, not_false_eq_true, decide_true, if_true, if_false]
      rw [BitVec.add_assoc]; rfl
  rw [hpc]
  refine K _ _ _ _ _ hrun (by simp [hl]) (ib_step ib pre X n j hl (by omega) hjX hpre hib) hwr ?_ ?_ ?_ ?_
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h9]; rw [add_add_ofNat]
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h8]
    rw [show (0x001#12).zeroExtend 64 = BitVec.ofNat 64 1 from rfl, ofNat_add_ofNat, Nat.add_assoc]
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h15]
  · intro i a1 a2 a3 a4
    simp only [upd_apply, a1, a2, a3, if_false]
    exact hs i a1 a2 a3 a4

/-- `0x514`–`0x524`: fill the input buffer from offset `n` up to 64 bytes from `src`. -/
theorem copy2 (c : Cx) (hE : EnvOk cpu c.env ex) {Q : State → Prop} (kb : Stk) (p0 : Nat) (src : BitVec 64)
    (X pre : List (BitVec 8)) (n : Nat) (hn : n < 64) (hX : 64 - n ≤ X.length) (hpre : pre.length = n)
    (hR : ∀ (m' : Memory) (k' : Stk), (m' ⊨ Mem c k' p0) → Readable m' src X)
    (rb : BitVec 5 → BitVec 64) (vb : BitVec 5 → BitVec 128)
    (K : ∀ (ib : List (BitVec 8)) (s1 : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory),
      s1.status = .Running → ib.length = 64 → ib.take 64 = pre ++ X.take (64 - n) →
      (m ⊨ Mem c { kb with ib := ib } p0) → r 15#5 = c.sp + 0x300#64 → Same4 r rb 8#5 9#5 12#5 12#5 →
      Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x528) r c.sp ps m vb) Q) :
    ∀ (d j : Nat), n + j + d + 1 = 64 → ∀ (ib : List (BitVec 8)) (s1 : State) (r : BitVec 5 → BitVec 64)
      (ps : PState) (m : Memory), s1.status = .Running → ib.length = 64 → ib.take (n + j) = pre ++ X.take j →
      (m ⊨ Mem c { kb with ib := ib } p0) → r 9#5 = src + BitVec.ofNat 64 j →
      r 8#5 = BitVec.ofNat 64 (n + j) → r 15#5 = c.sp + 0x300#64 → Same4 r rb 8#5 9#5 12#5 12#5 →
      Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x514) r c.sp ps m vb) Q := by
  intro d
  induction d with
  | zero =>
    intro j hj ib s1 r ps m hrun hl hib hm h9 h8 h15 hs
    refine copy2_step c hE kb p0 src X pre n hn hX hpre hR rb vb j (by omega) ?_ ib s1 r ps m hrun hl hib hm
      h9 h8 h15 hs
    intro ib' s2 r' ps' m' hr2 hl' hib' hm' _ _ a15 as
    rw [if_pos (by omega)]
    rw [show n + (j + 1) = 64 by omega, show j + 1 = 64 - n by omega] at hib'
    exact K ib' s2 r' ps' m' hr2 hl' hib' hm' a15 as
  | succ d ih =>
    intro j hj ib s1 r ps m hrun hl hib hm h9 h8 h15 hs
    refine copy2_step c hE kb p0 src X pre n hn hX hpre hR rb vb j (by omega) ?_ ib s1 r ps m hrun hl hib hm
      h9 h8 h15 hs
    intro ib' s2 r' ps' m' hr2 hl' hib' hm' a9 a8 a15 as
    rw [if_neg (by omega)]
    exact ih (j + 1) (by omega) ib' s2 r' ps' m' hr2 hl' hib' hm' a9 a8 a15 as

end

end ChachaPoly2GlueSealC

end
end

section
section
/-! # The main loop's state at its head `0x424`, and the dispatch at `0x414` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSealC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal ChachaPoly2GlueOpenC

/-- The main loop at `0x424`: in iovec `i < kk` at stream position `p` (a multiple of 64). -/
structure HS (Rep : PolyRep) (c : Cx) (kk : Nat) (tl fp : BitVec 64) (v0 : BitVec 5 → BitVec 128) (i p : Nat)
    (r : BitVec 5 → BitVec 64) (k : Stk) (m : Memory) (v : BitVec 5 → BitVec 128) : Prop where
  hi : i < kk
  hp : p % 64 = 0
  p1 : stOf c.g.vs i ≤ p
  p2 : p ≤ stOf c.g.vs (i + 1)
  r24 : r 24#5 = inAt c.g.vs i + BitVec.ofNat 64 (p - stOf c.g.vs i)
  r26 : r 26#5 = BitVec.ofNat 64 (stOf c.g.vs (i + 1) - p)
  r9 : r 9#5 = BitVec.ofNat 64 (kk - i)
  r25 : r 25#5 = c.iv + BitVec.ofNat 64 (24 * (i + 1))
  r22 : r 22#5 = BitVec.ofNat 64 (1 + p / 64)
  r23 : r 23#5 = BitVec.ofNat 64 p
  r21 : r 21#5 = BitVec.ofNat 64 c.ad.length
  r29 : r 29#5 = fp
  r4 : r 4#5 = c.na
  c50 : k.c50 = outAt c.g.vs i + BitVec.ofNat 64 (p - stOf c.g.vs i)
  c20 : k.c20 = tl
  c58 : k.c58 = c.ka
  c40 : k.c40 = c.na
  ok : k.Ok
  rep : Rep (c.sp + 0x70#64) k.st c.pk (c.A ++ c.R.take p)
  vk : VK v v0
  mem : m ⊨ Mem c k p

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)} {Rep : PolyRep}

/-- The continuation for the main loop head, below a measure bound `B`. -/
def KHead (cpu : V2.Cpu) (ex : String → Option (State → State)) (Rep : PolyRep) (c : Cx) (kk : Nat)
    (tl fp : BitVec 64) (v0 : BitVec 5 → BitVec 128) (B : Nat) : Prop :=
  ∀ (i p : Nat) (s1 : State) (r : BitVec 5 → BitVec 64) (ps : PState) (k : Stk) (m : Memory)
    (v : BitVec 5 → BitVec 128), s1.status = .Running → c.ct.length - p + (kk - i) < B →
    HS Rep c kk tl fp v0 i p r k m v →
    Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x424) r c.sp ps m v) (QF c tl fp v0)

set_option maxHeartbeats 1000000 in
/-- `0x414`: on to the head of the main loop in iovec `t`, or the direct path when `t = kk`. -/
theorem seg_414 (c : Cx) (hE : EnvOk cpu c.env ex) (S : Sibs cpu c.env ex Rep) (hc : c.Ok)
    (kk : Nat) (hkk : kk < c.g.vs.length) (hend : stOf c.g.vs (kk + 1) = c.ct.length)
    (tl fp : BitVec 64) (v0 : BitVec 5 → BitVec 128) (B : Nat) (KH : KHead cpu ex Rep c kk tl fp v0 B)
    {s1 : State} (hrun : s1.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (k : Stk) (t p : Nat) (ht : t ≤ kk) (hB : c.ct.length - p + (kk - t) < B)
    (hp : p % 64 = 0) (h1 : stOf c.g.vs t ≤ p) (h2 : p ≤ stOf c.g.vs (t + 1))
    (h20 : r 20#5 = BitVec.ofNat 64 (kk - t)) (h19 : r 19#5 = c.iv + BitVec.ofNat 64 (24 * (t + 1)))
    (h24 : r 24#5 = inAt c.g.vs t + BitVec.ofNat 64 (p - stOf c.g.vs t))
    (h26 : r 26#5 = BitVec.ofNat 64 (stOf c.g.vs (t + 1) - p))
    (h22 : r 22#5 = BitVec.ofNat 64 (1 + p / 64)) (h23 : r 23#5 = BitVec.ofNat 64 p)
    (h21 : r 21#5 = BitVec.ofNat 64 c.ad.length) (h29 : r 29#5 = fp)
    (c50 : k.c50 = outAt c.g.vs t + BitVec.ofNat 64 (p - stOf c.g.vs t)) (c20 : k.c20 = tl) (c58 : k.c58 = c.ka)
    (c40 : k.c40 = c.na) (hk : k.Ok) (hrep : Rep (c.sp + 0x70#64) k.st c.pk (c.A ++ c.R.take p))
    (hv : VK v v0) (hm : m ⊨ Mem c k p) :
    Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x414) r c.sp ps m v) (QF c tl fp v0) := by
  have hP := placeable hE
  have hal := hc.al
  have hnv := hc.nv
  have htot : c.ct.length < 2 ^ 38 - 64 := hc.tot
  have hm0 : m ⊨ StkP c.sp k ∗ (IoS c.g.vs 0 p c.R ∗ c.Fix) := hm
  obtain ⟨e40, r40, _⟩ := rd_c40 hm0
  refine Run.step hrun (fw hP 0x414 _) (ex_ldr64_sp 4#5 (by decide) 0x0000000000000040#64 hal r40) ?_
  rw [pc4, e40, c40]
  refine Run.step hrun (fw hP 0x418 _) (ex_mov 9#5 20#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x41c _) (ex_mov 25#5 19#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x420 _) (ex_cbz 20#5 (by decide) 0x0000000000000368#64) ?_
  by_cases hz : t = kk
  · subst hz
    have e : (upd (upd (upd r 4#5 c.na) 9#5 (upd r 4#5 c.na 20#5)) 25#5
        (upd (upd r 4#5 c.na) 9#5 (upd r 4#5 c.na 20#5) 19#5)) 20#5 = 0#64 := by
      simp [h20]
    rw [if_pos e]
    rw [show c.env.pl.base + BitVec.ofNat 64 (0x414 + 4 + 4 + 4) + 0x0000000000000368#64 =
      c.env.pl.base + BitVec.ofNat 64 0x788 by rw [BitVec.add_assoc]; rfl]
    obtain ⟨e20, r20, _⟩ := rd_c20 hm0
    refine Run.step hrun (fw hP 0x788 _) (ex_ldr64_sp 25#5 (by decide) 0x0000000000000020#64 hal r20) ?_
    rw [pc4, e20, c20]
    refine Run.step hrun (fw hP 0x78c _) (ex_b 0xffffffffffffff8c#64) ?_
    rw [show c.env.pl.base + BitVec.ofNat 64 (0x788 + 4) + 0xffffffffffffff8c#64 =
      c.env.pl.base + BitVec.ofNat 64 0x718 by rw [BitVec.add_assoc]; rfl]
    refine seg_direct c hE S hc hrun k hk tl fp v0 t hkk hend p hp h1 h2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hv ?_ c58 hrep hm
    · simp only [upd_apply, BitVec.reduceEq, if_false]; rw [h24, inAt_eq c.g.vs t hkk]
    · simp only [upd_apply, BitVec.reduceEq, if_false]; rw [h26, hend]
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h23
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h22
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h21
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h29
    · rw [c50, outAt_eq c.g.vs t hkk]
  · have e : (upd (upd (upd r 4#5 c.na) 9#5 (upd r 4#5 c.na 20#5)) 25#5
        (upd (upd r 4#5 c.na) 9#5 (upd r 4#5 c.na 20#5) 19#5)) 20#5 ≠ 0#64 := by
      simp only [upd_apply, BitVec.reduceEq, if_false, h20]
      rw [Ne, ofNat_ne_zero _ (by omega)]; omega
    rw [if_neg e, pc4]
    refine KH t p _ _ _ k m v hrun hB ⟨by omega, hp, h1, h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, c50, c20, c58,
      c40, hk, hrep, hv, hm⟩
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h24
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h26
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; exact h20
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; exact h19
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h22
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h23
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h21
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h29
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]

end

end ChachaPoly2GlueSealC

end
end

section
section
/-! # The buffered blocks: the final gathered block (`0x674`) and a full gathered block (`0x568`)

Seal order: `CRYPTO_chacha_20` from the input buffer into the output buffer first, then
`CRYPTO_poly1305_update` over the output buffer (the ciphertext). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSealC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal ChachaPoly2GlueOpenC

/-- The stream window of the output buffer after the cipher on a gathered window. -/
theorem ob_window (c : Cx) (k : Stk) (p0 N : Nat) (hp : p0 % 64 = 0) (hpN : p0 + N ≤ c.ct.length)
    (hib : k.ib.take N = (c.ct.drop p0).take N) :
    (chacha20Encrypt c.key (1#32 + BitVec.ofNat 32 (p0 / 64)) c.g.nonce (k.ib.take N) ++ k.ob.drop N).take N =
      (c.R.drop p0).take N := by
  have hl : (chacha20Encrypt c.key (1#32 + BitVec.ofNat 32 (p0 / 64)) c.g.nonce (k.ib.take N)).length = N := by
    rw [chacha20Encrypt_length, hib]; simp; omega
  rw [List.take_left' hl, hib, Cx.R, chacha_window c.key 1#32 c.g.nonce (inputs c.g.vs) p0 N hp (by
    unfold Cx.ct at hpN; omega)]
  rfl

theorem rep_window (c : Cx) (ob : List (BitVec 8)) (p0 N : Nat) (hob : ob.take N = (c.R.drop p0).take N) :
    c.A ++ c.R.take p0 ++ ob.take N = c.A ++ c.R.take (p0 + N) := by
  rw [List.append_assoc, hob, take_win]

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)} {Rep : PolyRep}

/-- `scatF` started at the registers in hand. -/
theorem scatF0 (c : Cx) (hE : EnvOk cpu c.env ex) (hc : c.Ok) {Q : State → Prop} (k : Stk) (hk : k.Ok)
    (kk : Nat) (hkk : kk < c.g.vs.length) (hend : stOf c.g.vs (kk + 1) = c.ct.length) (p0 N : Nat)
    (hN : N ≤ 64) (hpN : p0 + N ≤ c.ct.length) (hob : k.ob.take N = (c.R.drop p0).take N) (u q : Nat)
    {s1 : State} (hrun : s1.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (H : SF c kk p0 N r v k u q r m v)
    (Kx : ∀ (s2 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory) (v' : BitVec 5 → BitVec 128),
      s2.status = .Running → PresF r' r → VK v' v → (m' ⊨ Mem c k (p0 + N)) →
      Run cpu c.env.pl ex (mkS s2 (c.env.pl.base + BitVec.ofNat 64 0x708) r' c.sp ps' m' v') Q) :
    Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x6c8) r c.sp ps m v) Q :=
  scatF c hE hc k hk kk hkk hend p0 N hN hpN hob r v Kx (kk - u) u (by have := H.hu; omega) q s1 r ps m v hrun H

/-- `scatB` started at the registers in hand. -/
theorem scatB0 (c : Cx) (hE : EnvOk cpu c.env ex) (hc : c.Ok) {Q : State → Prop} (k : Stk) (hk : k.Ok)
    (kk : Nat) (hkk : kk < c.g.vs.length) (hend : stOf c.g.vs (kk + 1) = c.ct.length) (p0 N : Nat)
    (hN : N ≤ 64) (hpN : p0 + N ≤ c.ct.length) (hob : k.ob.take N = (c.R.drop p0).take N) (u q : Nat)
    {s1 : State} (hrun : s1.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (H : SB c kk p0 N r v k u q r m v)
    (Kx : ∀ (s2 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory) (v' : BitVec 5 → BitVec 128),
      s2.status = .Running → Pres r' r → VK v' v → (m' ⊨ Mem c k (p0 + N)) →
      Run cpu c.env.pl ex (mkS s2 (c.env.pl.base + BitVec.ofNat 64 0x40c) r' c.sp ps' m' v') Q) :
    Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x5c8) r c.sp ps m v) Q :=
  scatB c hE hc k hk kk hkk hend p0 N hN hpN hob r v Kx (kk - u) u (by have := H.hu; omega) q s1 r ps m v hrun H

set_option maxHeartbeats 4000000 in
/-- `0x674`: the last gathered bytes `[p0, p0 + N)` (the end of the stream): the cipher into the output
buffer, the update over it, scattered, then the tag. -/
theorem seg_fgather (c : Cx) (hE : EnvOk cpu c.env ex) (S : Sibs cpu c.env ex Rep) (hc : c.Ok)
    (kk : Nat) (hkk : kk < c.g.vs.length) (hend : stOf c.g.vs (kk + 1) = c.ct.length)
    (tl fp : BitVec 64) (v0 : BitVec 5 → BitVec 128)
    {s1 : State} (hrun : s1.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (k : Stk) (hk : k.Ok) (i p0 N : Nat) (hi : i ≤ kk) (hp : p0 % 64 = 0)
    (hN1 : 1 ≤ N) (hN : N ≤ 64) (hpN : p0 + N = c.ct.length)
    (q1 : stOf c.g.vs i ≤ p0) (q2 : p0 ≤ stOf c.g.vs (i + 1))
    (h8 : r 8#5 = BitVec.ofNat 64 N) (h22 : r 22#5 = BitVec.ofNat 64 (1 + p0 / 64))
    (h23 : r 23#5 = BitVec.ofNat 64 p0) (h25 : r 25#5 = c.iv + BitVec.ofNat 64 (24 * (i + 1)))
    (h26 : r 26#5 = BitVec.ofNat 64 (stOf c.g.vs (i + 1) - p0))
    (h28 : r 28#5 = outAt c.g.vs i + BitVec.ofNat 64 (p0 - stOf c.g.vs i))
    (h21 : r 21#5 = BitVec.ofNat 64 c.ad.length) (h29 : r 29#5 = fp) (hv : VK v v0)
    (c48 : k.c48 = BitVec.ofNat 64 (kk - i)) (c20 : k.c20 = tl) (c58 : k.c58 = c.ka) (c40 : k.c40 = c.na)
    (hib : k.ib.take N = (c.ct.drop p0).take N)
    (hrep : Rep (c.sp + 0x70#64) k.st c.pk (c.A ++ c.R.take p0)) (hm : m ⊨ Mem c k p0) :
    Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x674) r c.sp ps m v) (QF c tl fp v0) := by
  have hP := placeable hE
  have hal := hc.al
  have hnv := hc.nv
  have htot : c.ct.length < 2 ^ 38 - 64 := hc.tot
  refine Run.step hrun (fw hP 0x674 _) (ex_and32_ff 9#5 8#5 (by decide) (by decide)
    (by rw [h8, tn64 _ (by omega)]; omega)) ?_
  rw [pc4]
  obtain ⟨ps1, ex1, cs1, -⟩ := ex_cmp32_imm (svc := evalSvc (P c.env.pl ex).svc) (s0 := s1)
    (pc := c.env.pl.base + BitVec.ofNat 64 (0x674 + 4)) (r := upd r 9#5 (r 8#5)) (sp := c.sp) (ps := ps)
    (m := m) (v := v) 9#5 (by decide) 0x041#12 (by simp [h8]; omega)
  refine Run.step hrun (fw hP 0x678 _) ex1 ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x67c (.bCond .CS 0x0000000000000114#64)) (ex_bcond _ _) ?_
  have hcs : ConditionHolds .CS ps1 = false := by rw [cs1]; simp [h8]; omega
  rw [hcs]
  simp only [Bool.false_eq_true, if_false]
  rw [pc4]
  refine Run.step hrun (fw hP 0x680 _) (ex_and_imm 24#5 8#5 (by decide) (by decide) 0x00000000000000ff#64) ?_
  rw [pc4]
  have hm0 : m ⊨ StkP c.sp k ∗ (IoS c.g.vs 0 p0 c.R ∗ c.Fix) := hm
  obtain ⟨e58, r58, _⟩ := rd_c58 hm0
  obtain ⟨e40, r40, _⟩ := rd_c40 hm0
  refine Run.step hrun (fw hP 0x684 _) (ex_ldr64_sp 3#5 (by decide) 0x0000000000000058#64 hal r58) ?_
  rw [pc4, e58, c58]
  refine Run.step hrun (fw hP 0x688 _) (ex_ldr64_sp 4#5 (by decide) 0x0000000000000040#64 hal r40) ?_
  rw [pc4, e40, c40]
  refine Run.step hrun (fw hP 0x68c _) (ex_add_gpr_sp 0#5 (by decide) 0x2c0#12) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x690 _) (ex_add_gpr_sp 1#5 (by decide) 0x300#12) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x694 _) (ex_mov 2#5 24#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x698 _) (ex_mov32 5#5 22#5 (by decide) (by decide) (by
    simp only [upd_apply, BitVec.reduceEq, if_false, h22]; rw [tn64 _ (by omega)]; omega)) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x69c _) (ex_add_gpr_sp 22#5 (by decide) 0x2c0#12) ?_
  rw [pc4]
  refine callChachaBuf c S hrun (f_call hP 0x6a0 "CRYPTO_chacha_20" 4496) hc k hk N hN p0
    (1#32 + BitVec.ofNat 32 (p0 / 64)) (by simp) (by simp)
    (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h8]; rw [and_ff N (by omega), tn64 _ (by omega)])
    (by simp) (by simp)
    (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h22]; exact ctr_trunc p0 (by omega)) hm ?_
  intro sf hA hsf
  refine Run.ofAfter hA ?_
  rw [pc4]
  have hrun2 := hA.running
  have k21 : sf.regs.regs 21#5 = BitVec.ofNat 64 c.ad.length := by
    rw [hA.kept 21#5 (by decide) (by decide)]; simp [h21]
  have k23 : sf.regs.regs 23#5 = BitVec.ofNat 64 p0 := by
    rw [hA.kept 23#5 (by decide) (by decide)]; simp [h23]
  have k24 : sf.regs.regs 24#5 = BitVec.ofNat 64 N := by
    rw [hA.kept 24#5 (by decide) (by decide)]; simp [h8, and_ff N (by omega)]
  have k25 : sf.regs.regs 25#5 = c.iv + BitVec.ofNat 64 (24 * (i + 1)) := by
    rw [hA.kept 25#5 (by decide) (by decide)]; simp [h25]
  have k26 : sf.regs.regs 26#5 = BitVec.ofNat 64 (stOf c.g.vs (i + 1) - p0) := by
    rw [hA.kept 26#5 (by decide) (by decide)]; simp [h26]
  have k22 : sf.regs.regs 22#5 = c.sp + 0x2c0#64 := by
    rw [hA.kept 22#5 (by decide) (by decide)]; simp
  have k28 : sf.regs.regs 28#5 = outAt c.g.vs i + BitVec.ofNat 64 (p0 - stOf c.g.vs i) := by
    rw [hA.kept 28#5 (by decide) (by decide)]; simp [h28]
  have k29 : sf.regs.regs 29#5 = fp := by
    rw [hA.kept 29#5 (by decide) (by decide)]; simp [h29]
  generalize hK1 : ({ k with ob := (chacha20Encrypt c.key (1#32 + BitVec.ofNat 32 (p0 / 64)) c.g.nonce
    (k.ib.take N) ++ k.ob.drop N) } : Stk) = k1 at hsf
  have hob1 : k1.ob.take N = (c.R.drop p0).take N := by
    rw [← hK1]; exact ob_window c k p0 N hp (by omega) hib
  have hk1 : k1.Ok := by
    rw [← hK1]; refine ⟨hk.1, ?_, hk.2.2⟩
    simp only [List.length_append, List.length_drop, chacha20Encrypt_length, List.length_take, hk.2.2, hk.2.1]
    omega
  have hrep1 : Rep (c.sp + 0x70#64) k1.st c.pk (c.A ++ c.R.take p0) := by rw [← hK1]; exact hrep
  refine Run.step hrun2 (fw hP 0x6a4 _) (ex_add_gpr_sp 0#5 (by decide) 0x070#12) ?_
  rw [pc4]
  refine Run.step hrun2 (fw hP 0x6a8 _) (ex_add_gpr_sp 1#5 (by decide) 0x2c0#12) ?_
  rw [pc4]
  refine Run.step hrun2 (fw hP 0x6ac _) (ex_mov 2#5 24#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine callUpdBuf c S hrun2 (f_call hP 0x6b0 "CRYPTO_poly1305_update" 10272) hal k1 hk1 N hN p0 _ (by simp)
    (by simp) (by simp [k24]; omega) hrep1 hsf ?_
  intro sf2 hA2 st' hst' hrep' hsf2
  refine Run.ofAfter hA2 ?_
  rw [pc4]
  have hrun3 := hA2.running
  have j21 : sf2.regs.regs 21#5 = BitVec.ofNat 64 c.ad.length := by
    rw [hA2.kept 21#5 (by decide) (by decide)]; simp only [upd_apply, BitVec.reduceEq, if_false]; exact k21
  have j22 : sf2.regs.regs 22#5 = c.sp + 0x2c0#64 := by
    rw [hA2.kept 22#5 (by decide) (by decide)]; simp only [upd_apply, BitVec.reduceEq, if_false]; exact k22
  have j23 : sf2.regs.regs 23#5 = BitVec.ofNat 64 p0 := by
    rw [hA2.kept 23#5 (by decide) (by decide)]; simp only [upd_apply, BitVec.reduceEq, if_false]; exact k23
  have j24 : sf2.regs.regs 24#5 = BitVec.ofNat 64 N := by
    rw [hA2.kept 24#5 (by decide) (by decide)]; simp only [upd_apply, BitVec.reduceEq, if_false]; exact k24
  have j25 : sf2.regs.regs 25#5 = c.iv + BitVec.ofNat 64 (24 * (i + 1)) := by
    rw [hA2.kept 25#5 (by decide) (by decide)]; simp only [upd_apply, BitVec.reduceEq, if_false]; exact k25
  have j26 : sf2.regs.regs 26#5 = BitVec.ofNat 64 (stOf c.g.vs (i + 1) - p0) := by
    rw [hA2.kept 26#5 (by decide) (by decide)]; simp only [upd_apply, BitVec.reduceEq, if_false]; exact k26
  have j28 : sf2.regs.regs 28#5 = outAt c.g.vs i + BitVec.ofNat 64 (p0 - stOf c.g.vs i) := by
    rw [hA2.kept 28#5 (by decide) (by decide)]; simp only [upd_apply, BitVec.reduceEq, if_false]; exact k28
  have j29 : sf2.regs.regs 29#5 = fp := by
    rw [hA2.kept 29#5 (by decide) (by decide)]; simp only [upd_apply, BitVec.reduceEq, if_false]; exact k29
  generalize hK2 : ({ k1 with st := st' } : Stk) = k2 at hsf2
  have hk2 : k2.Ok := by rw [← hK2]; exact ⟨hst', hk1.2.1, hk1.2.2⟩
  have hob2 : k2.ob.take N = (c.R.drop p0).take N := by rw [← hK2]; exact hob1
  have e48 : k2.c48 = BitVec.ofNat 64 (kk - i) := by rw [← hK2, ← hK1]; exact c48
  have e20 : k2.c20 = tl := by rw [← hK2, ← hK1]; exact c20
  have est : k2.st = st' := by rw [← hK2]
  have hsf3 : sf2.mem ⊨ StkP c.sp k2 ∗ (IoS c.g.vs 0 p0 c.R ∗ c.Fix) := hsf2
  obtain ⟨_, _, w2b8⟩ := rd_c2b8 hsf3
  refine Run.step hrun3 (fw hP 0x6b4 _) (ex_str64_sp 28#5 (by decide) 0x00000000000002b8#64 hal w2b8) ?_
  rw [pc4, j28]
  have hsf4 := wr_c2b8 hsf3 (outAt c.g.vs i + BitVec.ofNat 64 (p0 - stOf c.g.vs i))
  generalize hK3 : ({ k2 with c2b8 := outAt c.g.vs i + BitVec.ofNat 64 (p0 - stOf c.g.vs i) } : Stk) = k3 at hsf4
  have hk3 : k3.Ok := by rw [← hK3]; exact hk2
  have hob3 : k3.ob.take N = (c.R.drop p0).take N := by rw [← hK3]; exact hob2
  have f2b8 : k3.c2b8 = outAt c.g.vs i + BitVec.ofNat 64 (p0 - stOf c.g.vs i) := by rw [← hK3]
  have f48 : k3.c48 = BitVec.ofNat 64 (kk - i) := by rw [← hK3]; exact e48
  have f20 : k3.c20 = tl := by rw [← hK3]; exact e20
  have st3 : k3.st = st' := by rw [← hK3]; exact est
  have hsf5 : _ ⊨ StkP c.sp k3 ∗ (IoS c.g.vs 0 p0 c.R ∗ c.Fix) := hsf4
  obtain ⟨g48, cg48, _⟩ := rd_c48 hsf5
  refine Run.step hrun3 (fw hP 0x6b8 _) (ex_ldr64_sp 28#5 (by decide) 0x0000000000000048#64 hal cg48) ?_
  rw [pc4, g48, f48]
  refine Run.step hrun3 (fw hP 0x6bc _) (ex_add_shift0 19#5 23#5 24#5 (by decide) (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step hrun3 (fw hP 0x6c0 _) (ex_add_imm 20#5 25#5 (by decide) (by decide) 0x010#12) ?_
  rw [pc4]
  refine Run.step hrun3 (fw hP 0x6c4 _) (ex_add_gpr_sp 8#5 (by decide) 0x2b8#12) ?_
  rw [pc4]
  obtain ⟨g2b8, cg2b8, _⟩ := rd_c2b8 hsf5
  refine scatF0 c hE hc k3 hk3 kk hkk hend p0 N hN (by omega) hob3 i p0 hrun3 ⟨hi, q1, q2, le_refl _,
    by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨rfl, rfl, rfl⟩, VK.refl _, hsf4⟩ ?_
  · simp only [upd_apply, BitVec.reduceEq, if_false]; rw [j24]; congr 1; omega
  · simp only [upd_apply, BitVec.reduceEq, if_false]; exact j26
  · simp only [upd_apply, BitVec.reduceEq, if_false]; rw [j22, Nat.sub_self]; simp
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
    rw [show c.sp + (0x2b8#12).zeroExtend 64 = c.sp + 0x2b8#64 from rfl, g2b8, f2b8]
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
    rw [show c.sp + (0x2b8#12).zeroExtend 64 = c.sp + 0x2b8#64 from rfl]; exact cg2b8
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, j25]
    rw [show (0x010#12).zeroExtend 64 = BitVec.ofNat 64 16 from rfl, add_add_ofNat]
  · simp only [upd_apply, BitVec.reduceEq, if_false]; exact j25
  · intro s4 r' ps' m' v' hr4 hpres hvk hm'
    obtain ⟨p21, p19, p29⟩ := hpres
    have hm4 : m' ⊨ StkP c.sp k3 ∗ (IoS c.g.vs 0 (p0 + N) c.R ∗ c.Fix) := hm'
    obtain ⟨g20, cg20, _⟩ := rd_c20 hm4
    refine Run.step hr4 (fw hP 0x708 _) (ex_ldr64_sp 25#5 (by decide) 0x0000000000000020#64 hal cg20) ?_
    rw [pc4, g20, f20]
    refine Run.step hr4 (fw hP 0x70c _) (ex_b 0x0000000000000038#64) ?_
    rw [show c.env.pl.base + BitVec.ofNat 64 (0x708 + 4) + 0x0000000000000038#64 =
      c.env.pl.base + BitVec.ofNat 64 0x744 by rw [BitVec.add_assoc]; rfl]
    rw [hpN] at hm'
    have hRl : c.R.length = c.ct.length := R_length c
    refine seg_tag c hE S hc hr4 k3 hk3 tl fp v0 ?_ ?_ ?_ ?_ ?_
      (VK.trans hvk (VK.trans hA2.vkept (VK.trans hA.vkept hv))) hm'
    · rw [st3]; rw [rep_window c k1.ob p0 N hob1, hpN, ← hRl, List.take_length] at hrep'; exact hrep'
    · simp only [upd_apply, BitVec.reduceEq, if_false]; rw [p21]
      simp only [upd_apply, BitVec.reduceEq, if_false]; exact j21
    · simp only [upd_apply, BitVec.reduceEq, if_false]; rw [p19]
      simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; rw [j23, j24, ofNat_add_ofNat, hpN]
    · simp only [upd_apply, if_true]
    · simp only [upd_apply, BitVec.reduceEq, if_false]; rw [p29]
      simp only [upd_apply, BitVec.reduceEq, if_false]; exact j29

set_option maxHeartbeats 4000000 in
/-- `0x568`: a full gathered block `[p0, p0 + 64)` (cipher into the output buffer, update over it),
scattered from iovec `i` on; the gather stopped inside iovec `t`, at `p0 + 64`. -/
theorem seg_block (c : Cx) (hE : EnvOk cpu c.env ex) (S : Sibs cpu c.env ex Rep) (hc : c.Ok)
    (kk : Nat) (hkk : kk < c.g.vs.length) (hend : stOf c.g.vs (kk + 1) = c.ct.length)
    (tl fp : BitVec 64) (v0 : BitVec 5 → BitVec 128) (B : Nat) (KH : KHead cpu ex Rep c kk tl fp v0 B)
    {s1 : State} (hrun : s1.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (k : Stk) (hk : k.Ok) (i t p0 : Nat) (hit : i ≤ t) (ht : t ≤ kk)
    (hp : p0 % 64 = 0) (hB : c.ct.length - p0 + (kk - i) ≤ B)
    (q1 : stOf c.g.vs i ≤ p0) (q2 : p0 ≤ stOf c.g.vs (i + 1))
    (t1 : stOf c.g.vs t ≤ p0 + 64) (t2 : p0 + 64 ≤ stOf c.g.vs (t + 1))
    (h8 : r 8#5 = BitVec.ofNat 64 64) (h22 : r 22#5 = BitVec.ofNat 64 (1 + p0 / 64))
    (h23 : r 23#5 = BitVec.ofNat 64 p0) (h25 : r 25#5 = c.iv + BitVec.ofNat 64 (24 * (i + 1)))
    (h26 : r 26#5 = BitVec.ofNat 64 (stOf c.g.vs (i + 1) - p0))
    (h28 : r 28#5 = outAt c.g.vs i + BitVec.ofNat 64 (p0 - stOf c.g.vs i))
    (h19 : r 19#5 = c.iv + BitVec.ofNat 64 (24 * (t + 1))) (h20 : r 20#5 = BitVec.ofNat 64 (kk - t))
    (h24 : r 24#5 = inAt c.g.vs t + BitVec.ofNat 64 (p0 + 64 - stOf c.g.vs t))
    (h21 : r 21#5 = BitVec.ofNat 64 c.ad.length) (h29 : r 29#5 = fp) (hv : VK v v0)
    (c48 : k.c48 = BitVec.ofNat 64 (kk - i)) (c20 : k.c20 = tl) (c58 : k.c58 = c.ka) (c40 : k.c40 = c.na)
    (c50 : k.c50 = outAt c.g.vs t + BitVec.ofNat 64 (p0 + 64 - stOf c.g.vs t))
    (c38 : k.c38 = BitVec.ofNat 64 (stOf c.g.vs (t + 1) - (p0 + 64)))
    (cnt : k.cnt = BitVec.ofNat 8 64)
    (hib : k.ib.take 64 = (c.ct.drop p0).take 64)
    (hrep : Rep (c.sp + 0x70#64) k.st c.pk (c.A ++ c.R.take p0)) (hm : m ⊨ Mem c k p0) :
    Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x568) r c.sp ps m v) (QF c tl fp v0) := by
  have hP := placeable hE
  have hal := hc.al
  have hnv := hc.nv
  have htot : c.ct.length < 2 ^ 38 - 64 := hc.tot
  have hle := stOf_mono c.g.vs (show t + 1 ≤ kk + 1 by omega)
  refine Run.step hrun (fw hP 0x568 _) (ex_and_imm 27#5 8#5 (by decide) (by decide) 0x00000000000000ff#64) ?_
  rw [pc4, h8, and_ff 64 (by omega)]
  have hm0 : m ⊨ StkP c.sp k ∗ (IoS c.g.vs 0 p0 c.R ∗ c.Fix) := hm
  obtain ⟨e58, r58, _⟩ := rd_c58 hm0
  obtain ⟨e40, r40, _⟩ := rd_c40 hm0
  refine Run.step hrun (fw hP 0x56c _) (ex_ldr64_sp 3#5 (by decide) 0x0000000000000058#64 hal r58) ?_
  rw [pc4, e58, c58]
  refine Run.step hrun (fw hP 0x570 _) (ex_ldr64_sp 4#5 (by decide) 0x0000000000000040#64 hal r40) ?_
  rw [pc4, e40, c40]
  refine Run.step hrun (fw hP 0x574 _) (ex_add_gpr_sp 0#5 (by decide) 0x2c0#12) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x578 _) (ex_add_gpr_sp 1#5 (by decide) 0x300#12) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x57c _) (ex_mov 2#5 27#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x580 _) (ex_mov32 5#5 22#5 (by decide) (by decide) (by
    simp only [upd_apply, BitVec.reduceEq, if_false, h22]; rw [tn64 _ (by omega)]; omega)) ?_
  rw [pc4]
  refine callChachaBuf c S hrun (f_call hP 0x584 "CRYPTO_chacha_20" 4496) hc k hk 64 (le_refl _) p0
    (1#32 + BitVec.ofNat 32 (p0 / 64)) (by simp) (by simp)
    (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; rfl)
    (by simp) (by simp)
    (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h22]; exact ctr_trunc p0 (by omega)) hm ?_
  intro sf hA hsf
  refine Run.ofAfter hA ?_
  rw [pc4]
  have hrun2 := hA.running
  have kk' := fun (i : BitVec 5) (h1 : 19 ≤ i.toNat) (h2 : i.toNat < 30) => hA.kept i h1 h2
  have k19 : sf.regs.regs 19#5 = c.iv + BitVec.ofNat 64 (24 * (t + 1)) := by
    rw [kk' 19#5 (by decide) (by decide)]; simp [h19]
  have k20 : sf.regs.regs 20#5 = BitVec.ofNat 64 (kk - t) := by rw [kk' 20#5 (by decide) (by decide)]; simp [h20]
  have k21 : sf.regs.regs 21#5 = BitVec.ofNat 64 c.ad.length := by
    rw [kk' 21#5 (by decide) (by decide)]; simp [h21]
  have k22 : sf.regs.regs 22#5 = BitVec.ofNat 64 (1 + p0 / 64) := by
    rw [kk' 22#5 (by decide) (by decide)]; simp [h22]
  have k23 : sf.regs.regs 23#5 = BitVec.ofNat 64 p0 := by rw [kk' 23#5 (by decide) (by decide)]; simp [h23]
  have k24 : sf.regs.regs 24#5 = inAt c.g.vs t + BitVec.ofNat 64 (p0 + 64 - stOf c.g.vs t) := by
    rw [kk' 24#5 (by decide) (by decide)]; simp [h24]
  have k25 : sf.regs.regs 25#5 = c.iv + BitVec.ofNat 64 (24 * (i + 1)) := by
    rw [kk' 25#5 (by decide) (by decide)]; simp [h25]
  have k26 : sf.regs.regs 26#5 = BitVec.ofNat 64 (stOf c.g.vs (i + 1) - p0) := by
    rw [kk' 26#5 (by decide) (by decide)]; simp [h26]
  have k27 : sf.regs.regs 27#5 = BitVec.ofNat 64 64 := by rw [kk' 27#5 (by decide) (by decide)]; simp
  have k28 : sf.regs.regs 28#5 = outAt c.g.vs i + BitVec.ofNat 64 (p0 - stOf c.g.vs i) := by
    rw [kk' 28#5 (by decide) (by decide)]; simp [h28]
  have k29 : sf.regs.regs 29#5 = fp := by rw [kk' 29#5 (by decide) (by decide)]; simp [h29]
  generalize hK1 : ({ k with ob := (chacha20Encrypt c.key (1#32 + BitVec.ofNat 32 (p0 / 64)) c.g.nonce
    (k.ib.take 64) ++ k.ob.drop 64) } : Stk) = k1 at hsf
  have hob1 : k1.ob.take 64 = (c.R.drop p0).take 64 := by
    rw [← hK1]; exact ob_window c k p0 64 hp (by omega) hib
  have hk1 : k1.Ok := by
    rw [← hK1]; refine ⟨hk.1, ?_, hk.2.2⟩
    simp only [List.length_append, List.length_drop, chacha20Encrypt_length, List.length_take, hk.2.2, hk.2.1]
    rfl
  have hrep1 : Rep (c.sp + 0x70#64) k1.st c.pk (c.A ++ c.R.take p0) := by rw [← hK1]; exact hrep
  refine Run.step hrun2 (fw hP 0x588 _) (ex_add_gpr_sp 0#5 (by decide) 0x070#12) ?_
  rw [pc4]
  refine Run.step hrun2 (fw hP 0x58c _) (ex_add_gpr_sp 1#5 (by decide) 0x2c0#12) ?_
  rw [pc4]
  refine Run.step hrun2 (fw hP 0x590 _) (ex_mov 2#5 27#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine callUpdBuf c S hrun2 (f_call hP 0x594 "CRYPTO_poly1305_update" 10272) hal k1 hk1 64 (le_refl _) p0 _
    (by simp) (by simp) (by simp [k27]) hrep1 hsf ?_
  intro sf2 hA2 st' hst' hrep' hsf2
  refine Run.ofAfter hA2 ?_
  rw [pc4]
  have hrun3 := hA2.running
  have j : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat < 30 → sf2.regs.regs i = sf.regs.regs i := by
    intro i a1 a2
    rw [hA2.kept i a1 a2]
    have n0 : i ≠ 0#5 := by intro e; subst e; simp at a1
    have n1 : i ≠ 1#5 := by intro e; subst e; simp at a1
    have n2 : i ≠ 2#5 := by intro e; subst e; simp at a1
    simp [upd_apply, n0, n1, n2]
  generalize hK2 : ({ k1 with st := st' } : Stk) = k2 at hsf2
  have hk2 : k2.Ok := by rw [← hK2]; exact ⟨hst', hk1.2.1, hk1.2.2⟩
  have hob2 : k2.ob.take 64 = (c.R.drop p0).take 64 := by rw [← hK2]; exact hob1
  have hsf3 : sf2.mem ⊨ StkP c.sp k2 ∗ (IoS c.g.vs 0 p0 c.R ∗ c.Fix) := hsf2
  refine Run.step hrun3 (fw hP 0x598 _) (ex_mov 8#5 22#5 (by decide) (by decide)) ?_
  rw [pc4]
  obtain ⟨gc, cgc, _⟩ := cnt_rd hsf2
  have ecnt : k2.cnt = BitVec.ofNat 8 64 := by rw [← hK2, ← hK1]; exact cnt
  refine Run.step hrun3 (fw hP 0x59c _) (ex_ldrb_sp 22#5 (by decide) 0x0000000000000340#64 hal cgc) ?_
  rw [pc4, gc, ecnt, ze8 64 (by omega)]
  refine Run.step hrun3 (fw hP 0x5a0 _) (ex_cmp_imm 22#5 (by decide) 0x041#12) ?_
  rw [pc4]
  refine Run.step hrun3 (fw hP 0x5a4 (.bCond .CS 0x00000000000001ec#64)) (ex_bcond _ _) ?_
  have hcs : ConditionHolds .CS (AddWithCarry64 ((upd (upd sf2.regs.regs 8#5 (sf2.regs.regs 22#5)) 22#5
      (BitVec.ofNat 64 64)) 22#5) (~~~((0x041#12).zeroExtend 64)) true).2 = false := by
    simp only [ConditionHolds, c_eq, upd_apply, if_true]
    rw [show (0x041#12).zeroExtend 64 = BitVec.ofNat 64 65 from rfl, tn64 _ (by omega), tn64 _ (by omega)]
    decide
  rw [hcs]
  simp only [Bool.false_eq_true, if_false]
  rw [pc4]
  refine Run.step hrun3 (fw hP 0x5a8 _) (ex_add_shift 8#5 8#5 27#5 (by decide) (by decide) (by decide) .LSR 6) ?_
  rw [pc4]
  refine Run.step hrun3 (fw hP 0x5ac _) (ex_add_shift0 23#5 23#5 27#5 (by decide) (by decide) (by decide)) ?_
  rw [pc4]
  have e48 : k2.c48 = BitVec.ofNat 64 (kk - i) := by rw [← hK2, ← hK1]; exact c48
  obtain ⟨g48, cg48, _⟩ := rd_c48 hsf3
  refine Run.step hrun3 (fw hP 0x5b0 _) (ex_ldr64_sp 9#5 (by decide) 0x0000000000000048#64 hal cg48) ?_
  rw [pc4, g48, e48]
  refine Run.step hrun3 (fw hP 0x5b4 _) (ex_add_gpr_sp 27#5 (by decide) 0x2c0#12) ?_
  rw [pc4]
  generalize hG : upd _ 27#5 (c.sp + (0x2c0#12).zeroExtend 64) = G
  have Gk : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat < 30 → i ≠ 22#5 → i ≠ 23#5 → i ≠ 27#5 →
      G i = sf.regs.regs i := by
    intro i a1 a2 a3 a4 a5
    have n8 : i ≠ 8#5 := by intro e; subst e; simp at a1
    have n9 : i ≠ 9#5 := by intro e; subst e; simp at a1
    rw [← hG]; simp only [upd_apply, n8, n9, a3, a4, a5, if_false]
    exact j i a1 a2
  have G8 : G 8#5 = BitVec.ofNat 64 (1 + (p0 + 64) / 64) := by
    rw [← hG]; simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
    rw [j 22#5 (by decide) (by decide), j 27#5 (by decide) (by decide), k22, k27, lsr6 64 (by omega),
      ofNat_add_ofNat]
    congr 1; omega
  have G23 : G 23#5 = BitVec.ofNat 64 (p0 + 64) := by
    rw [← hG]; simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
    rw [j 23#5 (by decide) (by decide), j 27#5 (by decide) (by decide), k23, k27, ofNat_add_ofNat]
  have G22 : G 22#5 = BitVec.ofNat 64 64 := by rw [← hG]; simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
  have G9 : G 9#5 = BitVec.ofNat 64 (kk - i) := by
    rw [← hG]; simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
  have G27 : G 27#5 = c.sp + 0x2c0#64 := by rw [← hG]; simp only [upd_apply, if_true]; rfl
  have G19 : G 19#5 = c.iv + BitVec.ofNat 64 (24 * (t + 1)) := by
    rw [Gk 19#5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact k19
  have G20 : G 20#5 = BitVec.ofNat 64 (kk - t) := by
    rw [Gk 20#5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact k20
  have G21 : G 21#5 = BitVec.ofNat 64 c.ad.length := by
    rw [Gk 21#5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact k21
  have G24 : G 24#5 = inAt c.g.vs t + BitVec.ofNat 64 (p0 + 64 - stOf c.g.vs t) := by
    rw [Gk 24#5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact k24
  have G25 : G 25#5 = c.iv + BitVec.ofNat 64 (24 * (i + 1)) := by
    rw [Gk 25#5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact k25
  have G26 : G 26#5 = BitVec.ofNat 64 (stOf c.g.vs (i + 1) - p0) := by
    rw [Gk 26#5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact k26
  have G28 : G 28#5 = outAt c.g.vs i + BitVec.ofNat 64 (p0 - stOf c.g.vs i) := by
    rw [Gk 28#5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact k28
  have G29 : G 29#5 = fp := by
    rw [Gk 29#5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact k29
  obtain ⟨_, _, w2b0⟩ := rd_c2b0 hsf3
  refine Run.step hrun3 (fw hP 0x5b8 _) (ex_str64_sp 28#5 (by decide) 0x00000000000002b0#64 hal w2b0) ?_
  rw [pc4, G28]
  have hsf4 := wr_c2b0 hsf3 (outAt c.g.vs i + BitVec.ofNat 64 (p0 - stOf c.g.vs i))
  obtain ⟨_, _, w28⟩ := rd_c28 hsf4
  obtain ⟨_, _, w30⟩ := rd_c30 hsf4
  have ea30 : c.sp + 0x28#64 + 8#64 = c.sp + 0x30#64 := by rw [BitVec.add_assoc]; rfl
  refine Run.step hrun3 (fw hP 0x5bc _) (ex_stp64_sp 8#5 23#5 (by decide) (by decide) 0x0000000000000028#64 hal
    w28 (by rw [ea30]; exact w30)) ?_
  rw [pc4, ea30, G8, G23]
  have hsf5 := wr_c30 (wr_c28 hsf4 (BitVec.ofNat 64 (1 + (p0 + 64) / 64))) (BitVec.ofNat 64 (p0 + 64))
  refine Run.step hrun3 (fw hP 0x5c0 _) (ex_add_imm 23#5 25#5 (by decide) (by decide) 0x010#12) ?_
  rw [pc4]
  refine Run.step hrun3 (fw hP 0x5c4 _) (ex_add_gpr_sp 8#5 (by decide) 0x2b0#12) ?_
  rw [pc4]
  generalize hK5 : ({ ({ ({ k2 with c2b0 := outAt c.g.vs i + BitVec.ofNat 64 (p0 - stOf c.g.vs i) } : Stk) with
    c28 := BitVec.ofNat 64 (1 + (p0 + 64) / 64) } : Stk) with c30 := BitVec.ofNat 64 (p0 + 64) } : Stk) = k5 at hsf5
  have hk5 : k5.Ok := by rw [← hK5]; exact hk2
  have hob5 : k5.ob.take 64 = (c.R.drop p0).take 64 := by rw [← hK5]; exact hob2
  have f2b0 : k5.c2b0 = outAt c.g.vs i + BitVec.ofNat 64 (p0 - stOf c.g.vs i) := by rw [← hK5]
  have f28 : k5.c28 = BitVec.ofNat 64 (1 + (p0 + 64) / 64) := by rw [← hK5]
  have f30 : k5.c30 = BitVec.ofNat 64 (p0 + 64) := by rw [← hK5]
  have f50 : k5.c50 = outAt c.g.vs t + BitVec.ofNat 64 (p0 + 64 - stOf c.g.vs t) := by
    rw [← hK5, ← hK2, ← hK1]; exact c50
  have f38 : k5.c38 = BitVec.ofNat 64 (stOf c.g.vs (t + 1) - (p0 + 64)) := by
    rw [← hK5, ← hK2, ← hK1]; exact c38
  have f20 : k5.c20 = tl := by rw [← hK5, ← hK2, ← hK1]; exact c20
  have f58 : k5.c58 = c.ka := by rw [← hK5, ← hK2, ← hK1]; exact c58
  have f40 : k5.c40 = c.na := by rw [← hK5, ← hK2, ← hK1]; exact c40
  have fst : k5.st = st' := by rw [← hK5, ← hK2]
  have hsf6 : _ ⊨ StkP c.sp k5 ∗ (IoS c.g.vs 0 p0 c.R ∗ c.Fix) := hsf5
  obtain ⟨g2b0, cg2b0, _⟩ := rd_c2b0 hsf6
  refine scatB0 c hE hc k5 hk5 kk hkk hend p0 64 (le_refl _) (by omega) hob5 i p0 hrun3 ⟨by omega, q1, q2,
    le_refl _, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, VK.refl _, hsf5⟩ ?_
  · simp only [upd_apply, BitVec.reduceEq, if_false]; rw [G22, show p0 + 64 - p0 = 64 by omega]
  · simp only [upd_apply, BitVec.reduceEq, if_false]; exact G26
  · simp only [upd_apply, BitVec.reduceEq, if_false]; rw [G27, Nat.sub_self]; simp
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
    rw [show c.sp + (0x2b0#12).zeroExtend 64 = c.sp + 0x2b0#64 from rfl, g2b0, f2b0]
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
    rw [show c.sp + (0x2b0#12).zeroExtend 64 = c.sp + 0x2b0#64 from rfl]; exact cg2b0
  · simp only [upd_apply, BitVec.reduceEq, if_false]; exact G9
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, G25]
    rw [show (0x010#12).zeroExtend 64 = BitVec.ofNat 64 16 from rfl, add_add_ofNat]
  · simp only [upd_apply, BitVec.reduceEq, if_false]; exact G25
  · intro s4 r' ps' m' v' hr4 hpres hvk hm'
    obtain ⟨p19, p20, p21, p24, p29⟩ := hpres
    have hm4 : m' ⊨ StkP c.sp k5 ∗ (IoS c.g.vs 0 (p0 + 64) c.R ∗ c.Fix) := hm'
    obtain ⟨g28, cg28, _⟩ := rd_c28 hm4
    obtain ⟨g30, cg30, _⟩ := rd_c30 hm4
    obtain ⟨g38, cg38, _⟩ := rd_c38 hm4
    refine Run.step hr4 (fw hP 0x40c _) (ex_ldp64_sp 22#5 23#5 (by decide) (by decide) 0x0000000000000028#64 hal
      cg28 (by rw [ea30]; exact cg30)) ?_
    rw [pc4, ea30, g28, g30, f28, f30]
    refine Run.step hr4 (fw hP 0x410 _) (ex_ldr64_sp 26#5 (by decide) 0x0000000000000038#64 hal cg38) ?_
    rw [pc4, g38, f38]
    have hrep5 : Rep (c.sp + 0x70#64) k5.st c.pk (c.A ++ c.R.take (p0 + 64)) := by
      rw [fst, ← rep_window c k1.ob p0 64 hob1]; exact hrep'
    refine seg_414 c hE S hc kk hkk hend tl fp v0 B KH hr4 k5 t (p0 + 64) ht (by omega) (by omega) t1 t2
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ f50 f20 f58 f40 hk5 hrep5 (VK.trans hvk (VK.trans hA2.vkept (VK.trans hA.vkept hv)))
      hm'
    · simp only [upd_apply, BitVec.reduceEq, if_false]; rw [p20]
      simp only [upd_apply, BitVec.reduceEq, if_false]; exact G20
    · simp only [upd_apply, BitVec.reduceEq, if_false]; rw [p19]
      simp only [upd_apply, BitVec.reduceEq, if_false]; exact G19
    · simp only [upd_apply, BitVec.reduceEq, if_false]; rw [p24]
      simp only [upd_apply, BitVec.reduceEq, if_false]; exact G24
    · simp only [upd_apply, if_true]
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
    · simp only [upd_apply, BitVec.reduceEq, if_false]; rw [p21]
      simp only [upd_apply, BitVec.reduceEq, if_false]; exact G21
    · simp only [upd_apply, BitVec.reduceEq, if_false]; rw [p29]
      simp only [upd_apply, BitVec.reduceEq, if_false]; exact G29


end

end ChachaPoly2GlueSealC

end
end

section
section
/-! # The gather loop (`0x484`–`0x544`): the bytes of the iovecs from position `p0` into the input buffer -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSealC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal ChachaPoly2GlueOpenC

theorem ls_cmp (x y : BitVec 64) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  have h : ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 =
      !(ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2) := rfl
  rw [h, hi_cmp]
  by_cases hh : y.toNat < x.toNat
  · simp [hh]
  · simp [hh]; omega

theorem drop_take_add (l : List (BitVec 8)) (p n cc : Nat) :
    (l.drop p).take n ++ (l.drop (p + n)).take cc = (l.drop p).take (n + cc) := by
  rw [← List.drop_drop, take_win]

/-- The gather loop at `0x49c`: bytes `[p0, p0 + n)` are in the buffer; iovec `t` holds the next ones. -/
structure GT (Rep : PolyRep) (c : Cx) (kk : Nat) (tl fp : BitVec 64) (v0 : BitVec 5 → BitVec 128)
    (i p0 t n : Nat) (r : BitVec 5 → BitVec 64) (k : Stk) (m : Memory) (v : BitVec 5 → BitVec 128) : Prop where
  hit : i ≤ t
  ht : t ≤ kk
  hp : p0 % 64 = 0
  q1 : stOf c.g.vs i ≤ p0
  q2 : p0 ≤ stOf c.g.vs (i + 1)
  t1 : stOf c.g.vs t ≤ p0 + n
  t2 : p0 + n ≤ stOf c.g.vs (t + 1)
  hn : stOf c.g.vs (t + 1) - p0 ≤ 64
  pos : p0 < stOf c.g.vs (t + 1)
  r8 : r 8#5 = BitVec.ofNat 64 n
  r13 : r 13#5 = BitVec.ofNat 64 n
  r14 : r 14#5 = BitVec.ofNat 64 64
  r15 : r 15#5 = c.sp + 0x300#64
  r17 : r 17#5 = BitVec.ofNat 64 (stOf c.g.vs (t + 1) - (p0 + n))
  r24 : r 24#5 = inAt c.g.vs t + BitVec.ofNat 64 (p0 + n - stOf c.g.vs t)
  r19 : r 19#5 = c.iv + BitVec.ofNat 64 (24 * (t + 1))
  r20 : r 20#5 = BitVec.ofNat 64 (kk - t)
  r22 : r 22#5 = BitVec.ofNat 64 (1 + p0 / 64)
  r23 : r 23#5 = BitVec.ofNat 64 p0
  r25 : r 25#5 = c.iv + BitVec.ofNat 64 (24 * (i + 1))
  r26 : r 26#5 = BitVec.ofNat 64 (stOf c.g.vs (i + 1) - p0)
  r28 : r 28#5 = outAt c.g.vs i + BitVec.ofNat 64 (p0 - stOf c.g.vs i)
  r21 : r 21#5 = BitVec.ofNat 64 c.ad.length
  r29 : r 29#5 = fp
  c48 : k.c48 = BitVec.ofNat 64 (kk - i)
  c20 : k.c20 = tl
  c58 : k.c58 = c.ka
  c40 : k.c40 = c.na
  cnt : k.cnt = BitVec.ofNat 8 n
  ib : k.ib.take n = (c.ct.drop p0).take n
  ok : k.Ok
  rep : Rep (c.sp + 0x70#64) k.st c.pk (c.A ++ c.R.take p0)
  vk : VK v v0
  mem : m ⊨ Mem c k p0

/-- At `0x4c4`: the rest of iovec `t` is copied; the count byte still says `n`. -/
structure B5 (Rep : PolyRep) (c : Cx) (kk : Nat) (tl fp : BitVec 64) (v0 : BitVec 5 → BitVec 128)
    (i p0 t n : Nat) (r : BitVec 5 → BitVec 64) (k : Stk) (m : Memory) (v : BitVec 5 → BitVec 128) : Prop where
  hit : i ≤ t
  ht : t ≤ kk
  hp : p0 % 64 = 0
  q1 : stOf c.g.vs i ≤ p0
  q2 : p0 ≤ stOf c.g.vs (i + 1)
  t1 : stOf c.g.vs t ≤ p0 + n
  t2 : p0 + n ≤ stOf c.g.vs (t + 1)
  hn : stOf c.g.vs (t + 1) - p0 ≤ 64
  pos : p0 < stOf c.g.vs (t + 1)
  r12 : r 12#5 = BitVec.ofNat 64 n
  r9 : r 9#5 = BitVec.ofNat 64 (stOf c.g.vs (t + 1) - (p0 + n))
  r14 : r 14#5 = BitVec.ofNat 64 64
  r15 : r 15#5 = c.sp + 0x300#64
  r19 : r 19#5 = c.iv + BitVec.ofNat 64 (24 * (t + 1))
  r20 : r 20#5 = BitVec.ofNat 64 (kk - t)
  r22 : r 22#5 = BitVec.ofNat 64 (1 + p0 / 64)
  r23 : r 23#5 = BitVec.ofNat 64 p0
  r25 : r 25#5 = c.iv + BitVec.ofNat 64 (24 * (i + 1))
  r26 : r 26#5 = BitVec.ofNat 64 (stOf c.g.vs (i + 1) - p0)
  r28 : r 28#5 = outAt c.g.vs i + BitVec.ofNat 64 (p0 - stOf c.g.vs i)
  r21 : r 21#5 = BitVec.ofNat 64 c.ad.length
  r29 : r 29#5 = fp
  c48 : k.c48 = BitVec.ofNat 64 (kk - i)
  c20 : k.c20 = tl
  c58 : k.c58 = c.ka
  c40 : k.c40 = c.na
  cnt : k.cnt = BitVec.ofNat 8 n
  ib : k.ib.take (stOf c.g.vs (t + 1) - p0) = (c.ct.drop p0).take (stOf c.g.vs (t + 1) - p0)
  ok : k.Ok
  rep : Rep (c.sp + 0x70#64) k.st c.pk (c.A ++ c.R.take p0)
  vk : VK v v0
  mem : m ⊨ Mem c k p0

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)} {Rep : PolyRep}

set_option maxHeartbeats 2000000 in
/-- `0x52c`: the input buffer is full; the gather stopped `64 - n` bytes into iovec `t`. -/
theorem gat_bc4 (c : Cx) (hE : EnvOk cpu c.env ex) (S : Sibs cpu c.env ex Rep) (hc : c.Ok)
    (kk : Nat) (hkk : kk < c.g.vs.length) (hend : stOf c.g.vs (kk + 1) = c.ct.length)
    (tl fp : BitVec 64) (v0 : BitVec 5 → BitVec 128) (B : Nat) (KH : KHead cpu ex Rep c kk tl fp v0 B)
    {s1 : State} (hrun : s1.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (k : Stk) (hk : k.Ok) (i t p0 n : Nat) (hit : i ≤ t) (ht : t ≤ kk)
    (hp : p0 % 64 = 0) (hB : c.ct.length - p0 + (kk - i) ≤ B)
    (q1 : stOf c.g.vs i ≤ p0) (q2 : p0 ≤ stOf c.g.vs (i + 1))
    (hn : n ≤ 64) (t1 : p0 + n = stOf c.g.vs t) (t2 : p0 + 64 ≤ stOf c.g.vs (t + 1))
    (h8 : r 8#5 = BitVec.ofNat 64 n) (h11 : r 11#5 = BitVec.ofNat 64 (64 - n))
    (h10 : r 10#5 = BitVec.ofNat 64 (stOf c.g.vs (t + 1) - (p0 + 64)))
    (h16 : r 16#5 = outAt c.g.vs t) (h24 : r 24#5 = inAt c.g.vs t)
    (h22 : r 22#5 = BitVec.ofNat 64 (1 + p0 / 64))
    (h23 : r 23#5 = BitVec.ofNat 64 p0) (h25 : r 25#5 = c.iv + BitVec.ofNat 64 (24 * (i + 1)))
    (h26 : r 26#5 = BitVec.ofNat 64 (stOf c.g.vs (i + 1) - p0))
    (h28 : r 28#5 = outAt c.g.vs i + BitVec.ofNat 64 (p0 - stOf c.g.vs i))
    (h19 : r 19#5 = c.iv + BitVec.ofNat 64 (24 * (t + 1))) (h20 : r 20#5 = BitVec.ofNat 64 (kk - t))
    (h21 : r 21#5 = BitVec.ofNat 64 c.ad.length) (h29 : r 29#5 = fp) (hv : VK v v0)
    (c48 : k.c48 = BitVec.ofNat 64 (kk - i)) (c20 : k.c20 = tl) (c58 : k.c58 = c.ka) (c40 : k.c40 = c.na)
    (hib : k.ib.take 64 = (c.ct.drop p0).take 64)
    (hrep : Rep (c.sp + 0x70#64) k.st c.pk (c.A ++ c.R.take p0)) (hm : m ⊨ Mem c k p0) :
    Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x52c) r c.sp ps m v) (QF c tl fp v0) := by
  have hP := placeable hE
  have hal := hc.al
  have hnv := hc.nv
  have htot : c.ct.length < 2 ^ 38 - 64 := hc.tot
  refine Run.step hrun (fw hP 0x52c _) (ex_add32 8#5 8#5 11#5 (by decide) (by decide) (by decide)
    (by rw [h8, h11, tn64 _ (by omega), tn64 _ (by omega)]; omega)) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x530 _) (ex_add_shift0 16#5 16#5 11#5 (by decide) (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x534 _) (ex_add_shift0 24#5 24#5 11#5 (by decide) (by decide) (by decide)) ?_
  rw [pc4]
  obtain ⟨_, _, wc⟩ := cnt_rd hm
  refine Run.step hrun (fw hP 0x538 _) (ex_strb_sp 8#5 (by decide) 0x0000000000000340#64 hal wc) ?_
  rw [pc4]
  have e8 : (upd (upd (upd r 8#5 (r 8#5 + r 11#5)) 16#5 (upd r 8#5 (r 8#5 + r 11#5) 16#5 +
      upd r 8#5 (r 8#5 + r 11#5) 11#5)) 24#5 (upd (upd r 8#5 (r 8#5 + r 11#5)) 16#5
      (upd r 8#5 (r 8#5 + r 11#5) 16#5 + upd r 8#5 (r 8#5 + r 11#5) 11#5) 24#5 +
      upd (upd r 8#5 (r 8#5 + r 11#5)) 16#5 (upd r 8#5 (r 8#5 + r 11#5) 16#5 +
      upd r 8#5 (r 8#5 + r 11#5) 11#5) 11#5)) 8#5 = BitVec.ofNat 64 64 := by
    simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h8, h11]
    rw [ofNat_add_ofNat]; congr 1; omega
  rw [e8, tr8]
  have hm1 := cnt_wr hm (BitVec.ofNat 8 64)
  generalize hK1 : ({ k with cnt := BitVec.ofNat 8 64 } : Stk) = k1 at hm1
  have hm1' : _ ⊨ StkP c.sp k1 ∗ (IoS c.g.vs 0 p0 c.R ∗ c.Fix) := hm1
  obtain ⟨_, _, w50⟩ := rd_c50 hm1'
  refine Run.step hrun (fw hP 0x53c _) (ex_str64_sp 16#5 (by decide) 0x0000000000000050#64 hal w50) ?_
  rw [pc4]
  have e16 : (upd (upd (upd r 8#5 (r 8#5 + r 11#5)) 16#5 (upd r 8#5 (r 8#5 + r 11#5) 16#5 +
      upd r 8#5 (r 8#5 + r 11#5) 11#5)) 24#5 (upd (upd r 8#5 (r 8#5 + r 11#5)) 16#5
      (upd r 8#5 (r 8#5 + r 11#5) 16#5 + upd r 8#5 (r 8#5 + r 11#5) 11#5) 24#5 +
      upd (upd r 8#5 (r 8#5 + r 11#5)) 16#5 (upd r 8#5 (r 8#5 + r 11#5) 16#5 +
      upd r 8#5 (r 8#5 + r 11#5) 11#5) 11#5)) 16#5 =
      outAt c.g.vs t + BitVec.ofNat 64 (p0 + 64 - stOf c.g.vs t) := by
    simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h16, h11]
    congr 2; omega
  rw [e16]
  have hm2 := wr_c50 hm1' (outAt c.g.vs t + BitVec.ofNat 64 (p0 + 64 - stOf c.g.vs t))
  obtain ⟨_, _, w60⟩ := rd_c38 hm2
  refine Run.step hrun (fw hP 0x540 _) (ex_str64_sp 10#5 (by decide) 0x0000000000000038#64 hal w60) ?_
  rw [pc4]
  have e10 : (upd (upd (upd r 8#5 (r 8#5 + r 11#5)) 16#5 (upd r 8#5 (r 8#5 + r 11#5) 16#5 +
      upd r 8#5 (r 8#5 + r 11#5) 11#5)) 24#5 (upd (upd r 8#5 (r 8#5 + r 11#5)) 16#5
      (upd r 8#5 (r 8#5 + r 11#5) 16#5 + upd r 8#5 (r 8#5 + r 11#5) 11#5) 24#5 +
      upd (upd r 8#5 (r 8#5 + r 11#5)) 16#5 (upd r 8#5 (r 8#5 + r 11#5) 16#5 +
      upd r 8#5 (r 8#5 + r 11#5) 11#5) 11#5)) 10#5 = BitVec.ofNat 64 (stOf c.g.vs (t + 1) - (p0 + 64)) := by
    simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h10]
  rw [e10]
  have hm3 := wr_c38 hm2 (BitVec.ofNat 64 (stOf c.g.vs (t + 1) - (p0 + 64)))
  refine Run.step hrun (fw hP 0x544 _) (ex_b 0x0000000000000024#64) ?_
  rw [show c.env.pl.base + BitVec.ofNat 64 (0x52c + 4 + 4 + 4 + 4 + 4 + 4) + 0x0000000000000024#64 =
    c.env.pl.base + BitVec.ofNat 64 0x568 by rw [BitVec.add_assoc]; rfl]
  generalize hK3 : ({ ({ k1 with c50 := outAt c.g.vs t + BitVec.ofNat 64 (p0 + 64 - stOf c.g.vs t) } : Stk) with
    c38 := BitVec.ofNat 64 (stOf c.g.vs (t + 1) - (p0 + 64)) } : Stk) = k3 at hm3
  refine seg_block c hE S hc kk hkk hend tl fp v0 B KH hrun k3 (by rw [← hK3, ← hK1]; exact hk) i t p0 hit ht hp
    hB q1 q2 (by omega) t2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hv
    (by rw [← hK3, ← hK1]; exact c48) (by rw [← hK3, ← hK1]; exact c20) (by rw [← hK3, ← hK1]; exact c58)
    (by rw [← hK3, ← hK1]; exact c40) (by rw [← hK3]) (by rw [← hK3]) (by rw [← hK3, ← hK1])
    (by rw [← hK3, ← hK1]; exact hib) (by rw [← hK3, ← hK1]; exact hrep) hm3
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h8, h11]
    rw [ofNat_add_ofNat]; congr 1; omega
  · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h22
  · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h23
  · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h25
  · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h26
  · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h28
  · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h19
  · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h20
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h24, h11]
    congr 2; omega
  · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h21
  · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h29

set_option maxHeartbeats 4000000 in
/-- `0x4ec`: iovec `t + 1` either fits in the buffer (back to `0x49c`) or fills it (`0x52c`). -/
theorem gat_b84 (c : Cx) (hE : EnvOk cpu c.env ex) (S : Sibs cpu c.env ex Rep) (hc : c.Ok)
    (kk : Nat) (hkk : kk < c.g.vs.length) (hend : stOf c.g.vs (kk + 1) = c.ct.length)
    (tl fp : BitVec 64) (v0 : BitVec 5 → BitVec 128) (B : Nat) (KH : KHead cpu ex Rep c kk tl fp v0 B)
    {s1 : State} (hrun : s1.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (k : Stk) (i p0 t n : Nat) (hB : c.ct.length - p0 + (kk - i) ≤ B)
    (hit : i ≤ t) (htk : t < kk) (hp : p0 % 64 = 0) (q1 : stOf c.g.vs i ≤ p0) (q2 : p0 ≤ stOf c.g.vs (i + 1))
    (hn : n ≤ 64) (hn1 : 1 ≤ n) (hpn : p0 + n = stOf c.g.vs (t + 1))
    (h8 : r 8#5 = BitVec.ofNat 64 n) (n0 cc : Nat) (hsum : n0 + cc = n) (h12 : r 12#5 = BitVec.ofNat 64 n0)
    (h9 : r 9#5 = BitVec.ofNat 64 cc) (h14 : r 14#5 = BitVec.ofNat 64 64) (h15 : r 15#5 = c.sp + 0x300#64)
    (h16 : r 16#5 = outAt c.g.vs (t + 1)) (h24 : r 24#5 = inAt c.g.vs (t + 1))
    (h17 : r 17#5 = BitVec.ofNat 64 (stOf c.g.vs (t + 2) - stOf c.g.vs (t + 1)))
    (h19 : r 19#5 = c.iv + BitVec.ofNat 64 (24 * (t + 2))) (h20 : r 20#5 = BitVec.ofNat 64 (kk - (t + 1)))
    (h22 : r 22#5 = BitVec.ofNat 64 (1 + p0 / 64))
    (h23 : r 23#5 = BitVec.ofNat 64 p0) (h25 : r 25#5 = c.iv + BitVec.ofNat 64 (24 * (i + 1)))
    (h26 : r 26#5 = BitVec.ofNat 64 (stOf c.g.vs (i + 1) - p0))
    (h28 : r 28#5 = outAt c.g.vs i + BitVec.ofNat 64 (p0 - stOf c.g.vs i))
    (h21 : r 21#5 = BitVec.ofNat 64 c.ad.length) (h29 : r 29#5 = fp) (hv : VK v v0)
    (c48 : k.c48 = BitVec.ofNat 64 (kk - i)) (c20 : k.c20 = tl) (c58 : k.c58 = c.ka) (c40 : k.c40 = c.na)
    (cnt : k.cnt = BitVec.ofNat 8 n) (hib : k.ib.take n = (c.ct.drop p0).take n) (hk : k.Ok)
    (hrep : Rep (c.sp + 0x70#64) k.st c.pk (c.A ++ c.R.take p0)) (hm : m ⊨ Mem c k p0)
    (KG : ∀ (s2 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (k' : Stk) (m' : Memory)
      (v' : BitVec 5 → BitVec 128), s2.status = .Running → t < kk →
      GT Rep c kk tl fp v0 i p0 (t + 1) (stOf c.g.vs (t + 1) - p0) r' k' m' v' →
      Run cpu c.env.pl ex (mkS s2 (c.env.pl.base + BitVec.ofNat 64 0x49c) r' c.sp ps' m' v') (QF c tl fp v0)) :
    Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x4ec) r c.sp ps m v) (QF c tl fp v0) := by
  have hP := placeable hE
  have hal := hc.al
  have hnv := hc.nv
  have htot : c.ct.length < 2 ^ 38 - 64 := hc.tot
  have ht1 : t + 1 < c.g.vs.length := by omega
  have hs1 := stOf_succ c.g.vs (t + 1) ht1
  have hle := stOf_mono c.g.vs (show t + 2 ≤ kk + 1 by omega)
  have hle1 := stOf_mono c.g.vs (show t + 1 ≤ t + 2 by omega)
  have e2 : stOf c.g.vs (t + 1 + 1) = stOf c.g.vs (t + 2) := rfl
  refine Run.step hrun (fw hP 0x4ec _) (ex_and_imm 13#5 8#5 (by decide) (by decide) 0x00000000000000ff#64) ?_
  rw [pc4, h8, and_ff n (by omega)]
  refine Run.step hrun (fw hP 0x4f0 _) (ex_sub_shift0 11#5 14#5 13#5 (by decide) (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x4f4 _) (ex_subs_reg 10#5 17#5 11#5 (by decide) (by decide) (by decide)) ?_
  rw [pc4]
  have e11 : (upd r 13#5 (BitVec.ofNat 64 n)) 14#5 - (upd r 13#5 (BitVec.ofNat 64 n)) 13#5 =
      BitVec.ofNat 64 (64 - n) := by
    simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h14]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, tn64 _ (by omega), tn64 _ (by omega), tn64 _ (by omega)]; omega
  rw [e11]
  have e17 : (upd (upd r 13#5 (BitVec.ofNat 64 n)) 11#5 (BitVec.ofNat 64 (64 - n))) 17#5 =
      BitVec.ofNat 64 (stOf c.g.vs (t + 2) - stOf c.g.vs (t + 1)) := by
    simp only [upd_apply, BitVec.reduceEq, if_false]; exact h17
  rw [e17]
  have e11' : (upd (upd r 13#5 (BitVec.ofNat 64 n)) 11#5 (BitVec.ofNat 64 (64 - n))) 11#5 =
      BitVec.ofNat 64 (64 - n) := by simp only [upd_apply, if_true]
  rw [e11']
  refine Run.step hrun (fw hP 0x4f8 (.bCond .LS 0xffffffffffffffa4#64)) (ex_bcond _ _) ?_
  rw [ls_cmp, tn64 _ (by omega), tn64 _ (by omega)]
  by_cases hls : stOf c.g.vs (t + 2) - stOf c.g.vs (t + 1) ≤ 64 - n
  · simp only [hls, decide_true, if_true]
    rw [show c.env.pl.base + BitVec.ofNat 64 (0x4ec + 4 + 4 + 4) + 0xffffffffffffffa4#64 =
      c.env.pl.base + BitVec.ofNat 64 0x49c by rw [BitVec.add_assoc]; rfl]
    have en : stOf c.g.vs (t + 1) - p0 = n := by omega
    refine KG _ _ _ k m v hrun htk ⟨by omega, by omega, hp, q1, q2, by omega, by omega, by omega, by omega,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, c48, c20, c58, c40, ?_, ?_, hk, hrep, hv, hm⟩
    all_goals (try rw [en])
    all_goals (try simp only [upd_apply, BitVec.reduceEq, if_false, if_true])
    · exact h8
    · exact h14
    · exact h15
    · rw [show p0 + n = stOf c.g.vs (t + 1) from hpn]; exact h17
    · rw [h24, hpn, Nat.sub_self, add_ofNat_zero]
    · exact h19
    · rw [h20]
    · exact h22
    · exact h23
    · exact h25
    · exact h26
    · exact h28
    · exact h21
    · exact h29
    · exact cnt
    · exact hib
  · simp only [hls, decide_false, Bool.false_eq_true, if_false]
    rw [pc4]
    have hlen : 64 - n < stOf c.g.vs (t + 2) - stOf c.g.vs (t + 1) := by omega
    have e10 : BitVec.ofNat 64 (stOf c.g.vs (t + 2) - stOf c.g.vs (t + 1)) - BitVec.ofNat 64 (64 - n) =
        BitVec.ofNat 64 (stOf c.g.vs (t + 2) - (p0 + 64)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, tn64 _ (by omega), tn64 _ (by omega), tn64 _ (by omega)]; omega
    rw [e10]
    generalize hR : upd (upd (upd r 13#5 (BitVec.ofNat 64 n)) 11#5 (BitVec.ofNat 64 (64 - n))) 10#5
      (BitVec.ofNat 64 (stOf c.g.vs (t + 2) - (p0 + 64))) = R
    have R8 : R 8#5 = BitVec.ofNat 64 n := by rw [← hR]; simp only [upd_apply, BitVec.reduceEq, if_false]; exact h8
    have R9 : R 9#5 = BitVec.ofNat 64 cc := by rw [← hR]; simp only [upd_apply, BitVec.reduceEq, if_false]; exact h9
    have R10 : R 10#5 = BitVec.ofNat 64 (stOf c.g.vs (t + 2) - (p0 + 64)) := by
      rw [← hR]; simp only [upd_apply, if_true]
    have R11 : R 11#5 = BitVec.ofNat 64 (64 - n) := by rw [← hR]; simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
    have R12 : R 12#5 = BitVec.ofNat 64 n0 := by rw [← hR]; simp only [upd_apply, BitVec.reduceEq, if_false]; exact h12
    have Rk : ∀ j : BitVec 5, j ≠ 10#5 → j ≠ 11#5 → j ≠ 13#5 → R j = r j := by
      intro j a1 a2 a3; rw [← hR]; simp only [upd_apply, a1, a2, a3, if_false]
    refine Run.step hrun (fw hP 0x4fc _) (ex_and32_ff 8#5 8#5 (by decide) (by decide)
      (by rw [R8, tn64 _ (by omega)]; omega)) ?_
    rw [pc4]
    have eR : upd R 8#5 (R 8#5) = R := by funext j; simp only [upd_apply]; split <;> simp_all
    rw [eR]
    obtain ⟨ps1, ex1, _, eq1⟩ := ex_cmp32_imm (svc := evalSvc (P c.env.pl ex).svc) (s0 := s1)
      (pc := c.env.pl.base + BitVec.ofNat 64 (0x4ec + 4 + 4 + 4 + 4 + 4)) (r := R) (sp := c.sp)
      (ps := (AddWithCarry64 (BitVec.ofNat 64 (stOf c.g.vs (t + 2) - stOf c.g.vs (t + 1)))
        (~~~BitVec.ofNat 64 (64 - n)) true).2) (m := m) (v := v) 8#5 (by decide) 0x040#12
      (by rw [R8, tn64 _ (by omega)]; omega)
    refine Run.step hrun (fw hP 0x500 _) ex1 ?_
    rw [pc4]
    refine Run.step hrun (fw hP 0x504 (.bCond .EQ 0x0000000000000028#64)) (ex_bcond _ _) ?_
    rw [eq1, R8, tn64 _ (by omega)]
    by_cases h64 : n = 64
    · subst h64
      simp only [show (0x040#12).toNat = 64 from rfl, decide_true, if_true]
      rw [show c.env.pl.base + BitVec.ofNat 64 (0x4ec + 4 + 4 + 4 + 4 + 4 + 4) + 0x0000000000000028#64 =
        c.env.pl.base + BitVec.ofNat 64 0x52c by rw [BitVec.add_assoc]; rfl]
      refine gat_bc4 c hE S hc kk hkk hend tl fp v0 B KH hrun k hk i (t + 1) p0 64 (by omega) (by omega) hp hB q1 q2
        (le_refl _) hpn (by omega) R8 R11 R10 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hv c48 c20 c58 c40 hib hrep hm
      all_goals rw [Rk _ (by decide) (by decide) (by decide)]
      all_goals assumption
    · have hne : decide ((0x040#12).toNat = n) = false := by
        simp only [show (0x040#12).toNat = 64 from rfl, decide_eq_false_iff_not]; omega
      rw [hne]
      simp only [Bool.false_eq_true, if_false]
      rw [pc4]
      refine Run.step hrun (fw hP 0x508 _) (ex_add32 8#5 12#5 9#5 (by decide) (by decide) (by decide)
        (by rw [R12, R9, tn64 _ (by omega), tn64 _ (by omega)]; omega)) ?_
      rw [pc4]
      refine Run.step hrun (fw hP 0x50c _) (ex_mov 9#5 24#5 (by decide) (by decide)) ?_
      rw [pc4]
      refine Run.step hrun (fw hP 0x510 _) (ex_and_imm 8#5 8#5 (by decide) (by decide) 0x00000000000000ff#64) ?_
      rw [pc4]
      generalize hR2 : upd (upd (upd R 8#5 (R 12#5 + R 9#5)) 9#5 (upd R 8#5 (R 12#5 + R 9#5) 24#5)) 8#5
        (upd (upd R 8#5 (R 12#5 + R 9#5)) 9#5 (upd R 8#5 (R 12#5 + R 9#5) 24#5) 8#5 &&& 0x00000000000000ff#64) = R2
      have R2_8 : R2 8#5 = BitVec.ofNat 64 n := by
        rw [← hR2]; simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
        rw [R12, R9, ofNat_add_ofNat, hsum, and_ff n (by omega)]
      have R2_9 : R2 9#5 = inAt c.g.vs (t + 1) := by
        rw [← hR2]; simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
        rw [Rk 24#5 (by decide) (by decide) (by decide)]; exact h24
      have R2k : ∀ j : BitVec 5, j ≠ 8#5 → j ≠ 9#5 → R2 j = R j := by
        intro j a1 a2; rw [← hR2]; simp only [upd_apply, a1, a2, if_false]
      have hX : 64 - n ≤ (c.g.vs[t + 1].x.drop (p0 + n - stOf c.g.vs (t + 1))).length := by
        rw [List.length_drop]; omega
      have hpre : ((c.ct.drop p0).take n).length = n := by
        rw [List.length_take, List.length_drop]; omega
      refine copy2 c hE k p0 (inAt c.g.vs (t + 1) + BitVec.ofNat 64 (p0 + n - stOf c.g.vs (t + 1)))
        (c.g.vs[t + 1].x.drop (p0 + n - stOf c.g.vs (t + 1))) ((c.ct.drop p0).take n) n (by omega) hX hpre
        (fun m' k' h => rd_in hc h (t + 1) ht1 (p0 + n) (by omega) (by omega)) R2 v ?_ (64 - n - 1) 0 (by omega)
        k.ib s1 R2 _ m hrun hk.2.2 (by rw [Nat.add_zero, hib]; simp) hm
        (by rw [R2_9, hpn, Nat.sub_self, add_ofNat_zero, add_ofNat_zero]) (by rw [R2_8, Nat.add_zero])
        (by rw [R2k 15#5 (by decide) (by decide), Rk 15#5 (by decide) (by decide) (by decide)]; exact h15)
        (fun _ _ _ _ _ => rfl)
      intro ib s2 r2 ps2 m2 hr2 hl2 hib2 hm2 a15 hs2
      obtain ⟨gc, cgc, _⟩ := cnt_rd hm2
      refine Run.step hr2 (fw hP 0x528 _) (ex_ldrb_sp 8#5 (by decide) 0x0000000000000340#64 hal cgc) ?_
      rw [pc4, gc]
      have ecnt : ({ k with ib := ib } : Stk).cnt = BitVec.ofNat 8 n := cnt
      rw [ecnt, ze8 n (by omega)]
      have hib3 : ({ k with ib := ib } : Stk).ib.take 64 = (c.ct.drop p0).take 64 := by
        show ib.take 64 = _
        rw [hib2, in_bytes c (t + 1) ht1 (p0 + n) (64 - n) (by omega) (by omega), drop_take_add,
          show n + (64 - n) = 64 by omega]
      have rr : ∀ j : BitVec 5, j ≠ 8#5 → j ≠ 9#5 → j ≠ 12#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 13#5 →
          (upd r2 8#5 (BitVec.ofNat 64 n)) j = r j := by
        intro j a1 a2 a3 a4 a5 a6
        simp only [upd_apply, a1, if_false]
        rw [hs2 j a1 a2 a3 a3, R2k j a1 a2, Rk j a4 a5 a6]
      refine gat_bc4 c hE S hc kk hkk hend tl fp v0 B KH hr2 { k with ib := ib } ⟨hk.1, hk.2.1, hl2⟩ i (t + 1) p0 n
        (by omega) (by omega) hp hB q1 q2 hn hpn (by omega) (by simp only [upd_apply, if_true]) ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ hv c48 c20 c58 c40 hib3 hrep hm2
      · simp only [upd_apply, BitVec.reduceEq, if_false]
        rw [hs2 11#5 (by decide) (by decide) (by decide) (by decide), R2k 11#5 (by decide) (by decide)]; exact R11
      · simp only [upd_apply, BitVec.reduceEq, if_false]
        rw [hs2 10#5 (by decide) (by decide) (by decide) (by decide), R2k 10#5 (by decide) (by decide)]; exact R10
      all_goals rw [rr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      all_goals assumption

set_option maxHeartbeats 4000000 in
/-- `0x4c4`: count the copied bytes, then: the final block, the next iovec (fits), or a full buffer. -/
theorem gat_b5c (c : Cx) (hE : EnvOk cpu c.env ex) (S : Sibs cpu c.env ex Rep) (hc : c.Ok)
    (kk : Nat) (hkk : kk < c.g.vs.length) (hend : stOf c.g.vs (kk + 1) = c.ct.length)
    (tl fp : BitVec 64) (v0 : BitVec 5 → BitVec 128) (B : Nat) (KH : KHead cpu ex Rep c kk tl fp v0 B)
    {s1 : State} (hrun : s1.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (k : Stk) (i p0 t n : Nat) (hB : c.ct.length - p0 + (kk - i) ≤ B)
    (H : B5 Rep c kk tl fp v0 i p0 t n r k m v)
    (KG : ∀ (s2 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (k' : Stk) (m' : Memory)
      (v' : BitVec 5 → BitVec 128), s2.status = .Running → t < kk →
      GT Rep c kk tl fp v0 i p0 (t + 1) (stOf c.g.vs (t + 1) - p0) r' k' m' v' →
      Run cpu c.env.pl ex (mkS s2 (c.env.pl.base + BitVec.ofNat 64 0x49c) r' c.sp ps' m' v') (QF c tl fp v0)) :
    Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x4c4) r c.sp ps m v) (QF c tl fp v0) := by
  have hP := placeable hE
  have hal := hc.al
  have hnv := hc.nv
  have htot : c.ct.length < 2 ^ 38 - 64 := hc.tot
  obtain ⟨hit, ht, hp, q1, q2, t1, t2, hn, pos, h12, h9, h14, h15, h19, h20, h22, h23, h25, h26, h28, h21, h29,
    c48, c20, c58, c40, cnt, hib, hk, hrep, hv, hm⟩ := H
  have hle := stOf_mono c.g.vs (show t + 1 ≤ kk + 1 by omega)
  refine Run.step hrun (fw hP 0x4c4 _) (ex_add32 8#5 12#5 9#5 (by decide) (by decide) (by decide)
    (by rw [h12, h9, tn64 _ (by omega), tn64 _ (by omega)]; omega)) ?_
  rw [pc4]
  have e8 : upd r 8#5 (r 12#5 + r 9#5) = upd r 8#5 (BitVec.ofNat 64 (stOf c.g.vs (t + 1) - p0)) := by
    rw [h12, h9, ofNat_add_ofNat]; congr 2; omega
  rw [e8]
  obtain ⟨_, _, wc⟩ := cnt_rd hm
  refine Run.step hrun (fw hP 0x4c8 _) (ex_strb_sp 8#5 (by decide) 0x0000000000000340#64 hal wc) ?_
  rw [pc4]
  simp only [upd_apply, if_true]
  rw [tr8]
  have hm1 := cnt_wr hm (BitVec.ofNat 8 (stOf c.g.vs (t + 1) - p0))
  generalize hK1 : ({ k with cnt := BitVec.ofNat 8 (stOf c.g.vs (t + 1) - p0) } : Stk) = k1 at hm1
  generalize hM1 : m.write8 (c.sp + 0x340#64) (BitVec.ofNat 8 (stOf c.g.vs (t + 1) - p0)) = m1 at hm1 ⊢
  have hk1 : k1.Ok := by rw [← hK1]; exact hk
  have f58 : k1.c48 = BitVec.ofNat 64 (kk - i) := by rw [← hK1]; exact c48
  have f38 : k1.c20 = tl := by rw [← hK1]; exact c20
  have f68 : k1.c58 = c.ka := by rw [← hK1]; exact c58
  have f70 : k1.c40 = c.na := by rw [← hK1]; exact c40
  have fib : k1.ib = k.ib := by rw [← hK1]
  have fst : k1.st = k.st := by rw [← hK1]
  refine Run.step hrun (fw hP 0x4cc _) (ex_cbz 20#5 (by decide) 0x00000000000001a8#64) ?_
  by_cases hz : t = kk
  · have e : (upd r 8#5 (BitVec.ofNat 64 (stOf c.g.vs (t + 1) - p0))) 20#5 = 0#64 := by simp [h20, hz]
    rw [if_pos e]
    rw [show c.env.pl.base + BitVec.ofNat 64 (0x4c4 + 4 + 4) + 0x00000000000001a8#64 =
      c.env.pl.base + BitVec.ofNat 64 0x674 by rw [BitVec.add_assoc]; rfl]
    have hend' : stOf c.g.vs (t + 1) = c.ct.length := by rw [hz]; exact hend
    refine seg_fgather c hE S hc kk hkk hend tl fp v0 hrun k1 hk1 i p0 (stOf c.g.vs (t + 1) - p0) (by omega) hp
      (by omega) hn (by omega) q1 q2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hv f58 f38 f68 f70 (by rw [fib]; exact hib)
      (by rw [fst]; exact hrep) hm1
    all_goals simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
    all_goals first | rfl | assumption
  · have e : (upd r 8#5 (BitVec.ofNat 64 (stOf c.g.vs (t + 1) - p0))) 20#5 ≠ 0#64 := by
      simp only [upd_apply, BitVec.reduceEq, if_false, h20]
      rw [Ne, ofNat_ne_zero _ (by omega)]; omega
    rw [if_neg e, pc4]
    have htk : t < kk := by omega
    have ht1 : t + 1 < c.g.vs.length := by omega
    have hl1 := len_lt c hc (t + 1) ht1
    have hs1 := stOf_succ c.g.vs (t + 1) ht1
    obtain ⟨ro, ri, rl, co, ci, cl⟩ := read_iov (rd_arrays hm1).1 (t + 1) ht1 (by omega)
    have a0 : (upd r 8#5 (BitVec.ofNat 64 (stOf c.g.vs (t + 1) - p0))) 19#5 + 0x0000000000000000#64 =
        c.iv + BitVec.ofNat 64 (24 * (t + 1)) := by simp [h19]
    have a8 : (upd r 8#5 (BitVec.ofNat 64 (stOf c.g.vs (t + 1) - p0))) 19#5 + 0x0000000000000000#64 + 8#64 =
        c.iv + BitVec.ofNat 64 (24 * (t + 1) + 8) := by
      rw [a0, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
    refine Run.step hrun (fw hP 0x4d0 _) (ex_ldp64_gpr 16#5 24#5 19#5 (by decide) (by decide) (by decide)
      0x0000000000000000#64 (by rw [a0]; exact co) (by rw [a8]; exact ci)) ?_
    rw [pc4, a0, show c.iv + BitVec.ofNat 64 (24 * (t + 1)) + 8#64 = c.iv + BitVec.ofNat 64 (24 * (t + 1) + 8) by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat], ro, ri]
    refine Run.step hrun (fw hP 0x4d4 _) (ex_and32_ff 10#5 8#5 (by decide) (by decide) (by
      simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; rw [tn64 _ (by omega)]; omega)) ?_
    rw [pc4]
    have a16 : (upd (upd (upd (upd r 8#5 (BitVec.ofNat 64 (stOf c.g.vs (t + 1) - p0))) 16#5 c.g.vs[t + 1].out)
        24#5 c.g.vs[t + 1].inp) 10#5 ((upd (upd (upd r 8#5 (BitVec.ofNat 64 (stOf c.g.vs (t + 1) - p0))) 16#5
        c.g.vs[t + 1].out) 24#5 c.g.vs[t + 1].inp) 8#5)) 19#5 + 0x0000000000000010#64 =
        c.iv + BitVec.ofNat 64 (24 * (t + 1) + 16) := by
      simp only [upd_apply, BitVec.reduceEq, if_false, h19]
      rw [show (0x0000000000000010#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]
    refine Run.step hrun (fw hP 0x4d8 _) (ex_ldr64_gpr 17#5 19#5 (by decide) (by decide) 0x0000000000000010#64
      (by rw [a16]; exact cl)) ?_
    rw [pc4, a16, rl]
    generalize hR : upd _ 17#5 (BitVec.ofNat 64 c.g.vs[t + 1].x.length) = R
    have Rk : ∀ j : BitVec 5, j ≠ 8#5 → j ≠ 10#5 → j ≠ 16#5 → j ≠ 17#5 → j ≠ 24#5 → R j = r j := by
      intro j a1 a2 a3 a4 a5; rw [← hR]; simp only [upd_apply, a1, a2, a3, a4, a5, if_false]
    have R8 : R 8#5 = BitVec.ofNat 64 (stOf c.g.vs (t + 1) - p0) := by
      rw [← hR]; simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
    have R10 : R 10#5 = BitVec.ofNat 64 (stOf c.g.vs (t + 1) - p0) := by
      rw [← hR]; simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
    have R16 : R 16#5 = outAt c.g.vs (t + 1) := by
      rw [← hR, outAt_eq c.g.vs _ ht1]; simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
    have R25 : R 24#5 = inAt c.g.vs (t + 1) := by
      rw [← hR, inAt_eq c.g.vs _ ht1]; simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
    have R17 : R 17#5 = BitVec.ofNat 64 (stOf c.g.vs (t + 2) - stOf c.g.vs (t + 1)) := by
      rw [← hR]; simp only [upd_apply, if_true]; congr 1; rw [hs1]; omega
    obtain ⟨ps1, ex1, cs1, -⟩ := ex_cmp32_imm (svc := evalSvc (P c.env.pl ex).svc) (s0 := s1)
      (pc := c.env.pl.base + BitVec.ofNat 64 (0x4c4 + 4 + 4 + 4 + 4 + 4 + 4)) (r := R) (sp := c.sp)
      (ps := ps) (m := m1) (v := v) 10#5 (by decide) 0x041#12 (by rw [R10, tn64 _ (by omega)]; omega)
    refine Run.step hrun (fw hP 0x4dc _) ex1 ?_
    rw [pc4]
    refine Run.step hrun (fw hP 0x4e0 _) (ex_add_imm 19#5 19#5 (by decide) (by decide) 0x018#12) ?_
    rw [pc4]
    refine Run.step hrun (fw hP 0x4e4 _) (ex_sub_imm 20#5 20#5 (by decide) (by decide) 0x001#12) ?_
    rw [pc4]
    refine Run.step hrun (fw hP 0x4e8 (.bCond .CS 0x0000000000000078#64)) (ex_bcond _ _) ?_
    have hcs : ConditionHolds .CS ps1 = false := by
      rw [cs1, R10, tn64 _ (by omega)]; simp only [show (0x041#12).toNat = 65 from rfl, decide_eq_false_iff_not]; omega
    rw [hcs]
    simp only [Bool.false_eq_true, if_false]
    rw [pc4]
    refine gat_b84 c hE S hc kk hkk hend tl fp v0 B KH hrun k1 i p0 t (stOf c.g.vs (t + 1) - p0) hB hit htk hp q1 q2
      hn (by omega) (by omega) ?_ n (stOf c.g.vs (t + 1) - (p0 + n)) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ hv f58 f38 f68 f70 (by rw [← hK1]) (by rw [fib]; exact hib) hk1 (by rw [fst]; exact hrep) hm1 KG
    all_goals simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
    · exact R8
    · rw [Rk 12#5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h12
    · rw [Rk 9#5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h9
    · rw [Rk 14#5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h14
    · rw [Rk 15#5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h15
    · exact R16
    · exact R25
    · exact R17
    · rw [Rk 19#5 (by decide) (by decide) (by decide) (by decide) (by decide), h19,
        show (0x018#12).zeroExtend 64 = BitVec.ofNat 64 24 from rfl, add_add_ofNat]; congr 2
    · rw [Rk 20#5 (by decide) (by decide) (by decide) (by decide) (by decide), h20]
      apply BitVec.eq_of_toNat_eq
      rw [show (0x001#12).zeroExtend 64 = BitVec.ofNat 64 1 from rfl, BitVec.toNat_sub, tn64 _ (by omega),
        tn64 _ (by omega), tn64 _ (by omega)]; omega
    · rw [Rk 22#5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h22
    · rw [Rk 23#5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h23
    · rw [Rk 25#5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h25
    · rw [Rk 26#5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h26
    · rw [Rk 28#5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h28
    · rw [Rk 21#5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h21
    · rw [Rk 29#5 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h29


set_option maxHeartbeats 4000000 in
/-- `0x49c`: copy the rest of iovec `t` into the buffer. -/
theorem gat_step (c : Cx) (hE : EnvOk cpu c.env ex) (S : Sibs cpu c.env ex Rep) (hc : c.Ok)
    (kk : Nat) (hkk : kk < c.g.vs.length) (hend : stOf c.g.vs (kk + 1) = c.ct.length)
    (tl fp : BitVec 64) (v0 : BitVec 5 → BitVec 128) (B : Nat) (KH : KHead cpu ex Rep c kk tl fp v0 B)
    {s1 : State} (hrun : s1.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (k : Stk) (i p0 t n : Nat) (hB : c.ct.length - p0 + (kk - i) ≤ B)
    (H : GT Rep c kk tl fp v0 i p0 t n r k m v)
    (KG : ∀ (s2 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (k' : Stk) (m' : Memory)
      (v' : BitVec 5 → BitVec 128), s2.status = .Running → t < kk →
      GT Rep c kk tl fp v0 i p0 (t + 1) (stOf c.g.vs (t + 1) - p0) r' k' m' v' →
      Run cpu c.env.pl ex (mkS s2 (c.env.pl.base + BitVec.ofNat 64 0x49c) r' c.sp ps' m' v') (QF c tl fp v0)) :
    Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x49c) r c.sp ps m v) (QF c tl fp v0) := by
  have hP := placeable hE
  have hal := hc.al
  have htot : c.ct.length < 2 ^ 38 - 64 := hc.tot
  obtain ⟨hit, ht, hp, q1, q2, t1, t2, hn, pos, h8, h13, h14, h15, h17, h24, h19, h20, h22, h23, h25, h26, h28,
    h21, h29, c48, c20, c58, c40, cnt, hib, hk, hrep, hv, hm⟩ := H
  have htl : t < c.g.vs.length := by omega
  have hle := stOf_mono c.g.vs (show t + 1 ≤ kk + 1 by omega)
  refine Run.step hrun (fw hP 0x49c _) (ex_mov 9#5 17#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x4a0 _) (ex_mov32 12#5 8#5 (by decide) (by decide) (by
    simp only [upd_apply, BitVec.reduceEq, if_false, h8]; rw [tn64 _ (by omega)]; omega)) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x4a4 _) (ex_cbz 17#5 (by decide) 0x0000000000000020#64) ?_
  by_cases hz : stOf c.g.vs (t + 1) - (p0 + n) = 0
  · have e : (upd (upd r 9#5 (r 17#5)) 12#5 (upd r 9#5 (r 17#5) 8#5)) 17#5 = 0#64 := by simp [h17, hz]
    rw [if_pos e]
    rw [show c.env.pl.base + BitVec.ofNat 64 (0x49c + 4 + 4) + 0x0000000000000020#64 =
      c.env.pl.base + BitVec.ofNat 64 0x4c4 by rw [BitVec.add_assoc]; rfl]
    have en : stOf c.g.vs (t + 1) - p0 = n := by omega
    refine gat_b5c c hE S hc kk hkk hend tl fp v0 B KH hrun k i p0 t n hB ⟨hit, ht, hp, q1, q2, t1, t2, hn, pos,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, c48, c20, c58, c40, cnt, by rw [en]; exact hib,
      hk, hrep, hv, hm⟩ KG
    all_goals simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
    all_goals first | assumption | skip
  · have e : (upd (upd r 9#5 (r 17#5)) 12#5 (upd r 9#5 (r 17#5) 8#5)) 17#5 ≠ 0#64 := by
      simp only [upd_apply, BitVec.reduceEq, if_false, h17]
      rw [Ne, ofNat_ne_zero _ (by omega)]; exact hz
    rw [if_neg e, pc4]
    refine Run.step hrun (fw hP 0x4a8 _) (ex_add_shift0 8#5 15#5 13#5 (by decide) (by decide) (by decide)) ?_
    rw [pc4]
    refine Run.step hrun (fw hP 0x4ac _) (ex_mov 10#5 9#5 (by decide) (by decide)) ?_
    rw [pc4]
    generalize hR : upd (upd (upd (upd r 9#5 (r 17#5)) 12#5 (upd r 9#5 (r 17#5) 8#5)) 8#5 _) 10#5 _ = R
    have Rk : ∀ j : BitVec 5, j ≠ 8#5 → j ≠ 9#5 → j ≠ 10#5 → j ≠ 12#5 → R j = r j := by
      intro j a1 a2 a3 a4; rw [← hR]; simp only [upd_apply, a1, a2, a3, a4, if_false]
    have R8 : R 8#5 = c.sp + 0x300#64 + BitVec.ofNat 64 (n + 0) := by
      rw [← hR]; simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h15, h13, Nat.add_zero]
    have R10 : R 10#5 = BitVec.ofNat 64 (stOf c.g.vs (t + 1) - (p0 + n) - 0) := by
      rw [← hR]; simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h17, Nat.sub_zero]
    have R12 : R 12#5 = BitVec.ofNat 64 n := by
      rw [← hR]; simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h8]
    have R9 : R 9#5 = BitVec.ofNat 64 (stOf c.g.vs (t + 1) - (p0 + n)) := by
      rw [← hR]; simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h17]
    have hs := stOf_succ c.g.vs t htl
    have hpre : ((c.ct.drop p0).take n).length = n := by
      rw [List.length_take, List.length_drop]; omega
    refine copy1 c hE k p0 (inAt c.g.vs t + BitVec.ofNat 64 (p0 + n - stOf c.g.vs t))
      (c.g.vs[t].x.drop (p0 + n - stOf c.g.vs t)) ((c.ct.drop p0).take n) n (stOf c.g.vs (t + 1) - (p0 + n))
      (by omega) (by rw [List.length_drop]; omega) hpre
      (fun m' k' h => rd_in hc h t htl (p0 + n) (by omega) t1) R v ?_
      (stOf c.g.vs (t + 1) - (p0 + n) - 1) 0 (by omega) k.ib s1 R _ m hrun hk.2.2 (by rw [Nat.add_zero, hib]; simp)
      hm (by rw [Rk 24#5 (by decide) (by decide) (by decide) (by decide), h24, add_ofNat_zero]) R8 R10
      (fun _ _ _ _ _ => rfl)
    intro ib s2 r2 ps2 m2 hr2 hl2 hib2 hm2 a25 a8 hs2
    obtain ⟨gc, cgc, _⟩ := cnt_rd hm2
    refine Run.step hr2 (fw hP 0x4c0 _) (ex_ldrb_sp 12#5 (by decide) 0x0000000000000340#64 hal cgc) ?_
    rw [pc4, gc]
    have ecnt : ({ k with ib := ib } : Stk).cnt = BitVec.ofNat 8 n := cnt
    rw [ecnt, ze8 n (by omega)]
    have hib3 : ({ k with ib := ib } : Stk).ib.take (stOf c.g.vs (t + 1) - p0) =
        (c.ct.drop p0).take (stOf c.g.vs (t + 1) - p0) := by
      show ib.take _ = _
      rw [show stOf c.g.vs (t + 1) - p0 = n + (stOf c.g.vs (t + 1) - (p0 + n)) by omega, hib2,
        in_bytes c t htl (p0 + n) _ t1 (by omega), drop_take_add]
    have rr : ∀ j : BitVec 5, j ≠ 8#5 → j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 → j ≠ 24#5 →
        (upd r2 12#5 (BitVec.ofNat 64 n)) j = r j := by
      intro j a1 a2 a3 a4 a5 a6
      simp only [upd_apply, a5, if_false]
      rw [hs2 j a1 a3 a4 a6, Rk j a1 a2 a3 a5]
    refine gat_b5c c hE S hc kk hkk hend tl fp v0 B KH hr2 { k with ib := ib } i p0 t n hB ⟨hit, ht, hp, q1, q2,
      t1, t2, hn, pos, by simp only [upd_apply, if_true], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, c48, c20,
      c58, c40, cnt, hib3, ⟨hk.1, hk.2.1, hl2⟩, hrep, hv, hm2⟩ KG
    · simp only [upd_apply, BitVec.reduceEq, if_false]
      rw [hs2 9#5 (by decide) (by decide) (by decide) (by decide)]; exact R9
    all_goals rw [rr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    all_goals assumption

/-- The gather loop. -/
theorem gather (c : Cx) (hE : EnvOk cpu c.env ex) (S : Sibs cpu c.env ex Rep) (hc : c.Ok)
    (kk : Nat) (hkk : kk < c.g.vs.length) (hend : stOf c.g.vs (kk + 1) = c.ct.length)
    (tl fp : BitVec 64) (v0 : BitVec 5 → BitVec 128) (B : Nat) (KH : KHead cpu ex Rep c kk tl fp v0 B)
    (i p0 : Nat) (hB : c.ct.length - p0 + (kk - i) ≤ B) :
    ∀ (d t : Nat), t + d = kk → ∀ (n : Nat) (s1 : State) (r : BitVec 5 → BitVec 64) (ps : PState) (k : Stk)
      (m : Memory) (v : BitVec 5 → BitVec 128), s1.status = .Running →
      GT Rep c kk tl fp v0 i p0 t n r k m v →
      Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x49c) r c.sp ps m v) (QF c tl fp v0) := by
  intro d
  induction d with
  | zero =>
    intro t ht n s1 r ps k m v hrun H
    exact gat_step c hE S hc kk hkk hend tl fp v0 B KH hrun k i p0 t n hB H
      (fun _ _ _ _ _ _ _ h _ => absurd h (by omega))
  | succ d ih =>
    intro t ht n s1 r ps k m v hrun H
    exact gat_step c hE S hc kk hkk hend tl fp v0 B KH hrun k i p0 t n hB H
      (fun s2 r' ps' k' m' v' hr2 _ H' => ih (t + 1) (by omega) _ s2 r' ps' k' m' v' hr2 H')

end

end ChachaPoly2GlueSealC

end
end

section
section
/-! # The main loop head `0x424`: whole blocks of iovec `i` directly (`CRYPTO_chacha_20` into the output, then
`CRYPTO_poly1305_update` over the ciphertext written), then the gather or the next iovec -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSealC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal ChachaPoly2GlueOpenC

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)} {Rep : PolyRep}

set_option maxHeartbeats 2000000 in
/-- `0x478`: fewer than 64 bytes of iovec `i` remain from `p`; gather them, or go on to iovec `i + 1`. -/
theorem hd_478 (c : Cx) (hE : EnvOk cpu c.env ex) (S : Sibs cpu c.env ex Rep) (hc : c.Ok)
    (kk : Nat) (hkk : kk < c.g.vs.length) (hend : stOf c.g.vs (kk + 1) = c.ct.length)
    (tl fp : BitVec 64) (v0 : BitVec 5 → BitVec 128) (B : Nat) (KH : KHead cpu ex Rep c kk tl fp v0 B)
    {s1 : State} (hrun : s1.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (k : Stk) (hk : k.Ok) (i p : Nat) (hi : i < kk) (hp : p % 64 = 0)
    (hB : c.ct.length - p + (kk - i) ≤ B)
    (p1 : stOf c.g.vs i ≤ p) (p2 : p ≤ stOf c.g.vs (i + 1)) (hn : stOf c.g.vs (i + 1) - p < 64)
    (h26 : r 26#5 = BitVec.ofNat 64 (stOf c.g.vs (i + 1) - p))
    (h24 : r 24#5 = inAt c.g.vs i + BitVec.ofNat 64 (p - stOf c.g.vs i))
    (h28 : r 28#5 = outAt c.g.vs i + BitVec.ofNat 64 (p - stOf c.g.vs i))
    (h9 : r 9#5 = BitVec.ofNat 64 (kk - i)) (h25 : r 25#5 = c.iv + BitVec.ofNat 64 (24 * (i + 1)))
    (h22 : r 22#5 = BitVec.ofNat 64 (1 + p / 64)) (h23 : r 23#5 = BitVec.ofNat 64 p)
    (h21 : r 21#5 = BitVec.ofNat 64 c.ad.length) (h29 : r 29#5 = fp)
    (c48 : k.c48 = BitVec.ofNat 64 (kk - i)) (c20 : k.c20 = tl) (c58 : k.c58 = c.ka) (c40 : k.c40 = c.na)
    (hrep : Rep (c.sp + 0x70#64) k.st c.pk (c.A ++ c.R.take p)) (hv : VK v v0) (hm : m ⊨ Mem c k p) :
    Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x478) r c.sp ps m v) (QF c tl fp v0) := by
  have hP := placeable hE
  have hal := hc.al
  have hnv := hc.nv
  have htot : c.ct.length < 2 ^ 38 - 64 := hc.tot
  have hle := stOf_mono c.g.vs (show i + 1 ≤ kk + 1 by omega)
  refine Run.step hrun (fw hP 0x478 _) (ex_movz32 14#5 (by decide) 0x0040#16) ?_
  rw [pc4]
  refine Run.step hrun (fw hP 0x47c _) (ex_add_gpr_sp 15#5 (by decide) 0x300#12) ?_
  rw [pc4]
  generalize hR : upd (upd r 14#5 _) 15#5 _ = R
  have Rk : ∀ j : BitVec 5, j ≠ 14#5 → j ≠ 15#5 → R j = r j := by
    intro j a1 a2; rw [← hR]; simp only [upd_apply, a1, a2, if_false]
  have R14 : R 14#5 = BitVec.ofNat 64 64 := by rw [← hR]; simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; rfl
  have R15 : R 15#5 = c.sp + 0x300#64 := by rw [← hR]; simp only [upd_apply, if_true]; rfl
  have R26 : R 26#5 = BitVec.ofNat 64 (stOf c.g.vs (i + 1) - p) := by rw [Rk _ (by decide) (by decide)]; exact h26
  have R25 : R 25#5 = c.iv + BitVec.ofNat 64 (24 * (i + 1)) := by rw [Rk _ (by decide) (by decide)]; exact h25
  have R9 : R 9#5 = BitVec.ofNat 64 (kk - i) := by rw [Rk _ (by decide) (by decide)]; exact h9
  refine Run.step hrun (fw hP 0x480 _) (ex_cbz 26#5 (by decide) 0x00000000000000c8#64) ?_
  have hm0 : m ⊨ StkP c.sp k ∗ (IoS c.g.vs 0 p c.R ∗ c.Fix) := hm
  by_cases hz : stOf c.g.vs (i + 1) - p = 0
  · -- on to iovec `i + 1`
    rw [if_pos (by rw [R26, hz])]
    rw [show c.env.pl.base + BitVec.ofNat 64 (0x478 + 4 + 4) + 0x00000000000000c8#64 =
      c.env.pl.base + BitVec.ofNat 64 0x548 by rw [BitVec.add_assoc]; rfl]
    have hpe : p = stOf c.g.vs (i + 1) := by omega
    have ht1 : i + 1 < c.g.vs.length := by omega
    have hl1 := len_lt c hc (i + 1) ht1
    have hs1 := stOf_succ c.g.vs (i + 1) ht1
    obtain ⟨ro, ri, rl, co, ci, cl⟩ := read_iov (rd_arrays hm).1 (i + 1) ht1 (by omega)
    have a8 : R 25#5 + 0x0000000000000008#64 = c.iv + BitVec.ofNat 64 (24 * (i + 1) + 8) := by
      rw [R25, show (0x0000000000000008#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
    have a16 : R 25#5 + 0x0000000000000008#64 + 8#64 = c.iv + BitVec.ofNat 64 (24 * (i + 1) + 16) := by
      rw [a8, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
    refine Run.step hrun (fw hP 0x548 _) (ex_ldp64_gpr 24#5 26#5 25#5 (by decide) (by decide) (by decide)
      0x0000000000000008#64 (by rw [a8]; exact ci) (by rw [a16]; exact cl)) ?_
    rw [pc4, a16, a8, ri, rl]
    refine Run.step hrun (fw hP 0x54c _) (ex_add_imm 19#5 25#5 (by decide) (by decide) 0x018#12) ?_
    rw [pc4]
    have a0 : (upd (upd (upd R 24#5 c.g.vs[i + 1].inp) 26#5 (BitVec.ofNat 64 c.g.vs[i + 1].x.length)) 19#5
        ((upd (upd R 24#5 c.g.vs[i + 1].inp) 26#5 (BitVec.ofNat 64 c.g.vs[i + 1].x.length)) 25#5 +
          (0x018#12).zeroExtend 64)) 25#5 + 0x0000000000000000#64 = c.iv + BitVec.ofNat 64 (24 * (i + 1)) := by
      simp only [upd_apply, BitVec.reduceEq, if_false, R25, BitVec.add_zero]
    refine Run.step hrun (fw hP 0x550 _) (ex_ldr64_gpr 8#5 25#5 (by decide) (by decide) 0x0000000000000000#64
      (by rw [a0]; exact co)) ?_
    rw [pc4, a0, ro]
    refine Run.step hrun (fw hP 0x554 _) (ex_sub_imm 20#5 9#5 (by decide) (by decide) 0x001#12) ?_
    rw [pc4]
    obtain ⟨_, _, w50⟩ := rd_c50 hm0
    refine Run.step hrun (fw hP 0x558 _) (ex_str64_sp 8#5 (by decide) 0x0000000000000050#64 hal w50) ?_
    rw [pc4]
    simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
    have hm1 := wr_c50 hm0 c.g.vs[i + 1].out
    refine Run.step hrun (fw hP 0x55c _) (ex_b 0xfffffffffffffeb8#64) ?_
    rw [show c.env.pl.base + BitVec.ofNat 64 (0x558 + 4) + 0xfffffffffffffeb8#64 =
      c.env.pl.base + BitVec.ofNat 64 0x414 by rw [BitVec.add_assoc]; rfl]
    refine seg_414 c hE S hc kk hkk hend tl fp v0 B KH hrun { k with c50 := c.g.vs[i + 1].out } (i + 1) p
      (by omega) (by omega) hp (by omega) (by rw [hs1]; omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ c20 c58 c40 hk hrep hv hm1
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, R9]
      rw [show (0x001#12).zeroExtend 64 = BitVec.ofNat 64 1 from rfl, show kk - i = (kk - (i + 1)) + 1 by omega,
        ← ofNat_add_ofNat]
      exact BitVec.add_sub_cancel _ _
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, R25]
      rw [show (0x018#12).zeroExtend 64 = BitVec.ofNat 64 24 from rfl, add_add_ofNat]; congr 2
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
      rw [inAt_eq c.g.vs _ ht1, show p - stOf c.g.vs (i + 1) = 0 by omega]; simp
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
      rw [hs1]; congr 1; omega
    · simp only [upd_apply, BitVec.reduceEq, if_false]; rw [Rk _ (by decide) (by decide)]; exact h22
    · simp only [upd_apply, BitVec.reduceEq, if_false]; rw [Rk _ (by decide) (by decide)]; exact h23
    · simp only [upd_apply, BitVec.reduceEq, if_false]; rw [Rk _ (by decide) (by decide)]; exact h21
    · simp only [upd_apply, BitVec.reduceEq, if_false]; rw [Rk _ (by decide) (by decide)]; exact h29
    · show c.g.vs[i + 1].out = _
      rw [outAt_eq c.g.vs _ ht1, show p - stOf c.g.vs (i + 1) = 0 by omega]; simp
  · -- the gather
    have e : R 26#5 ≠ 0#64 := by rw [R26, Ne, ofNat_ne_zero _ (by omega)]; exact hz
    rw [if_neg e, pc4]
    refine Run.step hrun (fw hP 0x484 _) (ex_mov_wzr 8#5 (by decide)) ?_
    rw [pc4]
    refine Run.step hrun (fw hP 0x488 _) (ex_mov_xzr 13#5 (by decide)) ?_
    rw [pc4]
    refine Run.step hrun (fw hP 0x48c _) (ex_mov 19#5 25#5 (by decide) (by decide)) ?_
    rw [pc4]
    refine Run.step hrun (fw hP 0x490 _) (ex_mov 20#5 9#5 (by decide) (by decide)) ?_
    rw [pc4]
    refine Run.step hrun (fw hP 0x494 _) (ex_mov 17#5 26#5 (by decide) (by decide)) ?_
    rw [pc4]
    obtain ⟨_, _, wc⟩ := cnt_rd hm
    refine Run.step hrun (fw hP 0x498 _) (ex_strb_xzr_sp 0x0000000000000340#64 hal wc) ?_
    rw [pc4]
    have hm2 := cnt_wr hm 0#8
    refine gather c hE S hc kk hkk hend tl fp v0 B KH i p hB (kk - i) i (by omega) 0 _ _ _ { k with cnt := 0#8 } _ _ hrun
      ⟨le_refl _, by omega, hp, p1, p2, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, c48, c20, c58, c40, rfl, by simp, hk, hrep, hv, hm2⟩
    all_goals simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
    all_goals first
      | rfl
      | exact R14
      | exact R15
      | exact R25
      | exact R9
      | exact R26
      | (rw [Rk _ (by decide) (by decide)]; assumption)

set_option maxHeartbeats 4000000 in
/-- `0x424`: the head of the main loop in iovec `i` at position `p`. -/
theorem seg_head (c : Cx) (hE : EnvOk cpu c.env ex) (S : Sibs cpu c.env ex Rep) (hc : c.Ok)
    (kk : Nat) (hkk : kk < c.g.vs.length) (hend : stOf c.g.vs (kk + 1) = c.ct.length)
    (tl fp : BitVec 64) (v0 : BitVec 5 → BitVec 128) (B : Nat) (KH : KHead cpu ex Rep c kk tl fp v0 B)
    {s1 : State} (hrun : s1.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (k : Stk) (i p : Nat) (hB : c.ct.length - p + (kk - i) ≤ B)
    (H : HS Rep c kk tl fp v0 i p r k m v) :
    Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x424) r c.sp ps m v) (QF c tl fp v0) := by
  obtain ⟨hi, hp, p1, p2, h24, h26, h9, h25, h22, h23, h21, h29, h4, c50, c20, c58, c40, hk, hrep, hv, hm⟩ := H
  have hP := placeable hE
  have hal := hc.al
  have htot : c.ct.length < 2 ^ 38 - 64 := hc.tot
  have hle := stOf_mono c.g.vs (show i + 1 ≤ kk + 1 by omega)
  have hiv : i < c.g.vs.length := by omega
  rw [inAt_eq c.g.vs i hiv] at h24
  rw [outAt_eq c.g.vs i hiv] at c50
  have hm0 : m ⊨ StkP c.sp k ∗ (IoS c.g.vs 0 p c.R ∗ c.Fix) := hm
  refine Run.step hrun (fw hP 0x424 _) (ex_ands_imm 27#5 26#5 (by decide) (by decide) 0xffffffffffffffc0#64) ?_
  rw [pc4]
  obtain ⟨_, _, w48⟩ := rd_c48 hm0
  refine Run.step hrun (fw hP 0x428 _) (ex_str64_sp 9#5 (by decide) 0x0000000000000048#64 hal w48) ?_
  rw [pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h9, h26]
  rw [andHi _ (by omega)]
  have hm1 := wr_c48 hm0 (BitVec.ofNat 64 (kk - i))
  generalize hK1 : ({ k with c48 := BitVec.ofNat 64 (kk - i) } : Stk) = k1 at hm1
  generalize hM1 : m.write64 (c.sp + 0x48#64) (BitVec.ofNat 64 (kk - i)) = m1 at hm1 ⊢
  have hk1 : k1.Ok := by rw [← hK1]; exact hk
  have f48 : k1.c48 = BitVec.ofNat 64 (kk - i) := by rw [← hK1]
  have f20 : k1.c20 = tl := by rw [← hK1]; exact c20
  have f58 : k1.c58 = c.ka := by rw [← hK1]; exact c58
  have f40 : k1.c40 = c.na := by rw [← hK1]; exact c40
  have f50 : k1.c50 = c.g.vs[i].out + BitVec.ofNat 64 (p - stOf c.g.vs i) := by rw [← hK1]; exact c50
  have fst : k1.st = k.st := by rw [← hK1]
  have hrep1 : Rep (c.sp + 0x70#64) k1.st c.pk (c.A ++ c.R.take p) := by rw [fst]; exact hrep
  have hm1' : m1 ⊨ Mem c k1 p := hm1
  have hm1s : m1 ⊨ StkP c.sp k1 ∗ (IoS c.g.vs 0 p c.R ∗ c.Fix) := hm1
  generalize hL : stOf c.g.vs (i + 1) - p - (stOf c.g.vs (i + 1) - p) % 64 = L
  generalize hR1 : upd r 27#5 _ = R1
  have Rk : ∀ j : BitVec 5, j ≠ 27#5 → R1 j = r j := by
    intro j a1; rw [← hR1]; simp only [upd_apply, a1, if_false]
  have R27 : R1 27#5 = BitVec.ofNat 64 L := by rw [← hR1]; simp only [upd_apply, if_true]
  have R26 : R1 26#5 = BitVec.ofNat 64 (stOf c.g.vs (i + 1) - p) := by rw [Rk _ (by decide)]; exact h26
  have R24 : R1 24#5 = c.g.vs[i].inp + BitVec.ofNat 64 (p - stOf c.g.vs i) := by rw [Rk _ (by decide)]; exact h24
  have R9 : R1 9#5 = BitVec.ofNat 64 (kk - i) := by rw [Rk _ (by decide)]; exact h9
  have R25 : R1 25#5 = c.iv + BitVec.ofNat 64 (24 * (i + 1)) := by rw [Rk _ (by decide)]; exact h25
  have R22 : R1 22#5 = BitVec.ofNat 64 (1 + p / 64) := by rw [Rk _ (by decide)]; exact h22
  have R23 : R1 23#5 = BitVec.ofNat 64 p := by rw [Rk _ (by decide)]; exact h23
  have R21 : R1 21#5 = BitVec.ofNat 64 c.ad.length := by rw [Rk _ (by decide)]; exact h21
  have R29 : R1 29#5 = fp := by rw [Rk _ (by decide)]; exact h29
  have R4 : R1 4#5 = c.na := by rw [Rk _ (by decide)]; exact h4
  simp only [Nat.reduceAdd]
  refine Run.step hrun (fw hP 0x42c (.bCond .EQ 0x0000000000000048#64)) (ex_bcond _ _) ?_
  by_cases hz : L = 0
  · -- no whole block: on to `0x474`
    have e : (BitVec.ofNat 64 L == 0#64) = true := by rw [hz]; rfl
    simp only [ConditionHolds, e, if_true]
    rw [show c.env.pl.base + BitVec.ofNat 64 0x42c + 0x0000000000000048#64 =
      c.env.pl.base + BitVec.ofNat 64 0x474 by rw [BitVec.add_assoc]; rfl]
    obtain ⟨e50, r50, _⟩ := rd_c50 hm1s
    refine Run.step hrun (fw hP 0x474 _) (ex_ldr64_sp 28#5 (by decide) 0x0000000000000050#64 hal r50) ?_
    rw [pc4, e50, f50]
    refine hd_478 c hE S hc kk hkk hend tl fp v0 B KH hrun k1 hk1 i p hi hp hB p1 p2 (by omega) ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ f48 f20 f58 f40 hrep1 hv hm1'
    all_goals simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
    · exact R26
    · rw [inAt_eq c.g.vs i hiv]; exact R24
    · rw [outAt_eq c.g.vs i hiv]
    · exact R9
    · exact R25
    · exact R22
    · exact R23
    · exact R21
    · exact R29
  · -- whole blocks directly
    have hzb : (BitVec.ofNat 64 L == 0#64) = false := by
      have : BitVec.ofNat 64 L ≠ 0#64 := by rw [Ne, ofNat_ne_zero _ (by omega)]; exact hz
      simpa using this
    simp only [ConditionHolds, hzb, Bool.false_eq_true, if_false]
    rw [pc4]
    obtain ⟨io, O, hna, hinp, hout, hx, hol, hpre, hpost⟩ :=
      dir_pre c hc i hiv L p1 (by omega) hp hm1'
    have hxl : io.x.length = L := by rw [hx]; simp only [List.length_take, List.length_drop]; omega
    obtain ⟨e50, r50, _⟩ := rd_c50 hm1s
    obtain ⟨e58, r58, _⟩ := rd_c58 hm1s
    have ea : c.sp + 0x50#64 + 8#64 = c.sp + 0x58#64 := by rw [BitVec.add_assoc]; rfl
    refine Run.step hrun (fw hP 0x430 _) (ex_ldp64_sp 19#5 3#5 (by decide) (by decide) 0x0000000000000050#64 hal
      r50 (by rw [ea]; exact r58)) ?_
    rw [pc4, ea, e50, e58, f50, f58]
    refine Run.step hrun (fw hP 0x434 _) (ex_mov 1#5 24#5 (by decide) (by decide)) ?_
    rw [pc4]
    refine Run.step hrun (fw hP 0x438 _) (ex_mov 2#5 27#5 (by decide) (by decide)) ?_
    rw [pc4]
    refine Run.step hrun (fw hP 0x43c _) (ex_mov32 5#5 22#5 (by decide) (by decide) (by
      simp only [upd_apply, BitVec.reduceEq, if_false, R22]; rw [tn64 _ (by omega)]; omega)) ?_
    rw [pc4]
    refine Run.step hrun (fw hP 0x440 _) (ex_mov 0#5 19#5 (by decide) (by decide)) ?_
    rw [pc4]
    have hpre2 : m1 ⊨ io.pre ∗ bytesIn c.roK c.ka c.key ∗ bytesIn c.roN c.na c.g.nonce ∗
        memRegion (c.sp - BitVec.ofNat 64 400) 400 ∗ Lent c.env.pl ∗
        (StkP c.sp k1 ∗ O ∗ arraysPre c.g.roI c.g.roA c.iv c.av c.g.vs c.g.as ∗
          aadPost c.g.as ∗ memRegion (c.sp - BitVec.ofNat 64 4256) (4256 - 400) ∗ c.Oth) := by
      rw [sepConj_left_comm, fix_cha] at hpre
      exact Satisfies.of_eq hpre (by ac_rfl)
    refine callChacha S hrun (f_call hP 0x444 "CRYPTO_chacha_20" 4496) hal io c.roK c.roN c.key c.g.nonce
      (1#32 + BitVec.ofNat 32 (p / 64)) hna hc.hk hc.hn (by rw [hol, hxl])
      (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true, R27]; rw [hxl, tn64 _ (by omega)])
      (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true, R22]; exact ctr_trunc p (by omega))
      (by simp [R24, hinp]) (by simp [hout]) _
      (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true, R4]; exact hpre2) ?_
    intro sf hA hsf
    refine Run.ofAfter hA ?_
    rw [pc4]
    have hrun2 := hA.running
    have k19 : sf.regs.regs 19#5 = io.out := by rw [hA.kept 19#5 (by decide) (by decide)]; simp [hout]
    have k21 : sf.regs.regs 21#5 = BitVec.ofNat 64 c.ad.length := by
      rw [hA.kept 21#5 (by decide) (by decide)]; simp [R21]
    have k22 : sf.regs.regs 22#5 = BitVec.ofNat 64 (1 + p / 64) := by
      rw [hA.kept 22#5 (by decide) (by decide)]; simp [R22]
    have k23 : sf.regs.regs 23#5 = BitVec.ofNat 64 p := by rw [hA.kept 23#5 (by decide) (by decide)]; simp [R23]
    have k24 : sf.regs.regs 24#5 = c.g.vs[i].inp + BitVec.ofNat 64 (p - stOf c.g.vs i) := by
      rw [hA.kept 24#5 (by decide) (by decide)]; simp [R24]
    have k25 : sf.regs.regs 25#5 = c.iv + BitVec.ofNat 64 (24 * (i + 1)) := by
      rw [hA.kept 25#5 (by decide) (by decide)]; simp [R25]
    have k26 : sf.regs.regs 26#5 = BitVec.ofNat 64 (stOf c.g.vs (i + 1) - p) := by
      rw [hA.kept 26#5 (by decide) (by decide)]; simp [R26]
    have k27 : sf.regs.regs 27#5 = BitVec.ofNat 64 L := by rw [hA.kept 27#5 (by decide) (by decide)]; simp [R27]
    have k29 : sf.regs.regs 29#5 = fp := by rw [hA.kept 29#5 (by decide) (by decide)]; simp [R29]
    have hW : chacha20Encrypt c.key (1#32 + BitVec.ofNat 32 (p / 64)) c.g.nonce io.x = (c.R.drop p).take L := by
      rw [hx]; exact dir_win c i hiv p _ p1 (by omega) hp
    simp only [upd_apply, BitVec.reduceEq, if_false, if_true, R4] at hsf
    rw [hW, post_eq io hna] at hsf
    refine Run.step hrun2 (fw hP 0x448 _) (ex_add_gpr_sp 0#5 (by decide) 0x070#12) ?_
    rw [pc4]
    refine Run.step hrun2 (fw hP 0x44c _) (ex_mov 1#5 19#5 (by decide) (by decide)) ?_
    rw [pc4]
    refine Run.step hrun2 (fw hP 0x450 _) (ex_mov 2#5 27#5 (by decide) (by decide)) ?_
    rw [pc4]
    have hWl : ((c.R.drop p).take L).length = L := by
      have hRl : c.R.length = c.ct.length := R_length c
      simp; omega
    have hsf2 : sf.mem ⊨ StkP c.sp k1 ∗ (bytesIn false io.out ((c.R.drop p).take L) ∗
        ((ioIn io ∗ O) ∗ c.Fix)) := by
      rw [bytesIn_false, fix_cha]
      exact Satisfies.of_eq hsf (by ac_rfl)
    refine callUpdK S hrun2 (f_call hP 0x454 "CRYPTO_poly1305_update" 10272) hal k1 hk1.1 _ _ false io.out
      ((c.R.drop p).take L) c.pk (c.A ++ c.R.take p) (fix_upd c _ _) (by simp) (by simp [k19])
      (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true, k27]; rw [hWl, tn64 _ (by omega)]) hrep1
      hsf2 ?_
    intro sf2 hA2 st' hst' hrep' hsf3
    refine Run.ofAfter hA2 ?_
    rw [pc4]
    have hrun3 := hA2.running
    have hk2 : Stk.Ok { k1 with st := st' } := ⟨hst', hk1.2.1, hk1.2.2⟩
    have hm3 : sf2.mem ⊨ Mem c { k1 with st := st' } (p + L) := by
      refine hpost sf2.mem { k1 with st := st' } ?_
      rw [bytesIn_false] at hsf3
      exact Satisfies.of_eq hsf3 (by ac_rfl)
    have hrep2 : Rep (c.sp + 0x70#64) st' c.pk (c.A ++ c.R.take (p + L)) := by
      rw [List.append_assoc, take_win] at hrep'
      exact hrep'
    have m19 : sf2.regs.regs 19#5 = c.g.vs[i].out + BitVec.ofNat 64 (p - stOf c.g.vs i) := by
      rw [hA2.kept 19#5 (by decide) (by decide)]; simp [k19, hout]
    have m21 : sf2.regs.regs 21#5 = BitVec.ofNat 64 c.ad.length := by
      rw [hA2.kept 21#5 (by decide) (by decide)]; simp [k21]
    have m22 : sf2.regs.regs 22#5 = BitVec.ofNat 64 (1 + p / 64) := by
      rw [hA2.kept 22#5 (by decide) (by decide)]; simp [k22]
    have m23 : sf2.regs.regs 23#5 = BitVec.ofNat 64 p := by
      rw [hA2.kept 23#5 (by decide) (by decide)]; simp [k23]
    have m24 : sf2.regs.regs 24#5 = c.g.vs[i].inp + BitVec.ofNat 64 (p - stOf c.g.vs i) := by
      rw [hA2.kept 24#5 (by decide) (by decide)]; simp [k24]
    have m25 : sf2.regs.regs 25#5 = c.iv + BitVec.ofNat 64 (24 * (i + 1)) := by
      rw [hA2.kept 25#5 (by decide) (by decide)]; simp [k25]
    have m26 : sf2.regs.regs 26#5 = BitVec.ofNat 64 (stOf c.g.vs (i + 1) - p) := by
      rw [hA2.kept 26#5 (by decide) (by decide)]; simp [k26]
    have m27 : sf2.regs.regs 27#5 = BitVec.ofNat 64 L := by
      rw [hA2.kept 27#5 (by decide) (by decide)]; simp [k27]
    have m29 : sf2.regs.regs 29#5 = fp := by rw [hA2.kept 29#5 (by decide) (by decide)]; simp [k29]
    have hm4 : sf2.mem ⊨ StkP c.sp { k1 with st := st' } ∗ (IoS c.g.vs 0 (p + L) c.R ∗ c.Fix) := hm3
    obtain ⟨g48, cg48, _⟩ := rd_c48 hm4
    refine Run.step hrun3 (fw hP 0x458 _) (ex_ldr64_sp 9#5 (by decide) 0x0000000000000048#64 hal cg48) ?_
    rw [pc4, g48]
    refine Run.step hrun3 (fw hP 0x45c _) (ex_add_shift 22#5 22#5 26#5 (by decide) (by decide) (by decide)
      .LSR 6) ?_
    rw [pc4]
    refine Run.step hrun3 (fw hP 0x460 _) (ex_add_shift0 23#5 27#5 23#5 (by decide) (by decide) (by decide)) ?_
    rw [pc4]
    refine Run.step hrun3 (fw hP 0x464 _) (ex_add_shift0 24#5 24#5 27#5 (by decide) (by decide) (by decide)) ?_
    rw [pc4]
    refine Run.step hrun3 (fw hP 0x468 _) (ex_add_shift0 28#5 19#5 27#5 (by decide) (by decide) (by decide)) ?_
    rw [pc4]
    refine Run.step hrun3 (fw hP 0x46c _) (ex_and_imm 26#5 26#5 (by decide) (by decide) 0x000000000000003f#64) ?_
    rw [pc4]
    generalize hG : upd _ 26#5 _ = G
    have G26 : G 26#5 = BitVec.ofNat 64 (stOf c.g.vs (i + 1) - (p + L)) := by
      rw [← hG]; simp only [upd_apply, BitVec.reduceEq, if_false, if_true, m26]; rw [and63 _ (by omega)]; congr 1; omega
    have G24 : G 24#5 = inAt c.g.vs i + BitVec.ofNat 64 (p + L - stOf c.g.vs i) := by
      rw [← hG]; simp only [upd_apply, BitVec.reduceEq, if_false, if_true, m24, m27]
      rw [inAt_eq c.g.vs i hiv, add_add_ofNat]; congr 2; omega
    have G28 : G 28#5 = outAt c.g.vs i + BitVec.ofNat 64 (p + L - stOf c.g.vs i) := by
      rw [← hG]; simp only [upd_apply, BitVec.reduceEq, if_false, if_true, m19, m27]
      rw [outAt_eq c.g.vs i hiv, add_add_ofNat]; congr 2; omega
    have G9 : G 9#5 = BitVec.ofNat 64 (kk - i) := by
      rw [← hG]; simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; first | rfl | exact f48
    have G25 : G 25#5 = c.iv + BitVec.ofNat 64 (24 * (i + 1)) := by
      rw [← hG]; simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; exact m25
    have G22 : G 22#5 = BitVec.ofNat 64 (1 + (p + L) / 64) := by
      rw [← hG]; simp only [upd_apply, BitVec.reduceEq, if_false, if_true, m22, m26]
      rw [lsr6 _ (by omega), ofNat_add_ofNat]; congr 1; omega
    have G23 : G 23#5 = BitVec.ofNat 64 (p + L) := by
      rw [← hG]; simp only [upd_apply, BitVec.reduceEq, if_false, if_true, m23, m27]
      rw [ofNat_add_ofNat]; congr 1; omega
    have G21 : G 21#5 = BitVec.ofNat 64 c.ad.length := by
      rw [← hG]; simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; exact m21
    have G29 : G 29#5 = fp := by
      rw [← hG]; simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; exact m29
    simp only [Nat.reduceAdd]
    refine Run.step hrun3 (fw hP 0x470 _) (ex_b 0x0000000000000008#64) ?_
    rw [show c.env.pl.base + BitVec.ofNat 64 0x470 + 0x0000000000000008#64 =
      c.env.pl.base + BitVec.ofNat 64 0x478 by rw [BitVec.add_assoc]; rfl]
    exact hd_478 c hE S hc kk hkk hend tl fp v0 B KH hrun3 { k1 with st := st' } hk2 i (p + L) hi (by omega)
      (by omega) (by omega) (by omega) (by omega) G26 G24 G28 G9 G25 G22 G23 G21 G29 f48 f20 f58 f40 hrep2
      (VK.trans hA2.vkept (VK.trans hA.vkept hv)) hm3

end

end ChachaPoly2GlueSealC

end
end

section
section
/-! # The main loop by induction on its measure, and the dispatch `0x3e0` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSealC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal ChachaPoly2GlueOpenC

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)} {Rep : PolyRep}

/-- The main loop head, for every bound on the measure. -/
theorem khead_all (c : Cx) (hE : EnvOk cpu c.env ex) (S : Sibs cpu c.env ex Rep) (hc : c.Ok)
    (kk : Nat) (hkk : kk < c.g.vs.length) (hend : stOf c.g.vs (kk + 1) = c.ct.length)
    (tl fp : BitVec 64) (v0 : BitVec 5 → BitVec 128) : ∀ B : Nat, KHead cpu ex Rep c kk tl fp v0 B := by
  intro B
  induction B with
  | zero => intro i p s1 r ps k m v _ hB _; omega
  | succ B ih =>
    intro i p s1 r ps k m v hrun hB H
    exact seg_head c hE S hc kk hkk hend tl fp v0 B ih hrun k i p (by omega) H

set_option maxHeartbeats 2000000 in
/-- `0x3e0`: the first iovec, then the direct path (`kk = 0`) or the main loop. -/
theorem seg_3e0 (c : Cx) (hE : EnvOk cpu c.env ex) (S : Sibs cpu c.env ex Rep) (hc : c.Ok)
    (kk : Nat) (hkk : kk < c.g.vs.length) (hend : stOf c.g.vs (kk + 1) = c.ct.length)
    (tl fp : BitVec 64) (v0 : BitVec 5 → BitVec 128)
    {s1 : State} (hrun : s1.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (k : Stk) (hk : k.Ok) (h8 : r 8#5 = 0#64 - BitVec.ofNat 64 kk)
    (h22 : r 22#5 = c.iv) (h25 : r 25#5 = tl) (h4 : r 4#5 = c.na)
    (h21 : r 21#5 = BitVec.ofNat 64 c.ad.length) (h29 : r 29#5 = fp)
    (c58 : k.c58 = c.ka) (hrep : Rep (c.sp + 0x70#64) k.st c.pk c.A) (hv : VK v v0)
    (hm : m ⊨ Mem c k 0) :
    Run cpu c.env.pl ex (mkS s1 (c.env.pl.base + BitVec.ofNat 64 0x3e0) r c.sp ps m v) (QF c tl fp v0) := by
  have hP := placeable hE
  have hal := hc.al
  have hnv := hc.nv
  have htot : c.ct.length < 2 ^ 38 - 64 := hc.tot
  have h0v : 0 < c.g.vs.length := by omega
  have hl0 := len_lt c hc 0 h0v
  have hs0 := stOf_succ c.g.vs 0 h0v
  rw [stOf_zero] at hs0
  have hle := stOf_mono c.g.vs (show 0 + 1 ≤ kk + 1 by omega)
  have hrep0 : Rep (c.sp + 0x70#64) k.st c.pk (c.A ++ c.R.take 0) := by
    rw [List.take_zero, List.append_nil]; exact hrep
  obtain ⟨ro, ri, rl, co, ci, cl⟩ := read_iov (rd_arrays hm).1 0 h0v (by omega)
  have a0 : r 22#5 + 0x0000000000000000#64 = c.iv + BitVec.ofNat 64 (24 * 0) := by rw [h22]
  have a8 : r 22#5 + 0x0000000000000000#64 + 8#64 = c.iv + BitVec.ofNat 64 (24 * 0 + 8) := by
    rw [h22, BitVec.add_zero]
  refine Run.step hrun (fw hP 0x3e0 _) (ex_ldp64_gpr 9#5 24#5 22#5 (by decide) (by decide) (by decide)
    0x0000000000000000#64 (by rw [a0]; exact co) (by rw [a8]; exact ci)) ?_
  rw [pc4, a8, a0, ro, ri]
  have a16 : (upd (upd r 9#5 c.g.vs[0].out) 24#5 c.g.vs[0].inp) 22#5 + 0x0000000000000010#64 =
      c.iv + BitVec.ofNat 64 (24 * 0 + 16) := by
    simp only [upd_apply, BitVec.reduceEq, if_false, h22]; (try rfl)
  refine Run.step hrun (fw hP 0x3e4 _) (ex_ldr64_gpr 26#5 22#5 (by decide) (by decide) 0x0000000000000010#64
    (by rw [a16]; exact cl)) ?_
  rw [pc4, a16, rl]
  have hm0 : m ⊨ StkP c.sp k ∗ (IoS c.g.vs 0 0 c.R ∗ c.Fix) := hm
  obtain ⟨_, _, w50⟩ := rd_c50 hm0
  refine Run.step hrun (fw hP 0x3e8 _) (ex_str64_sp 9#5 (by decide) 0x0000000000000050#64 hal w50) ?_
  rw [pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
  have hm1 := wr_c50 hm0 c.g.vs[0].out
  generalize hK1 : ({ k with c50 := c.g.vs[0].out } : Stk) = k1 at hm1
  generalize hM1 : m.write64 (c.sp + 0x50#64) c.g.vs[0].out = m1 at hm1 ⊢
  have hk1 : k1.Ok := by rw [← hK1]; exact hk
  have f50 : k1.c50 = c.g.vs[0].out := by rw [← hK1]
  have f58 : k1.c58 = c.ka := by rw [← hK1]; exact c58
  have fst : k1.st = k.st := by rw [← hK1]
  generalize hR : upd (upd (upd r 9#5 _) 24#5 _) 26#5 _ = R
  have Rk : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 24#5 → j ≠ 26#5 → R j = r j := by
    intro j a1 a2 a3; rw [← hR]; simp only [upd_apply, a1, a2, a3, if_false]
  have R24 : R 24#5 = c.g.vs[0].inp := by rw [← hR]; simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
  have R26 : R 26#5 = BitVec.ofNat 64 c.g.vs[0].x.length := by rw [← hR]; simp only [upd_apply, if_true]
  have R8 : R 8#5 = 0#64 - BitVec.ofNat 64 kk := by rw [Rk _ (by decide) (by decide) (by decide)]; exact h8
  have R22 : R 22#5 = c.iv := by rw [Rk _ (by decide) (by decide) (by decide)]; exact h22
  have R25 : R 25#5 = tl := by rw [Rk _ (by decide) (by decide) (by decide)]; exact h25
  have R4 : R 4#5 = c.na := by rw [Rk _ (by decide) (by decide) (by decide)]; exact h4
  have R21 : R 21#5 = BitVec.ofNat 64 c.ad.length := by rw [Rk _ (by decide) (by decide) (by decide)]; exact h21
  have R29 : R 29#5 = fp := by rw [Rk _ (by decide) (by decide) (by decide)]; exact h29
  refine Run.step hrun (fw hP 0x3ec _) (ex_cbz 8#5 (by decide) 0x0000000000000324#64) ?_
  by_cases hz : kk = 0
  · subst hz
    rw [if_pos (by rw [R8]; rfl)]
    rw [show c.env.pl.base + BitVec.ofNat 64 (0x3e0 + 4 + 4 + 4) + 0x0000000000000324#64 =
      c.env.pl.base + BitVec.ofNat 64 0x710 by rw [BitVec.add_assoc]; rfl]
    refine Run.step hrun (fw hP 0x710 _) (ex_mov_xzr 23#5 (by decide)) ?_
    rw [pc4]
    refine Run.step hrun (fw hP 0x714 _) (ex_movz32 22#5 (by decide) 0x0001#16) ?_
    rw [pc4]
    refine seg_direct c hE S hc hrun k1 hk1 tl fp v0 0 h0v hend 0 rfl (by rw [stOf_zero]) (Nat.zero_le _)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hv ?_ f58 (by rw [fst]; exact hrep0) hm1
    · simp only [upd_apply, BitVec.reduceEq, if_false]; rw [R24, stOf_zero]; simp
    · simp only [upd_apply, BitVec.reduceEq, if_false]; rw [R26]; congr 1; omega
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; (try rfl)
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; (try rfl)
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact R4
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact R21
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact R25
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact R29
    · rw [f50, stOf_zero]; simp
  · rw [if_neg (by rw [R8, neg_ofNat_eq_zero _ (by omega)]; exact hz), pc4]
    obtain ⟨_, _, w20⟩ := rd_c20 hm1
    refine Run.step hrun (fw hP 0x3f0 _) (ex_str64_sp 25#5 (by decide) 0x0000000000000020#64 hal w20) ?_
    rw [pc4, R25]
    have hm2 := wr_c20 hm1 tl
    refine Run.step hrun (fw hP 0x3f4 _) (ex_mov_xzr 23#5 (by decide)) ?_
    rw [pc4]
    refine Run.step hrun (fw hP 0x3f8 _) (ex_neg 9#5 8#5 (by decide) (by decide)) ?_
    rw [pc4]
    refine Run.step hrun (fw hP 0x3fc _) (ex_add_imm 25#5 22#5 (by decide) (by decide) 0x018#12) ?_
    rw [pc4]
    refine Run.step hrun (fw hP 0x400 _) (ex_movz32 22#5 (by decide) 0x0001#16) ?_
    rw [pc4]
    obtain ⟨_, _, w40⟩ := rd_c40 hm2
    refine Run.step hrun (fw hP 0x404 _) (ex_str64_sp 4#5 (by decide) 0x0000000000000040#64 hal w40) ?_
    rw [pc4]
    have e4 : (upd (upd (upd (upd R 23#5 0#64) 9#5 (0#64 - upd R 23#5 0#64 8#5)) 25#5
        (upd (upd R 23#5 0#64) 9#5 (0#64 - upd R 23#5 0#64 8#5) 22#5 + (0x018#12).zeroExtend 64)) 22#5
        ((((0x0001#16).zeroExtend 64).truncate 32).zeroExtend 64)) 4#5 = c.na := by
      simp only [upd_apply, BitVec.reduceEq, if_false]; exact R4
    rw [e4]
    have hm3 := wr_c40 hm2 c.na
    simp only [Nat.reduceAdd]
    refine Run.step hrun (fw hP 0x408 _) (ex_b 0x000000000000001c#64) ?_
    rw [show c.env.pl.base + BitVec.ofNat 64 0x408 + 0x000000000000001c#64 =
      c.env.pl.base + BitVec.ofNat 64 0x424 by rw [BitVec.add_assoc]; rfl]
    refine khead_all c hE S hc kk hkk hend tl fp v0 (c.ct.length - 0 + (kk - 0) + 1) 0 0 _ _ _
      { ({ k1 with c20 := tl } : Stk) with c40 := c.na } _ _ hrun
      (by omega) ⟨by omega, rfl, by rw [stOf_zero], Nat.zero_le _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl,
        f58, rfl, hk1, by rw [fst]; exact hrep0, hv, hm3⟩
    · simp only [upd_apply, BitVec.reduceEq, if_false]; rw [R24, inAt_eq c.g.vs 0 h0v, stOf_zero]; simp
    · simp only [upd_apply, BitVec.reduceEq, if_false]; rw [R26]; congr 1; omega
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; rw [R8]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; rw [R22]
      rw [show (0x018#12).zeroExtend 64 = BitVec.ofNat 64 (24 * (0 + 1)) from rfl]
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; (try rfl)
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; (try rfl)
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact R21
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact R29
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact R4
    · show k1.c50 = _
      rw [f50, outAt_eq c.g.vs 0 h0v, stOf_zero]; simp

end

end ChachaPoly2GlueSealC

end
end

section
section
/-! # The whole C path from `0x2c8` to `0x758`, for a context `c` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSealC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal ChachaPoly2GlueOpenC

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)} {Rep : PolyRep}

set_option maxHeartbeats 2000000 in
theorem cpath_run (c : Cx) (hE : EnvOk cpu c.env ex) (S : Sibs cpu c.env ex Rep) (hc : c.Ok)
    {s0 : State} (hrun : s0.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} (k : Stk) (hk : k.Ok) (h0 : r 0#5 = c.ka) (h22 : r 22#5 = c.iv)
    (h6 : r 6#5 = c.na) (h19 : r 19#5 = c.av) (h23 : (r 23#5).toNat = c.g.vs.length)
    (h20 : (r 20#5).toNat = c.g.as.length) (hm : m ⊨ Mem c k 0) :
    Run cpu c.env.pl ex (mkS s0 (c.env.pl.base + BitVec.ofNat 64 0x2c8) r c.sp ps m v)
      (QF c (r 25#5) (r 29#5) v) := by
  have hP := placeable hE
  have hnv := hc.nv
  refine seg_pro c hE S hc hrun k hk h0 h6 hm ?_
  intro s1 r1 ps1 m1 v1 k1 hr1 hk1 c58 hrep1 hcs hv1 hm1
  have e19 : r1 19#5 = c.av := by rw [hcs 19#5 (by decide) (by decide)]; simp [h19]
  have e20 : r1 20#5 = r 20#5 := by rw [hcs 20#5 (by decide) (by decide)]; simp
  have e22 : r1 22#5 = c.iv := by rw [hcs 22#5 (by decide) (by decide)]; simp [h22]
  have e23 : r1 23#5 = r 23#5 := by rw [hcs 23#5 (by decide) (by decide)]; simp
  have e24 : r1 24#5 = c.na := by rw [hcs 24#5 (by decide) (by decide)]; simp [h6]
  have e25 : r1 25#5 = r 25#5 := by rw [hcs 25#5 (by decide) (by decide)]; simp
  have e29 : r1 29#5 = r 29#5 := by rw [hcs 29#5 (by decide) (by decide)]; simp
  refine seg_aad c hE S hc hr1 k1 hk1 e19 (by rw [e20]; exact h20) e24 hrep1 hm1 ?_
  intro s2 r2 ps2 m2 v2 st2 hr2 hst2 hrep2 h21 h4 hO hv2 hm2
  have f22 : r2 22#5 = c.iv := by rw [hO 22#5 (by decide) (by decide) (by decide)]; exact e22
  have f23 : r2 23#5 = r 23#5 := by rw [hO 23#5 (by decide) (by decide) (by decide)]; exact e23
  have f25 : r2 25#5 = r 25#5 := by rw [hO 25#5 (by decide) (by decide) (by decide)]; exact e25
  have f29 : r2 29#5 = r 29#5 := by rw [hO 29#5 (by decide) (by decide) (by decide)]; exact e29
  have hk2 : Stk.Ok { k1 with st := st2 } := ⟨hst2, hk1.2.1, hk1.2.2⟩
  have hvv : VK v2 v := VK.trans hv2 hv1
  constructor
  · intro hz
    have hn0 : c.g.vs.length = 0 := by rw [e23] at hz; rw [← h23, hz]; rfl
    have hct : c.ct = [] := by
      have : c.g.vs = [] := List.eq_nil_of_length_eq_zero hn0
      show inputs c.g.vs = []
      rw [this]; rfl
    exact seg_empty c hE S hc hr2 { k1 with st := st2 } hk2 (r 25#5) (r 29#5) v hct hrep2 h21 f25 f29 hvv h4 c58
      hm2
  · intro hnz
    have hn : 0 < c.g.vs.length := by
      rw [e23] at hnz
      rcases Nat.eq_zero_or_pos c.g.vs.length with h | h
      · exfalso; apply hnz; apply BitVec.eq_of_toNat_eq; rw [h23, h]; rfl
      · exact h
    have h23n : r2 23#5 = BitVec.ofNat 64 c.g.vs.length := by
      rw [f23]; apply BitVec.eq_of_toNat_eq; rw [h23, tn64 _ (by omega)]
    refine Run.step hr2 (fw hP 0x384 _) (ex_movz32 8#5 (by decide) 0x0018#16) ?_
    rw [pc4]
    refine Run.step hr2 (fw hP 0x388 _) (ex_movn64 9#5 (by decide) 0x0007#16) ?_
    rw [pc4]
    refine Run.step hr2 (fw hP 0x38c _) (ex_madd 9#5 23#5 8#5 9#5 (by decide) (by decide) (by decide) (by decide)) ?_
    rw [pc4]
    refine Run.step hr2 (fw hP 0x390 _) (ex_movz32 8#5 (by decide) 0x0001#16) ?_
    rw [pc4]
    refine Run.step hr2 (fw hP 0x394 _) (ex_sub_shift0 8#5 8#5 23#5 (by decide) (by decide) (by decide)) ?_
    rw [pc4]
    generalize hR : upd _ 8#5 _ = R
    have Rk : ∀ j : BitVec 5, j ≠ 8#5 → j ≠ 9#5 → R j = r2 j := by
      intro j a1 a2; rw [← hR]; simp only [upd_apply, a1, a2, if_false]
    have R9 : R 9#5 = BitVec.ofNat 64 (24 * (c.g.vs.length - 1) + 16) := by
      rw [← hR]; simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h23n]
      rw [show ((((0x0018#16).zeroExtend 64).truncate 32).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 24 by decide,
        show (~~~((0x0007#16).zeroExtend 64) : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 8) by decide]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
      omega
    have R8 : R 8#5 = 0#64 - BitVec.ofNat 64 (c.g.vs.length - 1) := by
      rw [← hR]; simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h23n]
      rw [show ((((0x0001#16).zeroExtend 64).truncate 32).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 1 by decide]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have R22 : R 22#5 = c.iv := by rw [Rk _ (by decide) (by decide)]; exact f22
    have R21 : R 21#5 = BitVec.ofNat 64 c.ad.length := by rw [Rk _ (by decide) (by decide)]; exact h21
    have R25 : R 25#5 = r 25#5 := by rw [Rk _ (by decide) (by decide)]; exact f25
    have R29 : R 29#5 = r 29#5 := by rw [Rk _ (by decide) (by decide)]; exact f29
    have R4 : R 4#5 = c.na := by rw [Rk _ (by decide) (by decide)]; exact h4
    refine trimLoop c hE hc { k1 with st := st2 } 0 v2 R ?_ ?_ (c.g.vs.length - 1) (by omega) s2 R ps2 m2 hr2
      (fun t ht h => absurd h (by omega)) R22 R9 R8 (fun _ _ _ _ => rfl) hm2
    · intro s3 r3 ps3 m3 hr3 hct hO3 hm3
      exact seg_empty c hE S hc hr3 { k1 with st := st2 } hk2 (r 25#5) (r 29#5) v hct hrep2
        (by rw [hO3 _ (by decide) (by decide) (by decide)]; exact R21)
        (by rw [hO3 _ (by decide) (by decide) (by decide)]; exact R25)
        (by rw [hO3 _ (by decide) (by decide) (by decide)]; exact R29) hvv
        (by rw [hO3 _ (by decide) (by decide) (by decide)]; exact R4) c58 hm3
    · intro s3 r3 ps3 m3 kk hkk hr3 _ hend h8 hO3 hm3
      exact seg_3e0 c hE S hc kk hkk hend (r 25#5) (r 29#5) v hr3 { k1 with st := st2 } hk2 h8
        (by rw [hO3 _ (by decide) (by decide) (by decide)]; exact R22)
        (by rw [hO3 _ (by decide) (by decide) (by decide)]; exact R25)
        (by rw [hO3 _ (by decide) (by decide) (by decide)]; exact R4)
        (by rw [hO3 _ (by decide) (by decide) (by decide)]; exact R21)
        (by rw [hO3 _ (by decide) (by decide) (by decide)]; exact R29) c58 hrep2 hvv hm3

end

end ChachaPoly2GlueSealC

end
end

section
section
/-! # The entry memory of the C path: `sCPathPre' ∗ F` as `Mem c k 0` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSealC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal ChachaPoly2GlueOpenC

/-- The stack regions the C path owns, as the cells of some `Stk`. -/
theorem stk_of_regions {m : Memory} (sp : BitVec 64) {X : SepProp}
    (h : m ⊨ memRegion (sp + 0x20#64) 64 ∗ memRegion (sp + 0x70#64) 512 ∗ memRegion (sp + 0x2b0#64) 145 ∗ X) :
    ∃ k : Stk, k.Ok ∧ m ⊨ StkP sp k ∗ X := by
  obtain ⟨w1, h⟩ := peel (n := 56) h (sp + 0x28#64) (by rw [BitVec.add_assoc]; rfl) (by norm_num)
  have h := sat_swap h
  obtain ⟨w2, h⟩ := peel (n := 48) h (sp + 0x30#64) (by rw [BitVec.add_assoc]; rfl) (by norm_num)
  have h := sat_mv h
  obtain ⟨w3, h⟩ := peel (n := 40) h (sp + 0x38#64) (by rw [BitVec.add_assoc]; rfl) (by norm_num)
  have h := sat_mv h
  obtain ⟨w4, h⟩ := peel (n := 32) h (sp + 0x40#64) (by rw [BitVec.add_assoc]; rfl) (by norm_num)
  have h := sat_mv h
  obtain ⟨w5, h⟩ := peel (n := 24) h (sp + 0x48#64) (by rw [BitVec.add_assoc]; rfl) (by norm_num)
  have h := sat_mv h
  obtain ⟨w6, h⟩ := peel (n := 16) h (sp + 0x50#64) (by rw [BitVec.add_assoc]; rfl) (by norm_num)
  have h := sat_mv h
  obtain ⟨w7, h⟩ := peel (n := 8) h (sp + 0x58#64) (by rw [BitVec.add_assoc]; rfl) (by norm_num)
  have h := sat_mv h
  obtain ⟨w8, h⟩ := region8_cell h
  have h := sat_swap (sat_al h)
  obtain ⟨bst, lst, h⟩ := region_bytes (by norm_num) h
  have h := sat_swap (sat_al h)
  obtain ⟨w9, h⟩ := peel (n := 137) h (sp + 0x2b8#64) (by rw [BitVec.add_assoc]; rfl) (by norm_num)
  have h := sat_mv h
  obtain ⟨w10, h⟩ := peel (n := 129) h (sp + 0x2c0#64) (by rw [BitVec.add_assoc]; rfl) (by norm_num)
  have h := sat_mv h
  rw [show (129 : Nat) = 64 + 65 from rfl,
    mr_split (sp + 0x2c0#64) (sp + 0x300#64) 64 65 (by rw [BitVec.add_assoc]; rfl) (by norm_num)] at h
  have h := sat_left h
  obtain ⟨bob, lob, h⟩ := region_bytes (by norm_num) h
  have h := sat_mv h
  rw [show (65 : Nat) = 64 + 1 from rfl,
    mr_split (sp + 0x300#64) (sp + 0x340#64) 64 1 (by rw [BitVec.add_assoc]; rfl) (by norm_num)] at h
  have h := sat_left h
  obtain ⟨bib, lib, h⟩ := region_bytes (by norm_num) h
  have h := sat_mv h
  obtain ⟨bcn, lcn, h⟩ := region_bytes (by norm_num) h
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp lcn
  refine ⟨⟨w1, w2, w3, w4, w5, w6, w7, w8, bst, w9, w10, bob, bib, x⟩, ⟨lst, lob, lib⟩, ?_⟩
  unfold StkP
  dsimp only
  exact Satisfies.of_eq h (by ac_rfl)

/-- The array lengths, from the owned count byte. -/
theorem nv_of_mem {m : Memory} {c : Cx} {k : Stk} {p : Nat} (h : m ⊨ Mem c k p) :
    24 * c.g.vs.length < 2 ^ 64 ∧ 16 * c.g.as.length < 2 ^ 64 := by
  unfold Mem Cx.Fix arraysPre at h
  rw [StkP_cnt_eq] at h
  have h1 : m ⊨ bytesIn c.g.roI c.iv (c.g.vs.flatMap (·.iovecBytes)) ∗ (((c.sp + 0x340#64) ↦ₛ [k.cnt]) ∗
      (StkP_cnt c.sp k ∗ IoS c.g.vs 0 p c.R ∗ bytesIn c.roK c.ka c.key ∗ bytesIn c.roN c.na c.g.nonce ∗
        bytesIn c.g.roA c.av (c.g.as.flatMap (·.ivecBytes)) ∗ aadPost c.g.as ∗
        memRegion (c.sp - BitVec.ofNat 64 4256) 4256 ∗ Lent c.env.pl ∗ c.Oth)) :=
    Satisfies.of_eq h (by ac_rfl)
  have h2 : m ⊨ bytesIn c.g.roA c.av (c.g.as.flatMap (·.ivecBytes)) ∗ (((c.sp + 0x340#64) ↦ₛ [k.cnt]) ∗
      (StkP_cnt c.sp k ∗ IoS c.g.vs 0 p c.R ∗ bytesIn c.roK c.ka c.key ∗ bytesIn c.roN c.na c.g.nonce ∗
        bytesIn c.g.roI c.iv (c.g.vs.flatMap (·.iovecBytes)) ∗ aadPost c.g.as ∗
        memRegion (c.sp - BitVec.ofNat 64 4256) 4256 ∗ Lent c.env.pl ∗ c.Oth)) :=
    Satisfies.of_eq h (by ac_rfl)
  have l1 := len_lt_of_byte (G := SepProp.emp) (by rw [emp_sepConj]; exact h1)
  have l2 := len_lt_of_byte (G := SepProp.emp) (by rw [emp_sepConj]; exact h2)
  rw [chunk_length' (fun v : IoBuf => v.iovecBytes) 24 iovecBytes_length'] at l1
  rw [chunk_length' (fun a : AadChunk => a.ivecBytes) 16 ivecBytes_length'] at l2
  exact ⟨l1, l2⟩

/-- The context of the C path for the entry state `s`. -/
def mkCx (env : LibEnv) (key : List (BitVec 8)) (roK : Bool) (g : VecG) (roN : Bool) (s : State)
    (lenp tagp : BitVec 64) (F : SepProp) : Cx :=
  ⟨env, key, roK, g, roN, s.sp, s.readReg64 .x0, s.readReg64 .x6, s.readReg64 .x22, s.readReg64 .x19,
    lenp, tagp, F⟩

theorem low_eq (sp : BitVec 64) : memRegion (sp - BitVec.ofNat 64 4256) (4256 + 0x60) =
    memRegion (sp - BitVec.ofNat 64 4256) 4256 ∗ memRegion sp 0x20 ∗ memRegion (sp + 0x20#64) 64 := by
  rw [show 4256 + 0x60 = 4256 + (0x20 + 64) from rfl,
    mr_split (sp - BitVec.ofNat 64 4256) sp 4256 (0x20 + 64) (by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := sp.isLt; omega) (by norm_num),
    mr_split sp (sp + 0x20#64) 0x20 64 rfl (by norm_num)]

theorem high_eq (sp : BitVec 64) : memRegion (sp + 0x70#64) 0x2f0 =
    memRegion (sp + 0x70#64) 512 ∗ memRegion (sp + 0x270#64) 64 ∗ memRegion (sp + 0x2b0#64) 145 ∗
      memRegion (sp + 0x341#64) 31 := by
  rw [show (0x2f0 : Nat) = 512 + (64 + (145 + 31)) from rfl,
    mr_split (sp + 0x70#64) (sp + 0x270#64) 512 (64 + (145 + 31)) (by rw [BitVec.add_assoc]; rfl) (by norm_num),
    mr_split (sp + 0x270#64) (sp + 0x2b0#64) 64 (145 + 31) (by rw [BitVec.add_assoc]; rfl) (by norm_num),
    mr_split (sp + 0x2b0#64) (sp + 0x341#64) 145 31 (by rw [BitVec.add_assoc]; rfl) (by norm_num)]

/-- The entry memory. -/
theorem entry_mem {env : LibEnv} {key : List (BitVec 8)} {roK : Bool} {g : VecG} {s0 s : State}
    {rs : List (BitVec 64 × Nat)} {lenp tagp : BitVec 64} {F : SepProp} {m : Memory} (roN : Bool)
    (hnat : g.nonceAt = .own roN) (hna : ∀ v ∈ g.vs, v.NoAlias) (hown : ∀ a ∈ g.as, a.at_ ≠ .inside)
    (h : m ⊨ sCPathPre' env key roK g s0 rs s lenp tagp ∗ F) :
    (∀ v ∈ g.vs, Good v) ∧ ∃ k : Stk, k.Ok ∧ m ⊨ Mem (mkCx env key roK g roN s lenp tagp F) k 0 := by
  unfold sCPathPre' at h
  rw [aadPre_eq s0 _ g.as hown, hnat] at h
  have h1 : m ⊨ iovecsPre g.vs ∗ (bytesIn roK (s.readReg64 .x0) key ∗
      arraysPre g.roI g.roA (s.readReg64 .x22) (s.readReg64 .x19) g.vs g.as ∗ aadPost g.as ∗
      bytesIn roN (s.readReg64 .x6) g.nonce ∗
      memRegion (s.sp - BitVec.ofNat 64 4256) (4256 + 0x60) ∗ ((s.sp + 0x60#64) ↦ₛ leN 8 lenp.toNat) ∗
      ((s.sp + 0x68#64) ↦ₛ leN 8 tagp.toNat) ∗
      memRegion (s.sp + 0x70#64) 0x2f0 ∗ Lent env.pl ∗ F) :=
    Satisfies.of_eq h (by simp only [argPre]; ac_rfl)
  obtain ⟨hg, h2⟩ := IoS_of_pre (chacha20Encrypt key 1#32 g.nonce (inputs g.vs)) g.vs 0 hna h1
  rw [low_eq, high_eq] at h2
  have h3 : m ⊨ memRegion (s.sp + 0x20#64) 64 ∗ memRegion (s.sp + 0x70#64) 512 ∗
      memRegion (s.sp + 0x2b0#64) 145 ∗ (IoS g.vs 0 0 (chacha20Encrypt key 1#32 g.nonce (inputs g.vs)) ∗
      (mkCx env key roK g roN s lenp tagp F).Fix) := by
    unfold Cx.Fix Cx.Oth
    dsimp only [mkCx]
    exact Satisfies.of_eq h2 (by ac_rfl)
  obtain ⟨k, hk, h4⟩ := stk_of_regions s.sp h3
  exact ⟨fun v hv => (hg v hv).1, k, hk, h4⟩

end ChachaPoly2GlueSealC

end
end

section
section
/-! # `sealvCPath'`: the statement of `ChachaPoly2GlueSeal.sealvCPath`, with `sCPathPre'`/`sCPathPost'` (copies of
`sCPathPre`/`sCPathPost`, definitionally equal) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSealC

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPolyKseal ChachaPoly2GlueOpenC

/-- The C path of `chacha20_poly1305_sealv`, from offset `0x2c8` to offset `0x758`. -/
theorem sealvCPath'
    (hc : internalOkAll "CRYPTO_chacha_20" (fun _ _ => chacha20Spec (fr "CRYPTO_chacha_20")))
    (hp : ∃ Rep : PolyRep,
      internalOkAll "CRYPTO_poly1305_init" (fun _ _ => polyInitSpec 0 Rep) ∧
      internalOkAll "CRYPTO_poly1305_update" (fun _ _ => polyUpdateSpec (fr "CRYPTO_poly1305_update") Rep) ∧
      internalOkAll "CRYPTO_poly1305_finish" (fun _ _ => polyFinishSpec (fr "CRYPTO_poly1305_finish") Rep))
    {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)} (hE : EnvOk cpu env ex)
    (key : List (BitVec 8)) (roK : Bool) (g : VecG) (s0 : State) (rs : List (BitVec 64 × Nat))
    (s : State) (lenp tagp : BitVec 64) (F : SepProp)
    (hpc : s.pc = env.pl.base + BitVec.ofNat 64 0x2c8) (hrun : s.status = .Running)
    (hal : s.sp &&& 0b1111#64 = 0#64)
    (hkey : key.length = 32) (hnl : g.nonce.length = 12) (hna : ∀ v ∈ g.vs, v.NoAlias)
    (hsz : g.Sized) (htot : (inputs g.vs).length < 2 ^ 38 - 64) (hown : ¬ g.AnyInside)
    (hcp : 2 < g.vs.length ∨ 1 < g.as.length)
    (hx23 : (s.readReg64 .x23).toNat = g.vs.length) (hx20 : (s.readReg64 .x20).toNat = g.as.length)
    (hmem : s.mem ⊨ sCPathPre' env key roK g s0 rs s lenp tagp ∗ F)
    (hCL : (P env.pl ex).CodeLoaded s.mem) :
    Reach cpu (P env.pl ex) s fun sf =>
      sf.status = .Running ∧ sf.pc = env.pl.base + BitVec.ofNat 64 0x758 ∧ sf.sp = s.sp ∧
      sf.regs.regs 25#5 = s.regs.regs 25#5 ∧ sf.regs.regs 29#5 = s.regs.regs 29#5 ∧
      (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
        (sf.vregs.regs k).truncate 64 = (s.vregs.regs k).truncate 64) ∧
      ∃ rest : List (BitVec 8), rest.length = 48 ∧
        sf.mem ⊨ sCPathPost' env key roK g s lenp tagp rest ∗ F := by
  obtain ⟨Rep, hi, hu, hf⟩ := hp
  have S : Sibs cpu env ex Rep := sibs_of hc hi hu hf hE
  have hnI : g.nonceAt ≠ .inside := fun e => hown (Or.inl e)
  have hoA : ∀ a ∈ g.as, a.at_ ≠ .inside := fun a ha e => hown (Or.inr ⟨a, ha, e⟩)
  obtain ⟨roN, hnat⟩ : ∃ roN, g.nonceAt = .own roN := by
    cases e : g.nonceAt with
    | own ro => exact ⟨ro, rfl⟩
    | inside => exact absurd e hnI
  obtain ⟨hg, k, hk, hm⟩ := entry_mem roN hnat hna hoA hmem
  have hnv := nv_of_mem hm
  have hcok : (mkCx env key roK g roN s lenp tagp F).Ok :=
    ⟨hg, hkey, hnl, htot, hnv.1, hnv.2, hsz.2, hal, hoA, hnat⟩
  have hR := cpath_run (mkCx env key roK g roN s lenp tagp F) hE S hcok hrun (r := s.regs.regs)
    (ps := s.pstate) (v := s.vregs.regs) k hk (readGpr_eq s 0#5 (by decide)).symm
    (readGpr_eq s 22#5 (by decide)).symm (readGpr_eq s 6#5 (by decide)).symm
    (readGpr_eq s 19#5 (by decide)).symm
    (by rw [← readGpr_eq s 23#5 (by decide)]; exact hx23) (by rw [← readGpr_eq s 20#5 (by decide)]; exact hx20) hm
  have e : mkS s ((mkCx env key roK g roN s lenp tagp F).env.pl.base + BitVec.ofNat 64 0x2c8) s.regs.regs
      (mkCx env key roK g roN s lenp tagp F).sp s.pstate s.mem s.vregs.regs = s := by
    rw [show (mkCx env key roK g roN s lenp tagp F).env.pl.base + BitVec.ofNat 64 0x2c8 = s.pc from hpc.symm]
    rfl
  rw [e] at hR
  refine Reach.mono (hR hCL) ?_
  intro sf ⟨q1, q2, q3, q4, q5, q6, rest, hl, hmf⟩
  exact ⟨q1, q2, q3, q4, q5, q6, rest, hl, hmf⟩

end ChachaPoly2GlueSealC

end
end

section
section
/-! # The C path of `chacha20_poly1305_sealv` (stub)

`chacha20_poly1305_sealv` (text offset `0xe8`) takes the assembly kernel for at most two iovecs and at
most one AAD chunk; otherwise it runs its C path, from offset `0x2c8` (`0x2107c8`) to the common tail
at offset `0x758` (`0x210c58`): `CRYPTO_chacha_20` makes the Poly1305 key in the 32 bytes at
`sp + 0x300` (the key pointer saved at `sp + 0x58`), `CRYPTO_poly1305_init` sets up the state at
`sp + 0x70`, the AAD chunks are absorbed and padded (`calc_tag_pre`), the iovecs are encrypted block
by block with `CRYPTO_chacha_20` (counter from 1) and the ciphertext absorbed, through the 64-byte
gather buffers at `sp + 0x2c0` / `sp + 0x300` for the pieces that straddle iovecs
(`ForEachBlockRange<64>`, scattering with `memmove`), and `calc_tag_post` (`0x210c94`) absorbs the
padding and the two lengths and writes the 16-byte tag to `sp + 0x270`. The path's code is not
contiguous: the assembly path's blocks `0x358`–`0x380`, `0x610`–`0x674` lie inside `0x2c8`–`0x758`.

`sealvCPath` states that run, from the state `s` the code reaches at `0x2c8` (after the prologue, the
three checks, `mov x22, x1; mov x23, x2` and `stp x5, x3, [sp, #0x60]`), for the resources the function
owns there:

* registers: `x0` the key, `x6` the nonce, `x19` the AAD array, `x20` the number of AAD chunks, `x22`
  the iovec array, `x23` the number of iovecs, `x25` the tag length (kept for the tail); `sp` 16-byte
  aligned;
* the key, both arrays, the iovecs (each input on its own: the glue admits an input inside another
  iovec's output only with two iovecs and the assembly path), the AAD chunks and the nonce (none of
  them inside written memory: the glue admits that only with one AAD chunk, the assembly path), the
  library's lent data;
* the stack: `4256` bytes below `sp` (the deepest callee frame: `calc_tag_post`'s 64 bytes and
  `CRYPTO_poly1305_update`'s 4192), the frame's `[sp, sp + 0x60)`, the two cells at `sp + 0x60`
  (`out_tag_len`) and `sp + 0x68` (`out_tag`), stored before the C path, and `[sp + 0x70, sp + 0x360)`.

It reaches offset `0x758` with `sp`, `x25` (the tag length) and `x29` (the frame pointer the epilogue
restores `sp` from) as on entry, the low halves of `v8`–`v15` kept, the iovecs' outputs holding the
ciphertext `chacha20Encrypt key 1 nonce (inputs vs)` cut like the inputs, RFC 8439's tag over the AAD
and that ciphertext in the first 16 of the 64 bytes at `sp + 0x270`, the two cells kept, and
everything else given back. The bounds checks `bl abort` (`0x790`) on this path are never reached. -/

set_option autoImplicit false

namespace ChachaPoly2GlueSeal

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2Fw

/-- What the C path owns on entry (besides the frame `F`), for the state `s` at offset `0x2c8`;
`rs` the regions of the entry's `aadPre` / `argPre` (immaterial: nothing lies inside). -/
def sCPathPre (env : LibEnv) (key : List (BitVec 8)) (roK : Bool) (g : VecG) (s0 : State)
    (rs : List (BitVec 64 × Nat)) (s : State) (lenp tagp : BitVec 64) : SepProp :=
  bytesIn roK (s.readReg64 .x0) key ∗
    arraysPre g.roI g.roA (s.readReg64 .x22) (s.readReg64 .x19) g.vs g.as ∗
    iovecsPre g.vs ∗ aadPre s0 rs g.as ∗ argPre g.nonceAt s0 rs (s.readReg64 .x6) g.nonce ∗
    memRegion (s.sp - BitVec.ofNat 64 4256) (4256 + 0x60) ∗
    ((s.sp + 0x60#64) ↦ₛ leN 8 lenp.toNat) ∗ ((s.sp + 0x68#64) ↦ₛ leN 8 tagp.toNat) ∗
    memRegion (s.sp + 0x70#64) 0x2f0 ∗ Lent env.pl

/-- What the C path gives back at offset `0x758`, from the entry state `s`. -/
def sCPathPost (env : LibEnv) (key : List (BitVec 8)) (roK : Bool) (g : VecG) (s : State)
    (lenp tagp : BitVec 64) (rest : List (BitVec 8)) : SepProp :=
  bytesIn roK (s.readReg64 .x0) key ∗
    arraysPre g.roI g.roA (s.readReg64 .x22) (s.readReg64 .x19) g.vs g.as ∗
    iovecsPost g.vs (cutLike g.vs (chacha20Encrypt key 1#32 g.nonce (inputs g.vs))) ∗
    aadPost g.as ∗ argPost g.nonceAt (s.readReg64 .x6) g.nonce ∗
    memRegion (s.sp - BitVec.ofNat 64 4256) (4256 + 0x60) ∗
    ((s.sp + 0x60#64) ↦ₛ leN 8 lenp.toNat) ∗ ((s.sp + 0x68#64) ↦ₛ leN 8 tagp.toNat) ∗
    memRegion (s.sp + 0x70#64) 0x200 ∗
    ((s.sp + 0x270#64) ↦ₛ (aeadTag key g.nonce (aadOf g.as)
      (chacha20Encrypt key 1#32 g.nonce (inputs g.vs)) ++ rest)) ∗
    memRegion (s.sp + 0x2b0#64) 0xb0 ∗ Lent env.pl

/-- The C path of `chacha20_poly1305_sealv`, from offset `0x2c8` to offset `0x758`. -/
theorem sealvCPath
    (hc : internalOkAll "CRYPTO_chacha_20" (fun _ _ => chacha20Spec (fr "CRYPTO_chacha_20")))
    (hp : ∃ Rep : PolyRep,
      internalOkAll "CRYPTO_poly1305_init" (fun _ _ => polyInitSpec 0 Rep) ∧
      internalOkAll "CRYPTO_poly1305_update" (fun _ _ => polyUpdateSpec (fr "CRYPTO_poly1305_update") Rep) ∧
      internalOkAll "CRYPTO_poly1305_finish" (fun _ _ => polyFinishSpec (fr "CRYPTO_poly1305_finish") Rep))
    {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)} (hE : EnvOk cpu env ex)
    (key : List (BitVec 8)) (roK : Bool) (g : VecG) (s0 : State) (rs : List (BitVec 64 × Nat))
    (s : State) (lenp tagp : BitVec 64) (F : SepProp)
    (hpc : s.pc = env.pl.base + BitVec.ofNat 64 0x2c8) (hrun : s.status = .Running)
    (hal : s.sp &&& 0b1111#64 = 0#64)
    (hkey : key.length = 32) (hnl : g.nonce.length = 12) (hna : ∀ v ∈ g.vs, v.NoAlias)
    (hsz : g.Sized) (htot : (inputs g.vs).length < 2 ^ 38 - 64) (hown : ¬ g.AnyInside)
    (hcp : 2 < g.vs.length ∨ 1 < g.as.length)
    (hx23 : (s.readReg64 .x23).toNat = g.vs.length) (hx20 : (s.readReg64 .x20).toNat = g.as.length)
    (hmem : s.mem ⊨ sCPathPre env key roK g s0 rs s lenp tagp ∗ F)
    (hCL : (P env.pl ex).CodeLoaded s.mem) :
    Reach cpu (P env.pl ex) s fun sf =>
      sf.status = .Running ∧ sf.pc = env.pl.base + BitVec.ofNat 64 0x758 ∧ sf.sp = s.sp ∧
      sf.regs.regs 25#5 = s.regs.regs 25#5 ∧ sf.regs.regs 29#5 = s.regs.regs 29#5 ∧
      (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
        (sf.vregs.regs k).truncate 64 = (s.vregs.regs k).truncate 64) ∧
      ∃ rest : List (BitVec 8), rest.length = 48 ∧
        sf.mem ⊨ sCPathPost env key roK g s lenp tagp rest ∗ F := by
  exact ChachaPoly2GlueSealC.sealvCPath' hc hp hE key roK g s0 rs s lenp tagp F hpc hrun hal hkey hnl hna hsz htot hown hcp hx23 hx20 hmem hCL

end ChachaPoly2GlueSeal

end
end

section
section
/-! # The two cells (`stp x5, x3, [sp, #0x60]`) and the C path (`0x2c8`, the stub), then the tail -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSeal

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPoly2GlueOpen.W

/-- Everything but the saves once `out_tag_len` and `out_tag` are in the cells at `sp + 0x60`. -/
def SRest2 (env : LibEnv) (key : List (BitVec 8)) (roK : Bool) (tl : Nat) (g : VecG) (R : SepProp)
    (s0 : State) (av : BitVec 64) (d : Nat) : SepProp :=
  Junk s0.sp (sp1Of s0.sp) d ∗ memRegion (sp1Of s0.sp - BitVec.ofNat 64 4256) 4256 ∗
    memRegion (sp1Of s0.sp) 0x60 ∗ ((sp1Of s0.sp + 0x60#64) ↦ₛ leN 8 (s0.readReg64 .x5).toNat) ∗
    ((sp1Of s0.sp + 0x68#64) ↦ₛ leN 8 (s0.readReg64 .x3).toNat) ∗
    memRegion (sp1Of s0.sp + 0x70#64) 0x2f0 ∗
    SBody key roK tl g s0 av ∗ libState repC env g.q ∗ Lent env.pl ∗ R

/-- `stp x5, x3, [sp, #0x60]`. -/
theorem cells_write {m : Memory} {fp : BitVec 64} {rr : BitVec 5 → BitVec 64} {env : LibEnv}
    {key : List (BitVec 8)} {roK : Bool} {tl : Nat} {g : VecG} {R : SepProp} {s0 : State}
    {av : BitVec 64} {d : Nat} (h : m ⊨ Saves fp rr ∗ SRest env key roK tl g R s0 av d) :
    m.canWrite (sp1Of s0.sp + 0x60#64) 8 = true ∧ m.canWrite (sp1Of s0.sp + 0x60#64 + 8#64) 8 = true ∧
      (m.write64 (sp1Of s0.sp + 0x60#64) (s0.readReg64 .x5)).write64 (sp1Of s0.sp + 0x60#64 + 8#64)
        (s0.readReg64 .x3) ⊨ Saves fp rr ∗ SRest2 env key roK tl g R s0 av d := by
  unfold SRest at h
  rw [loc_eq] at h
  have e68 : sp1Of s0.sp + 0x60#64 + 8#64 = sp1Of s0.sp + 0x68#64 := by bv_omega
  rw [e68]
  have h1 : m ⊨ memRegion (sp1Of s0.sp + 0x60#64) 8 ∗ (memRegion (sp1Of s0.sp + 0x68#64) 8 ∗
      (Saves fp rr ∗ Junk s0.sp (sp1Of s0.sp) d ∗ memRegion (sp1Of s0.sp - BitVec.ofNat 64 4256) 4256 ∗
        memRegion (sp1Of s0.sp) 0x60 ∗ memRegion (sp1Of s0.sp + 0x70#64) 0x2f0 ∗
        SBody key roK tl g s0 av ∗ libState repC env g.q ∗ Lent env.pl ∗ R)) :=
    Satisfies.of_eq h (by ac_rfl)
  obtain ⟨w1, h2⟩ := region8_cell h1
  have h3 := Satisfies.of_eq h2 (by rw [sepConj_left_comm])
  obtain ⟨w2, h4⟩ := region8_cell h3
  have h5 := Satisfies.of_eq h4 (by rw [sepConj_left_comm])
  obtain ⟨c1, c2, h6⟩ := two_write h5 (s0.readReg64 .x5) (s0.readReg64 .x3)
  refine ⟨c1, c2, ?_⟩
  rw [cell_bytes, cell_bytes] at h6
  unfold SRest2
  exact Satisfies.of_eq h6 (by ac_rfl)

theorem iovAt_not (g : VecG) (s0 : State) (h : g.in2Inside = false) : g.iovecsPreAt s0 = iovecsPre g.vs := by
  unfold VecG.iovecsPreAt
  rcases g.vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, vs⟩⟩⟩ <;> simp [h]

theorem iovPostAt_not (g : VecG) (ys : List (List (BitVec 8))) (h : g.in2Inside = false) :
    g.iovecsPostAt ys = iovecsPost g.vs ys := by
  unfold VecG.iovecsPostAt
  rcases g.vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, vs⟩⟩⟩ <;> rcases ys with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, ys⟩⟩⟩ <;>
    simp [h]

theorem low_merge (sp : BitVec 64) :
    memRegion (sp - BitVec.ofNat 64 4256) (4256 + 0x60) =
      memRegion (sp - BitVec.ofNat 64 4256) 160 ∗ memRegion (sp - BitVec.ofNat 64 4096) 4096 ∗
        memRegion sp 0x60 := by
  rw [memRegion_eq _ _ _ (by norm_num), low160]
  rw [show sp - BitVec.ofNat 64 4256 + BitVec.ofNat 64 4256 = sp by bv_omega, sepConj_assoc]

/-- The C path from `0x2c8` (the stub) when no input lies inside another iovec's output, then the
tail. -/
theorem scPathRun (S : SSibs) {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    {key : List (BitVec 8)} {roK : Bool} {tl : Nat} {g : VecG} {R : SepProp} {s0 : State}
    {av : BitVec 64} {d : Nat} (C : SCtx cpu env ex key tl g s0 av d)
    {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (h0 : r 0#5 = s0.readReg64 .x0) (h6 : r 6#5 = s0.readReg64 .x6) (h19 : r 19#5 = av)
    (h20 : (r 20#5).toNat = g.as.length) (h22 : r 22#5 = s0.readReg64 .x1)
    (h23 : (r 23#5).toNat = g.vs.length)
    (h25 : r 25#5 = BitVec.ofNat 64 tl) (h29 : r 29#5 = s0.sp + 0xffffffffffffffa0#64)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hnl : g.nonce.length = 12) (hroom : tl ≤ g.tagBuf.length)
    (htot : (inputs g.vs).length < 2 ^ 38 - 64) (hown : ¬ g.AnyInside) (hi2 : g.in2Inside = false)
    (hcp : 2 < g.vs.length ∨ 1 < g.as.length)
    (hm : m ⊨ Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ SRest2 env key roK tl g R s0 av d) :
    Run cpu env.pl ex (mkS s0 (env.pl.base + BitVec.ofNat 64 0x2c8) r (sp1Of s0.sp) ps m v)
      (SGoal cpu env (key, roK, tl, g) R s0) := by
  refine Run.seq (fun hCL => sealvCPath S.hc S.hp C.hE key roK g s0 (sRs g s0)
    (mkS s0 (env.pl.base + BitVec.ofNat 64 0x2c8) r (sp1Of s0.sp) ps m v) (s0.readReg64 .x5)
    (s0.readReg64 .x3)
    (Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ Junk s0.sp (sp1Of s0.sp) d ∗
      wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 tl] ∗
      (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗ (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗ libState repC env g.q ∗ R)
    rfl C.run C.al1 C.pre.1 hnl C.pre.2.2.2.1 C.pre.2.2.2.2.2.1 htot hown hcp
    (by simp only [mkS_readGpr, BitVec.reduceEq, if_false]; exact h23)
    (by simp only [mkS_readGpr, BitVec.reduceEq, if_false]; exact h20) ?_ hCL) ?_
  · simp only [sCPathPre, mkS_readGpr, mkS_sp, mkS_mem, BitVec.reduceEq, if_false, h0, h6, h19, h22,
      low_merge]
    unfold SRest2 SBody at hm
    rw [iovAt_not g s0 hi2, low160] at hm
    exact Satisfies.of_eq hm (by ac_rfl)
  intro sf hM
  obtain ⟨hrun', hpc', hsp', h25', h29', hv', rest, hrest, hmem'⟩ := hM
  have e : mkS sf (env.pl.base + BitVec.ofNat 64 0x758) sf.regs.regs (sp1Of s0.sp) sf.pstate sf.mem
      sf.vregs.regs = sf := by
    rw [← hpc', show sp1Of s0.sp = sf.sp from hsp'.symm]; rfl
  rw [← e]
  refine stail C hrun' (by rw [h25']; exact h25) (by rw [h29']; exact h29)
    (fun k a b => by rw [hv' k a b]; exact hv k a b) hroom (serr_none hroom hnl htot) rest hrest ?_
  simp only [sCPathPost, mkS_readGpr, mkS_sp, BitVec.reduceEq, if_false, h0, h6, h19, h22,
    low_merge] at hmem'
  unfold TailRest SUPost
  rw [iovPostAt_not g _ hi2]
  exact Satisfies.of_eq hmem' (by ac_rfl)

/-- The C path from `0x2c8`. -/
theorem scPath (S : SSibs) {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    {key : List (BitVec 8)} {roK : Bool} {tl : Nat} {g : VecG} {R : SepProp} {s0 : State}
    {av : BitVec 64} {d : Nat} (C : SCtx cpu env ex key tl g s0 av d)
    {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (h0 : r 0#5 = s0.readReg64 .x0) (h6 : r 6#5 = s0.readReg64 .x6) (h19 : r 19#5 = av)
    (h20 : (r 20#5).toNat = g.as.length) (h22 : r 22#5 = s0.readReg64 .x1)
    (h23 : (r 23#5).toNat = g.vs.length)
    (h25 : r 25#5 = BitVec.ofNat 64 tl) (h29 : r 29#5 = s0.sp + 0xffffffffffffffa0#64)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hnl : g.nonce.length = 12) (hroom : tl ≤ g.tagBuf.length)
    (htot : (inputs g.vs).length < 2 ^ 38 - 64)
    (hcp : 2 < g.vs.length ∨ 1 < g.as.length)
    (hm : m ⊨ Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ SRest2 env key roK tl g R s0 av d) :
    Run cpu env.pl ex (mkS s0 (env.pl.base + BitVec.ofNat 64 0x2c8) r (sp1Of s0.sp) ps m v)
      (SGoal cpu env (key, roK, tl, g) R s0) := by
  have hshape := C.pre.2.2.2.2.1
  have hown : ¬ g.AnyInside := by
    intro ha
    have := hshape.1 (Or.inl ha)
    omega
  cases hi : g.in2Inside
  · exact scPathRun S C h0 h6 h19 h20 h22 h23 h25 h29 hv hnl hroom htot hown hi hcp hm
  · -- second edition: `in2Inside` asks one AAD chunk (`SealInsideShape`), so this is the asm path
    have hvs := hshape.2 hi
    have has := (hshape.1 (Or.inr hi)).1
    omega

end ChachaPoly2GlueSeal

end
end

section
section
/-! # The sum of the iovec lengths (`0x860`–`0x880`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpen

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen.W

theorem iov_len_slice (vs : List IoBuf) (k : Nat) (hk : k < vs.length) :
    ((vs.flatMap (·.iovecBytes)).drop (16 + 24 * k)).take 8 = leN 8 vs[k].x.length := by
  have hc := chunk_slice (fun v : IoBuf => v.iovecBytes) 24 iovecBytes_length vs k hk
  rw [show 16 + 24 * k = 24 * k + 16 by omega, ← List.drop_drop]
  generalize (vs.flatMap (·.iovecBytes)).drop (24 * k) = l at hc ⊢
  have e : ((l.take 24).drop 16).take 8 = (l.drop 16).take 8 := by
    simp [List.drop_take, List.take_take]
  rw [← e, hc]
  simp only [IoBuf.iovecBytes, List.append_assoc]
  rw [show (16 : Nat) = 8 + 8 from rfl, ← List.drop_drop, List.drop_left' (leN8_length _),
    List.drop_left' (leN8_length _), List.take_of_length_le (by rw [leN8_length])]

theorem inputs_take_succ (vs : List IoBuf) (k : Nat) (hk : k < vs.length) :
    (inputs (vs.take (k + 1))).length = (inputs (vs.take k)).length + vs[k].x.length := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
  simp only [inputs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append]

theorem len_le_inputs (vs : List IoBuf) (k : Nat) (hk : k < vs.length) :
    vs[k].x.length ≤ (inputs vs).length := by
  have := inputs_take_succ vs k hk
  have h2 : (inputs (vs.take (k + 1))).length ≤ (inputs vs).length := by
    conv_rhs => rw [← List.take_append_drop (k + 1) vs]
    simp only [inputs, List.flatMap_append, List.length_append]
    omega
  omega

theorem ofNat_sub24 (j : Nat) (hj : 1 ≤ j) (h : 24 * j < 2 ^ 64) :
    BitVec.ofNat 64 (24 * j) - (0x18#12).zeroExtend 64 = BitVec.ofNat 64 (24 * (j - 1)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have e : ((0x18#12).zeroExtend 64 : BitVec 64).toNat = 24 := rfl
  rw [e]
  omega

theorem ofNat_add24 (k : Nat) :
    BitVec.ofNat 64 (16 + 24 * k) + (0x18#12).zeroExtend 64 = BitVec.ofNat 64 (16 + 24 * (k + 1)) := by
  rw [show (0x18#12).zeroExtend 64 = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add]
  congr 1

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

end

end ChachaPoly2GlueOpen

end
end

section
section
/-! # The sum of the iovec lengths (`0x144`–`0x160`): `ldr x11, [x10], #0x18` (post-index) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSeal

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPoly2GlueOpen.W

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

theorem sloopHead (hP : bsslAeadLib.Placeable pl) {sb : State} (hrun : sb.status = .Running)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {m : Memory} {vr : BitVec 5 → BitVec 128}
    {Q : State → Prop} (vs : List IoBuf) (hrd : Readable m (r 1#5) (vs.flatMap (·.iovecBytes)))
    (h24 : 24 * vs.length < 2 ^ 64) (hsz : (inputs vs).length < 2 ^ 64)
    (K : ∀ (r' : BitVec 5 → BitVec 64) (ps' : PState),
      (∀ k : BitVec 5, k ≠ 8#5 → k ≠ 9#5 → k ≠ 10#5 → k ≠ 11#5 → r' k = r k) →
      r' 8#5 = BitVec.ofNat 64 (inputs vs).length →
      Run cpu pl ex (mkS sb (pl.base + BitVec.ofNat 64 0x164) r' sp ps' m vr) Q) :
    ∀ (j k : Nat), k + j = vs.length → 0 < j → ∀ (r' : BitVec 5 → BitVec 64) (ps' : PState),
      (∀ i : BitVec 5, i ≠ 8#5 → i ≠ 9#5 → i ≠ 10#5 → i ≠ 11#5 → r' i = r i) →
      r' 9#5 = BitVec.ofNat 64 (24 * j) → r' 10#5 = r 1#5 + BitVec.ofNat 64 (16 + 24 * k) →
      r' 8#5 = BitVec.ofNat 64 (inputs (vs.take k)).length →
      Run cpu pl ex (mkS sb (pl.base + BitVec.ofNat 64 0x154) r' sp ps' m vr) Q := by
  have hflat := chunk_length (fun v : IoBuf => v.iovecBytes) 24 iovecBytes_length vs
  intro j
  induction j with
  | zero => intro k _ h; omega
  | succ j ih =>
    intro k hkj _ r' ps' hr h9 h10 h8
    have hk : k < vs.length := by omega
    have hcr : m.canRead (r' 10#5) 8 = true := by
      rw [h10]; exact canRead_slice hrd (16 + 24 * k) 8 (by rw [hflat]; omega)
    have hval : m.read64 (r' 10#5) = BitVec.ofNat 64 vs[k].x.length := by
      rw [h10]
      refine read64_leN hrd (16 + 24 * k) _ (by rw [hflat]; omega) ?_
      rw [iov_len_slice vs k hk, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (lt_of_le_of_lt (len_le_inputs vs k hk) hsz)]
    refine Run.step hrun (sfw hP 0x154 _) (ex_ldr64_post 11#5 10#5 (by decide) (by decide) 0x18#64 hcr) ?_
    rw [pc4, hval]
    refine Run.step hrun (sfw hP 0x158 _) (ex_subs_imm 9#5 9#5 (by decide) (by decide) 0x18#12) ?_
    rw [pc4]
    refine Run.step hrun (sfw hP 0x15c _) (ex_add_shift0 8#5 11#5 8#5 (by decide) (by decide) (by decide)) ?_
    rw [pc4]
    refine Run.step hrun (sfw hP 0x160 (.bCond .NE 0xfffffffffffffff4#64)) (ex_bcond _ _) ?_
    simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h9, h8]
    rw [ne_cmp, ofNat_sub24 (j + 1) (by omega) (by omega)]
    have hsum : BitVec.ofNat 64 vs[k].x.length + BitVec.ofNat 64 (inputs (vs.take k)).length =
        BitVec.ofNat 64 (inputs (vs.take (k + 1))).length := by
      rw [inputs_take_succ vs k hk, ← BitVec.ofNat_add, Nat.add_comm]
    rw [hsum]
    have h10' : r' 10#5 + 0x18#64 = r 1#5 + BitVec.ofNat 64 (16 + 24 * (k + 1)) := by
      rw [h10, BitVec.add_assoc, ← ofNat_add24]; rfl
    by_cases hj : j = 0
    · subst hj
      have e : BitVec.ofNat 64 (24 * (0 + 1)) = (0x18#12).zeroExtend 64 := rfl
      rw [e]
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
      rw [pc4]
      refine K _ _ (fun i a b c d => ?_) ?_
      · simp only [upd_apply, a, b, c, d, if_false]; exact hr i a b c d
      · simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
        rw [show k + 1 = vs.length by omega, List.take_length]
    · have hne : BitVec.ofNat 64 (24 * (j + 1)) ≠ (0x18#12).zeroExtend 64 := by
        intro h
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        have e : ((0x18#12).zeroExtend 64 : BitVec 64).toNat = 24 := rfl
        omega
      simp only [hne, decide_true, if_true, ne_eq, not_false_eq_true]
      rw [show pl.base + BitVec.ofNat 64 0x160 + 0xfffffffffffffff4#64 = pl.base + BitVec.ofNat 64 0x154 by
        rw [BitVec.add_assoc]; rfl]
      refine ih (k + 1) (by omega) (by omega) _ _ (fun i a b c d => ?_) ?_ ?_ ?_
      · simp only [upd_apply, a, b, c, d, if_false]; exact hr i a b c d
      · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; rfl
      · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; exact h10'
      · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]

theorem ssumLoop (hP : bsslAeadLib.Placeable pl) {sb : State} (hrun : sb.status = .Running)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory} {vr : BitVec 5 → BitVec 128}
    {Q : State → Prop} (vs : List IoBuf) (hrd : Readable m (r 1#5) (vs.flatMap (·.iovecBytes)))
    (hn : (r 2#5).toNat = vs.length) (hpos : 0 < vs.length) (h24 : 24 * vs.length < 2 ^ 64)
    (hsz : (inputs vs).length < 2 ^ 64)
    (K : ∀ (r' : BitVec 5 → BitVec 64) (ps' : PState),
      (∀ k : BitVec 5, k ≠ 8#5 → k ≠ 9#5 → k ≠ 10#5 → k ≠ 11#5 → r' k = r k) →
      r' 8#5 = BitVec.ofNat 64 (inputs vs).length →
      Run cpu pl ex (mkS sb (pl.base + BitVec.ofNat 64 0x164) r' sp ps' m vr) Q) :
    Run cpu pl ex (mkS sb (pl.base + BitVec.ofNat 64 0x144) r sp ps m vr) Q := by
  refine Run.step hrun (sfw hP 0x144 _) (ex_add_shift 9#5 2#5 2#5 (by decide) (by decide) (by decide) .LSL 1) ?_
  rw [pc4]
  refine Run.step hrun (sfw hP 0x148 _) (ex_mov_xzr 8#5 (by decide)) ?_
  rw [pc4]
  refine Run.step hrun (sfw hP 0x14c _) (ex_add_imm 10#5 1#5 (by decide) (by decide) 0x10#12) ?_
  rw [pc4]
  refine Run.step hrun (sfw hP 0x150 _) (ex_lsl3 9#5 9#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine sloopHead hP hrun vs hrd h24 hsz K vs.length 0 (by omega) hpos _ _ (fun i a b c d => ?_) ?_ ?_ ?_
  · simp only [upd_apply, a, b, c, if_false]
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
    apply BitVec.eq_of_toNat_eq
    simp only [shift64, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, hn,
      Nat.shiftLeft_eq]
    have : vs.length < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt (show vs.length * 2 ^ (1 % 64) < 2 ^ 64 by norm_num; omega),
      Nat.mod_eq_of_lt (show vs.length + vs.length * 2 ^ (1 % 64) < 2 ^ 64 by norm_num; omega)]
    norm_num
    omega
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; rfl
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; rfl

end

end ChachaPoly2GlueSeal

end
end

section
section
/-! # ChaCha20 of a concatenation: the second iovec's keystream continues the first's

`chacha20Encrypt key 1 nonce (x0 ++ x1) = chacha20Encrypt key 1 nonce x0 ++ extraCt …`: with
`c = 1 + len0 / 64` and `off = len0 % 64`, the extra input is `chacha20Encrypt key c nonce x1` when
`off = 0`, and otherwise its first `64 - off` bytes are XORed with bytes `off ..` of the block at `c`
and the rest is `chacha20Encrypt key (c + 1) nonce`. -/

set_option autoImplicit false

namespace ChachaPoly2GlueSeal

open ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen

/-- The extra ciphertext for `q` full blocks and `off` more bytes before it. -/
def extraCt' (key nonce : List (BitVec 8)) (q off : Nat) (x1 : List (BitVec 8)) : List (BitVec 8) :=
  if off = 0 then chacha20Encrypt key (1#32 + BitVec.ofNat 32 q) nonce x1
  else xorBytes (x1.take (64 - off)) ((chacha20Block key (1#32 + BitVec.ofNat 32 q) nonce).drop off) ++
    chacha20Encrypt key (1#32 + BitVec.ofNat 32 q + 1#32) nonce (x1.drop (64 - off))

/-- What the code writes to the second iovec's output for the first input's length `n0`. -/
def extraCt (key nonce : List (BitVec 8)) (n0 : Nat) (x1 : List (BitVec 8)) : List (BitVec 8) :=
  extraCt' key nonce (n0 / 64) (n0 % 64) x1

theorem chacha_append_blocks (key nonce : List (BitVec 8)) :
    ∀ (q : Nat) (c : BitVec 32) (x y : List (BitVec 8)), x.length = 64 * q →
      chacha20Encrypt key c nonce (x ++ y) =
        chacha20Encrypt key c nonce x ++ chacha20Encrypt key (c + BitVec.ofNat 32 q) nonce y
  | 0, c, x, y, hx => by
    have : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [chacha20Encrypt_nil']
  | q + 1, c, x, y, hx => by
    have hne : x ≠ [] := by intro h; subst h; simp at hx
    have hne' : x ++ y ≠ [] := by simp [hne]
    rw [chacha20Encrypt_cons_block' key c nonce _ hne', chacha20Encrypt_cons_block' key c nonce _ hne,
      List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      chacha_append_blocks key nonce q (c + 1#32) (x.drop 64) y (by simp; omega), List.append_assoc]
    congr 3
    bv_omega

theorem xorBytes_append (a b ks : List (BitVec 8)) (h : a.length ≤ ks.length) :
    xorBytes (a ++ b) ks = xorBytes a ks ++ xorBytes b (ks.drop a.length) := by
  induction a generalizing ks with
  | nil => simp [xorBytes]
  | cons x a ih =>
    rcases ks with _ | ⟨k, ks⟩
    · simp at h
    · simp only [xorBytes, List.cons_append, List.zipWith_cons_cons, List.length_cons,
        List.drop_succ_cons] at ih ⊢
      rw [ih ks (by simp at h; omega)]

theorem chacha_short (key nonce : List (BitVec 8)) (c : BitVec 32) (x : List (BitVec 8))
    (hx : x.length ≤ 64) : chacha20Encrypt key c nonce x = xorBytes x (chacha20Block key c nonce) := by
  by_cases h : x = []
  · subst h; simp [chacha20Encrypt_nil', xorBytes]
  · rw [chacha20Encrypt_cons_block' key c nonce x h, List.take_of_length_le hx,
      List.drop_eq_nil_of_le hx, chacha20Encrypt_nil', List.append_nil]

theorem split_aux (key nonce full part x1 : List (BitVec 8)) (q : Nat) (hft : full.length = 64 * q)
    (hp : part.length < 64) :
    chacha20Encrypt key 1#32 nonce (full ++ part ++ x1) =
      chacha20Encrypt key 1#32 nonce (full ++ part) ++ extraCt' key nonce q part.length x1 := by
  rw [List.append_assoc, chacha_append_blocks key nonce q 1#32 full _ hft,
    chacha_append_blocks key nonce q 1#32 full part hft, List.append_assoc]
  congr 1
  unfold extraCt'
  generalize 1#32 + BitVec.ofNat 32 q = c
  by_cases h : part = []
  · subst h; simp [chacha20Encrypt_nil']
  · have h0 : part.length ≠ 0 := by simpa using h
    rw [if_neg h0]
    have hne : part ++ x1 ≠ [] := by simp [h]
    rw [chacha20Encrypt_cons_block' key c nonce _ hne, chacha_short key nonce c part (by omega),
      List.take_append, List.take_of_length_le (by omega),
      xorBytes_append _ _ _ (by rw [chacha20Block_length']; omega), List.append_assoc,
      List.drop_append]
    have hd : part.drop 64 = [] := List.drop_eq_nil_of_le (by omega)
    rw [hd, List.nil_append]

theorem chacha_split (key nonce x0 x1 : List (BitVec 8)) :
    chacha20Encrypt key 1#32 nonce (x0 ++ x1) =
      chacha20Encrypt key 1#32 nonce x0 ++ extraCt key nonce x0.length x1 := by
  have h := split_aux key nonce (x0.take (64 * (x0.length / 64))) (x0.drop (64 * (x0.length / 64))) x1
    (x0.length / 64) (by simp only [List.length_take]; omega) (by simp only [List.length_drop]; omega)
  rw [List.take_append_drop] at h
  rw [h]
  unfold extraCt
  congr 2
  simp only [List.length_drop]
  omega

end ChachaPoly2GlueSeal

end
end

section
section
/-! # The kernel call of the assembly path (`0x668`–`0x670`): `add x5, sp, #0x270`,
`bl chacha20_poly1305_seal`, `b` to the tail -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSeal

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPoly2GlueOpen.W

theorem rng_below_nat (sp1 sp0 : BitVec 64) (d j k : Nat) (hd : d ≤ 48) (hj : j ≤ 4256) (hk : k ≤ j + 912)
    (hR : (sp0 - BitVec.ofNat 64 5264).toNat + 5264 ≤ 2 ^ 48) (hsp : sp1 + BitVec.ofNat 64 (960 + d) = sp0) :
    (sp1 - BitVec.ofNat 64 j).toNat + k ≤ 2 ^ 48 := by
  subst hsp
  have h1 := sp1.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at hR ⊢
  rw [Nat.mod_eq_of_lt (show 960 + d < 2^64 by omega)] at hR
  rw [Nat.mod_eq_of_lt (show j < 2^64 by omega)]
  omega

theorem rng_above_nat (sp1 sp0 : BitVec 64) (d j k : Nat) (hd : d ≤ 48) (hk : j + k ≤ 912)
    (hR : (sp0 - BitVec.ofNat 64 5264).toNat + 5264 ≤ 2 ^ 48) (hsp : sp1 + BitVec.ofNat 64 (960 + d) = sp0) :
    (sp1 + BitVec.ofNat 64 j).toNat + k ≤ 2 ^ 48 := by
  subst hsp
  have h1 := sp1.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at hR ⊢
  rw [Nat.mod_eq_of_lt (show 960 + d < 2^64 by omega)] at hR
  rw [Nat.mod_eq_of_lt (show j < 2^64 by omega)]
  omega

theorem srng_below {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    {key : List (BitVec 8)} {tl : Nat} {g : VecG} {s0 : State} {av : BitVec 64} {d : Nat}
    (C : SCtx cpu env ex key tl g s0 av d) (j k : Nat) (hj : j ≤ 4256) (hk : k ≤ j + 912) :
    UserSpace.Range (sp1Of s0.sp - BitVec.ofNat 64 j) k :=
  rng_below_nat (sp1Of s0.sp) s0.sp d j k C.hd hj hk C.rng.1 C.sp1

theorem srng_above {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    {key : List (BitVec 8)} {tl : Nat} {g : VecG} {s0 : State} {av : BitVec 64} {d : Nat}
    (C : SCtx cpu env ex key tl g s0 av d) (j k : Nat) (hk : j + k ≤ 912) :
    UserSpace.Range (sp1Of s0.sp + BitVec.ofNat 64 j) k :=
  rng_above_nat (sp1Of s0.sp) s0.sp d j k C.hd hk C.rng.1 C.sp1

/-- What the tail needs besides the data block and the kernel's frame. -/
def KNeed (env : LibEnv) (key : List (BitVec 8)) (roK : Bool) (tl : Nat) (g : VecG) (R : SepProp)
    (s0 : State) (av : BitVec 64) (d : Nat) : SepProp :=
  ((sp1Of s0.sp + 0x60#64) ↦ₛ leN 8 (s0.readReg64 .x5).toNat) ∗
    ((sp1Of s0.sp + 0x68#64) ↦ₛ leN 8 (s0.readReg64 .x3).toNat) ∗
    (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗ (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗
    memRegion (sp1Of s0.sp - BitVec.ofNat 64 4096) 4016 ∗
    Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗
    Junk s0.sp (sp1Of s0.sp) d ∗ memRegion (sp1Of s0.sp - BitVec.ofNat 64 4256) 160 ∗
    memRegion (sp1Of s0.sp) 0x60 ∗ memRegion (sp1Of s0.sp + 0x70#64) 0x200 ∗
    memRegion (sp1Of s0.sp + 0x2b0#64) 0xb0 ∗ SUPost key roK tl g s0 av ∗
    g.iovecsPostAt (cutLike g.vs (chacha20Encrypt key 1#32 g.nonce (inputs g.vs))) ∗
    libState repC env g.q ∗ R

theorem low80 (sp1 : BitVec 64) :
    memRegion (sp1 - BitVec.ofNat 64 4096) 4096 =
      memRegion (sp1 - BitVec.ofNat 64 4096) 4016 ∗ memRegion (sp1 - BitVec.ofNat 64 80) 80 :=
  mr_split _ _ 4016 80 4096 rfl (by norm_num) (by bv_omega)

/-- The data block of the kernel. -/
abbrev kdata (key nonce : List (BitVec 8)) (exPtr : BitVec 64) (ex : List (BitVec 8)) : List (BitVec 8) :=
  key ++ zeros 4 ++ nonce ++ leN 8 exPtr.toNat ++ leN 8 ex.length

theorem kdata_len {key nonce : List (BitVec 8)} (hk : key.length = 32) (hn : nonce.length = 12)
    (exPtr : BitVec 64) (ex : List (BitVec 8)) : (kdata key nonce exPtr ex).length = 64 := by
  simp [kdata, zeros, hk, hn, leN8_length]

/-- `add x5, sp, #0x270; bl chacha20_poly1305_seal; b` to the tail, from `0x668`. -/
theorem sk668 (S : SSibs) {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    {key : List (BitVec 8)} {roK : Bool} {tl : Nat} {g : VecG} {R : SepProp} {s0 : State}
    {av : BitVec 64} {d : Nat} (C : SCtx cpu env ex key tl g s0 av d)
    {sb : State} (hrun : sb.status = .Running)
    {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {io : IoBuf} {adAt : ArgAt} {ad xe : List (BitVec 8)} {roE : Bool} {exPtr : BitVec 64} {Z : SepProp}
    (hna : io.NoAlias) (hxo : io.x.length ≤ io.o.length) (h2 : (r 2#5).toNat = io.x.length)
    (h4 : (r 4#5).toNat = ad.length) (htot : io.x.length + xe.length < 2 ^ 38 - 64)
    (h1 : io.inp = r 1#5) (h0 : io.out = r 0#5)
    (hBio : Bnd io.pre) (hBad : ∀ ro, adAt = .own ro → 0 < ad.length → UserSpace.Range (r 3#5) ad.length)
    (hBex : 0 < xe.length → UserSpace.Range exPtr xe.length)
    (h25 : r 25#5 = BitVec.ofNat 64 tl) (h29 : r 29#5 = s0.sp + 0xffffffffffffffa0#64)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hroom : tl ≤ g.tagBuf.length)
    (hcode : sealErrChacha g.tagBuf.length tl g.nonce.length (inputs g.vs).length = none)
    (htag : aeadTag key g.nonce ad (chacha20Encrypt key 1#32 g.nonce io.x ++ xe) = sTag key g)
    (hm : m ⊨ ((sp1Of s0.sp + 0x270#64) ↦ₛ kdata key g.nonce exPtr xe) ∗
      memRegion (sp1Of s0.sp - BitVec.ofNat 64 80) 80 ∗ io.pre ∗
      argPre adAt (mkS sb (env.pl.base + BitVec.ofNat 64 12224)
        (upd (upd r 5#5 (sp1Of s0.sp + 0x270#64)) 30#5 (env.pl.base + BitVec.ofNat 64 0x66c + 4#64))
        (sp1Of s0.sp) ps m v) [(io.out, io.o.length)] (r 3#5) ad ∗ bytesIn roE exPtr xe ∗ Lent env.pl ∗ Z)
    (hZ : io.post (chacha20Encrypt key 1#32 g.nonce io.x ++ io.o.drop io.x.length) ∗
      argPost adAt (r 3#5) ad ∗ bytesIn roE exPtr xe ∗ Z ⊢ KNeed env key roK tl g R s0 av d) :
    Run cpu env.pl ex (mkS sb (env.pl.base + BitVec.ofNat 64 0x668) r (sp1Of s0.sp) ps m v)
      (SGoal cpu env (key, roK, tl, g) R s0) := by
  have hP := placeable C.hE
  obtain ⟨hkey, htl1, htl16, hna', hshape, hsz, hx2, hx4, hlc, hx7⟩ := C.pre
  have hnl : g.nonce.length = 12 := by
    unfold sealErrChacha at hcode
    by_contra h
    rw [if_neg (by omega), if_pos h] at hcode
    cases hcode
  have hR80 : UserSpace.Range (sp1Of s0.sp - BitVec.ofNat 64 80) 80 := srng_below C 80 80 (by omega) (by omega)
  have hR64 : UserSpace.Range (sp1Of s0.sp + 0x270#64) 64 := srng_above C 0x270 64 (by omega)
  refine Run.step hrun (sfw hP 0x668 _) (ex_add_gpr_sp 5#5 (by decide) 0x270#12) ?_
  rw [pc4, show (0x270#12).zeroExtend 64 = (0x270#64 : BitVec 64) from rfl]
  have hOk := ok_at S.hk (off := 12224) (by decide +kernel) C.hE
  refine Run.call _ ⟨io, adAt, roE, key, g.nonce, ad, xe, exPtr⟩ hOk (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (pc := env.pl.base + BitVec.ofNat 64 0x66c) Z
    hrun (sf_kernel hP) C.al1 ?_ ?_
  · simp only [UserSpace.Spec.within, withData, kernelSealSpec, fr_seal, frame, stackFrame, KernelPre,
      KernelG.outRegion, mkS_readGpr, mkS_sp, upd_apply, BitVec.reduceEq, if_false, if_true]
    have hd64 := kdata_len hkey hnl exPtr xe
    refine within_pre (Bnd_sep (Bnd_pure_sep fun _ => Bnd_sep hBio (Bnd_sep (bnd_arg _ _ _ hBad)
      (Bnd_sep (Bnd_bytes' _ _ fun _ => by rw [hd64]; exact hR64)
        (Bnd_sep (Bnd_bytesIn' _ _ _ hBex) (Bnd_memRegion' _ _ fun _ => hR80))))) C.rng.2.2.2.2.2.2.1) ?_
    rw [sepConj_assoc, sepConj_assoc, sat_pure_sep]
    refine ⟨⟨hna, hkey, hnl, hxo, h2, h4, htot, h1, h0⟩, ?_⟩
    unfold Lent at hm
    simp only [kdata, List.append_assoc] at hm
    exact Satisfies.of_eq hm (by ac_rfl)
  · intro sf hA hsf
    simp only [UserSpace.Spec.within, withData, kernelSealSpec, fr_seal, frame, stackFrame, KernelPre,
      KernelG.outRegion, mkS_readGpr, mkS_sp, upd_apply, BitVec.reduceEq, if_false, if_true] at hsf
    obtain ⟨rest, hr⟩ := ex_post hsf
    rw [sepConj_assoc, sat_pure_sep] at hr
    obtain ⟨hrest, hr⟩ := hr
    refine Run.ofAfter hA ?_
    rw [pc4]
    refine Run.step hA.running (sfw hP 0x670 (.b 0xe8#64)) (ex_b _) ?_
    rw [show env.pl.base + BitVec.ofNat 64 (0x66c + 4) + 0xe8#64 = env.pl.base + BitVec.ofNat 64 0x758 by
      rw [BitVec.add_assoc]; rfl]
    rw [htag] at hr
    have h2 : sf.mem ⊨ (io.post (chacha20Encrypt key 1#32 g.nonce io.x ++ io.o.drop io.x.length) ∗
        argPost adAt (r 3#5) ad ∗ bytesIn roE exPtr xe ∗ Z) ∗
        (((sp1Of s0.sp + 0x270#64) ↦ₛ (sTag key g ++ rest)) ∗
          memRegion (sp1Of s0.sp - BitVec.ofNat 64 80) 80 ∗ (roData env.pl ∗ weakGot env.pl)) :=
      Satisfies.of_eq hr (by ac_rfl)
    have h3 := sat_sep_mono h2 hZ
    refine stail C hA.running ?_ ?_ (fun k a b => by rw [hA.vkept k a b]; exact hv k a b) hroom hcode
      rest hrest ?_
    · rw [hA.kept 25#5 (by decide) (by decide)]
      simp only [upd_apply, BitVec.reduceEq, if_false]; exact h25
    · rw [hA.kept 29#5 (by decide) (by decide)]
      simp only [upd_apply, BitVec.reduceEq, if_false]; exact h29
    · rw [low80]
      unfold KNeed at h3
      unfold TailRest Lent
      exact Satisfies.of_eq h3 (by ac_rfl)

end ChachaPoly2GlueSeal

end
end

section
section
/-! # An argument read inside two owned regions

With one iovec the seal admits the nonce and the AAD inside the iovec's output or `out_tag`. Two
regions owned separately are disjoint, so a contiguous argument lying in their union lies in one of
them, or straddles their common boundary when one ends where the other starts. -/

set_option autoImplicit false

namespace ChachaPoly2GlueSeal

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen

theorem bytes_disjoint {m : Memory} {a b : BitVec 64} {A B : List (BitVec 8)} {F : SepProp}
    (hm : m ⊨ (a ↦ₛ A) ∗ (b ↦ₛ B) ∗ F) :
    ∀ i, i < A.length → ∀ j, j < B.length → a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j := by
  obtain ⟨h, hh, -⟩ := SepProp.satisfies_iff.mp hm
  obtain ⟨h1, h23, hd, rfl, h1A, h23h⟩ := SepProp.holds_sepConj_iff.mp hh
  obtain ⟨h2, h3, -, rfl, h2B, -⟩ := SepProp.holds_sepConj_iff.mp h23h
  intro i hi j hj heq
  have p1 := Arm64.bytes_phys h1A i hi
  have p2 := Arm64.bytes_phys h2B j hj
  have n := Heap.rw_phys_right_none hd p1
  rw [heq] at n
  simp [Heap.union, p2] at n

theorem inR_iff {a x : BitVec 64} {L : Nat} (h : a.toNat + L ≤ 2 ^ 64) :
    InRegion a L x ↔ a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + L := by
  unfold InRegion
  rw [BitVec.toNat_sub]
  have := a.isLt; have := x.isLt
  constructor
  · intro hx
    by_cases hc : a.toNat ≤ x.toNat
    · rw [show 2 ^ 64 - a.toNat + x.toNat = (x.toNat - a.toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hx
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hx
      omega
  · intro ⟨h1, h2⟩
    rw [show 2 ^ 64 - a.toNat + x.toNat = (x.toNat - a.toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega

theorem ivt (P : Nat → Prop) [DecidablePred P] (i : Nat) (hi : ¬ P i) :
    ∀ j, i < j → P j → ∃ k, i ≤ k ∧ k < j ∧ ¬ P k ∧ P (k + 1)
  | 0, hij, _ => absurd hij (Nat.not_lt_zero _)
  | j + 1, hij, hj => by
    by_cases hPj : P j
    · have hne : i ≠ j := fun h => hi (h ▸ hPj)
      obtain ⟨k, h1, h2, h3, h4⟩ := ivt P i hi j (by omega) hPj
      exact ⟨k, h1, by omega, h3, h4⟩
    · exact ⟨j, by omega, by omega, hPj, hj⟩

theorem toNat_add_ofNat {p : BitVec 64} {i : Nat} (h : p.toNat + i < 2 ^ 64) :
    (p + BitVec.ofNat 64 i).toNat = p.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt h]

/-- No wrap: a contiguous run of bytes each below `2^48`. -/
theorem no_wrap {p : BitVec 64} {n : Nat} (hn : n < 2 ^ 64)
    (h : ∀ i, i < n → (p + BitVec.ofNat 64 i).toNat < 2 ^ 48) (i : Nat) (hi : i < n) :
    p.toNat + i < 2 ^ 48 := by
  have h0 := h 0 (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  by_contra hc
  by_cases hw : p.toNat + i < 2 ^ 64
  · have := h i hi
    rw [toNat_add_ofNat hw] at this
    omega
  · -- some index hits `2^64 - 1`
    have hk : 2 ^ 64 - 1 - p.toNat < n := by omega
    have := h _ hk
    rw [toNat_add_ofNat (by omega)] at this
    omega

theorem readable_append {m : Memory} {a : BitVec 64} {A B : List (BitVec 8)} (hA : Readable m a A)
    (hB : Readable m (a + BitVec.ofNat 64 A.length) B) : Readable m a (A ++ B) := by
  intro j hj
  by_cases h : j < A.length
  · rw [List.getElem_append_left h]; exact hA j h
  · rw [List.getElem_append_right (by omega)]
    have := hB (j - A.length) (by simp at hj; omega)
    rw [add_add_ofNat, show A.length + (j - A.length) = j by omega] at this
    exact this

/-- A contiguous argument read inside two separately owned regions: inside one of them, or across
their common boundary. -/
theorem two_region {m : Memory} {a b p : BitVec 64} {A B bs : List (BitVec 8)} {F : SepProp} {s : State}
    (hm : m ⊨ (a ↦ₛ A) ∗ (b ↦ₛ B) ∗ F)
    (hRI : ReadInside s p bs [(a, A.length), (b, B.length)])
    (hRa : 0 < A.length → UserSpace.Range a A.length) (hRb : 0 < B.length → UserSpace.Range b B.length)
    (hn : bs.length < 2 ^ 64) :
    ReadInside s p bs [(a, A.length)] ∨ ReadInside s p bs [(b, B.length)] ∨
      (b = a + BitVec.ofNat 64 A.length ∧ ReadInside s p bs [(a, (A ++ B).length)]) ∨
      (a = b + BitVec.ofNat 64 B.length ∧ ¬ ReadInside s p bs [(a, A.length)] ∧
        ¬ ReadInside s p bs [(b, B.length)] ∧ ReadInside s p bs [(b, (B ++ A).length)]) := by
  have hdis := bytes_disjoint hm
  -- each byte lies in `A` or in `B`
  have hin : ∀ i, i < bs.length →
      InRegion a A.length (p + BitVec.ofNat 64 i) ∨ InRegion b B.length (p + BitVec.ofNat 64 i) := by
    intro i hi
    obtain ⟨r, hr, hx⟩ := hRI.2 i hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Or.inl hx
    · exact Or.inr hx
  -- intervals as naturals
  have iA : ∀ x : BitVec 64, InRegion a A.length x → a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + A.length ∧
      a.toNat + A.length ≤ 2 ^ 48 := by
    intro x hx
    have hpos : 0 < A.length := by unfold InRegion at hx; omega
    have hR := hRa hpos
    unfold UserSpace.Range at hR
    have := (inR_iff (x := x) (by omega)).1 hx
    exact ⟨this.1, this.2, hR⟩
  have iB : ∀ x : BitVec 64, InRegion b B.length x → b.toNat ≤ x.toNat ∧ x.toNat < b.toNat + B.length ∧
      b.toNat + B.length ≤ 2 ^ 48 := by
    intro x hx
    have hpos : 0 < B.length := by unfold InRegion at hx; omega
    have hR := hRb hpos
    unfold UserSpace.Range at hR
    have := (inR_iff (x := x) (by omega)).1 hx
    exact ⟨this.1, this.2, hR⟩
  have hlow : ∀ i, i < bs.length → (p + BitVec.ofNat 64 i).toNat < 2 ^ 48 := by
    intro i hi
    rcases hin i hi with h | h
    · have := iA _ h; omega
    · have := iB _ h; omega
  have hnw := no_wrap hn hlow
  have hx : ∀ i, i < bs.length → (p + BitVec.ofNat 64 i).toNat = p.toNat + i := by
    intro i hi; have := hnw i hi; exact toNat_add_ofNat (by omega)
  -- disjoint as naturals
  have hdisN : ∀ y : Nat, ¬ (a.toNat ≤ y ∧ y < a.toNat + A.length ∧ b.toNat ≤ y ∧ y < b.toNat + B.length) := by
    intro y ⟨h1, h2, h3, h4⟩
    have hra := hRa (by omega); have hrb := hRb (by omega)
    unfold UserSpace.Range at hra hrb
    apply hdis (y - a.toNat) (by omega) (y - b.toNat) (by omega)
    apply BitVec.eq_of_toNat_eq
    have := a.isLt; have := b.isLt
    rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)]
    omega
  by_cases hallA : ∀ i, i < bs.length → InRegion a A.length (p + BitVec.ofNat 64 i)
  · exact Or.inl ⟨hRI.1, fun i hi => ⟨_, List.mem_singleton.mpr rfl, hallA i hi⟩⟩
  by_cases hallB : ∀ i, i < bs.length → InRegion b B.length (p + BitVec.ofNat 64 i)
  · exact Or.inr (Or.inl ⟨hRI.1, fun i hi => ⟨_, List.mem_singleton.mpr rfl, hallB i hi⟩⟩)
  push_neg at hallA hallB
  obtain ⟨i, hi, hiA⟩ := hallA
  obtain ⟨j, hj, hjB⟩ := hallB
  have hiB : InRegion b B.length (p + BitVec.ofNat 64 i) := (hin i hi).resolve_left hiA
  have hjA : InRegion a A.length (p + BitVec.ofNat 64 j) := (hin j hj).resolve_right hjB
  have nA : ¬ ReadInside s p bs [(a, A.length)] := by
    intro h; obtain ⟨r, hr, hh⟩ := h.2 i hi
    simp only [List.mem_singleton] at hr; subst hr; exact hiA hh
  have nB : ¬ ReadInside s p bs [(b, B.length)] := by
    intro h; obtain ⟨r, hr, hh⟩ := h.2 j hj
    simp only [List.mem_singleton] at hr; subst hr; exact hjB hh
  -- membership of `A` as a predicate on indices
  let P : Nat → Prop := fun k => k < bs.length ∧ InRegion a A.length (p + BitVec.ofNat 64 k)
  have hpos : 0 < A.length ∧ 0 < B.length := ⟨by have := iA _ hjA; omega, by have := iB _ hiB; omega⟩
  have hRA := hRa hpos.1
  have hRB := hRb hpos.2
  unfold UserSpace.Range at hRA hRB
  -- an index `k` with `k ∈ A`, `k + 1 ∈ B` gives `b = a + |A|`; the reverse gives `a = b + |B|`
  have adjAB : ∀ k, k + 1 < bs.length → InRegion a A.length (p + BitVec.ofNat 64 k) →
      ¬ InRegion a A.length (p + BitVec.ofNat 64 (k + 1)) → b.toNat = a.toNat + A.length := by
    intro k hk h1 h2
    have h3 := (hin (k + 1) hk).resolve_left h2
    have e1 := iA _ h1; have e3 := iB _ h3
    rw [hx k (by omega)] at e1; rw [hx (k + 1) hk] at e3
    have n2 : ¬ (a.toNat ≤ p.toNat + (k + 1) ∧ p.toNat + (k + 1) < a.toNat + A.length) := by
      intro hh; apply h2; rw [inR_iff (by omega), hx (k + 1) hk]; exact hh
    have := hdisN (p.toNat + k)
    have := hdisN (p.toNat + (k + 1))
    omega
  have adjBA : ∀ k, k + 1 < bs.length → ¬ InRegion a A.length (p + BitVec.ofNat 64 k) →
      InRegion a A.length (p + BitVec.ofNat 64 (k + 1)) → a.toNat = b.toNat + B.length := by
    intro k hk h1 h2
    have h3 := (hin k (by omega)).resolve_left h1
    have e2 := iA _ h2; have e3 := iB _ h3
    rw [hx (k + 1) hk] at e2; rw [hx k (by omega)] at e3
    have n1 : ¬ (a.toNat ≤ p.toNat + k ∧ p.toNat + k < a.toNat + A.length) := by
      intro hh; apply h1; rw [inR_iff (by omega), hx k (by omega)]; exact hh
    have := hdisN (p.toNat + k)
    have := hdisN (p.toNat + (k + 1))
    omega
  have hadj : b.toNat = a.toNat + A.length ∨ a.toNat = b.toNat + B.length := by
    rcases Nat.lt_or_gt_of_ne (show i ≠ j from fun h => hiA (h ▸ hjA)) with hij | hji
    · -- `i ∉ A`, `j ∈ A`, `i < j`
      obtain ⟨k, -, hk2, hk3, hk4⟩ := ivt P i (fun h => hiA h.2) j hij ⟨hj, hjA⟩
      exact Or.inr (adjBA k (by omega) (fun h => hk3 ⟨by omega, h⟩) hk4.2)
    · -- `j ∈ A`, `i ∉ A`, `j < i`: the first index after `j` outside `A`
      obtain ⟨k, -, hk2, hk3, hk4⟩ := ivt (fun k => ¬ P k) j (by simp [P, hj, hjA]) i hji
        (fun h => hiA h.2)
      have hk3' : P k := by simpa using hk3
      exact Or.inl (adjAB k (by omega) hk3'.2 (fun h => hk4 ⟨by omega, h⟩))
  rcases hadj with hab | hba
  · right; right; left
    refine ⟨BitVec.eq_of_toNat_eq ?_, hRI.1, fun i hi => ⟨_, List.mem_singleton.mpr rfl, ?_⟩⟩
    · rw [toNat_add_ofNat (by omega)]; exact hab
    · show InRegion a (A ++ B).length _
      rw [List.length_append, inR_iff (by omega)]
      rcases hin i hi with h | h
      · have := iA _ h; omega
      · have := iB _ h; omega
  · right; right; right
    refine ⟨BitVec.eq_of_toNat_eq ?_, nA, nB, hRI.1, fun i hi => ⟨_, List.mem_singleton.mpr rfl, ?_⟩⟩
    · rw [toNat_add_ofNat (by omega)]; exact hba
    · show InRegion b (B ++ A).length _
      rw [List.length_append, inR_iff (by omega)]
      rcases hin i hi with h | h
      · have := iA _ h; omega
      · have := iB _ h; omega

/-- An argument read inside one region of at most `2^48` bytes is at most that long. -/
theorem ri_len {s : State} {p out : BitVec 64} {bs : List (BitVec 8)} {L : Nat}
    (h : ReadInside s p bs [(out, L)]) (hR : 0 < L → UserSpace.Range out L) (hn : bs.length < 2 ^ 64) :
    bs.length ≤ 2 ^ 48 := by
  rcases Nat.eq_zero_or_pos bs.length with h0 | h0
  · omega
  have hlow : ∀ i, i < bs.length → (p + BitVec.ofNat 64 i).toNat < 2 ^ 48 := by
    intro i hi
    obtain ⟨r, hr, hx⟩ := h.2 i hi
    simp only [List.mem_singleton] at hr
    subst hr
    change InRegion out L _ at hx
    have hL : 0 < L := by unfold InRegion at hx; omega
    have hR' := hR hL
    unfold UserSpace.Range at hR'
    have := (inR_iff (x := p + BitVec.ofNat 64 i) (by omega)).1 hx
    omega
  have := no_wrap hn hlow (bs.length - 1) (by omega)
  omega

end ChachaPoly2GlueSeal

end
end

section
section
/-! # The kernel's arguments on the assembly path: the first iovec and the AAD chunk

The kernel takes the first iovec as its buffers and the AAD chunk as its AD. The AD may lie inside
the first iovec's output, or (one iovec) inside `out_tag`: carved from `out_tag` and owned for the
call, or, when `out_tag` follows the output directly, inside the output region extended by `out_tag`.
The one shape the kernel's contract cannot take is an AD across the boundary of an `out_tag` lying
directly before the output (`SGap`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSeal

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPoly2GlueOpen.W

theorem pre_out (v : IoBuf) (hna : v.NoAlias) : ∃ Y, v.pre = (v.out ↦ₛ v.o) ∗ Y := by
  obtain ⟨mode, inp, out, base, x, o, buf, chk⟩ := v
  cases mode with
  | inPlace => exact ⟨_, by unfold IoBuf.pre; exact sepConj_comm _ _⟩
  | separate ro =>
    refine ⟨⌜IoBuf.Ok ⟨.separate ro, inp, out, base, x, o, buf, chk⟩⌝ ∗ bytesIn ro inp x, ?_⟩
    unfold IoBuf.pre; ac_rfl
  | overlap => exact absurd rfl hna

/-- The first iovec with `out_tag`'s bytes appended to its output region. -/
def ioMerge (v : IoBuf) (t : List (BitVec 8)) : IoBuf := { v with o := v.o ++ t }

theorem merge_pre {m : Memory} {v : IoBuf} {t : List (BitVec 8)} {Z : SepProp} (hna : v.NoAlias)
    (hol : v.o.length = v.x.length)
    (h : m ⊨ v.pre ∗ ((v.out + BitVec.ofNat 64 v.o.length) ↦ₛ t) ∗ Z) : m ⊨ (ioMerge v t).pre ∗ Z := by
  obtain ⟨mode, inp, out, base, x, o, buf, chk⟩ := v
  simp only at hol
  cases mode with
  | inPlace =>
    simp only [IoBuf.pre, ioMerge] at h ⊢
    rw [sepConj_assoc, sat_pure_sep] at h ⊢
    obtain ⟨⟨h1, h2, h3⟩, h⟩ := h
    refine ⟨⟨h1, by simp; omega, ?_⟩, ?_⟩
    · simp only at h3 ⊢; rw [List.take_append_of_le_length (by omega)]; exact h3
    · rw [pointsToBytes_append]; exact Satisfies.of_eq h (by ac_rfl)
  | separate ro =>
    simp only [IoBuf.pre, ioMerge] at h ⊢
    rw [sepConj_assoc, sat_pure_sep] at h ⊢
    obtain ⟨-, h⟩ := h
    refine ⟨trivial, ?_⟩
    rw [pointsToBytes_append]; exact Satisfies.of_eq h (by ac_rfl)
  | overlap => exact absurd rfl hna

theorem merge_post (key nonce : List (BitVec 8)) (v : IoBuf) (t : List (BitVec 8)) (hna : v.NoAlias)
    (hol : v.o.length = v.x.length) :
    (ioMerge v t).post (chacha20Encrypt key 1#32 nonce (ioMerge v t).x ++
        (ioMerge v t).o.drop (ioMerge v t).x.length) =
      iovecsPost [v] (cutLike [v] (chacha20Encrypt key 1#32 nonce (inputs [v]))) ∗
        ((v.out + BitVec.ofNat 64 v.o.length) ↦ₛ t) := by
  rw [← post_io1 key nonce v hol]
  obtain ⟨mode, inp, out, base, x, o, buf, chk⟩ := v
  simp only at hol ⊢
  have hd : (o ++ t).drop x.length = t := by rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
  have hd2 : o.drop x.length = [] := List.drop_of_length_le (by omega)
  have hl : (chacha20Encrypt key 1#32 nonce x).length = o.length := by rw [chacha20Encrypt_length']; omega
  cases mode with
  | inPlace =>
    simp only [IoBuf.post, ioMerge]
    rw [hd, hd2, List.append_nil, pointsToBytes_append, hl]
  | separate ro =>
    simp only [IoBuf.post, ioMerge]
    rw [hd, hd2, List.append_nil, pointsToBytes_append, hl, sepConj_assoc]
  | overlap => exact absurd rfl hna

/-- The kernel's buffers and AD from the first iovec and the AAD chunk. -/
def KPack (key nonce : List (BitVec 8)) (vs1 : List IoBuf) (as : List AadChunk) (tA : BitVec 64)
    (tB : List (BitVec 8)) (sK : State) (m : Memory) (x0 x1 x3 : BitVec 64) (n2 n4 : Nat) (Z : SepProp) :
    Prop :=
  ∃ (io : IoBuf) (adAt : ArgAt) (ad : List (BitVec 8)) (W : SepProp),
    io.x = inputs vs1 ∧ io.x.length ≤ io.o.length ∧ io.NoAlias ∧ ad = aadOf as ∧
    io.out = x0 ∧ io.inp = x1 ∧ n2 = io.x.length ∧ n4 = ad.length ∧ Bnd io.pre ∧
    (∀ ro, adAt = .own ro → 0 < ad.length → UserSpace.Range x3 ad.length) ∧
    (m ⊨ io.pre ∗ argPre adAt sK [(io.out, io.o.length)] x3 ad ∗ W ∗ Z) ∧
    (io.post (chacha20Encrypt key 1#32 nonce io.x ++ io.o.drop io.x.length) ∗ argPost adAt x3 ad ∗ W ⊢
      iovecsPost vs1 (cutLike vs1 (chacha20Encrypt key 1#32 nonce (inputs vs1))) ∗ aadPost as ∗
        (tA ↦ₛ tB))

theorem take1_nil {g : VecG} (h : g.vs = []) : g.vs.take 1 = [] := by rw [h]; rfl
theorem take1_cons {g : VecG} {v : IoBuf} {rest : List IoBuf} (h : g.vs = v :: rest) : g.vs.take 1 = [v] := by
  rw [h]; rfl

theorem iovecsPre_nil : iovecsPre [] = emp := rfl

theorem ri_nil (s : State) (a : BitVec 64) (rs : List (BitVec 64 × Nat)) : ReadInside s a [] rs :=
  ⟨by simp [Memory.readBytes], fun i hi => absurd hi (Nat.not_lt_zero _)⟩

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

/-- The AD argument of the kernel from at most one AAD chunk, given how an inside chunk moves to the
kernel's region. -/
theorem ad_pack {m : Memory} {as : List AadChunk} {s0 sK : State} {rs rs' : List (BitVec 64 × Nat)}
    (x3 : BitVec 64) (n4 : Nat) {Y : SepProp} (has : as.length ≤ 1)
    (hRa : ∀ a, as = [a] → ∀ ro, a.at_ = .own ro → 0 < a.bytes.length → UserSpace.Range a.addr a.bytes.length)
    (had0 : as = [] → x3 = 0#64 ∧ n4 = 0) (had1 : ∀ a, as = [a] → x3 = a.addr ∧ n4 = a.bytes.length)
    (hT : ∀ a, as = [a] → a.at_ = .inside → ReadInside s0 a.addr a.bytes rs → ReadInside sK a.addr a.bytes rs')
    (h : m ⊨ aadPre s0 rs as ∗ Y) :
    ∃ adAt ad, ad = aadOf as ∧ n4 = ad.length ∧
      (∀ ro, adAt = .own ro → 0 < ad.length → UserSpace.Range x3 ad.length) ∧
      (m ⊨ argPre adAt sK rs' x3 ad ∗ Y) ∧ (argPost adAt x3 ad ⊢ aadPost as) := by
  rcases as with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · obtain ⟨rfl, rfl⟩ := had0 rfl
    exact ⟨.own false, [], rfl, rfl, fun _ _ hp => absurd hp (Nat.lt_irrefl 0), h, Entails.refl _⟩
  · obtain ⟨rfl, rfl⟩ := had1 a rfl
    rw [aadPre1] at h
    rcases a with ⟨at_, addr, bytes⟩
    have hb : aadOf [⟨at_, addr, bytes⟩] = bytes := by simp [aadOf]
    cases at_ with
    | own ro =>
      exact ⟨.own ro, bytes, hb.symm, rfl, fun ro' e hp => hRa _ rfl ro rfl hp, h, Entails.refl _⟩
    | inside =>
      simp only [argPre] at h
      obtain ⟨hR, h⟩ := sat_pure_sep.mp h
      refine ⟨.inside, bytes, hb.symm, rfl, (fun _ e _ => by cases e), ?_, Entails.refl _⟩
      simp only [argPre]
      exact sat_pure_intro (hT _ rfl rfl hR) h
  · simp at has

/-- One iovec and one AAD chunk inside written memory. -/
theorem skargs_one {m : Memory} (key nonce : List (BitVec 8)) {v : IoBuf} {a : AadChunk} {s0 sK : State}
    {tA : BitVec 64} {tag : List (BitVec 8)} {Z : SepProp}
    (hsK : sK.mem = m) (hna : v.NoAlias) (hin : a.at_ = .inside)
    (hRo : 0 < v.o.length → UserSpace.Range v.out v.o.length)
    (hRi : ∀ ro, v.mode = .separate ro → 0 < v.x.length → UserSpace.Range v.inp v.x.length)
    (hRt : 0 < tag.length → UserSpace.Range tA tag.length)
    (hrd0 : Readable s0.mem v.out v.o) (hrdT : Readable s0.mem tA tag)
    (hasz : a.bytes.length < 2 ^ 64)
    (h : m ⊨ iovecsPre [v] ∗ aadPre s0 [(v.out, v.o.length), (tA, tag.length)] [a] ∗ (tA ↦ₛ tag) ∗ Z) :
    KPack key nonce [v] [a] tA tag sK m v.out v.inp a.addr v.x.length a.bytes.length Z ∨
      (v.out = tA + BitVec.ofNat 64 tag.length ∧
        ¬ ReadInside s0 a.addr a.bytes [(v.out, v.o.length)] ∧ ¬ ReadInside s0 a.addr a.bytes [(tA, tag.length)]) := by
  rw [iovPre1, aadPre1] at h
  rcases a with ⟨at_, addr, bytes⟩
  simp only at hin hasz ⊢
  subst hin
  simp only [argPre] at h
  obtain ⟨⟨hol, -⟩, h⟩ := sat_pure_sep.mp (sat_left h)
  obtain ⟨hRI, h3⟩ := sat_pure_sep.mp (Satisfies.of_eq h (by ac_rfl) :
    m ⊨ ⌜ReadInside s0 addr bytes [(v.out, v.o.length), (tA, tag.length)]⌝ ∗ (v.pre ∗ (tA ↦ₛ tag) ∗ Z))
  obtain ⟨Y, hY⟩ := pre_out v hna
  have hmo : m ⊨ (v.out ↦ₛ v.o) ∗ (tA ↦ₛ tag) ∗ (Y ∗ Z) := by
    rw [hY] at h3; exact Satisfies.of_eq h3 (by ac_rfl)
  have hrdm : Readable m v.out v.o := readable_of_rw hmo
  have hrdTm : Readable m tA tag :=
    readable_of_rw (F := (v.out ↦ₛ v.o) ∗ (Y ∗ Z)) (Satisfies.of_eq hmo (by ac_rfl))
  have hBv : Bnd v.pre := bnd_iopre v hna hRo hRi
  have hab : aadOf [(⟨.inside, addr, bytes⟩ : AadChunk)] = bytes := by simp [aadOf]
  by_cases h1 : ReadInside s0 addr bytes [(v.out, v.o.length)]
  · refine Or.inl ⟨v, .inside, bytes, (tA ↦ₛ tag), (inputs1 v).symm, by omega, hna, hab.symm, rfl, rfl,
      rfl, rfl, hBv, (fun _ e _ => by cases e), ?_, ?_⟩
    · have := readInside_move h1 rfl hrd0 (hsK ▸ hrdm)
      simp only [argPre]
      exact Satisfies.of_eq (sat_pure_intro this h3) (by ac_rfl)
    · rw [post_io1 key nonce v hol]
      simp only [argPost, aadPost1]
      exact Entails.refl _
  by_cases hbn : bytes = []
  · subst hbn; exact absurd (ri_nil _ _ _) h1
  have hpos : 0 < bytes.length := List.length_pos_iff.mpr hbn
  rcases two_region hmo hRI hRo hRt hasz with c1 | c2 | ⟨hb, c3⟩ | ⟨ha, n1, n2, -⟩
  · exact absurd c1 h1
  · have hlen := ri_len c2 hRt hasz
    obtain ⟨j, hj, hadr, hbytes⟩ := carve c2 hrdT hRt hpos (by omega)
    refine Or.inl ⟨v, .own false, bytes, ((tA ↦ₛ tag.take j) ∗
      ((tA + BitVec.ofNat 64 (j + bytes.length)) ↦ₛ tag.drop (j + bytes.length))), (inputs1 v).symm,
      by omega, hna, hab.symm, rfl, rfl, rfl, rfl, hBv,
      fun _ _ _ => hadr ▸ Range_add_ofNat (hRt (by omega)) hj, ?_, ?_⟩
    · rw [out_split tA tag j bytes.length hj, hbytes, ← hadr] at h3
      simp only [argPre, bytesIn_false]
      exact Satisfies.of_eq h3 (by ac_rfl)
    · rw [post_io1 key nonce v hol, out_split tA tag j bytes.length hj, hbytes, ← hadr]
      simp only [argPost, aadPost1, bytesIn_false]
      exact Entails.of_eq (by rw [emp_sepConj])
  · subst hb
    refine Or.inl ⟨ioMerge v tag, .inside, bytes, emp, (inputs1 v).symm,
      by simp only [ioMerge, List.length_append]; omega, hna, hab.symm, rfl, rfl, rfl, rfl,
      bnd_iopre (ioMerge v tag) hna (fun hp => by
        simp only [ioMerge, List.length_append] at hp ⊢; exact rng_cat hRo hRt hp) hRi,
      (fun _ e _ => by cases e), ?_, ?_⟩
    · have hR : ReadInside sK addr bytes [((ioMerge v tag).out, (ioMerge v tag).o.length)] :=
        readInside_move c3 rfl (readable_append hrd0 hrdT) (hsK ▸ readable_append hrdm hrdTm)
      have h4 : m ⊨ v.pre ∗ ((v.out + BitVec.ofNat 64 v.o.length) ↦ₛ tag) ∗
          (⌜ReadInside sK addr bytes [((ioMerge v tag).out, (ioMerge v tag).o.length)]⌝ ∗ emp ∗ Z) :=
        Satisfies.of_eq (sat_pure_intro hR h3) (by rw [emp_sepConj]; ac_rfl)
      simp only [argPre]
      exact merge_pre hna hol h4
    · rw [merge_post key nonce v tag hna hol]
      simp only [argPost, aadPost1, emp_sepConj, sepConj_emp]
      exact Entails.of_eq (by ac_rfl)
  · exact Or.inr ⟨ha, n1, n2⟩

/-- The first iovec as the kernel's buffers. -/
theorem kp_simple {m : Memory} (key nonce : List (BitVec 8)) {v : IoBuf} {as : List AadChunk} {s0 sK : State}
    {rs : List (BitVec 64 × Nat)} {tA : BitVec 64} {tag : List (BitVec 8)} {Z : SepProp}
    (hna : v.NoAlias)
    (hRo : 0 < v.o.length → UserSpace.Range v.out v.o.length)
    (hRi : ∀ ro, v.mode = .separate ro → 0 < v.x.length → UserSpace.Range v.inp v.x.length)
    (x3 : BitVec 64) (n4 : Nat) (has : as.length ≤ 1)
    (hRa : ∀ a, as = [a] → ∀ ro, a.at_ = .own ro → 0 < a.bytes.length → UserSpace.Range a.addr a.bytes.length)
    (had0 : as = [] → x3 = 0#64 ∧ n4 = 0) (had1 : ∀ a, as = [a] → x3 = a.addr ∧ n4 = a.bytes.length)
    (hT : ∀ a, as = [a] → a.at_ = .inside → ReadInside s0 a.addr a.bytes rs →
      ReadInside sK a.addr a.bytes [(v.out, v.o.length)])
    (h : m ⊨ iovecsPre [v] ∗ aadPre s0 rs as ∗ (tA ↦ₛ tag) ∗ Z) :
    KPack key nonce [v] as tA tag sK m v.out v.inp x3 v.x.length n4 Z := by
  rw [iovPre1] at h
  obtain ⟨⟨hol, -⟩, h⟩ := sat_pure_sep.mp (sat_left h)
  obtain ⟨adAt, ad, had, hn4, hrng, hm, hpost⟩ := ad_pack (Y := v.pre ∗ (tA ↦ₛ tag) ∗ Z) x3 n4 has hRa
    had0 had1 hT (Satisfies.of_eq h (by ac_rfl))
  refine ⟨v, adAt, ad, (tA ↦ₛ tag), (inputs1 v).symm, by omega, hna, had, rfl, rfl, rfl, hn4,
    bnd_iopre v hna hRo hRi, hrng, Satisfies.of_eq hm (by ac_rfl), ?_⟩
  rw [post_io1 key nonce v hol]
  exact sepConj_mono (Entails.refl _) (sepConj_mono hpost (Entails.refl _))

/-- No iovec: the kernel's buffers are empty. -/
theorem kp_zero {m : Memory} (key nonce : List (BitVec 8)) {as : List AadChunk} {s0 sK : State}
    {rs : List (BitVec 64 × Nat)} {tA : BitVec 64} {tag : List (BitVec 8)} {Z : SepProp}
    (x3 : BitVec 64) (n4 : Nat) (has : as.length ≤ 1)
    (hRa : ∀ a, as = [a] → ∀ ro, a.at_ = .own ro → 0 < a.bytes.length → UserSpace.Range a.addr a.bytes.length)
    (had0 : as = [] → x3 = 0#64 ∧ n4 = 0) (had1 : ∀ a, as = [a] → x3 = a.addr ∧ n4 = a.bytes.length)
    (hT : ∀ a, as = [a] → a.at_ = .inside → ReadInside s0 a.addr a.bytes rs →
      ReadInside sK a.addr a.bytes [(0#64, 0)])
    (h : m ⊨ aadPre s0 rs as ∗ (tA ↦ₛ tag) ∗ Z) :
    KPack key nonce [] as tA tag sK m 0#64 0#64 x3 0 n4 Z := by
  obtain ⟨adAt, ad, had, hn4, hrng, hm, hpost⟩ := ad_pack (Y := (tA ↦ₛ tag) ∗ Z) x3 n4 has hRa
    had0 had1 hT h
  refine ⟨io0, adAt, ad, (tA ↦ₛ tag), rfl, Nat.le_refl _, nofun, had, rfl, rfl, rfl, hn4,
    bnd_io0, hrng, ?_, ?_⟩
  · rw [io0_pre, sepConj_assoc, emp_sepConj]; exact sat_pure_intro io0_ok hm
  · rw [post_io0 key nonce]
    exact sepConj_mono (Entails.refl _) (sepConj_mono hpost (Entails.refl _))

/-! ## Second edition: `sealRegions` with one iovec (q750)

`out0`, extended over `out_tag` only when `out_tag` directly follows it. An argument inside those regions
is inside the first edition's `[out0, out_tag]`, and never straddles an `out_tag` lying before `out0`. -/

theorem ri_widen {s : State} {a : BitVec 64} {bs : List (BitVec 8)} {rs rs' : List (BitVec 64 × Nat)}
    (h : ReadInside s a bs rs)
    (hw : ∀ p, (∃ r ∈ rs, InRegion r.1 r.2 p) → ∃ r ∈ rs', InRegion r.1 r.2 p) :
    ReadInside s a bs rs' :=
  ⟨h.1, fun i hi => hw _ (h.2 i hi)⟩

theorem inRegion_cat {o t p : BitVec 64} {n k : Nat} (ht : t = o + BitVec.ofNat 64 n) (hn : n < 2 ^ 64)
    (h : InRegion o (n + k) p) : InRegion o n p ∨ InRegion t k p := by
  unfold InRegion at *
  subst ht
  by_cases h1 : (p - o).toNat < n
  · exact Or.inl h1
  · right; bv_omega

theorem len_le_of_rng {a : BitVec 64} {n : Nat} (h : 0 < n → UserSpace.Range a n) : n ≤ 2 ^ 48 := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · omega
  · have := h h0; unfold UserSpace.Range at this; omega

theorem sRs_one {g : VecG} {s0 : State} {v : IoBuf} (hv : g.vs = [v]) :
    sRs g s0 = if s0.readReg64 .x3 = v.out + BitVec.ofNat 64 v.o.length then
      [(v.out, v.o.length + g.tagBuf.length)] else [(v.out, v.o.length)] := by
  simp [VecG.sealRegions, hv]

theorem ri_one_v1 {g : VecG} {s0 : State} {v : IoBuf} {a : BitVec 64} {bs : List (BitVec 8)} (hv : g.vs = [v])
    (hlen : v.o.length ≤ 2 ^ 48) (h : ReadInside s0 a bs (sRs g s0)) :
    ReadInside s0 a bs [(v.out, v.o.length), (s0.readReg64 .x3, g.tagBuf.length)] := by
  rw [sRs_one hv] at h
  refine ri_widen h ?_
  intro p ⟨r, hr, hin⟩
  split at hr
  · rename_i hc
    simp only [List.mem_singleton] at hr
    subst hr
    rcases inRegion_cat hc (by omega) hin with h1 | h1
    · exact ⟨(v.out, v.o.length), List.mem_cons_self .., h1⟩
    · exact ⟨(s0.readReg64 .x3, g.tagBuf.length), List.mem_cons_of_mem _ (List.mem_cons_self ..), h1⟩
  · simp only [List.mem_singleton] at hr
    subst hr
    exact ⟨(v.out, v.o.length), List.mem_cons_self .., hin⟩

/-- The first edition's gap shape cannot happen under the second edition's regions. -/
theorem no_gap_one {g : VecG} {s0 : State} {v : IoBuf} {a : BitVec 64} {bs : List (BitVec 8)} (hv : g.vs = [v])
    (hlen : v.o.length ≤ 2 ^ 48) (htl : g.tagBuf.length ≤ 2 ^ 48) (h : ReadInside s0 a bs (sRs g s0))
    (e : v.out = s0.readReg64 .x3 + BitVec.ofNat 64 g.tagBuf.length)
    (n1 : ¬ ReadInside s0 a bs [(v.out, v.o.length)]) : False := by
  rw [sRs_one hv] at h
  split at h
  · rename_i hc
    have h0 : v.o.length + g.tagBuf.length = 0 := by
      rw [hc] at e
      have : (v.out + BitVec.ofNat 64 v.o.length + BitVec.ofNat 64 g.tagBuf.length).toNat = v.out.toNat := by
        rw [← e]
      bv_omega
    apply n1
    refine ri_widen h ?_
    intro p ⟨r, hr, hin⟩
    simp only [List.mem_singleton] at hr
    subst hr
    refine ⟨(v.out, v.o.length), List.mem_cons_self .., ?_⟩
    simp only [InRegion] at hin ⊢
    omega
  · exact n1 h

/-- The kernel's package, or the one shape it cannot take. -/
theorem skargs {m : Memory} (key nonce : List (BitVec 8)) {g : VecG} {s0 : State} {Z : SepProp}
    (sK : State) (hsK : sK.mem = m)
    (hna : ∀ v ∈ g.vs, v.NoAlias) (hshape : g.SealInsideShape)
    (hRh : ∀ v, g.vs.head? = some v → (0 < v.o.length → UserSpace.Range v.out v.o.length) ∧
      (∀ ro, v.mode = .separate ro → 0 < v.x.length → UserSpace.Range v.inp v.x.length))
    (hRa : ∀ a, g.as = [a] → ∀ ro, a.at_ = .own ro → 0 < a.bytes.length →
      UserSpace.Range a.addr a.bytes.length)
    (hRt : 0 < g.tagBuf.length → UserSpace.Range (s0.readReg64 .x3) g.tagBuf.length)
    (hrd0 : ∀ v, g.vs.head? = some v → Readable s0.mem v.out v.o)
    (hrdT : Readable s0.mem (s0.readReg64 .x3) g.tagBuf)
    (has : g.as.length ≤ 1) (hasz : (aadOf g.as).length < 2 ^ 64)
    (x0 x1 x3 : BitVec 64) (n2 n4 : Nat)
    (hio0 : g.vs = [] → x0 = 0#64 ∧ x1 = 0#64 ∧ n2 = 0)
    (hio1 : ∀ v, g.vs.head? = some v → x0 = v.out ∧ x1 = v.inp ∧ n2 = v.x.length)
    (had0 : g.as = [] → x3 = 0#64 ∧ n4 = 0)
    (had1 : ∀ a, g.as = [a] → x3 = a.addr ∧ n4 = a.bytes.length)
    (h : m ⊨ iovecsPre (g.vs.take 1) ∗ aadPre s0 (sRs g s0) g.as ∗ (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗ Z) :
    KPack key nonce (g.vs.take 1) g.as (s0.readReg64 .x3) g.tagBuf sK m x0 x1 x3 n2 n4 Z := by
  rcases hv : g.vs with _ | ⟨v, _ | ⟨w, rest⟩⟩
  · obtain ⟨rfl, rfl, rfl⟩ := hio0 hv
    rw [take1_nil hv, iovecsPre_nil, emp_sepConj] at h
    refine (kp_zero key nonce x3 n4 has (hRa) had0 had1 ?_ h)
    intro a _ _ hR
    by_cases hb : a.bytes = []
    · rw [hb]; exact ri_nil _ _ _
    · obtain ⟨r, hr, -⟩ := hR.2 0 (List.length_pos_iff.mpr hb)
      simp [VecG.sealRegions, hv, outRegions] at hr
  · have hv1 : g.vs.head? = some v := by rw [hv]; rfl
    obtain ⟨rfl, rfl, rfl⟩ := hio1 v hv1
    rw [take1_cons hv] at h
    have hlen : v.o.length ≤ 2 ^ 48 := len_le_of_rng (hRh v hv1).1
    by_cases hin : ∃ a, g.as = [a] ∧ a.at_ = .inside
    · obtain ⟨a, ha, hai⟩ := hin
      obtain ⟨rfl, rfl⟩ := had1 a ha
      have hasz' : a.bytes.length < 2 ^ 64 := by
        have := hasz; rw [ha] at this; simpa [aadOf] using this
      rw [ha] at h
      rcases a with ⟨at_, addr, bytes⟩
      simp only at hai
      subst hai
      have hR2 : ReadInside s0 addr bytes (sRs g s0) := by
        rw [aadPre1] at h
        simp only [argPre] at h
        exact (sat_pure_sep.mp (Satisfies.of_eq h (by ac_rfl) :
          m ⊨ ⌜ReadInside s0 addr bytes (sRs g s0)⌝ ∗ (iovecsPre [v] ∗ (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗ Z))).1
      have hR1 := ri_one_v1 hv hlen hR2
      have e1 : aadPre s0 (sRs g s0) [⟨.inside, addr, bytes⟩] =
          aadPre s0 [(v.out, v.o.length), (s0.readReg64 .x3, g.tagBuf.length)] [⟨.inside, addr, bytes⟩] := by
        simp only [aadPre1, argPre]
        exact congrArg _ (propext (iff_of_true hR2 hR1))
      rw [e1] at h
      rcases skargs_one key nonce hsK (hna v (by simp [hv])) rfl (hRh v hv1).1 (hRh v hv1).2 hRt
        (hrd0 v hv1) hrdT hasz' h with hk | ⟨e, n1, -⟩
      · rw [ha]; exact hk
      · exact (no_gap_one hv hlen (len_le_of_rng hRt) hR2 e n1).elim
    · refine (kp_simple key nonce (hna v (by simp [hv])) (hRh v hv1).1 (hRh v hv1).2 x3 n4 has
        hRa had0 had1 ?_ h)
      intro a ha hai
      exact absurd ⟨a, ha, hai⟩ hin
  · have hv1 : g.vs.head? = some v := by rw [hv]; rfl
    obtain ⟨rfl, rfl, rfl⟩ := hio1 v hv1
    rw [take1_cons hv] at h
    have hrs : sRs g s0 = [(v.out, v.o.length)] := by
      simp [VecG.sealRegions, hv, outRegions]
    have hrdm : Readable m v.out v.o := rd_iov (hna v (by simp [hv])) h
    refine (kp_simple key nonce (hna v (by simp [hv])) (hRh v hv1).1 (hRh v hv1).2 x3 n4 has
      hRa had0 had1 ?_ h)
    intro a _ _ hR
    rw [hrs] at hR
    exact readInside_move hR rfl (hrd0 v hv1) (hsK ▸ hrdm)

end ChachaPoly2GlueSeal

end
end

section
section
/-! # The assembly path's key block and nonce copy (`0x200`–`0x224`)

`ldp q0, q1, [x0]` loads the key, `str wzr, [sp, #0x290]` zeroes the counter, `stp q0, q1,
[sp, #0x270]` stores the key, and `bl memmove` copies the nonce to `sp + 0x294`. The nonce is owned, or
(one iovec) inside the iovec's output or `out_tag`, read from the one of them it lies in or from both
when they are adjacent. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSeal

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPoly2GlueOpen.W ProofLib VerifiedLibraries.Musl

theorem sbody_rd {m : Memory} {key : List (BitVec 8)} {roK : Bool} {tl : Nat} {g : VecG} {s0 : State}
    {av : BitVec 64} {Z : SepProp} (h : m ⊨ SBody key roK tl g s0 av ∗ Z) :
    Readable m (s0.readReg64 .x0) key ∧
    Readable m s0.sp ([av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 tl].flatMap fun v => leN 8 v.toNat) ∧
    Readable m (s0.readReg64 .x1) (g.vs.flatMap (·.iovecBytes)) ∧
    Readable m av (g.as.flatMap (·.ivecBytes)) := by
  unfold SBody at h
  have h1 := sat_left h
  have h2 := sat_left (drop1 h1)
  have h3 := sat_left (drop1 h2)
  unfold arraysPre at h3
  have h4 := sat_left h3
  have h5 := drop1 h4
  unfold wordsAt at h2
  exact ⟨readable_of_bytesIn h1, readable_of_rw h2, readable_of_bytesIn h4, readable_of_bytesIn h5⟩

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_str64_xzr_sp (off : BitVec 64) (hal : (sp &&& 0b1111#64) = 0#64)
    (hw : m.canWrite (sp + off) 8 = true) :
    execInstWithSvc svc (.str .X64 .xzr (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (sp + off) 0#64) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw,
    Memory.writeSized, AddrMode.baseReg]

end exec

/-- Everything but the saves after the key block (`0x224`). -/
def SRest25 (env : LibEnv) (key : List (BitVec 8)) (roK : Bool) (tl : Nat) (g : VecG) (R : SepProp)
    (s0 : State) (av : BitVec 64) (d : Nat) : SepProp :=
  Junk s0.sp (sp1Of s0.sp) d ∗ memRegion (sp1Of s0.sp - BitVec.ofNat 64 4256) 160 ∗
    memRegion (sp1Of s0.sp - BitVec.ofNat 64 4096) 4096 ∗
    memRegion (sp1Of s0.sp) 0x60 ∗ ((sp1Of s0.sp + 0x60#64) ↦ₛ leN 8 (s0.readReg64 .x5).toNat) ∗
    ((sp1Of s0.sp + 0x68#64) ↦ₛ leN 8 (s0.readReg64 .x3).toNat) ∗
    memRegion (sp1Of s0.sp + 0x70#64) 0x200 ∗ ((sp1Of s0.sp + 0x270#64) ↦ₛ (key ++ zeros 4)) ∗
    memRegion (sp1Of s0.sp + 0x294#64) 12 ∗ memRegion (sp1Of s0.sp + 0x2a0#64) 0x10 ∗
    memRegion (sp1Of s0.sp + 0x2b0#64) 0xb0 ∗
    SBody key roK tl g s0 av ∗ libState repC env g.q ∗ Lent env.pl ∗ R

/-- Everything but the saves after the nonce copy (`0x228`). -/
def SRest3 (env : LibEnv) (key : List (BitVec 8)) (roK : Bool) (tl : Nat) (g : VecG) (R : SepProp)
    (s0 : State) (av : BitVec 64) (d : Nat) : SepProp :=
  Junk s0.sp (sp1Of s0.sp) d ∗ memRegion (sp1Of s0.sp - BitVec.ofNat 64 4256) 160 ∗
    memRegion (sp1Of s0.sp - BitVec.ofNat 64 4096) 4096 ∗
    memRegion (sp1Of s0.sp) 0x60 ∗ ((sp1Of s0.sp + 0x60#64) ↦ₛ leN 8 (s0.readReg64 .x5).toNat) ∗
    ((sp1Of s0.sp + 0x68#64) ↦ₛ leN 8 (s0.readReg64 .x3).toNat) ∗
    memRegion (sp1Of s0.sp + 0x70#64) 0x200 ∗ ((sp1Of s0.sp + 0x270#64) ↦ₛ ((key ++ zeros 4) ++ g.nonce)) ∗
    memRegion (sp1Of s0.sp + 0x2a0#64) 0x10 ∗ memRegion (sp1Of s0.sp + 0x2b0#64) 0xb0 ∗
    SBody key roK tl g s0 av ∗ libState repC env g.q ∗ Lent env.pl ∗ R

/-- What the nonce copy does not touch. -/
def SNFr (env : LibEnv) (key : List (BitVec 8)) (roK : Bool) (tl : Nat) (g : VecG) (R : SepProp)
    (s0 : State) (av : BitVec 64) (d : Nat) : SepProp :=
  Junk s0.sp (sp1Of s0.sp) d ∗ memRegion (sp1Of s0.sp - BitVec.ofNat 64 4256) 160 ∗
    memRegion (sp1Of s0.sp) 0x60 ∗ ((sp1Of s0.sp + 0x60#64) ↦ₛ leN 8 (s0.readReg64 .x5).toNat) ∗
    ((sp1Of s0.sp + 0x68#64) ↦ₛ leN 8 (s0.readReg64 .x3).toNat) ∗
    memRegion (sp1Of s0.sp + 0x70#64) 0x200 ∗ ((sp1Of s0.sp + 0x270#64) ↦ₛ (key ++ zeros 4)) ∗
    memRegion (sp1Of s0.sp + 0x2a0#64) 0x10 ∗ memRegion (sp1Of s0.sp + 0x2b0#64) 0xb0 ∗
    bytesIn roK (s0.readReg64 .x0) key ∗
    wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 tl] ∗
    arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as ∗ aadPre s0 (sRs g s0) g.as ∗
    (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗ libState repC env g.q ∗ Lent env.pl ∗ R

theorem seq25 (env : LibEnv) (key : List (BitVec 8)) (roK : Bool) (tl : Nat) (g : VecG) (R : SepProp)
    (s0 : State) (av : BitVec 64) (d : Nat) :
    SRest25 env key roK tl g R s0 av d = memRegion (sp1Of s0.sp + 0x294#64) 12 ∗
      memRegion (sp1Of s0.sp - BitVec.ofNat 64 4096) 4096 ∗
      argPre g.nonceAt s0 (sRs g s0) (s0.readReg64 .x6) g.nonce ∗ g.iovecsPreAt s0 ∗
      (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗ SNFr env key roK tl g R s0 av d := by
  unfold SRest25 SNFr SBody; ac_rfl

theorem seq3 (env : LibEnv) {key : List (BitVec 8)} (roK : Bool) (tl : Nat) (g : VecG) (R : SepProp)
    (s0 : State) (av : BitVec 64) (d : Nat) (hk : key.length = 32) :
    SRest3 env key roK tl g R s0 av d = ((sp1Of s0.sp + 0x294#64) ↦ₛ g.nonce) ∗
      memRegion (sp1Of s0.sp - BitVec.ofNat 64 4096) 4096 ∗
      argPre g.nonceAt s0 (sRs g s0) (s0.readReg64 .x6) g.nonce ∗ g.iovecsPreAt s0 ∗
      (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗ SNFr env key roK tl g R s0 av d := by
  unfold SRest3 SNFr SBody
  have e : sp1Of s0.sp + 0x270#64 + BitVec.ofNat 64 (key ++ zeros 4).length = sp1Of s0.sp + 0x294#64 := by
    simp only [List.length_append, hk, zeros, List.length_replicate]
    rw [BitVec.add_assoc]; rfl
  rw [pointsToBytes_append, e]
  ac_rfl

theorem split70 (sp1 : BitVec 64) :
    memRegion (sp1 + 0x70#64) 0x2f0 =
      memRegion (sp1 + 0x70#64) 0x200 ∗ memRegion (sp1 + 0x270#64) 32 ∗ memRegion (sp1 + 0x290#64) 4 ∗
        memRegion (sp1 + 0x294#64) 12 ∗ memRegion (sp1 + 0x2a0#64) 0x10 ∗
        memRegion (sp1 + 0x2b0#64) 0xb0 := by
  rw [mr_split _ (sp1 + 0x270#64) 0x200 0xf0 0x2f0 rfl (by norm_num) (by bv_omega),
    mr_split _ (sp1 + 0x290#64) 32 0xd0 0xf0 rfl (by norm_num) (by bv_omega),
    mr_split _ (sp1 + 0x294#64) 4 0xcc 0xd0 rfl (by norm_num) (by bv_omega),
    mr_split _ (sp1 + 0x2a0#64) 12 0xc0 0xcc rfl (by norm_num) (by bv_omega),
    mr_split _ (sp1 + 0x2b0#64) 0x10 0xb0 0xc0 rfl (by norm_num) (by bv_omega)]

/-- `str wzr, [sp, #0x290]; stp q0, q1, [sp, #0x270]`. -/
theorem sblk_mem {m : Memory} {fp : BitVec 64} {rr : BitVec 5 → BitVec 64} {env : LibEnv}
    {key : List (BitVec 8)} {roK : Bool} {tl : Nat} {g : VecG} {R : SepProp} {s0 : State}
    {av : BitVec 64} {d : Nat} (hk : key.length = 32)
    (hm : m ⊨ Saves fp rr ∗ SRest2 env key roK tl g R s0 av d)
    (w0 w1 : BitVec 128) (hw0 : leBytes 16 w0 = key.take 16) (hw1 : leBytes 16 w1 = key.drop 16) :
    m.canWrite (sp1Of s0.sp + 0x290#64) 4 = true ∧
      (m.write32 (sp1Of s0.sp + 0x290#64) 0#32).canWrite (sp1Of s0.sp + 0x270#64) 16 = true ∧
      (m.write32 (sp1Of s0.sp + 0x290#64) 0#32).canWrite (sp1Of s0.sp + 0x270#64 + 16#64) 16 = true ∧
      ((m.write32 (sp1Of s0.sp + 0x290#64) 0#32).write128 (sp1Of s0.sp + 0x270#64) w0).write128
        (sp1Of s0.sp + 0x270#64 + 16#64) w1 ⊨ Saves fp rr ∗ SRest25 env key roK tl g R s0 av d := by
  have ea : sp1Of s0.sp + 0x270#64 + 0x20#64 = sp1Of s0.sp + 0x290#64 := by
    rw [BitVec.add_assoc]; rfl
  unfold SRest2 at hm
  rw [split70, low160] at hm
  have h1 : m ⊨ memRegion (sp1Of s0.sp + 0x270#64 + 0x20#64) 4 ∗ (memRegion (sp1Of s0.sp + 0x270#64) 32 ∗
      (Saves fp rr ∗ Junk s0.sp (sp1Of s0.sp) d ∗ memRegion (sp1Of s0.sp - BitVec.ofNat 64 4256) 160 ∗
        memRegion (sp1Of s0.sp - BitVec.ofNat 64 4096) 4096 ∗
        memRegion (sp1Of s0.sp) 0x60 ∗ ((sp1Of s0.sp + 0x60#64) ↦ₛ leN 8 (s0.readReg64 .x5).toNat) ∗
        ((sp1Of s0.sp + 0x68#64) ↦ₛ leN 8 (s0.readReg64 .x3).toNat) ∗
        memRegion (sp1Of s0.sp + 0x70#64) 0x200 ∗
        memRegion (sp1Of s0.sp + 0x294#64) 12 ∗ memRegion (sp1Of s0.sp + 0x2a0#64) 0x10 ∗
        memRegion (sp1Of s0.sp + 0x2b0#64) 0xb0 ∗
        SBody key roK tl g s0 av ∗ libState repC env g.q ∗ Lent env.pl ∗ R)) := by
    rw [ea]; exact Satisfies.of_eq hm (by ac_rfl)
  obtain ⟨c1, c2, c3, h2⟩ := blk_core hk h1 w0 w1 hw0 hw1
  rw [ea] at c1 c2 c3 h2
  refine ⟨c1, c2, c3, ?_⟩
  unfold SRest25
  exact Satisfies.of_eq h2 (by ac_rfl)

/-- The source of a copy inside two regions: one of them, or both when adjacent. -/
theorem carve_src {m : Memory} {s : State} {a b p : BitVec 64} {A B bs : List (BitVec 8)} {F : SepProp}
    (hm : m ⊨ (a ↦ₛ A) ∗ (b ↦ₛ B) ∗ F)
    (hRI : ReadInside s p bs [(a, A.length), (b, B.length)])
    (hRa : 0 < A.length → UserSpace.Range a A.length) (hRb : 0 < B.length → UserSpace.Range b B.length)
    (hrA : Readable s.mem a A) (hrB : Readable s.mem b B)
    (hpos : 0 < bs.length) (hn : bs.length < 2 ^ 64) :
    ∃ (base : BitVec 64) (Cs : List (BitVec 8)) (j : Nat) (Rest : SepProp),
      ((a ↦ₛ A) ∗ (b ↦ₛ B) = (base ↦ₛ Cs) ∗ Rest) ∧ j + bs.length ≤ Cs.length ∧
      p = base + BitVec.ofNat 64 j ∧ (Cs.drop j).take bs.length = bs := by
  rcases two_region hm hRI hRa hRb hn with c1 | c2 | ⟨hb, c3⟩ | ⟨ha, -, -, c4⟩
  · have := ri_len c1 hRa hn
    obtain ⟨j, hj, hp, hs⟩ := carve c1 hrA hRa hpos (by omega)
    exact ⟨a, A, j, (b ↦ₛ B), rfl, hj, hp, hs⟩
  · have := ri_len c2 hRb hn
    obtain ⟨j, hj, hp, hs⟩ := carve c2 hrB hRb hpos (by omega)
    exact ⟨b, B, j, (a ↦ₛ A), sepConj_comm _ _, hj, hp, hs⟩
  · have hR : 0 < (A ++ B).length → UserSpace.Range a (A ++ B).length := by
      rw [List.length_append]; exact rng_cat hRa (by rw [← hb]; exact hRb)
    have := ri_len c3 hR hn
    obtain ⟨j, hj, hp, hs⟩ := carve c3 (readable_append hrA (by rw [← hb]; exact hrB)) hR hpos (by omega)
    exact ⟨a, A ++ B, j, emp, by rw [sepConj_emp, pointsToBytes_append, hb], hj, hp, hs⟩
  · have hR : 0 < (B ++ A).length → UserSpace.Range b (B ++ A).length := by
      rw [List.length_append]; exact rng_cat hRb (by rw [← ha]; exact hRa)
    have := ri_len c4 hR hn
    obtain ⟨j, hj, hp, hs⟩ := carve c4 (readable_append hrB (by rw [← ha]; exact hrA)) hR hpos (by omega)
    exact ⟨b, B ++ A, j, emp, by rw [sepConj_emp, pointsToBytes_append, ha, sepConj_comm], hj, hp, hs⟩

/-- `bl memmove` at `0x224` copying `bs` from `src` (owned or read-only) to `dst`. -/
theorem sRunMemcpy {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    {key : List (BitVec 8)} {tl : Nat} {g : VecG} {s0 : State} {av : BitVec 64} {d : Nat}
    (C : SCtx cpu env ex key tl g s0 av d) {sb : State} (hrun : sb.status = .Running)
    {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {dst src : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} (hn : bs.length = n) (ro : Bool)
    (h0 : r 0#5 = dst) (h1 : r 1#5 = src) (h2 : r 2#5 = BitVec.ofNat 64 n) (F : SepProp)
    (hm : m ⊨ memRegion dst n ∗ bytesIn ro src bs ∗
      memRegion (sp1Of s0.sp - BitVec.ofNat 64 4096) 4096 ∗ F)
    (K : ∀ sf : State, After r (env.pl.base + BitVec.ofNat 64 0x224) (sp1Of s0.sp) v sf →
      sf.mem ⊨ (dst ↦ₛ bs) ∗ bytesIn ro src bs ∗ memRegion (sp1Of s0.sp - BitVec.ofNat 64 4096) 4096 ∗ F →
      Run cpu env.pl ex sf Q) :
    Run cpu env.pl ex (mkS sb (env.pl.base + BitVec.ofNat 64 0x224) r (sp1Of s0.sp) ps m v) Q := by
  have hP := placeable C.hE
  subst hn
  cases ro
  · rw [bytesIn_false] at hm
    refine Run.hook (linkOk C.hE) extern_memmove cryptoMemcpySpec (dst, src, bs)
      (memmove_hook (hooksOk C.hE)) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) F hrun
      (sf_memmove hP 0x224 (Or.inl rfl)) C.al1 ?_ ?_
    · simp only [cryptoMemcpySpec, cExtern, stackAt, externStack, mkS_readGpr, mkS_sp, upd_apply,
        BitVec.reduceEq, if_false]
      rw [sepConj_assoc, sat_pure_sep]
      exact ⟨⟨h0, h1, h2⟩, Satisfies.of_eq hm (by ac_rfl)⟩
    · intro sf hA hsf
      simp only [cryptoMemcpySpec, cExtern, stackAt, externStack] at hsf
      rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at hsf
      refine K sf hA ?_
      rw [bytesIn_false]
      exact Satisfies.of_eq hsf.2 (by ac_rfl)
  · rw [bytesIn_true] at hm
    refine Run.hook (linkOk C.hE) extern_memmove cryptoMemcpyROSpec (dst, src, bs)
      (memmoveRO_hook (hooksOk C.hE)) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) F hrun
      (sf_memmove hP 0x224 (Or.inl rfl)) C.al1 ?_ ?_
    · simp only [cryptoMemcpyROSpec, cExtern, stackAt, externStack, mkS_readGpr, mkS_sp, upd_apply,
        BitVec.reduceEq, if_false]
      rw [sepConj_assoc, sat_pure_sep]
      exact ⟨⟨h0, h1, h2⟩, Satisfies.of_eq hm (by ac_rfl)⟩
    · intro sf hA hsf
      simp only [cryptoMemcpyROSpec, cExtern, stackAt, externStack] at hsf
      rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at hsf
      refine K sf hA ?_
      rw [bytesIn_true]
      exact Satisfies.of_eq hsf.2 (by ac_rfl)

/-- `bl memmove` copying the nonce to `sp + 0x294` (at most one iovec). -/
theorem snonce {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    {key : List (BitVec 8)} {roK : Bool} {tl : Nat} {g : VecG} {R : SepProp} {s0 : State}
    {av : BitVec 64} {d : Nat} (C : SCtx cpu env ex key tl g s0 av d)
    {sb : State} (hrun : sb.status = .Running)
    {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop}
    (h0 : r 0#5 = sp1Of s0.sp + 0x294#64) (h1 : r 1#5 = s0.readReg64 .x6)
    (h2 : r 2#5 = BitVec.ofNat 64 12) (hnl : g.nonce.length = 12) (hvs : g.vs.length ≤ 1)
    (hm : m ⊨ Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ SRest25 env key roK tl g R s0 av d)
    (K : ∀ sf : State, After r (env.pl.base + BitVec.ofNat 64 0x224) (sp1Of s0.sp) v sf →
      sf.mem ⊨ Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ SRest3 env key roK tl g R s0 av d →
      Run cpu env.pl ex sf Q) :
    Run cpu env.pl ex (mkS sb (env.pl.base + BitVec.ofNat 64 0x224) r (sp1Of s0.sp) ps m v) Q := by
  have hkey := C.pre.1
  rw [seq25] at hm
  rcases hat : g.nonceAt with ro | _
  · rw [hat] at hm
    simp only [argPre] at hm
    refine sRunMemcpy C hrun hnl ro h0 h1 h2 (g.iovecsPreAt s0 ∗ (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗
      SNFr env key roK tl g R s0 av d ∗ Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs)
      (Satisfies.of_eq hm (by ac_rfl)) (fun sf hA hsf => K sf hA ?_)
    rw [seq3 env roK tl g R s0 av d hkey, hat]
    simp only [argPre]
    exact Satisfies.of_eq hsf (by ac_rfl)
  · have hv1 : g.vs.length = 1 := by
      have := (C.pre.2.2.2.2.1.1 (Or.inl (Or.inl hat))).2; omega
    obtain ⟨w, hw⟩ : ∃ w, g.vs = [w] := by
      rcases vs_cases (g := g) (by omega) with h | h
      · rw [h] at hv1; simp at hv1
      · exact h
    have hnaw : w.NoAlias := C.pre.2.2.2.1 w (by rw [hw]; simp)
    have hw1 : g.vs.head? = some w := by rw [hw]; rfl
    have hIA : g.iovecsPreAt s0 = iovecsPre [w] := by
      unfold VecG.iovecsPreAt; rw [hw]
    have hlen : w.o.length ≤ 2 ^ 48 := len_le_of_rng (C.rng.2.2.1 w hw1).1
    obtain ⟨Y, hY⟩ := pre_out w hnaw
    rw [hat, hIA, iovPre1, hY] at hm
    simp only [argPre] at hm
    have hm2 : m ⊨ ⌜ReadInside s0 (s0.readReg64 .x6) g.nonce (sRs g s0)⌝ ∗
        ((w.out ↦ₛ w.o) ∗ (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗
          (memRegion (sp1Of s0.sp + 0x294#64) 12 ∗ memRegion (sp1Of s0.sp - BitVec.ofNat 64 4096) 4096 ∗
            ⌜w.o.length = w.x.length ∧ w.chk = w.x.length⌝ ∗ Y ∗ SNFr env key roK tl g R s0 av d ∗
            Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs)) :=
      Satisfies.of_eq hm (by ac_rfl)
    obtain ⟨hRI2, hm3⟩ := sat_pure_sep.mp hm2
    have hRI := ri_one_v1 hw hlen hRI2
    obtain ⟨base, Cs, j, Rest, heq, hj, hp, hs⟩ := carve_src hm3 hRI (C.rng.2.2.1 w hw1).1
      C.rng.2.2.2.2.2.1 (C.rd0 w hw1) C.rdT (by rw [hnl]; omega) (by rw [hnl]; omega)
    rw [← sepConj_assoc, heq, out_split base Cs j g.nonce.length hj, hs, ← hp] at hm3
    refine sRunMemcpy C hrun hnl false h0 h1 h2
      ((((base ↦ₛ Cs.take j) ∗ ((base + BitVec.ofNat 64 (j + g.nonce.length)) ↦ₛ Cs.drop (j + g.nonce.length))) ∗
        Rest) ∗ ⌜w.o.length = w.x.length ∧ w.chk = w.x.length⌝ ∗ Y ∗ SNFr env key roK tl g R s0 av d ∗
          Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs)
      (by rw [bytesIn_false]; exact Satisfies.of_eq hm3 (by ac_rfl)) (fun sf hA hsf => K sf hA ?_)
    rw [seq3 env roK tl g R s0 av d hkey, hat, hIA, iovPre1, hY]
    simp only [argPre]
    have h5 : sf.mem ⊨ ((w.out ↦ₛ w.o) ∗ (s0.readReg64 .x3 ↦ₛ g.tagBuf)) ∗
        (((sp1Of s0.sp + 0x294#64) ↦ₛ g.nonce) ∗ memRegion (sp1Of s0.sp - BitVec.ofNat 64 4096) 4096 ∗
          ⌜w.o.length = w.x.length ∧ w.chk = w.x.length⌝ ∗ Y ∗ SNFr env key roK tl g R s0 av d ∗
          Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs) := by
      rw [heq, out_split base Cs j g.nonce.length hj, hs, ← hp]
      rw [bytesIn_false] at hsf
      exact Satisfies.of_eq hsf (by ac_rfl)
    exact Satisfies.of_eq (sat_pure_intro hRI2 h5) (by ac_rfl)

end ChachaPoly2GlueSeal

end
end

section
section
/-! # The assembly path of `chacha20_poly1305_openv_detached` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueOpen

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen.W

theorem vkeep {v : BitVec 5 → BitVec 128} {x y : BitVec 128} {k : BitVec 5} (hk : 8 ≤ k.toNat) :
    upd (upd v 0#5 x) 1#5 y k = v k := by
  have h0 : k ≠ 0#5 := by intro h; subst h; simp at hk
  have h1 : k ≠ 1#5 := by intro h; subst h; simp at hk
  simp only [upd_apply, h0, h1, if_false]

theorem key_reads {m : Memory} {a : BitVec 64} {key : List (BitVec 8)} (hrd : Readable m a key)
    (hk : key.length = 32) :
    m.canRead (a + 0#64) 16 = true ∧ m.canRead (a + 0#64 + 16#64) 16 = true ∧
      leBytes 16 (m.read128 (a + 0#64)) = key.take 16 ∧
      leBytes 16 (m.read128 (a + 0#64 + 16#64)) = key.drop 16 := by
  rw [BitVec.add_zero]
  refine ⟨?_, canRead_slice hrd 16 16 (by omega), ?_, ?_⟩
  · have := canRead_slice hrd 0 16 (by omega)
    rwa [BitVec.add_zero] at this
  · have := leBytes_read128 hrd 0 (by omega)
    rwa [BitVec.add_zero, List.drop_zero] at this
  · rw [leBytes_read128 hrd 16 (by omega), List.take_of_length_le (by simp [hk])]

theorem iov_read {m : Memory} {iv : BitVec 64} {w : IoBuf}
    (hrd : Readable m iv ([w].flatMap (·.iovecBytes))) (hl : w.x.length < 2 ^ 64) :
    m.canRead (iv + 0#64) 8 = true ∧ m.canRead (iv + 0#64 + 8#64) 8 = true ∧
      m.canRead (iv + 0x10#64) 8 = true ∧
      m.read64 (iv + 0#64) = w.out ∧ m.read64 (iv + 0#64 + 8#64) = w.inp ∧
      m.read64 (iv + 0x10#64) = BitVec.ofNat 64 w.x.length := by
  have hb : [w].flatMap (·.iovecBytes) = leN 8 w.out.toNat ++ (leN 8 w.inp.toNat ++ leN 8 w.x.length) := by
    simp [IoBuf.iovecBytes]
  rw [hb] at hrd
  have e8 : iv + 0#64 + 8#64 = iv + BitVec.ofNat 64 8 := by rw [BitVec.add_zero]
  have hlen : (leN 8 w.out.toNat ++ (leN 8 w.inp.toNat ++ leN 8 w.x.length)).length = 24 := by
    simp only [List.length_append, leN8_length]
  rw [e8]
  refine ⟨canRead_slice hrd 0 8 (by omega), canRead_slice hrd 8 8 (by omega),
    canRead_slice hrd 16 8 (by omega),
    read64_leN hrd 0 _ (by omega) ?_, read64_leN hrd 8 _ (by omega) ?_, read64_leN hrd 16 _ (by omega) ?_⟩
  · rw [List.drop_zero, List.take_left' (leN8_length _)]
  · rw [List.drop_left' (leN8_length _), List.take_left' (leN8_length _)]
  · rw [show (16 : Nat) = 8 + 8 from rfl, ← List.drop_drop, List.drop_left' (leN8_length _),
      List.drop_left' (leN8_length _), List.take_of_length_le (by rw [leN8_length]),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]

end ChachaPoly2GlueOpen

end
end

section
section
/-! # The assembly path with at most one iovec (`0x200`, `0x228`–`0x230`, `0x358`–`0x374`,
`0x650`–`0x668`)

After the key block and the nonce copy, `b.lo` takes `0x358` (`x23 < 2`), which zeroes the extra
ciphertext's pointer and length in the data block; the first iovec's pointers and length go to
`x0`–`x2` (or zeros), the AAD chunk's to `x3`, `x4` (or zeros), and the kernel follows at `0x668`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSeal

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPoly2GlueOpen.W

/-- Everything but the saves after `0x35c` (the data block complete, no extra ciphertext). -/
def SRest4 (env : LibEnv) (key : List (BitVec 8)) (roK : Bool) (tl : Nat) (g : VecG) (R : SepProp)
    (s0 : State) (av : BitVec 64) (d : Nat) : SepProp :=
  Junk s0.sp (sp1Of s0.sp) d ∗ memRegion (sp1Of s0.sp - BitVec.ofNat 64 4256) 160 ∗
    memRegion (sp1Of s0.sp - BitVec.ofNat 64 4096) 4096 ∗
    memRegion (sp1Of s0.sp) 0x60 ∗ ((sp1Of s0.sp + 0x60#64) ↦ₛ leN 8 (s0.readReg64 .x5).toNat) ∗
    ((sp1Of s0.sp + 0x68#64) ↦ₛ leN 8 (s0.readReg64 .x3).toNat) ∗
    memRegion (sp1Of s0.sp + 0x70#64) 0x200 ∗ ((sp1Of s0.sp + 0x270#64) ↦ₛ kdata key g.nonce 0#64 []) ∗
    memRegion (sp1Of s0.sp + 0x2b0#64) 0xb0 ∗
    SBody key roK tl g s0 av ∗ libState repC env g.q ∗ Lent env.pl ∗ R

/-- What the kernel call keeps aside. -/
def SZr (env : LibEnv) (key : List (BitVec 8)) (roK : Bool) (tl : Nat) (g : VecG) (R : SepProp)
    (s0 : State) (av : BitVec 64) (d : Nat) : SepProp :=
  Junk s0.sp (sp1Of s0.sp) d ∗ memRegion (sp1Of s0.sp - BitVec.ofNat 64 4256) 160 ∗
    memRegion (sp1Of s0.sp - BitVec.ofNat 64 4096) 4016 ∗
    memRegion (sp1Of s0.sp) 0x60 ∗ ((sp1Of s0.sp + 0x60#64) ↦ₛ leN 8 (s0.readReg64 .x5).toNat) ∗
    ((sp1Of s0.sp + 0x68#64) ↦ₛ leN 8 (s0.readReg64 .x3).toNat) ∗
    memRegion (sp1Of s0.sp + 0x70#64) 0x200 ∗ memRegion (sp1Of s0.sp + 0x2b0#64) 0xb0 ∗
    bytesIn roK (s0.readReg64 .x0) key ∗
    wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 tl] ∗
    arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as ∗
    (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗ libState repC env g.q ∗ R

theorem eq4 (env : LibEnv) (key : List (BitVec 8)) (roK : Bool) (tl : Nat) (g : VecG) (R : SepProp)
    (s0 : State) (av : BitVec 64) (d : Nat) :
    SRest4 env key roK tl g R s0 av d = ((sp1Of s0.sp + 0x270#64) ↦ₛ kdata key g.nonce 0#64 []) ∗
      memRegion (sp1Of s0.sp - BitVec.ofNat 64 80) 80 ∗ g.iovecsPreAt s0 ∗ aadPre s0 (sRs g s0) g.as ∗
      (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗ argPre g.nonceAt s0 (sRs g s0) (s0.readReg64 .x6) g.nonce ∗
      Lent env.pl ∗ SZr env key roK tl g R s0 av d := by
  unfold SRest4 SZr SBody
  rw [low80]
  ac_rfl

theorem srest4_body {m : Memory} {fp : BitVec 64} {rr : BitVec 5 → BitVec 64} {env : LibEnv}
    {key : List (BitVec 8)} {roK : Bool} {tl : Nat} {g : VecG} {R : SepProp} {s0 : State}
    {av : BitVec 64} {d : Nat} (h : m ⊨ Saves fp rr ∗ SRest4 env key roK tl g R s0 av d) :
    m ⊨ SBody key roK tl g s0 av ∗ (Saves fp rr ∗ Junk s0.sp (sp1Of s0.sp) d ∗
      memRegion (sp1Of s0.sp - BitVec.ofNat 64 4256) 160 ∗
      memRegion (sp1Of s0.sp - BitVec.ofNat 64 4096) 4096 ∗
      memRegion (sp1Of s0.sp) 0x60 ∗ ((sp1Of s0.sp + 0x60#64) ↦ₛ leN 8 (s0.readReg64 .x5).toNat) ∗
      ((sp1Of s0.sp + 0x68#64) ↦ₛ leN 8 (s0.readReg64 .x3).toNat) ∗
      memRegion (sp1Of s0.sp + 0x70#64) 0x200 ∗ ((sp1Of s0.sp + 0x270#64) ↦ₛ kdata key g.nonce 0#64 []) ∗
      memRegion (sp1Of s0.sp + 0x2b0#64) 0xb0 ∗ libState repC env g.q ∗ Lent env.pl ∗ R) := by
  unfold SRest4 at h
  exact Satisfies.of_eq h (by ac_rfl)

theorem iovAt_le1 (g : VecG) (s0 : State) (h : g.vs.length ≤ 1) : g.iovecsPreAt s0 = iovecsPre g.vs := by
  unfold VecG.iovecsPreAt
  rcases vs_cases h with h1 | ⟨w, h1⟩ <;> rw [h1]

theorem iovPostAt_le1 (g : VecG) (ys : List (List (BitVec 8))) (h : g.vs.length ≤ 1) :
    g.iovecsPostAt ys = iovecsPost g.vs ys := by
  unfold VecG.iovecsPostAt
  rcases vs_cases h with h1 | ⟨w, h1⟩ <;> rw [h1]

theorem head_one {g : VecG} {w : IoBuf} (hvs : g.vs.length ≤ 1) (hw : g.vs.head? = some w) : g.vs = [w] := by
  rcases vs_cases hvs with h | ⟨w', h⟩
  · rw [h] at hw; cases hw
  · rw [h] at hw ⊢; simp at hw; rw [hw]

/-- `bl chacha20_poly1305_seal` at `0x66c` (at most one iovec, no extra ciphertext), outside the one
shape the kernel's contract cannot take. -/
theorem s668w (S : SSibs) {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    {key : List (BitVec 8)} {roK : Bool} {tl : Nat} {g : VecG} {R : SepProp} {s0 : State}
    {av : BitVec 64} {d : Nat} (C : SCtx cpu env ex key tl g s0 av d)
    {sb : State} (hrun : sb.status = .Running)
    {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (hio0 : g.vs = [] → r 0#5 = 0#64 ∧ r 1#5 = 0#64 ∧ (r 2#5).toNat = 0)
    (hio1 : ∀ w, g.vs = [w] → r 0#5 = w.out ∧ r 1#5 = w.inp ∧ (r 2#5).toNat = w.x.length)
    (had0 : g.as = [] → r 3#5 = 0#64 ∧ (r 4#5).toNat = 0)
    (had1 : ∀ a, g.as = [a] → r 3#5 = a.addr ∧ (r 4#5).toNat = a.bytes.length)
    (h25 : r 25#5 = BitVec.ofNat 64 tl) (h29 : r 29#5 = s0.sp + 0xffffffffffffffa0#64)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hvs : g.vs.length ≤ 1) (has : g.as.length ≤ 1) (hnl : g.nonce.length = 12)
    (hroom : tl ≤ g.tagBuf.length) (htot : (inputs g.vs).length < 2 ^ 38 - 64)
    (hm : m ⊨ Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ SRest4 env key roK tl g R s0 av d) :
    Run cpu env.pl ex (mkS sb (env.pl.base + BitVec.ofNat 64 0x668) r (sp1Of s0.sp) ps m v)
      (SGoal cpu env (key, roK, tl, g) R s0) := by
  obtain ⟨hkey, htl1, htl16, hna, hshape, hsz, hx2, hx4, hlc, hx7⟩ := C.pre
  have htk : g.vs.take 1 = g.vs := List.take_of_length_le hvs
  rw [eq4, iovAt_le1 g s0 hvs] at hm
  have h' : m ⊨ iovecsPre (g.vs.take 1) ∗ aadPre s0 (sRs g s0) g.as ∗ (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗
      (((sp1Of s0.sp + 0x270#64) ↦ₛ kdata key g.nonce 0#64 []) ∗
        memRegion (sp1Of s0.sp - BitVec.ofNat 64 80) 80 ∗ Lent env.pl ∗
        (argPre g.nonceAt s0 (sRs g s0) (s0.readReg64 .x6) g.nonce ∗
          Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ SZr env key roK tl g R s0 av d)) := by
    rw [htk]; exact Satisfies.of_eq hm (by ac_rfl)
  have hcode : sealErrChacha g.tagBuf.length tl g.nonce.length (inputs g.vs).length = none := by
    unfold sealErrChacha; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rcases skargs key g.nonce (mkS sb (env.pl.base + BitVec.ofNat 64 12224)
      (upd (upd r 5#5 (sp1Of s0.sp + 0x270#64)) 30#5 (env.pl.base + BitVec.ofNat 64 0x66c + 4#64))
      (sp1Of s0.sp) ps m v) rfl hna hshape C.rng.2.2.1 C.rng.2.2.2.2.1 C.rng.2.2.2.2.2.1 C.rd0 C.rdT
      has hsz.2 (r 0#5) (r 1#5) (r 3#5) (r 2#5).toNat (r 4#5).toNat hio0
      (fun w hw => hio1 w (head_one hvs hw)) had0 had1 h' with hk
  · obtain ⟨io, adAt, ad, W, hx, hxo, hnaio, had, hout, hinp, hn2, hn4, hBio, hBad, hmK, hpost⟩ := hk
    rw [htk] at hx hpost
    refine sk668 S C hrun (io := io) (adAt := adAt) (ad := ad) (xe := []) (roE := false) (exPtr := 0#64)
      (Z := W ∗ argPre g.nonceAt s0 (sRs g s0) (s0.readReg64 .x6) g.nonce ∗
        Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ SZr env key roK tl g R s0 av d)
      hnaio hxo hn2 hn4 (by rw [hx]; simp only [List.length_nil, Nat.add_zero]; exact htot)
      hinp hout hBio hBad (fun h => absurd h (by simp)) h25 h29 hv hroom hcode
      (by rw [List.append_nil, hx, had]) ?_ ?_
    · rw [bytesIn_false, pointsToBytes_nil, emp_sepConj]
      exact Satisfies.of_eq hmK (by ac_rfl)
    · rw [bytesIn_false, pointsToBytes_nil, emp_sepConj]
      refine Entails.trans (Entails.of_eq (by ac_rfl : _ =
        (io.post (chacha20Encrypt key 1#32 g.nonce io.x ++ io.o.drop io.x.length) ∗ argPost adAt (r 3#5) ad ∗ W) ∗
        (argPre g.nonceAt s0 (sRs g s0) (s0.readReg64 .x6) g.nonce ∗
          Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ SZr env key roK tl g R s0 av d))) ?_
      refine Entails.trans (sepConj_mono hpost (sepConj_mono (arg_pre_post _ _ _ _ _) (Entails.refl _))) ?_
      unfold KNeed SUPost SZr
      rw [iovPostAt_le1 g _ hvs]
      exact Entails.of_eq (by ac_rfl)

theorem s668 (S : SSibs) {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    {key : List (BitVec 8)} {roK : Bool} {tl : Nat} {g : VecG} {R : SepProp} {s0 : State}
    {av : BitVec 64} {d : Nat} (C : SCtx cpu env ex key tl g s0 av d)
    {sb : State} (hrun : sb.status = .Running)
    {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (hio0 : g.vs = [] → r 0#5 = 0#64 ∧ r 1#5 = 0#64 ∧ (r 2#5).toNat = 0)
    (hio1 : ∀ w, g.vs = [w] → r 0#5 = w.out ∧ r 1#5 = w.inp ∧ (r 2#5).toNat = w.x.length)
    (had0 : g.as = [] → r 3#5 = 0#64 ∧ (r 4#5).toNat = 0)
    (had1 : ∀ a, g.as = [a] → r 3#5 = a.addr ∧ (r 4#5).toNat = a.bytes.length)
    (h25 : r 25#5 = BitVec.ofNat 64 tl) (h29 : r 29#5 = s0.sp + 0xffffffffffffffa0#64)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hvs : g.vs.length ≤ 1) (has : g.as.length ≤ 1) (hnl : g.nonce.length = 12)
    (hroom : tl ≤ g.tagBuf.length) (htot : (inputs g.vs).length < 2 ^ 38 - 64)
    (hm : m ⊨ Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ SRest4 env key roK tl g R s0 av d) :
    Run cpu env.pl ex (mkS sb (env.pl.base + BitVec.ofNat 64 0x668) r (sp1Of s0.sp) ps m v)
      (SGoal cpu env (key, roK, tl, g) R s0) := by
  exact s668w S C hrun hio0 hio1 had0 had1 h25 h29 hv hvs has hnl hroom htot hm

/-- `mov x3, xzr; mov x4, xzr` (no AAD chunk), from `0x660`. -/
theorem s660 (S : SSibs) {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    {key : List (BitVec 8)} {roK : Bool} {tl : Nat} {g : VecG} {R : SepProp} {s0 : State}
    {av : BitVec 64} {d : Nat} (C : SCtx cpu env ex key tl g s0 av d)
    {sb : State} (hrun : sb.status = .Running)
    {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (hio0 : g.vs = [] → r 0#5 = 0#64 ∧ r 1#5 = 0#64 ∧ (r 2#5).toNat = 0)
    (hio1 : ∀ w, g.vs = [w] → r 0#5 = w.out ∧ r 1#5 = w.inp ∧ (r 2#5).toNat = w.x.length)
    (has0 : g.as = [])
    (h25 : r 25#5 = BitVec.ofNat 64 tl) (h29 : r 29#5 = s0.sp + 0xffffffffffffffa0#64)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hvs : g.vs.length ≤ 1) (hnl : g.nonce.length = 12)
    (hroom : tl ≤ g.tagBuf.length) (htot : (inputs g.vs).length < 2 ^ 38 - 64)
    (hm : m ⊨ Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ SRest4 env key roK tl g R s0 av d) :
    Run cpu env.pl ex (mkS sb (env.pl.base + BitVec.ofNat 64 0x660) r (sp1Of s0.sp) ps m v)
      (SGoal cpu env (key, roK, tl, g) R s0) := by
  have hP := placeable C.hE
  refine Run.step hrun (sfw hP 0x660 _) (ex_mov_xzr 3#5 (by decide)) ?_
  rw [pc4]
  refine Run.step hrun (sfw hP 0x664 _) (ex_mov_xzr 4#5 (by decide)) ?_
  rw [pc4]
  refine s668 S C hrun (fun h => ?_) (fun w h => ?_) (fun _ => ?_) (fun a h => ?_) ?_ ?_ hv hvs
    (by rw [has0]; simp) hnl hroom htot hm
  · simp only [upd_apply, BitVec.reduceEq, if_false]; exact hio0 h
  · simp only [upd_apply, BitVec.reduceEq, if_false]; exact hio1 w h
  · simp
  · rw [has0] at h; cases h
  · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h25
  · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h29

/-- `ldp x3, x4, [x19]` (one AAD chunk), `b` to `0x668`, from `0x370`. -/
theorem s370 (S : SSibs) {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    {key : List (BitVec 8)} {roK : Bool} {tl : Nat} {g : VecG} {R : SepProp} {s0 : State}
    {av : BitVec 64} {d : Nat} (C : SCtx cpu env ex key tl g s0 av d)
    {sb : State} (hrun : sb.status = .Running)
    {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (hio0 : g.vs = [] → r 0#5 = 0#64 ∧ r 1#5 = 0#64 ∧ (r 2#5).toNat = 0)
    (hio1 : ∀ w, g.vs = [w] → r 0#5 = w.out ∧ r 1#5 = w.inp ∧ (r 2#5).toNat = w.x.length)
    {a : AadChunk} (has1 : g.as = [a]) (h19 : r 19#5 = av)
    (h25 : r 25#5 = BitVec.ofNat 64 tl) (h29 : r 29#5 = s0.sp + 0xffffffffffffffa0#64)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hvs : g.vs.length ≤ 1) (hnl : g.nonce.length = 12)
    (hroom : tl ≤ g.tagBuf.length) (htot : (inputs g.vs).length < 2 ^ 38 - 64)
    (hm : m ⊨ Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ SRest4 env key roK tl g R s0 av d) :
    Run cpu env.pl ex (mkS sb (env.pl.base + BitVec.ofNat 64 0x370) r (sp1Of s0.sp) ps m v)
      (SGoal cpu env (key, roK, tl, g) R s0) := by
  have hP := placeable C.hE
  have hrdA := (sbody_rd (srest4_body hm)).2.2.2
  rw [has1] at hrdA
  have hl : a.bytes.length < 2 ^ 64 := by
    have := C.pre.2.2.2.2.2.1.2
    rw [has1] at this
    simpa [aadOf] using this
  obtain ⟨c1, c2, e1, e2⟩ := aad_read hrdA hl
  rw [← h19] at c1 c2 e1 e2
  refine Run.step hrun (sfw hP 0x370 _)
    (ex_ldp64_gpr 3#5 4#5 19#5 (by decide) (by decide) (by decide) 0#64 c1 c2) ?_
  rw [pc4, e1, e2]
  refine Run.step hrun (sfw hP 0x374 (.b 0x2f4#64)) (ex_b _) ?_
  rw [show env.pl.base + BitVec.ofNat 64 (0x370 + 4) + 0x2f4#64 = env.pl.base + BitVec.ofNat 64 0x668 by
    rw [BitVec.add_assoc]; rfl]
  refine s668 S C hrun (fun h => ?_) (fun w h => ?_) (fun h => ?_) (fun a' h => ?_) ?_ ?_ hv hvs
    (by rw [has1]; simp) hnl hroom htot hm
  · simp only [upd_apply, BitVec.reduceEq, if_false]; exact hio0 h
  · simp only [upd_apply, BitVec.reduceEq, if_false]; exact hio1 w h
  · rw [has1] at h; cases h
  · rw [has1] at h
    obtain rfl : a = a' := by simpa using h
    simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
    exact ⟨trivial, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]⟩
  · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h25
  · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h29

/-- `ldp x0, x1, [x22]; ldr x2, [x22, #0x10]; cbz x20` (one iovec), from `0x364`. -/
theorem s364 (S : SSibs) {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    {key : List (BitVec 8)} {roK : Bool} {tl : Nat} {g : VecG} {R : SepProp} {s0 : State}
    {av : BitVec 64} {d : Nat} (C : SCtx cpu env ex key tl g s0 av d)
    {sb : State} (hrun : sb.status = .Running)
    {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {w : IoBuf} (hw : g.vs = [w])
    (h19 : r 19#5 = av) (h20 : (r 20#5).toNat = g.as.length) (h22 : r 22#5 = s0.readReg64 .x1)
    (h25 : r 25#5 = BitVec.ofNat 64 tl) (h29 : r 29#5 = s0.sp + 0xffffffffffffffa0#64)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (has : g.as.length ≤ 1) (hnl : g.nonce.length = 12)
    (hroom : tl ≤ g.tagBuf.length) (htot : (inputs g.vs).length < 2 ^ 38 - 64)
    (hm : m ⊨ Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ SRest4 env key roK tl g R s0 av d) :
    Run cpu env.pl ex (mkS sb (env.pl.base + BitVec.ofNat 64 0x364) r (sp1Of s0.sp) ps m v)
      (SGoal cpu env (key, roK, tl, g) R s0) := by
  have hP := placeable C.hE
  have hvs : g.vs.length ≤ 1 := by rw [hw]; simp
  have hxl : w.x.length < 2 ^ 64 := by
    have := C.pre.2.2.2.2.2.1.1; rw [hw, inputs1] at this; exact this
  have hrdI := (sbody_rd (srest4_body hm)).2.2.1
  rw [hw] at hrdI
  obtain ⟨d1, d2, d3, e1, e2, e3⟩ := iov_read hrdI hxl
  rw [← h22] at d1 d2 d3 e1 e2 e3
  refine Run.step hrun (sfw hP 0x364 _)
    (ex_ldp64_gpr 0#5 1#5 22#5 (by decide) (by decide) (by decide) 0#64 d1 d2) ?_
  rw [pc4, e1, e2]
  refine Run.step hrun (sfw hP 0x368 _) (ex_ldr64_gpr 2#5 22#5 (by decide) (by decide) 0x10#64 ?_) ?_
  · simp only [upd_apply, BitVec.reduceEq, if_false]; exact d3
  rw [pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false]
  rw [e3]
  refine Run.step hrun (sfw hP 0x36c (.cbz .W64 false (.gpr 20#5) 0x2f4#64)) (ex_cbz _ (by decide) _) ?_
  simp only [upd_apply, BitVec.reduceEq, if_false]
  have hio0 : ∀ x0 x1 x2 : BitVec 64, g.vs = [] → x0 = 0#64 ∧ x1 = 0#64 ∧ x2.toNat = 0 := by
    intro _ _ _ h; rw [hw] at h; cases h
  rcases as_cases has with ha0 | ⟨a, ha1⟩
  · have hz : r 20#5 = 0#64 := by
      apply BitVec.eq_of_toNat_eq; rw [h20, ha0]; rfl
    rw [if_pos hz, show env.pl.base + BitVec.ofNat 64 (0x368 + 4) + 0x2f4#64 =
      env.pl.base + BitVec.ofNat 64 0x660 by rw [BitVec.add_assoc]; rfl]
    refine s660 S C hrun (fun h => hio0 _ _ _ h) (fun w' h => ?_) ha0 ?_ ?_ hv hvs hnl hroom htot hm
    · rw [hw] at h; obtain rfl : w = w' := by simpa using h
      simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
      exact ⟨trivial, trivial, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxl]⟩
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h25
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h29
  · have hnz : r 20#5 ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h; rw [h20, ha1] at this; simp at this
    rw [if_neg hnz, pc4]
    refine s370 S C hrun (fun h => hio0 _ _ _ h) (fun w' h => ?_) ha1 ?_ ?_ ?_ hv hvs hnl hroom htot hm
    · rw [hw] at h; obtain rfl : w = w' := by simpa using h
      simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
      exact ⟨trivial, trivial, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxl]⟩
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h19
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h25
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h29

/-- `mov x1, xzr; mov x0, xzr; mov x2, xzr; cbnz x20` (no iovec), from `0x650`. -/
theorem s650 (S : SSibs) {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    {key : List (BitVec 8)} {roK : Bool} {tl : Nat} {g : VecG} {R : SepProp} {s0 : State}
    {av : BitVec 64} {d : Nat} (C : SCtx cpu env ex key tl g s0 av d)
    {sb : State} (hrun : sb.status = .Running)
    {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (hv0 : g.vs = [])
    (h19 : r 19#5 = av) (h20 : (r 20#5).toNat = g.as.length)
    (h25 : r 25#5 = BitVec.ofNat 64 tl) (h29 : r 29#5 = s0.sp + 0xffffffffffffffa0#64)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (has : g.as.length ≤ 1) (hnl : g.nonce.length = 12)
    (hroom : tl ≤ g.tagBuf.length) (htot : (inputs g.vs).length < 2 ^ 38 - 64)
    (hm : m ⊨ Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ SRest4 env key roK tl g R s0 av d) :
    Run cpu env.pl ex (mkS sb (env.pl.base + BitVec.ofNat 64 0x650) r (sp1Of s0.sp) ps m v)
      (SGoal cpu env (key, roK, tl, g) R s0) := by
  have hP := placeable C.hE
  have hvs : g.vs.length ≤ 1 := by rw [hv0]; simp
  refine Run.step hrun (sfw hP 0x650 _) (ex_mov_xzr 1#5 (by decide)) ?_
  rw [pc4]
  refine Run.step hrun (sfw hP 0x654 _) (ex_mov_xzr 0#5 (by decide)) ?_
  rw [pc4]
  refine Run.step hrun (sfw hP 0x658 _) (ex_mov_xzr 2#5 (by decide)) ?_
  rw [pc4]
  refine Run.step hrun (sfw hP 0x65c (.cbz .W64 true (.gpr 20#5) 0xfffffffffffffd14#64))
    (ex_cbnz _ (by decide) _) ?_
  simp only [upd_apply, BitVec.reduceEq, if_false]
  have hio1 : ∀ x0 x1 x2 : BitVec 64, ∀ w, g.vs = [w] → x0 = w.out ∧ x1 = w.inp ∧ x2.toNat = w.x.length := by
    intro _ _ _ w h; rw [hv0] at h; cases h
  rcases as_cases has with ha0 | ⟨a, ha1⟩
  · have hz : r 20#5 = 0#64 := by
      apply BitVec.eq_of_toNat_eq; rw [h20, ha0]; rfl
    rw [if_pos hz, pc4]
    refine s660 S C hrun (fun _ => ?_) (fun w h => hio1 _ _ _ w h) ha0 ?_ ?_ hv hvs hnl hroom htot hm
    · simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
      exact ⟨trivial, trivial, rfl⟩
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h25
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h29
  · have hnz : r 20#5 ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h; rw [h20, ha1] at this; simp at this
    rw [if_neg hnz, show env.pl.base + BitVec.ofNat 64 (0x658 + 4) + 0xfffffffffffffd14#64 =
      env.pl.base + BitVec.ofNat 64 0x370 by rw [BitVec.add_assoc]; rfl]
    refine s370 S C hrun (fun _ => ?_) (fun w h => hio1 _ _ _ w h) ha1 ?_ ?_ ?_ hv hvs hnl hroom htot hm
    · simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
      exact ⟨trivial, trivial, rfl⟩
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h19
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h25
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h29

theorem kdata_split (sp1 : BitVec 64) {key nonce : List (BitVec 8)} (hk : key.length = 32)
    (hnl : nonce.length = 12) :
    ((sp1 + 0x270#64) ↦ₛ kdata key nonce 0#64 []) = ((sp1 + 0x270#64) ↦ₛ ((key ++ zeros 4) ++ nonce)) ∗
      ((sp1 + 0x2a0#64) ↦ₛ leN 8 (0#64).toNat) ∗ ((sp1 + 0x2a8#64) ↦ₛ leN 8 (0#64).toNat) := by
  have e : kdata key nonce 0#64 [] = ((key ++ zeros 4) ++ nonce) ++ (leN 8 (0#64).toNat ++ leN 8 (0#64).toNat) := by
    simp only [kdata, List.append_assoc]; rfl
  have l1 : ((key ++ zeros 4) ++ nonce).length = 48 := by simp [hk, hnl, zeros]
  rw [e, pointsToBytes_append (sp1 + 0x270#64) ((key ++ zeros 4) ++ nonce), l1,
    show sp1 + 0x270#64 + BitVec.ofNat 64 48 = sp1 + 0x2a0#64 by rw [BitVec.add_assoc]; rfl,
    pointsToBytes_append (sp1 + 0x2a0#64) (leN 8 (0#64).toNat), leN8_length,
    show sp1 + 0x2a0#64 + BitVec.ofNat 64 8 = sp1 + 0x2a8#64 by rw [BitVec.add_assoc]; rfl]

/-- `str xzr, [sp, #0x2a8]; str xzr, [sp, #0x2a0]`. -/
theorem zero_cells {m : Memory} {fp : BitVec 64} {rr : BitVec 5 → BitVec 64} {env : LibEnv}
    {key : List (BitVec 8)} {roK : Bool} {tl : Nat} {g : VecG} {R : SepProp} {s0 : State}
    {av : BitVec 64} {d : Nat} (hk : key.length = 32) (hnl : g.nonce.length = 12)
    (hm : m ⊨ Saves fp rr ∗ SRest3 env key roK tl g R s0 av d) :
    m.canWrite (sp1Of s0.sp + 0x2a8#64) 8 = true ∧
      (m.write64 (sp1Of s0.sp + 0x2a8#64) 0#64).canWrite (sp1Of s0.sp + 0x2a0#64) 8 = true ∧
      (m.write64 (sp1Of s0.sp + 0x2a8#64) 0#64).write64 (sp1Of s0.sp + 0x2a0#64) 0#64 ⊨
        Saves fp rr ∗ SRest4 env key roK tl g R s0 av d := by
  unfold SRest3 at hm
  rw [mr_split (sp1Of s0.sp + 0x2a0#64) (sp1Of s0.sp + 0x2a8#64) 8 8 0x10 rfl (by norm_num)
    (by rw [BitVec.add_assoc]; rfl)] at hm
  have h1 : m ⊨ memRegion (sp1Of s0.sp + 0x2a8#64) 8 ∗ (memRegion (sp1Of s0.sp + 0x2a0#64) 8 ∗
      (Saves fp rr ∗ Junk s0.sp (sp1Of s0.sp) d ∗ memRegion (sp1Of s0.sp - BitVec.ofNat 64 4256) 160 ∗
        memRegion (sp1Of s0.sp - BitVec.ofNat 64 4096) 4096 ∗
        memRegion (sp1Of s0.sp) 0x60 ∗ ((sp1Of s0.sp + 0x60#64) ↦ₛ leN 8 (s0.readReg64 .x5).toNat) ∗
        ((sp1Of s0.sp + 0x68#64) ↦ₛ leN 8 (s0.readReg64 .x3).toNat) ∗
        memRegion (sp1Of s0.sp + 0x70#64) 0x200 ∗
        ((sp1Of s0.sp + 0x270#64) ↦ₛ ((key ++ zeros 4) ++ g.nonce)) ∗
        memRegion (sp1Of s0.sp + 0x2b0#64) 0xb0 ∗
        SBody key roK tl g s0 av ∗ libState repC env g.q ∗ Lent env.pl ∗ R)) :=
    Satisfies.of_eq hm (by ac_rfl)
  obtain ⟨w1, h2⟩ := region8_cell h1
  have h3 := Satisfies.of_eq h2 (by rw [sepConj_left_comm])
  obtain ⟨w2, h4⟩ := region8_cell h3
  have h5 := Satisfies.of_eq h4 (by rw [sepConj_left_comm])
  have ca := (sat64_read h5).2.2
  have w5 := sat64_write h5 0#64
  have h6 := Satisfies.of_eq w5 (by rw [sepConj_left_comm])
  have cb := (sat64_read h6).2.2
  have w7 := sat64_write h6 0#64
  refine ⟨ca, cb, ?_⟩
  rw [cell_bytes, cell_bytes] at w7
  unfold SRest4
  rw [kdata_split _ hk hnl]
  exact Satisfies.of_eq w7 (by ac_rfl)

/-- The stores at `0x358`, then `cbz x24` to `0x650` (no iovec) or on to `0x364`. -/
theorem s358 (S : SSibs) {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    {key : List (BitVec 8)} {roK : Bool} {tl : Nat} {g : VecG} {R : SepProp} {s0 : State}
    {av : BitVec 64} {d : Nat} (C : SCtx cpu env ex key tl g s0 av d)
    {sb : State} (hrun : sb.status = .Running)
    {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (h19 : r 19#5 = av) (h20 : (r 20#5).toNat = g.as.length) (h22 : r 22#5 = s0.readReg64 .x1)
    (h24 : (r 24#5).toNat = g.vs.length)
    (h25 : r 25#5 = BitVec.ofNat 64 tl) (h29 : r 29#5 = s0.sp + 0xffffffffffffffa0#64)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hvs : g.vs.length ≤ 1) (has : g.as.length ≤ 1) (hnl : g.nonce.length = 12)
    (hroom : tl ≤ g.tagBuf.length) (htot : (inputs g.vs).length < 2 ^ 38 - 64)
    (hm : m ⊨ Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ SRest3 env key roK tl g R s0 av d) :
    Run cpu env.pl ex (mkS sb (env.pl.base + BitVec.ofNat 64 0x358) r (sp1Of s0.sp) ps m v)
      (SGoal cpu env (key, roK, tl, g) R s0) := by
  have hP := placeable C.hE
  obtain ⟨c1, c2, hm'⟩ := zero_cells C.pre.1 hnl hm
  refine Run.step hrun (sfw hP 0x358 _) (ex_str64_xzr_sp 0x2a8#64 C.al1 c1) ?_
  rw [pc4]
  refine Run.step hrun (sfw hP 0x35c _) (ex_str64_xzr_sp 0x2a0#64 C.al1 c2) ?_
  rw [pc4]
  refine Run.step hrun (sfw hP 0x360 (.cbz .W64 false (.gpr 24#5) 0x2f0#64)) (ex_cbz _ (by decide) _) ?_
  rcases vs_cases hvs with hv0 | ⟨w, hw⟩
  · have hz : r 24#5 = 0#64 := by
      apply BitVec.eq_of_toNat_eq; rw [h24, hv0]; rfl
    rw [if_pos hz, show env.pl.base + BitVec.ofNat 64 (0x35c + 4) + 0x2f0#64 =
      env.pl.base + BitVec.ofNat 64 0x650 by rw [BitVec.add_assoc]; rfl]
    exact s650 S C hrun hv0 h19 h20 h25 h29 hv has hnl hroom htot hm'
  · have hnz : r 24#5 ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h; rw [h24, hw] at this; simp at this
    rw [if_neg hnz, pc4]
    exact s364 S C hrun hw h19 h20 h22 h25 h29 hv has hnl hroom htot hm'

theorem srest2_body {m : Memory} {fp : BitVec 64} {rr : BitVec 5 → BitVec 64} {env : LibEnv}
    {key : List (BitVec 8)} {roK : Bool} {tl : Nat} {g : VecG} {R : SepProp} {s0 : State}
    {av : BitVec 64} {d : Nat} (h : m ⊨ Saves fp rr ∗ SRest2 env key roK tl g R s0 av d) :
    m ⊨ SBody key roK tl g s0 av ∗ (Saves fp rr ∗ Junk s0.sp (sp1Of s0.sp) d ∗
      memRegion (sp1Of s0.sp - BitVec.ofNat 64 4256) 4256 ∗
      memRegion (sp1Of s0.sp) 0x60 ∗ ((sp1Of s0.sp + 0x60#64) ↦ₛ leN 8 (s0.readReg64 .x5).toNat) ∗
      ((sp1Of s0.sp + 0x68#64) ↦ₛ leN 8 (s0.readReg64 .x3).toNat) ∗
      memRegion (sp1Of s0.sp + 0x70#64) 0x2f0 ∗ libState repC env g.q ∗ Lent env.pl ∗ R) := by
  unfold SRest2 at h
  exact Satisfies.of_eq h (by ac_rfl)

/-- The assembly path with at most one iovec, from `0x200`. -/
theorem sasm1 (S : SSibs) {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    {key : List (BitVec 8)} {roK : Bool} {tl : Nat} {g : VecG} {R : SepProp} {s0 : State}
    {av : BitVec 64} {d : Nat} (C : SCtx cpu env ex key tl g s0 av d)
    {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (h0 : r 0#5 = s0.readReg64 .x0) (h6 : r 6#5 = s0.readReg64 .x6) (h19 : r 19#5 = av)
    (h20 : (r 20#5).toNat = g.as.length) (h22 : r 22#5 = s0.readReg64 .x1)
    (h23 : (r 23#5).toNat = g.vs.length)
    (h25 : r 25#5 = BitVec.ofNat 64 tl) (h29 : r 29#5 = s0.sp + 0xffffffffffffffa0#64)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hvs : g.vs.length ≤ 1) (has : g.as.length ≤ 1)
    (hnl : g.nonce.length = 12) (hroom : tl ≤ g.tagBuf.length)
    (htot : (inputs g.vs).length < 2 ^ 38 - 64)
    (hm : m ⊨ Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ SRest2 env key roK tl g R s0 av d) :
    Run cpu env.pl ex (mkS s0 (env.pl.base + BitVec.ofNat 64 0x200) r (sp1Of s0.sp) ps m v)
      (SGoal cpu env (key, roK, tl, g) R s0) := by
  have hP := placeable C.hE
  have hcpu : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    exacts [(cpuOk C.hE).1, (cpuOk C.hE).2]
  have hkey := C.pre.1
  have hrdK : Readable m (r 0#5) key := by rw [h0]; exact (sbody_rd (srest2_body hm)).1
  obtain ⟨c1, c2, hw0, hw1⟩ := key_reads hrdK hkey
  obtain ⟨cw, cw1, cw2, hm'⟩ := sblk_mem hkey hm _ _ hw0 hw1
  refine Run.step C.run (sfw hP 0x200 _) (ex_ldpq_gpr 0#5 1#5 0#5 (by decide) 0#64 c1 c2) ?_
  rw [pc4]
  refine Run.step C.run (sfw hP 0x204 _) (ex_add_gpr_sp 8#5 (by decide) 0x270#12) ?_
  rw [pc4]
  refine Run.step C.run (sfw hP 0x208 _) (ex_mov 21#5 0#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step C.run (sfw hP 0x20c _) (ex_add_imm 0#5 8#5 (by decide) (by decide) 0x24#12) ?_
  rw [pc4]
  refine Run.step C.run (sfw hP 0x210 _) (ex_mov 1#5 6#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step C.run (sfw hP 0x214 _) (ex_movz32 2#5 (by decide) 12#16) ?_
  rw [pc4, movz_val]
  refine Run.step C.run (sfw hP 0x218 _) (ex_str32_xzr_sp 0x290#64 C.al1 cw) ?_
  rw [pc4]
  refine Run.step C.run (sfw hP 0x21c _) (ex_mov 27#5 6#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step C.run (sfw hP 0x220 _) (ex_stpq_sp 0#5 1#5 0x270#64 C.al1 cw1 cw2) ?_
  rw [pc4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
  refine snonce C C.run ?_ ?_ ?_ hnl hvs hm' (fun sf hA hsf => ?_)
  · simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
    rw [BitVec.add_assoc]; rfl
  · simp only [upd_apply, BitVec.reduceEq, if_true, if_false]; exact h6
  · simp only [upd_apply, BitVec.reduceEq, if_true, if_false]; rfl
  have k : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat < 30 → i ≠ 21#5 → i ≠ 27#5 → sf.regs.regs i = r i := by
    intro i a b c e
    rw [hA.kept i a b]
    have : i ≠ 0#5 ∧ i ≠ 1#5 ∧ i ≠ 2#5 ∧ i ≠ 8#5 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at a)
    simp only [upd_apply, this.1, this.2.1, this.2.2.1, this.2.2.2, c, e, if_false]
  have hv' : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat < 16 →
      (sf.vregs.regs i).truncate 64 = (s0.vregs.regs i).truncate 64 := by
    intro i a b; rw [hA.vkept i a b, vkeep a]; exact hv i a b
  refine Run.ofAfter hA ?_
  rw [pc4]
  refine Run.step hA.running (sfw hP 0x228 _) (ex_mov 24#5 23#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step hA.running (sfw hP 0x22c _) (ex_cmp_imm 23#5 (by decide) 2#12) ?_
  rw [pc4]
  refine Run.step hA.running (sfw hP 0x230 (.bCond .CC 0x128#64)) (ex_bcond _ _) ?_
  rw [lo_cmp, upd_ne _ _ (by decide), k 23#5 (by decide) (by decide) (by decide) (by decide)]
  have hz2 : ((2#12).zeroExtend 64 : BitVec 64).toNat = 2 := rfl
  rw [hz2, if_pos (by simp only [decide_eq_true_eq]; omega),
    show env.pl.base + BitVec.ofNat 64 (0x22c + 4) + 0x128#64 = env.pl.base + BitVec.ofNat 64 0x358 by
      rw [BitVec.add_assoc]; rfl]
  refine s358 S C hA.running ?_ ?_ ?_ ?_ ?_ ?_ hv' hvs has hnl hroom htot hsf
  · simp only [upd_apply, BitVec.reduceEq, if_false]
    rw [k 19#5 (by decide) (by decide) (by decide) (by decide)]; exact h19
  · simp only [upd_apply, BitVec.reduceEq, if_false]
    rw [k 20#5 (by decide) (by decide) (by decide) (by decide)]; exact h20
  · simp only [upd_apply, BitVec.reduceEq, if_false]
    rw [k 22#5 (by decide) (by decide) (by decide) (by decide)]; exact h22
  · simp only [upd_apply, BitVec.reduceEq, if_true]; exact h23
  · simp only [upd_apply, BitVec.reduceEq, if_false]
    rw [k 25#5 (by decide) (by decide) (by decide) (by decide)]; exact h25
  · simp only [upd_apply, BitVec.reduceEq, if_false]
    rw [k 29#5 (by decide) (by decide) (by decide) (by decide)]; exact h29

end ChachaPoly2GlueSeal

end
end

section
section
/-! # The two-iovec assembly path: helpers

The second iovec's pieces in `iovecsPreAt`, the iovec array's second record, the `CRYPTO_chacha_20`
calls, the 64 zero bytes at `sp + 0x70`, and the flag lemmas of the byte loop. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSeal

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPoly2GlueOpen.W

/-! ## The second iovec -/

/-- The input an iovec owns besides its output: its input when separate. -/
def inOwn (w : IoBuf) : SepProp :=
  match w.mode with
  | .separate ro => bytesIn ro w.inp w.x
  | _ => emp

/-- What the second iovec owns besides its output: its input when separate and not read inside the
first iovec's output. -/
def In1 (g : VecG) (w1 : IoBuf) : SepProp :=
  if g.in2Inside then emp else inOwn w1

theorem pre_eq (w : IoBuf) (hna : w.NoAlias) : w.pre = ⌜w.Ok⌝ ∗ (w.out ↦ₛ w.o) ∗ inOwn w := by
  obtain ⟨mode, inp, out, base, x, o, buf, chk⟩ := w
  cases mode with
  | inPlace => simp only [IoBuf.pre, inOwn, sepConj_emp]
  | separate ro => simp only [IoBuf.pre, inOwn]; ac_rfl
  | overlap => exact absurd rfl hna

theorem post_eq (w : IoBuf) (hna : w.NoAlias) (y : List (BitVec 8)) :
    w.post y = (w.out ↦ₛ y) ∗ inOwn w := by
  obtain ⟨mode, inp, out, base, x, o, buf, chk⟩ := w
  cases mode with
  | inPlace => simp only [IoBuf.post, inOwn, sepConj_emp]
  | separate ro => simp only [IoBuf.post, inOwn]; ac_rfl
  | overlap => exact absurd rfl hna

/-- The pure facts of the second iovec. -/
def Ok1 (g : VecG) (s0 : State) (w0 w1 : IoBuf) : Prop :=
  w1.o.length = w1.x.length ∧
    (if g.in2Inside then (∃ ro, w1.mode = .separate ro) ∧ ReadInside s0 w1.inp w1.x (outRegions [w0])
     else w1.Ok)

theorem pure_true_eq {φ : Prop} (h : φ) (X : SepProp) : (⌜φ⌝ ∗ X) = X := by
  ext hp
  constructor
  · intro hh; exact (pure_sepConj_holds.mp hh).2
  · intro hh; exact pure_sepConj_holds.mpr ⟨h, hh⟩

theorem iov2_out {m : Memory} {g : VecG} {s0 : State} {w0 w1 : IoBuf} {F : SepProp}
    (hv : g.vs = [w0, w1]) (hna : w1.NoAlias) (h : m ⊨ g.iovecsPreAt s0 ∗ F) :
    Ok1 g s0 w0 w1 ∧ m ⊨ iovecsPre [w0] ∗ (w1.out ↦ₛ w1.o) ∗ In1 g w1 ∗ F := by
  unfold VecG.iovecsPreAt at h
  rw [hv] at h
  unfold Ok1 In1
  cases hi : g.in2Inside
  · simp only [hi, Bool.false_eq_true, if_false] at h ⊢
    simp only [iovecsPre, List.map_cons, List.map_nil, sepAll] at h
    have h1 : m ⊨ ⌜w1.o.length = w1.x.length ∧ w1.chk = w1.x.length⌝ ∗
        (w1.pre ∗ (⌜w0.o.length = w0.x.length ∧ w0.chk = w0.x.length⌝ ∗ w0.pre) ∗ F) :=
      Satisfies.of_eq h (by ac_rfl)
    obtain ⟨⟨hl, -⟩, h2⟩ := sat_pure_sep.mp h1
    rw [pre_eq w1 hna, sepConj_assoc, sat_pure_sep] at h2
    obtain ⟨hok, h3⟩ := h2
    refine ⟨⟨hl, hok⟩, ?_⟩
    simp only [iovecsPre, List.map_cons, List.map_nil, sepAll]
    exact Satisfies.of_eq h3 (by ac_rfl)
  · simp only [hi, if_true] at h ⊢
    have h1 : m ⊨ ⌜w1.o.length = w1.x.length ∧ w1.chk = w1.x.length ∧ (∃ ro, w1.mode = .separate ro) ∧
        ReadInside s0 w1.inp w1.x (outRegions [w0])⌝ ∗ (iovecsPre [w0] ∗ (w1.out ↦ₛ w1.o) ∗ F) :=
      Satisfies.of_eq h (by ac_rfl)
    obtain ⟨⟨hl, -, hs, hr⟩, h2⟩ := sat_pure_sep.mp h1
    refine ⟨⟨hl, hs, hr⟩, ?_⟩
    rw [emp_sepConj]; exact h2

theorem iov2_post {g : VecG} {w0 w1 : IoBuf} (hv : g.vs = [w0, w1]) (hna : w1.NoAlias)
    (y0 y1 : List (BitVec 8)) :
    w0.post y0 ∗ (w1.out ↦ₛ y1) ∗ In1 g w1 ⊢ g.iovecsPostAt [y0, y1] := by
  unfold VecG.iovecsPostAt In1
  rw [hv]
  cases hi : g.in2Inside
  · simp only [Bool.false_eq_true, if_false]
    show _ ⊢ iovecsPost [w0, w1] [y0, y1]
    simp only [iovecsPost, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, sepAll]
    rw [post_eq w1 hna]
    exact Entails.refl _
  · simp only [if_true, sepConj_emp]; exact Entails.refl _

theorem cut2 (w0 w1 : IoBuf) (xs : List (BitVec 8)) :
    cutLike [w0, w1] xs = [xs.take w0.x.length, (xs.drop w0.x.length).take w1.x.length] := by
  simp [cutLike]

theorem inputs2 (w0 w1 : IoBuf) : inputs [w0, w1] = w0.x ++ w1.x := by simp [inputs]

theorem extraCt_length (key nonce : List (BitVec 8)) (n0 : Nat) (x1 : List (BitVec 8)) :
    (extraCt key nonce n0 x1).length = x1.length := by
  have h := congrArg List.length (chacha_split key nonce (zeros n0) x1)
  simp only [List.length_append, chacha20Encrypt_length', zeros, List.length_replicate] at h
  omega

/-- The ciphertext of two iovecs, cut like them. -/
theorem cut2_ct (key nonce : List (BitVec 8)) (w0 w1 : IoBuf) :
    cutLike [w0, w1] (chacha20Encrypt key 1#32 nonce (inputs [w0, w1])) =
      [chacha20Encrypt key 1#32 nonce w0.x, extraCt key nonce w0.x.length w1.x] := by
  rw [cut2, inputs2, chacha_split]
  have l0 : (chacha20Encrypt key 1#32 nonce w0.x).length = w0.x.length := chacha20Encrypt_length' _ _ _ _
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
    List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append,
    List.take_of_length_le (by rw [extraCt_length])]

/-! ## The second record of the iovec array -/

theorem iov2_read {m : Memory} {iv : BitVec 64} {w0 w1 : IoBuf}
    (hrd : Readable m iv ([w0, w1].flatMap (·.iovecBytes))) (hl0 : w0.x.length < 2 ^ 64)
    (hl1 : w1.x.length < 2 ^ 64) :
    (m.canRead (iv + 0x10#64) 8 = true ∧ m.read64 (iv + 0x10#64) = BitVec.ofNat 64 w0.x.length) ∧
    (m.canRead (iv + 0x18#64) 8 = true ∧ m.read64 (iv + 0x18#64) = w1.out) ∧
    (m.canRead (iv + 0x18#64 + 8#64) 8 = true ∧ m.read64 (iv + 0x18#64 + 8#64) = w1.inp) ∧
    (m.canRead (iv + 0x28#64) 8 = true ∧ m.read64 (iv + 0x28#64) = BitVec.ofNat 64 w1.x.length) := by
  have hb : [w0, w1].flatMap (·.iovecBytes) = [w0].flatMap (·.iovecBytes) ++ [w1].flatMap (·.iovecBytes) := by
    simp
  rw [hb] at hrd
  have hl : ([w0].flatMap (·.iovecBytes)).length = 24 := by
    simp [IoBuf.iovecBytes, leN8_length]
  have r0 : Readable m iv ([w0].flatMap (·.iovecBytes)) := fun j hj => by
    have := hrd j (by simp only [List.length_append]; omega)
    rwa [List.getElem_append_left hj] at this
  have r1 : Readable m (iv + 0x18#64) ([w1].flatMap (·.iovecBytes)) := fun j hj => by
    have := hrd (24 + j) (by simp only [List.length_append]; omega)
    rw [List.getElem_append_right (by omega)] at this
    simp only [hl, Nat.add_sub_cancel_left] at this
    rw [show iv + 0x18#64 + BitVec.ofNat 64 j = iv + BitVec.ofNat 64 (24 + j) by
      rw [show (0x18#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, add_add_ofNat]]
    exact this
  obtain ⟨-, -, a3, -, -, b3⟩ := iov_read r0 hl0
  obtain ⟨c1, c2, c3, d1, d2, d3⟩ := iov_read r1 hl1
  rw [BitVec.add_zero] at c1 c2 d1 d2
  refine ⟨⟨a3, b3⟩, ⟨c1, d1⟩, ⟨c2, d2⟩, ?_⟩
  rw [show iv + 0x28#64 = iv + 0x18#64 + 0x10#64 by rw [BitVec.add_assoc]; rfl]
  exact ⟨c3, d3⟩

/-! ## Flags -/

theorem hs_cmp (x y : BitVec 64) :
    ConditionHolds .CS (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat ≤ x.toNat) := by
  simp only [ConditionHolds, c_eq]

theorem ls_cmp (x y : BitVec 64) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  simp only [ConditionHolds, c_eq, res_eq]
  by_cases h : x = y
  · subst h; simp
  · have : x.toNat ≠ y.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    by_cases h2 : y.toNat ≤ x.toNat <;> simp [h, h2] <;> omega

theorem xor8 (a b : BitVec 8) :
    ((((a.zeroExtend 64 ^^^ b.zeroExtend 64 : BitVec 64)).truncate 32).zeroExtend 64 : BitVec 64).truncate 8 =
      a ^^^ b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp

end ChachaPoly2GlueSeal

end
end

section
section
/-! # The two-iovec assembly path: the resources between `0x234` and `0x364`, the `CRYPTO_chacha_20`
calls, and the byte loop at `0x288`

The loop XORs the second iovec's first `min(len1, 64 - len0 % 64)` input bytes with the keystream
block at `sp + 0x70` (from byte `len0 % 64` on) into its output. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSeal

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPoly2GlueOpen.W

/-- The resources between `0x234` and `0x364`: the keystream block, the cell at `sp + 0x58`, the
data block's extra-ciphertext cells `db`, the second iovec's output, `N` (the nonce, the first
iovec, the second input), the frame of `CRYPTO_chacha_20`, the key, the data, the rest `G`. -/
def Mid (env : LibEnv) (sp1 kp out1 : BitVec 64) (roK : Bool) (key : List (BitVec 8)) (N G db : SepProp)
    (ks c58 L1 : List (BitVec 8)) : SepProp :=
  ((sp1 + 0x70#64) ↦ₛ ks) ∗ ((sp1 + 0x58#64) ↦ₛ c58) ∗ db ∗ (out1 ↦ₛ L1) ∗ N ∗
    memRegion (sp1 - BitVec.ofNat 64 400) 400 ∗ bytesIn roK kp key ∗ Lent env.pl ∗ G

/-! ## `bl CRYPTO_chacha_20` -/

section
variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
  {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
  {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}

/-- `bl CRYPTO_chacha_20` at `0x278` or `0x638`. -/
theorem schacha (S : SSibs) (hE : EnvOk cpu env ex) (hrun : s0.status = .Running) (off : Nat)
    (hoff : off = 0x278 ∨ off = 0x638) (hal : sp &&& 0b1111#64 = 0#64)
    (io : IoBuf) (roK roC : Bool) (key nonce : List (BitVec 8)) (ctr : BitVec 32)
    (hna : io.NoAlias) (hk : key.length = 32) (hn : nonce.length = 12) (hol : io.o.length = io.x.length)
    (h2 : (r 2#5).toNat = io.x.length) (h5 : (r 5#5).truncate 32 = ctr) (h1 : io.inp = r 1#5)
    (h0 : io.out = r 0#5) (F : SepProp)
    (hm : m ⊨ io.pre ∗ bytesIn roK (r 3#5) key ∗ bytesIn roC (r 4#5) nonce ∗
      memRegion (sp - BitVec.ofNat 64 400) 400 ∗ Lent env.pl ∗ F)
    (K : ∀ sf : State, After r (env.pl.base + BitVec.ofNat 64 off) sp v sf →
      (sf.mem ⊨ io.post (chacha20Encrypt key ctr nonce io.x) ∗ bytesIn roK (r 3#5) key ∗
        bytesIn roC (r 4#5) nonce ∗ memRegion (sp - BitVec.ofNat 64 400) 400 ∗ Lent env.pl ∗ F) →
      Run cpu env.pl ex sf Q) :
    Run cpu env.pl ex (mkS s0 (env.pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  have hP := placeable hE
  have hOk := okAll_at S.hc (off := 4496) (by decide +kernel) hE
  refine Run.call _ ⟨io, roK, roC, key, ctr, nonce, false, false⟩ hOk (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) F hrun (sf_chacha hP off hoff) hal ?_ ?_
  · simp only [withData, chacha20Spec, ChachaG.keyPre, ChachaG.keyPost, argPre, argPost, Bool.false_eq_true, if_false, fr_chacha, frame, stackFrame, mkS_readGpr, mkS_sp, upd_apply,
      BitVec.reduceEq, if_false, State.readReg32, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.x5]
    rw [sepConj_assoc, sepConj_assoc, sat_pure_sep]
    refine ⟨⟨hna, hk, hn, hol, h2, h5, h1, h0⟩, ?_⟩
    unfold Lent at hm
    exact Satisfies.of_eq hm (by ac_rfl)
  · intro sf hA hsf
    refine K sf hA ?_
    simp only [withData, chacha20Spec, ChachaG.keyPre, ChachaG.keyPost, argPre, argPost, Bool.false_eq_true, if_false, fr_chacha, frame, stackFrame, mkS_readGpr, mkS_sp, upd_apply,
      BitVec.reduceEq, if_false, Reg.x3, Reg.x4] at hsf
    unfold Lent
    exact Satisfies.of_eq hsf (by ac_rfl)

end

/-! ## The second `CRYPTO_chacha_20` call, abstracted over how the nonce is held (q755)

`CallOk io np nonce NR`: `bl CRYPTO_chacha_20` at `0x278`/`0x638` runs with the buffers `io` and the nonce resource
`NR`, given back unchanged. The nonce owned on its own (`bytesIn`) is `callOk_own` (the published contract); read
from memory lent to the call (two regions) is `callOk_lent` (`SSibs.hl`). -/

/-- The call at `0x278` or `0x638` with the nonce resource `NR`. -/
def CallOk (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State)) (io : IoBuf) (np : BitVec 64)
    (nonce : List (BitVec 8)) (NR : SepProp) : Prop :=
  ∀ (s0 : State) (off : Nat) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (Q : State → Prop) (roK : Bool) (key : List (BitVec 8)) (ctr : BitVec 32)
    (F : SepProp),
    s0.status = .Running → (off = 0x278 ∨ off = 0x638) → sp &&& 0b1111#64 = 0#64 → key.length = 32 →
    (r 2#5).toNat = io.x.length → (r 5#5).truncate 32 = ctr → io.inp = r 1#5 → io.out = r 0#5 → r 4#5 = np →
    (m ⊨ io.pre ∗ bytesIn roK (r 3#5) key ∗ NR ∗ memRegion (sp - BitVec.ofNat 64 400) 400 ∗ Lent env.pl ∗ F) →
    (∀ sf : State, After r (env.pl.base + BitVec.ofNat 64 off) sp v sf →
      (sf.mem ⊨ io.post (chacha20Encrypt key ctr nonce io.x) ∗ bytesIn roK (r 3#5) key ∗ NR ∗
        memRegion (sp - BitVec.ofNat 64 400) 400 ∗ Lent env.pl ∗ F) → Run cpu env.pl ex sf Q) →
    Run cpu env.pl ex (mkS s0 (env.pl.base + BitVec.ofNat 64 off) r sp ps m v) Q

section
variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

theorem callOk_own (S : SSibs) (hE : EnvOk cpu env ex) {io : IoBuf} {roC : Bool} {np : BitVec 64}
    {nonce : List (BitVec 8)} (hna : io.NoAlias) (hn : nonce.length = 12) (hol : io.o.length = io.x.length) :
    CallOk cpu env ex io np nonce (bytesIn roC np nonce) := by
  intro s0 off r sp ps m v Q roK key ctr F hrun hoff hal hk h2 h5 h1 h0 h4 hm K
  subst h4
  exact schacha S hE hrun off hoff hal io roK roC key nonce ctr hna hk hn hol h2 h5 h1 h0 F hm K

theorem callOk_lent (S : SSibs) (hE : EnvOk cpu env ex) {io : IoBuf} {np A1 A2 : BitVec 64}
    {nonce B1 B2 : List (BitVec 8)} (hna : io.NoAlias) (hn : nonce.length = 12) (hol : io.o.length = io.x.length)
    (hRI : ∀ (s : State) (X : SepProp), (s.mem ⊨ io.pre ∗ ((A1 ↦ₛ B1) ∗ (A2 ↦ₛ B2)) ∗ X) →
      ReadInside s np nonce [(io.inp, io.x.length), (io.out, io.o.length), (A1, B1.length), (A2, B2.length)]) :
    CallOk cpu env ex io np nonce ((A1 ↦ₛ B1) ∗ (A2 ↦ₛ B2)) := by
  intro s0 off r sp ps m v Q roK key ctr F hrun hoff hal hk h2 h5 h1 h0 h4 hm K
  have hP := placeable hE
  have hOk := okAll_at S.hl (off := 4496) (by decide +kernel) hE
  have hri := hRI (mkS s0 (env.pl.base + BitVec.ofNat 64 off) r sp ps m v)
    (bytesIn roK (r 3#5) key ∗ memRegion (sp - BitVec.ofNat 64 400) 400 ∗ Lent env.pl ∗ F)
    (by rw [mkS_mem]; exact Satisfies.of_eq hm (by ac_rfl))
  refine Run.call _ ((io, roK, key, ctr, nonce, A1, B1, A2, B2) : ChachaPoly2GlueGap.LentG) hOk
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) F hrun (sf_chacha hP off hoff) hal ?_ ?_
  · simp only [withData, ChachaPoly2GlueGap.lentSpec, fr_chacha, frame, stackFrame, mkS_readGpr, mkS_sp,
      upd_apply, BitVec.reduceEq, if_false, State.readReg32, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.x5]
      at hri ⊢
    rw [sepConj_assoc, sepConj_assoc, sat_pure_sep]
    refine ⟨⟨hna, hk, hn, hol, h2, h5, h1, h0, by rw [h4]; exact hri⟩, ?_⟩
    unfold Lent at hm
    exact Satisfies.of_eq hm (by ac_rfl)
  · intro sf hA hsf
    refine K sf hA ?_
    simp only [withData, ChachaPoly2GlueGap.lentSpec, fr_chacha, frame, stackFrame, mkS_readGpr, mkS_sp,
      upd_apply, BitVec.reduceEq, if_false, Reg.x3, Reg.x4] at hsf
    unfold Lent
    exact Satisfies.of_eq hsf (by ac_rfl)

end

/-! ## Zeroing the keystream block -/

theorem leBytes_zero16 : leBytes 16 (0#128) = zeros 16 := by decide

theorem zero16 {m : Memory} {a : BitVec 64} {F : SepProp} (h : m ⊨ memRegion a 16 ∗ F) :
    m.canWrite a 16 = true ∧ m.write128 a 0#128 ⊨ (a ↦ₛ zeros 16) ∗ F := by
  obtain ⟨bs, hl, h1⟩ := region_bytes (by norm_num) h
  have := sat_write128 h1 0 (by omega) 0#128
  rw [show a + BitVec.ofNat 64 0 = a by simp] at this
  refine ⟨this.1, ?_⟩
  have e : splice bs 0 (leBytes 16 0#128) = zeros 16 := by
    rw [leBytes_zero16]; simp [splice, zeros, hl]
  rw [← e]; exact this.2

theorem ks_split (a : BitVec 64) :
    memRegion a 64 = memRegion a 16 ∗ memRegion (a + 16#64) 16 ∗ memRegion (a + 0x20#64) 16 ∗
      memRegion (a + 0x20#64 + 16#64) 16 := by
  rw [mr_split a (a + 16#64) 16 48 64 rfl (by norm_num) rfl,
    mr_split (a + 16#64) (a + 0x20#64) 16 32 48 rfl (by norm_num) (by bv_omega),
    mr_split (a + 0x20#64) (a + 0x20#64 + 16#64) 16 16 32 rfl (by norm_num) rfl]

theorem zeros_split (a : BitVec 64) :
    (a ↦ₛ zeros 64) = (a ↦ₛ zeros 16) ∗ ((a + 16#64) ↦ₛ zeros 16) ∗ ((a + 0x20#64) ↦ₛ zeros 16) ∗
      ((a + 0x20#64 + 16#64) ↦ₛ zeros 16) := by
  have e : zeros 64 = zeros 16 ++ (zeros 16 ++ (zeros 16 ++ zeros 16)) := by decide
  rw [e, pointsToBytes_append, pointsToBytes_append, pointsToBytes_append]
  simp only [zeros, List.length_replicate]
  rw [add_add_ofNat, add_add_ofNat,
    show a + BitVec.ofNat 64 16 = a + 16#64 from rfl,
    show a + BitVec.ofNat 64 (16 + 16) = a + 0x20#64 from rfl,
    show a + BitVec.ofNat 64 (16 + (16 + 16)) = a + 0x20#64 + 16#64 by rw [BitVec.add_assoc]; rfl]

/-- `stp q0, q0, [sp, #0x70]; stp q0, q0, [sp, #0x90]` with `q0 = 0`. -/
theorem ks_zero {m : Memory} {sp1 : BitVec 64} {F : SepProp} (h : m ⊨ memRegion (sp1 + 0x70#64) 64 ∗ F) :
    m.canWrite (sp1 + 0x70#64) 16 = true ∧ m.canWrite (sp1 + 0x70#64 + 16#64) 16 = true ∧
    ((m.write128 (sp1 + 0x70#64) 0#128).write128 (sp1 + 0x70#64 + 16#64) 0#128).canWrite (sp1 + 0x90#64) 16 = true ∧
    ((m.write128 (sp1 + 0x70#64) 0#128).write128 (sp1 + 0x70#64 + 16#64) 0#128).canWrite
      (sp1 + 0x90#64 + 16#64) 16 = true ∧
    ((((m.write128 (sp1 + 0x70#64) 0#128).write128 (sp1 + 0x70#64 + 16#64) 0#128).write128 (sp1 + 0x90#64)
      0#128).write128 (sp1 + 0x90#64 + 16#64) 0#128) ⊨ ((sp1 + 0x70#64) ↦ₛ zeros 64) ∗ F := by
  have e9 : sp1 + 0x70#64 + 0x20#64 = sp1 + 0x90#64 := by rw [BitVec.add_assoc]; rfl
  rw [ks_split, e9] at h
  have h0 : m ⊨ memRegion (sp1 + 0x70#64) 16 ∗ (memRegion (sp1 + 0x70#64 + 16#64) 16 ∗
      memRegion (sp1 + 0x90#64) 16 ∗ memRegion (sp1 + 0x90#64 + 16#64) 16 ∗ F) :=
    Satisfies.of_eq h (by ac_rfl)
  have h0' : m ⊨ memRegion (sp1 + 0x70#64 + 16#64) 16 ∗ (memRegion (sp1 + 0x70#64) 16 ∗
      memRegion (sp1 + 0x90#64) 16 ∗ memRegion (sp1 + 0x90#64 + 16#64) 16 ∗ F) :=
    Satisfies.of_eq h (by ac_rfl)
  have c2 := (zero16 h0').1
  obtain ⟨c1, h1⟩ := zero16 h0
  have h1' : _ ⊨ memRegion (sp1 + 0x70#64 + 16#64) 16 ∗ (memRegion (sp1 + 0x90#64) 16 ∗
      memRegion (sp1 + 0x90#64 + 16#64) 16 ∗ ((sp1 + 0x70#64) ↦ₛ zeros 16) ∗ F) :=
    Satisfies.of_eq h1 (by ac_rfl)
  obtain ⟨-, h2⟩ := zero16 h1'
  have h2' : _ ⊨ memRegion (sp1 + 0x90#64) 16 ∗ (memRegion (sp1 + 0x90#64 + 16#64) 16 ∗
      ((sp1 + 0x70#64 + 16#64) ↦ₛ zeros 16) ∗ ((sp1 + 0x70#64) ↦ₛ zeros 16) ∗ F) :=
    Satisfies.of_eq h2 (by ac_rfl)
  have h2'' : _ ⊨ memRegion (sp1 + 0x90#64 + 16#64) 16 ∗ (memRegion (sp1 + 0x90#64) 16 ∗
      ((sp1 + 0x70#64 + 16#64) ↦ₛ zeros 16) ∗ ((sp1 + 0x70#64) ↦ₛ zeros 16) ∗ F) :=
    Satisfies.of_eq h2 (by ac_rfl)
  have c4 := (zero16 h2'').1
  obtain ⟨c3, h3⟩ := zero16 h2'
  have h3' : _ ⊨ memRegion (sp1 + 0x90#64 + 16#64) 16 ∗ (((sp1 + 0x90#64) ↦ₛ zeros 16) ∗
      ((sp1 + 0x70#64 + 16#64) ↦ₛ zeros 16) ∗ ((sp1 + 0x70#64) ↦ₛ zeros 16) ∗ F) :=
    Satisfies.of_eq h3 (by ac_rfl)
  obtain ⟨-, h4⟩ := zero16 h3'
  refine ⟨c1, c2, c3, c4, ?_⟩
  rw [zeros_split, e9]
  exact Satisfies.of_eq h4 (by ac_rfl)

/-! ## List facts of the loop -/

theorem xb_succ (x ks : List (BitVec 8)) (j : Nat) (hj : j < x.length) (hk : j < ks.length) :
    xorBytes (x.take (j + 1)) ks = xorBytes (x.take j) ks ++ [x[j] ^^^ ks[j]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
    xorBytes_append _ _ _ (by simp; omega)]
  congr 1
  have hl : (x.take j).length = j := by simp; omega
  rw [hl, List.drop_eq_getElem_cons hk]
  rfl

theorem xb_length (x ks : List (BitVec 8)) (j : Nat) (hj : j ≤ x.length) (hk : j ≤ ks.length) :
    (xorBytes (x.take j) ks).length = j := by
  simp [xorBytes]; omega

theorem set_mid (P o : List (BitVec 8)) (j : Nat) (hP : P.length = j) (hj : j < o.length) (b : BitVec 8) :
    (P ++ o.drop j).set j b = (P ++ [b]) ++ o.drop (j + 1) := by
  rw [List.drop_eq_getElem_cons hj, List.set_append_right _ _ (by omega), hP, Nat.sub_self,
    List.set_cons_zero, List.append_assoc]
  rfl

end ChachaPoly2GlueSeal

end
end

section
section
/-! # The two-iovec assembly path: the byte loop (`0x288`–`0x2b8`)

```
0x288 ldr x11, [x22, #0x28]   0x29c ldrb w11, [x11, x8]   0x2ac add x11, x25, x8
0x28c cmp x8, x11             0x2a0 eor w11, w13, w11     0x2b0 cmp x11, #0x40
0x290 b.hs 0x2bc              0x2a4 strb w11, [x12, x8]   0x2b4 b.ne 0x288
0x294 ldp x12, x11, [x22, #0x18]  0x2a8 add x8, x8, #1    0x2b8 mov x8, x9
0x298 ldrb w13, [x10, x8]
``` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSeal

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPoly2GlueOpen.W

theorem tn64s (n : Nat) (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- Registers other than `x8`, `x11`, `x12`, `x13` agree. -/
def SameL (r rb : BitVec 5 → BitVec 64) : Prop :=
  ∀ i : BitVec 5, i ≠ 8#5 → i ≠ 11#5 → i ≠ 12#5 → i ≠ 13#5 → r i = rb i

theorem mid_G {m : Memory} {env : LibEnv} {sp1 kp out1 : BitVec 64} {roK : Bool} {key : List (BitVec 8)}
    {N G db : SepProp} {ks c58 L1 : List (BitVec 8)} (h : m ⊨ Mid env sp1 kp out1 roK key N G db ks c58 L1) :
    m ⊨ G ∗ (((sp1 + 0x70#64) ↦ₛ ks) ∗ ((sp1 + 0x58#64) ↦ₛ c58) ∗ db ∗ (out1 ↦ₛ L1) ∗ N ∗
      memRegion (sp1 - BitVec.ofNat 64 400) 400 ∗ bytesIn roK kp key ∗ Lent env.pl) := by
  unfold Mid at h; exact Satisfies.of_eq h (by ac_rfl)

theorem mid_N {m : Memory} {env : LibEnv} {sp1 kp out1 : BitVec 64} {roK : Bool} {key : List (BitVec 8)}
    {N G db : SepProp} {ks c58 L1 : List (BitVec 8)} (h : m ⊨ Mid env sp1 kp out1 roK key N G db ks c58 L1) :
    m ⊨ N ∗ (out1 ↦ₛ L1) ∗ (((sp1 + 0x70#64) ↦ₛ ks) ∗ ((sp1 + 0x58#64) ↦ₛ c58) ∗ db ∗
      memRegion (sp1 - BitVec.ofNat 64 400) 400 ∗ bytesIn roK kp key ∗ Lent env.pl ∗ G) := by
  unfold Mid at h; exact Satisfies.of_eq h (by ac_rfl)

theorem mid_out_eq (env : LibEnv) (sp1 kp out1 : BitVec 64) (roK : Bool) (key : List (BitVec 8))
    (N G db : SepProp) (ks c58 L1 : List (BitVec 8)) :
    Mid env sp1 kp out1 roK key N G db ks c58 L1 = (out1 ↦ₛ L1) ∗ (((sp1 + 0x70#64) ↦ₛ ks) ∗
      ((sp1 + 0x58#64) ↦ₛ c58) ∗ db ∗ N ∗ memRegion (sp1 - BitVec.ofNat 64 400) 400 ∗
      bytesIn roK kp key ∗ Lent env.pl ∗ G) := by
  unfold Mid; ac_rfl

section
variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

set_option maxHeartbeats 4000000 in
/-- The byte loop from `0x288` with `j` bytes done, to `0x2bc` with `min(len1, 64 - off)` done. -/
theorem sloop (hE : EnvOk cpu env ex) {Q : State → Prop}
    (sp1 kp iv : BitVec 64) (roK : Bool) (key : List (BitVec 8)) (N G db : SepProp)
    (ks c58 : List (BitVec 8)) (w0 w1 : IoBuf) (off : Nat)
    (hks : ks.length = 64) (hoff : off < 64) (hol : w1.o.length = w1.x.length)
    (hl0 : w0.x.length < 2 ^ 64) (hl1 : w1.x.length < 2 ^ 64)
    (hRA : ∀ (m : Memory) (X : SepProp), m ⊨ G ∗ X → Readable m iv ([w0, w1].flatMap (·.iovecBytes)))
    (hRI : ∀ (m : Memory) (j : Nat) (L : List (BitVec 8)) (X : SepProp) (_ : j < w1.x.length),
      L.length = w1.x.length → L.drop j = w1.o.drop j → m ⊨ N ∗ (w1.out ↦ₛ L) ∗ X →
      m.canRead (w1.inp + BitVec.ofNat 64 j) 1 = true ∧ m.read8 (w1.inp + BitVec.ofNat 64 j) = w1.x[j])
    (rb : BitVec 5 → BitVec 64) (v : BitVec 5 → BitVec 128)
    (h9 : rb 9#5 = BitVec.ofNat 64 (64 - off)) (h10 : rb 10#5 = sp1 + 0x70#64 + BitVec.ofNat 64 off)
    (h22 : rb 22#5 = iv) (h25 : rb 25#5 = BitVec.ofNat 64 off)
    (K : ∀ (s1 : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory), s1.status = .Running →
      m ⊨ Mid env sp1 kp w1.out roK key N G db ks c58
        (xorBytes (w1.x.take (min w1.x.length (64 - off))) (ks.drop off) ++
          w1.o.drop (min w1.x.length (64 - off))) →
      r 8#5 = BitVec.ofNat 64 (min w1.x.length (64 - off)) → SameL r rb →
      Run cpu env.pl ex (mkS s1 (env.pl.base + BitVec.ofNat 64 0x2bc) r sp1 ps m v) Q) :
    ∀ (d j : Nat), j + d = min w1.x.length (64 - off) → j < 64 - off →
      ∀ (s1 : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory), s1.status = .Running →
      m ⊨ Mid env sp1 kp w1.out roK key N G db ks c58 (xorBytes (w1.x.take j) (ks.drop off) ++ w1.o.drop j) →
      r 8#5 = BitVec.ofNat 64 j → SameL r rb →
      Run cpu env.pl ex (mkS s1 (env.pl.base + BitVec.ofNat 64 0x288) r sp1 ps m v) Q := by
  have hP := placeable hE
  intro d
  induction d with
  | zero =>
    intro j hj hj64 s1 r ps m hrun hm h8 hs
    have hjl : j = w1.x.length := by omega
    have r22 : r 22#5 = iv := by rw [hs 22#5 (by decide) (by decide) (by decide) (by decide), h22]
    obtain ⟨-, -, -, ⟨c28, e28⟩⟩ := iov2_read (hRA m _ (mid_G hm)) hl0 hl1
    refine Run.step hrun (sfw hP 0x288 _) (ex_ldr64_gpr 11#5 22#5 (by decide) (by decide) 0x28#64
      (by rw [r22]; exact c28)) ?_
    rw [pc4]
    refine Run.step hrun (sfw hP 0x28c _) (ex_cmp_reg 8#5 11#5 (by decide) (by decide)) ?_
    rw [pc4]
    refine Run.step hrun (sfw hP 0x290 (.bCond .CS 0x2c#64)) (ex_bcond _ _) ?_
    rw [hs_cmp]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h8, r22, e28]
    rw [if_pos (by simp only [decide_eq_true_eq, tn64s _ hl1, tn64s _ (show j < 2 ^ 64 by omega)]; omega),
      show env.pl.base + BitVec.ofNat 64 (0x28c + 4) + 0x2c#64 = env.pl.base + BitVec.ofNat 64 0x2bc by
        rw [BitVec.add_assoc]; rfl]
    refine K s1 _ _ m hrun ?_ ?_ ?_
    · rw [← hj, Nat.add_zero]; exact hm
    · simp only [upd_apply, BitVec.reduceEq, if_false]; rw [h8, ← hj, Nat.add_zero]
    intro i a1 a2 a3 a4
    simp only [upd_apply, a2, if_false]
    exact hs i a1 a2 a3 a4
  | succ d ih =>
    intro j hj hj64 s1 r ps m hrun hm h8 hs
    have hjl : j < w1.x.length := by omega
    have r22 : r 22#5 = iv := by rw [hs 22#5 (by decide) (by decide) (by decide) (by decide), h22]
    have r10 : r 10#5 = sp1 + 0x70#64 + BitVec.ofNat 64 off := by
      rw [hs 10#5 (by decide) (by decide) (by decide) (by decide), h10]
    have r25 : r 25#5 = BitVec.ofNat 64 off := by
      rw [hs 25#5 (by decide) (by decide) (by decide) (by decide), h25]
    have r9 : r 9#5 = BitVec.ofNat 64 (64 - off) := by
      rw [hs 9#5 (by decide) (by decide) (by decide) (by decide), h9]
    obtain ⟨-, ⟨c18, e18⟩, ⟨c20, e20⟩, ⟨c28, e28⟩⟩ := iov2_read (hRA m _ (mid_G hm)) hl0 hl1
    refine Run.step hrun (sfw hP 0x288 _) (ex_ldr64_gpr 11#5 22#5 (by decide) (by decide) 0x28#64
      (by rw [r22]; exact c28)) ?_
    rw [pc4]
    refine Run.step hrun (sfw hP 0x28c _) (ex_cmp_reg 8#5 11#5 (by decide) (by decide)) ?_
    rw [pc4]
    refine Run.step hrun (sfw hP 0x290 (.bCond .CS 0x2c#64)) (ex_bcond _ _) ?_
    rw [hs_cmp]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h8, r22, e28]
    rw [if_neg (by simp only [decide_eq_true_eq, tn64s _ hl1, tn64s _ (show j < 2 ^ 64 by omega)]; omega), pc4]
    refine Run.step hrun (sfw hP 0x294 _) (ex_ldp64_gpr 12#5 11#5 22#5 (by decide) (by decide) (by decide)
      0x18#64 (by simp only [upd_apply, BitVec.reduceEq, if_false, r22]; exact c18)
      (by simp only [upd_apply, BitVec.reduceEq, if_false, r22]; exact c20)) ?_
    rw [pc4]
    simp only [upd_apply, BitVec.reduceEq, if_false, r22, e18, e20]
    -- the keystream byte
    have hrK : Readable m (sp1 + 0x70#64) ks := readable_of_rw (by unfold Mid at hm; exact hm)
    have hko : off + j < 64 := by omega
    have aK : r 10#5 + r 8#5 = sp1 + 0x70#64 + BitVec.ofNat 64 (off + j) := by rw [r10, h8, add_add_ofNat]
    refine Run.step hrun (sfw hP 0x298 _) (ex_ldrb_reg 13#5 10#5 8#5 (by decide) (by decide) (by decide)
      (by simp only [upd_apply, BitVec.reduceEq, if_false]; rw [aK]; exact canRead_slice hrK _ 1 (by omega))) ?_
    rw [pc4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
    rw [aK, read8_of hrK _ (by omega)]
    -- the input byte
    have hP' : (xorBytes (w1.x.take j) (ks.drop off)).length = j :=
      xb_length w1.x (ks.drop off) j (by omega) (by rw [List.length_drop, hks]; omega)
    have hL : (xorBytes (w1.x.take j) (ks.drop off) ++ w1.o.drop j).length = w1.x.length := by
      rw [List.length_append, hP', List.length_drop, hol]; omega
    have hdj : (xorBytes (w1.x.take j) (ks.drop off) ++ w1.o.drop j).drop j = w1.o.drop j := by
      rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
    obtain ⟨ci, ei⟩ := hRI m j _ _ hjl hL hdj (mid_N hm)
    refine Run.step hrun (sfw hP 0x29c _) (ex_ldrb_reg 11#5 11#5 8#5 (by decide) (by decide) (by decide)
      (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; rw [h8]; exact ci)) ?_
    rw [pc4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
    rw [h8, ei]
    refine Run.step hrun (sfw hP 0x2a0 _) (ex_eor32 11#5 13#5 11#5 (by decide) (by decide) (by decide)) ?_
    rw [pc4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
    -- the store
    have hmo := mid_out_eq env sp1 kp w1.out roK key N G db ks c58
      (xorBytes (w1.x.take j) (ks.drop off) ++ w1.o.drop j) ▸ hm
    have hrd := sat_bytes_read hmo j (by rw [hL]; exact hjl)
    have cw : m.canWrite (w1.out + BitVec.ofNat 64 j) 1 = true := canWrite_of (fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0; rw [show w1.out + BitVec.ofNat 64 j + BitVec.ofNat 64 0 = w1.out + BitVec.ofNat 64 j by simp]
      exact hrd.2.1)
    refine Run.step hrun (sfw hP 0x2a4 _) (ex_strb_reg 11#5 12#5 8#5 (by decide) (by decide) (by decide)
      (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true]; rw [h8]; exact cw)) ?_
    rw [pc4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
    rw [h8, xor8]
    have hw := sat_bytes_write hmo j (by rw [hL]; exact hjl) (ks[off + j] ^^^ w1.x[j])
    have hset : (xorBytes (w1.x.take j) (ks.drop off) ++ w1.o.drop j).set j (ks[off + j] ^^^ w1.x[j]) =
        xorBytes (w1.x.take (j + 1)) (ks.drop off) ++ w1.o.drop (j + 1) := by
      rw [set_mid _ _ j hP' (by omega), xb_succ w1.x (ks.drop off) j hjl (by rw [List.length_drop, hks]; omega), List.getElem_drop,
        BitVec.xor_comm]
    rw [hset, ← mid_out_eq] at hw
    refine Run.step hrun (sfw hP 0x2a8 _) (ex_add_imm 8#5 8#5 (by decide) (by decide) 0x001#12) ?_
    rw [pc4]
    refine Run.step hrun (sfw hP 0x2ac _) (ex_add_shift0 11#5 25#5 8#5 (by decide) (by decide) (by decide)) ?_
    rw [pc4]
    refine Run.step hrun (sfw hP 0x2b0 _) (ex_cmp_imm 11#5 (by decide) 0x040#12) ?_
    rw [pc4]
    refine Run.step hrun (sfw hP 0x2b4 (.bCond .NE 0xffffffffffffffd4#64)) (ex_bcond _ _) ?_
    rw [ne_cmp]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, r25, h8]
    have e8 : BitVec.ofNat 64 j + (0x001#12).zeroExtend 64 = BitVec.ofNat 64 (j + 1) := by
      rw [show (0x001#12).zeroExtend 64 = BitVec.ofNat 64 1 from rfl]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, tn64s _ (by omega), tn64s _ (by omega), tn64s _ (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [e8]
    have hne : decide (BitVec.ofNat 64 off + BitVec.ofNat 64 (j + 1) ≠ (0x040#12).zeroExtend 64) =
        decide (off + (j + 1) ≠ 64) := by
      apply decide_eq_decide.mpr
      rw [show (0x040#12).zeroExtend 64 = BitVec.ofNat 64 64 from rfl]
      constructor
      · intro h e; apply h
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, tn64s _ (by omega), tn64s _ (by omega), tn64s _ (by omega), Nat.mod_eq_of_lt (by omega)]
        exact e
      · intro h e; apply h
        have := congrArg BitVec.toNat e
        rw [BitVec.toNat_add, tn64s _ (by omega), tn64s _ (by omega), tn64s _ (by omega),
          Nat.mod_eq_of_lt (by omega)] at this
        exact this
    rw [hne]
    by_cases h64 : off + (j + 1) = 64
    · rw [if_neg (by simp [h64]), pc4]
      refine Run.step hrun (sfw hP 0x2b8 _) (ex_mov 8#5 9#5 (by decide) (by decide)) ?_
      rw [pc4]
      have hk : j + 1 = min w1.x.length (64 - off) := by omega
      rw [hk] at hw
      refine K s1 _ _ _ hrun hw ?_ ?_
      · simp only [upd_apply, BitVec.reduceEq, if_true, if_false]; rw [r9, ← hk]; congr 1; omega
      · intro i a1 a2 a3 a4
        simp only [upd_apply, a1, a2, a3, a4, if_false]
        exact hs i a1 a2 a3 a4
    · rw [if_pos (by simp [h64]),
        show env.pl.base + BitVec.ofNat 64 (0x2b0 + 4) + 0xffffffffffffffd4#64 =
          env.pl.base + BitVec.ofNat 64 0x288 by rw [BitVec.add_assoc]; rfl]
      refine ih (j + 1) (by omega) (by omega) s1 _ _ _ hrun hw (by simp) ?_
      intro i a1 a2 a3 a4
      simp only [upd_apply, a1, a2, a3, a4, if_false]
      exact hs i a1 a2 a3 a4

end

end ChachaPoly2GlueSeal

end
end

section
section
/-! # The two-iovec assembly path: the rest of the second iovec (`0x614`–`0x64c`)

```
0x614 ldr x9, [x22, #0x28]       0x628 mov x3, x21     0x638 bl CRYPTO_chacha_20
0x618 mov x25, x28               0x62c mov x4, x27     0x63c ldr x9, [x22, #0x28]
0x61c subs x2, x9, x8            0x630 add x0, x9, x8  0x640 ldr x8, [x22, #0x18]
0x620 b.ls 0x640                 0x634 add x1, x10, x8 0x644 str x9, [sp, #0x2a8]
0x624 ldp x9, x10, [x22, #0x18]                        0x648 str x8, [sp, #0x2a0]
                                                       0x64c cbnz x24, 0x364
``` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSeal

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPoly2GlueOpen.W

/-- The data block's extra-ciphertext cells: pointer and length. -/
abbrev dbCells (sp1 p : BitVec 64) (n : Nat) : SepProp :=
  ((sp1 + 0x2a0#64) ↦ₛ leN 8 p.toNat) ∗ ((sp1 + 0x2a8#64) ↦ₛ leN 8 (BitVec.ofNat 64 n).toNat)

theorem db_write {m : Memory} {sp1 p q : BitVec 64} {F : SepProp}
    (h : m ⊨ memRegion (sp1 + 0x2a0#64) 0x10 ∗ F) :
    m.canWrite (sp1 + 0x2a8#64) 8 = true ∧ (m.write64 (sp1 + 0x2a8#64) q).canWrite (sp1 + 0x2a0#64) 8 = true ∧
      (m.write64 (sp1 + 0x2a8#64) q).write64 (sp1 + 0x2a0#64) p ⊨
        ((sp1 + 0x2a0#64) ↦ₛ leN 8 p.toNat) ∗ ((sp1 + 0x2a8#64) ↦ₛ leN 8 q.toNat) ∗ F := by
  rw [mr_split (sp1 + 0x2a0#64) (sp1 + 0x2a8#64) 8 8 0x10 rfl (by norm_num)
    (by rw [BitVec.add_assoc]; rfl)] at h
  have h1 : m ⊨ memRegion (sp1 + 0x2a8#64) 8 ∗ (memRegion (sp1 + 0x2a0#64) 8 ∗ F) :=
    Satisfies.of_eq h (by ac_rfl)
  obtain ⟨w1, h2⟩ := region8_cell h1
  have h3 := Satisfies.of_eq h2 (by rw [sepConj_left_comm])
  obtain ⟨w2, h4⟩ := region8_cell h3
  have h5 := Satisfies.of_eq h4 (by rw [sepConj_left_comm])
  have ca := (sat64_read h5).2.2
  have w5 := sat64_write h5 q
  have h6 := Satisfies.of_eq w5 (by rw [sepConj_left_comm])
  have cb := (sat64_read h6).2.2
  have w7 := sat64_write h6 p
  refine ⟨ca, cb, ?_⟩
  rw [cell_bytes, cell_bytes] at w7
  exact Satisfies.of_eq w7 (by ac_rfl)

section
variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

theorem mid_db (env : LibEnv) (sp1 kp out1 : BitVec 64) (roK : Bool) (key : List (BitVec 8))
    (N G db : SepProp) (ks c58 L1 : List (BitVec 8)) :
    Mid env sp1 kp out1 roK key N G db ks c58 L1 = db ∗ (((sp1 + 0x70#64) ↦ₛ ks) ∗
      ((sp1 + 0x58#64) ↦ₛ c58) ∗ (out1 ↦ₛ L1) ∗ N ∗ memRegion (sp1 - BitVec.ofNat 64 400) 400 ∗
      bytesIn roK kp key ∗ Lent env.pl ∗ G) := by
  unfold Mid; ac_rfl

/-- `0x640`–`0x64c`: the extra ciphertext's pointer and length to the data block, on to `0x364`. -/
theorem s640 (hE : EnvOk cpu env ex) {Q : State → Prop} {sp1 kp iv : BitVec 64} {roK : Bool}
    {key : List (BitVec 8)} {N G : SepProp} {ks c58 L1 : List (BitVec 8)} {w0 w1 : IoBuf}
    (hal : sp1 &&& 0b1111#64 = 0#64) (hl0 : w0.x.length < 2 ^ 64) (hl1 : w1.x.length < 2 ^ 64)
    (hRA : ∀ (m : Memory) (X : SepProp), m ⊨ G ∗ X → Readable m iv ([w0, w1].flatMap (·.iovecBytes)))
    {s1 : State} (hrun : s1.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128}
    (h9 : r 9#5 = BitVec.ofNat 64 w1.x.length) (h22 : r 22#5 = iv) (h24 : r 24#5 ≠ 0#64)
    (hm : m ⊨ Mid env sp1 kp w1.out roK key N G (memRegion (sp1 + 0x2a0#64) 0x10) ks c58 L1)
    (K : ∀ (r' : BitVec 5 → BitVec 64) (m' : Memory), (∀ i, i ≠ 8#5 → r' i = r i) →
      m' ⊨ Mid env sp1 kp w1.out roK key N G (dbCells sp1 w1.out w1.x.length) ks c58 L1 →
      Run cpu env.pl ex (mkS s1 (env.pl.base + BitVec.ofNat 64 0x364) r' sp1 ps m' v) Q) :
    Run cpu env.pl ex (mkS s1 (env.pl.base + BitVec.ofNat 64 0x640) r sp1 ps m v) Q := by
  have hP := placeable hE
  obtain ⟨-, ⟨c18, e18⟩, -, -⟩ := iov2_read (hRA m _ (mid_G hm)) hl0 hl1
  refine Run.step hrun (sfw hP 0x640 _) (ex_ldr64_gpr 8#5 22#5 (by decide) (by decide) 0x18#64
    (by rw [h22]; exact c18)) ?_
  rw [pc4, h22, e18]
  rw [mid_db] at hm
  obtain ⟨ca, cb, hw⟩ := db_write (p := w1.out) (q := BitVec.ofNat 64 w1.x.length) hm
  refine Run.step hrun (sfw hP 0x644 _) (ex_str64_sp 9#5 (by decide) 0x2a8#64 hal ca) ?_
  rw [pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, h9]
  refine Run.step hrun (sfw hP 0x648 _) (ex_str64_sp 8#5 (by decide) 0x2a0#64 hal cb) ?_
  rw [pc4]
  simp only [upd_apply, BitVec.reduceEq, if_true]
  refine Run.step hrun (sfw hP 0x64c (.cbz .W64 true (.gpr 24#5) 0xfffffffffffffd18#64))
    (ex_cbnz _ (by decide) _) ?_
  simp only [upd_apply, BitVec.reduceEq, if_false]
  rw [if_neg h24, show env.pl.base + BitVec.ofNat 64 (0x648 + 4) + 0xfffffffffffffd18#64 =
    env.pl.base + BitVec.ofNat 64 0x364 by rw [BitVec.add_assoc]; rfl]
  refine K _ _ (fun i hi => by simp only [upd_apply, hi, if_false]) ?_
  rw [mid_db]
  unfold dbCells
  exact Satisfies.of_eq hw (by ac_rfl)

set_option maxHeartbeats 4000000 in
/-- `0x614`–`0x64c`: the second iovec's bytes from `k` on through `CRYPTO_chacha_20` (counter `ctr`),
then on to `0x364`. -/
theorem s614 (S : SSibs) (hE : EnvOk cpu env ex) {Q : State → Prop} {sp1 kp np iv : BitVec 64} {roK : Bool}
    {key nonce : List (BitVec 8)} {N G : SepProp} {ks c58 P : List (BitVec 8)} {w0 w1 : IoBuf}
    {k : Nat} {ctr : BitVec 32}
    (hal : sp1 &&& 0b1111#64 = 0#64) (hl0 : w0.x.length < 2 ^ 64) (hl1 : w1.x.length < 2 ^ 64)
    (hkey : key.length = 32) (hnl : nonce.length = 12)
    (hol : w1.o.length = w1.x.length) (hk : k ≤ w1.x.length) (hP : P.length = k)
    (hRA : ∀ (m : Memory) (X : SepProp), m ⊨ G ∗ X → Readable m iv ([w0, w1].flatMap (·.iovecBytes)))
    (hN2 : k < w1.x.length → ∃ (io2 : IoBuf) (NR R2 : SepProp), io2.NoAlias ∧
      io2.inp = w1.inp + BitVec.ofNat 64 k ∧ io2.out = w1.out + BitVec.ofNat 64 k ∧ io2.x = w1.x.drop k ∧
      io2.o = w1.o.drop k ∧
      (N ∗ ((w1.out + BitVec.ofNat 64 k) ↦ₛ w1.o.drop k) = io2.pre ∗ NR ∗ R2) ∧
      (∀ y, io2.post y ∗ NR ∗ R2 = N ∗ ((w1.out + BitVec.ofNat 64 k) ↦ₛ y)) ∧
      CallOk cpu env ex io2 np nonce NR)
    {s1 : State} (hrun : s1.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128}
    (h8 : r 8#5 = BitVec.ofNat 64 k) (h5 : (r 5#5).truncate 32 = ctr) (h21 : r 21#5 = kp)
    (h22 : r 22#5 = iv) (h24 : r 24#5 ≠ 0#64) (h27 : r 27#5 = np)
    (hm : m ⊨ Mid env sp1 kp w1.out roK key N G (memRegion (sp1 + 0x2a0#64) 0x10) ks c58 (P ++ w1.o.drop k))
    (K : ∀ (s2 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory) (v' : BitVec 5 → BitVec 128),
      s2.status = .Running → r' 19#5 = r 19#5 → r' 20#5 = r 20#5 → r' 22#5 = r 22#5 → r' 25#5 = r 28#5 →
      r' 29#5 = r 29#5 →
      (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v' k).truncate 64 = (v k).truncate 64) →
      m' ⊨ Mid env sp1 kp w1.out roK key N G (dbCells sp1 w1.out w1.x.length) ks c58
        (P ++ chacha20Encrypt key ctr nonce (w1.x.drop k)) →
      Run cpu env.pl ex (mkS s2 (env.pl.base + BitVec.ofNat 64 0x364) r' sp1 ps' m' v') Q) :
    Run cpu env.pl ex (mkS s1 (env.pl.base + BitVec.ofNat 64 0x614) r sp1 ps m v) Q := by
  have hP' := placeable hE
  obtain ⟨-, ⟨c18, e18⟩, ⟨c20, e20⟩, ⟨c28, e28⟩⟩ := iov2_read (hRA m _ (mid_G hm)) hl0 hl1
  refine Run.step hrun (sfw hP' 0x614 _) (ex_ldr64_gpr 9#5 22#5 (by decide) (by decide) 0x28#64
    (by rw [h22]; exact c28)) ?_
  rw [pc4, h22, e28]
  refine Run.step hrun (sfw hP' 0x618 _) (ex_mov 25#5 28#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step hrun (sfw hP' 0x61c _) (ex_subs_reg 2#5 9#5 8#5 (by decide) (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step hrun (sfw hP' 0x620 (.bCond .LS 0x20#64)) (ex_bcond _ _) ?_
  rw [ls_cmp]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h8]
  by_cases hkl : k = w1.x.length
  · -- nothing left
    rw [if_pos (by simp only [decide_eq_true_eq, tn64s _ hl1, tn64s _ (show k < 2 ^ 64 by omega)]; omega),
      show env.pl.base + BitVec.ofNat 64 (0x61c + 4) + 0x20#64 = env.pl.base + BitVec.ofNat 64 0x640 by
        rw [BitVec.add_assoc]; rfl]
    have hd : w1.o.drop k = [] := List.drop_of_length_le (by omega)
    have hd' : chacha20Encrypt key ctr nonce (w1.x.drop k) = [] := by
      rw [List.drop_of_length_le (by omega), chacha20Encrypt_nil']
    rw [hd] at hm
    refine s640 hE hal hl0 hl1 hRA hrun (by simp) (by simp [h22]) (by simp [h24]) hm ?_
    intro r' m' hr' hm'
    refine K s1 r' _ m' v hrun ?_ ?_ ?_ ?_ ?_ (fun _ _ _ => rfl) ?_
    · rw [hr' _ (by decide)]; simp
    · rw [hr' _ (by decide)]; simp
    · rw [hr' _ (by decide)]; simp
    · rw [hr' _ (by decide)]; simp
    · rw [hr' _ (by decide)]; simp
    · rw [hd']; exact hm'
  · have hlt : k < w1.x.length := by omega
    rw [if_neg (by simp only [decide_eq_true_eq, tn64s _ hl1, tn64s _ (show k < 2 ^ 64 by omega)]; omega), pc4]
    refine Run.step hrun (sfw hP' 0x624 _) (ex_ldp64_gpr 9#5 10#5 22#5 (by decide) (by decide) (by decide)
      0x18#64 (by simp only [upd_apply, BitVec.reduceEq, if_false, h22]; exact c18)
      (by simp only [upd_apply, BitVec.reduceEq, if_false, h22]; exact c20)) ?_
    rw [pc4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h22, e18, e20]
    refine Run.step hrun (sfw hP' 0x628 _) (ex_mov 3#5 21#5 (by decide) (by decide)) ?_
    rw [pc4]
    refine Run.step hrun (sfw hP' 0x62c _) (ex_mov 4#5 27#5 (by decide) (by decide)) ?_
    rw [pc4]
    refine Run.step hrun (sfw hP' 0x630 _) (ex_add_shift0 0#5 9#5 8#5 (by decide) (by decide) (by decide)) ?_
    rw [pc4]
    refine Run.step hrun (sfw hP' 0x634 _) (ex_add_shift0 1#5 10#5 8#5 (by decide) (by decide) (by decide)) ?_
    rw [pc4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h8, h21, h27]
    obtain ⟨io2, NR, R2, hna2, hi2, ho2, hx2, hoo2, hpre2, hpost2, hcall⟩ := hN2 hlt
    have hsplit : (w1.out ↦ₛ (P ++ w1.o.drop k)) = (w1.out ↦ₛ P) ∗ ((w1.out + BitVec.ofNat 64 k) ↦ₛ w1.o.drop k) := by
      rw [pointsToBytes_append, hP]
    have hm2 : m ⊨ io2.pre ∗ bytesIn roK kp key ∗ NR ∗
        memRegion (sp1 - BitVec.ofNat 64 400) 400 ∗ Lent env.pl ∗
        (((sp1 + 0x70#64) ↦ₛ ks) ∗ ((sp1 + 0x58#64) ↦ₛ c58) ∗ memRegion (sp1 + 0x2a0#64) 0x10 ∗
          (w1.out ↦ₛ P) ∗ G ∗ R2) := by
      have := mid_N hm
      rw [hsplit] at this
      have h' : m ⊨ (N ∗ ((w1.out + BitVec.ofNat 64 k) ↦ₛ w1.o.drop k)) ∗ ((w1.out ↦ₛ P) ∗
          ((sp1 + 0x70#64) ↦ₛ ks) ∗ ((sp1 + 0x58#64) ↦ₛ c58) ∗ memRegion (sp1 + 0x2a0#64) 0x10 ∗
          memRegion (sp1 - BitVec.ofNat 64 400) 400 ∗ bytesIn roK kp key ∗ Lent env.pl ∗ G) :=
        Satisfies.of_eq this (by ac_rfl)
      rw [hpre2] at h'
      exact Satisfies.of_eq h' (by ac_rfl)
    have hxl : io2.x.length = w1.x.length - k := by rw [hx2, List.length_drop]
    refine hcall _ 0x638 _ sp1 _ _ _ _ roK key ctr
      (((sp1 + 0x70#64) ↦ₛ ks) ∗ ((sp1 + 0x58#64) ↦ₛ c58) ∗ memRegion (sp1 + 0x2a0#64) 0x10 ∗
        (w1.out ↦ₛ P) ∗ G ∗ R2) hrun (Or.inr rfl) hal hkey ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
      rw [hxl, BitVec.toNat_sub, tn64s _ hl1, tn64s _ (show k < 2 ^ 64 by omega)]
      rw [show 2 ^ 64 - k + w1.x.length = (w1.x.length - k) + 2 ^ 64 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h5
    · simp only [upd_apply, BitVec.reduceEq, if_true, if_false]; exact hi2
    · simp only [upd_apply, BitVec.reduceEq, if_true, if_false]; exact ho2
    · simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
    · simp only [upd_apply, BitVec.reduceEq, if_true, if_false]; exact hm2
    intro sf hA hsf
    refine Run.ofAfter hA ?_
    rw [pc4]
    have k22 : sf.regs.regs 22#5 = iv := by
      rw [hA.kept 22#5 (by decide) (by decide)]; simp [h22]
    have k24 : sf.regs.regs 24#5 ≠ 0#64 := by
      rw [hA.kept 24#5 (by decide) (by decide)]; simp [h24]
    obtain ⟨-, -, -, ⟨d28, f28⟩⟩ := iov2_read (hRA sf.mem _ (Satisfies.of_eq hsf (by ac_rfl :
      _ = G ∗ (io2.post (chacha20Encrypt key ctr nonce io2.x) ∗ bytesIn roK kp key ∗ NR ∗
        memRegion (sp1 - BitVec.ofNat 64 400) 400 ∗ Lent env.pl ∗ ((sp1 + 0x70#64) ↦ₛ ks) ∗
        ((sp1 + 0x58#64) ↦ₛ c58) ∗ memRegion (sp1 + 0x2a0#64) 0x10 ∗ (w1.out ↦ₛ P) ∗ R2)))) hl0 hl1
    refine Run.step hA.running (sfw hP' 0x63c _) (ex_ldr64_gpr 9#5 22#5 (by decide) (by decide) 0x28#64
      (by rw [k22]; exact d28)) ?_
    rw [pc4]
    have hm3 : sf.mem ⊨ Mid env sp1 kp w1.out roK key N G (memRegion (sp1 + 0x2a0#64) 0x10) ks c58
        (P ++ chacha20Encrypt key ctr nonce (w1.x.drop k)) := by
      have hlc : (chacha20Encrypt key ctr nonce (w1.x.drop k)).length = (w1.x.drop k).length :=
        chacha20Encrypt_length' _ _ _ _
      have e1 : (w1.out ↦ₛ (P ++ chacha20Encrypt key ctr nonce (w1.x.drop k))) =
          (w1.out ↦ₛ P) ∗ ((w1.out + BitVec.ofNat 64 k) ↦ₛ chacha20Encrypt key ctr nonce (w1.x.drop k)) := by
        rw [pointsToBytes_append, hP]
      have h' : sf.mem ⊨ (io2.post (chacha20Encrypt key ctr nonce io2.x) ∗ NR ∗ R2) ∗
          ((w1.out ↦ₛ P) ∗ ((sp1 + 0x70#64) ↦ₛ ks) ∗ ((sp1 + 0x58#64) ↦ₛ c58) ∗
            memRegion (sp1 + 0x2a0#64) 0x10 ∗ memRegion (sp1 - BitVec.ofNat 64 400) 400 ∗
            bytesIn roK kp key ∗ Lent env.pl ∗ G) := by
        simp only [upd_apply, BitVec.reduceEq, if_true, if_false] at hsf
        exact Satisfies.of_eq hsf (by ac_rfl)
      rw [hpost2, hx2] at h'
      unfold Mid
      rw [e1]
      exact Satisfies.of_eq h' (by ac_rfl)
    refine s640 hE hal hl0 hl1 hRA hA.running (by simp only [upd_apply, if_true]; rw [k22, f28])
      (by simp only [upd_apply, BitVec.reduceEq, if_false]; exact k22)
      (by simp only [upd_apply, BitVec.reduceEq, if_false]; exact k24) hm3 ?_
    intro r' m' hr' hm'
    refine K _ r' _ m' _ hA.running ?_ ?_ ?_ ?_ ?_ ?_ hm'
    · rw [hr' _ (by decide)]; simp only [upd_apply, BitVec.reduceEq, if_false]
      rw [hA.kept 19#5 (by decide) (by decide)]; simp
    · rw [hr' _ (by decide)]; simp only [upd_apply, BitVec.reduceEq, if_false]
      rw [hA.kept 20#5 (by decide) (by decide)]; simp
    · rw [hr' _ (by decide)]; simp only [upd_apply, BitVec.reduceEq, if_false]
      rw [hA.kept 22#5 (by decide) (by decide)]; simp
    · rw [hr' _ (by decide)]; simp only [upd_apply, BitVec.reduceEq, if_false]
      rw [hA.kept 25#5 (by decide) (by decide)]; simp
    · rw [hr' _ (by decide)]; simp only [upd_apply, BitVec.reduceEq, if_false]
      rw [hA.kept 29#5 (by decide) (by decide)]; simp
    · intro j a b; rw [hA.vkept j a b]

end

end ChachaPoly2GlueSeal

end
end

section
section
/-! # The two-iovec assembly path from `0x234` to `0x364`

```
0x234 ldr x8, [x22, #0x10]   0x24c movi v0.2d, #0        0x264 str x24, [sp, #0x58]   0x27c mov x8, xzr
0x238 mov x28, x25           0x250 add x0, sp, #0x70     0x268 mov w26, #0x40         0x280 sub x9, x26, x25
0x23c lsr x23, x8, #6        0x254 add x1, sp, #0x70     0x26c add x24, sp, #0x70     0x284 add x10, x24, x25
0x240 ands x25, x8, #0x3f    0x258 mov w2, #0x40         0x270 stp q0, q0, [sp, #0x70]  (loop 0x288)
0x244 add w5, w23, #1        0x25c mov x3, x21           0x274 stp q0, q0, [sp, #0x90]  0x2bc ldr x24, [sp, #0x58]
0x248 b.eq 0x610             0x260 mov x4, x27           0x278 bl CRYPTO_chacha_20     0x2c0 add w5, w23, #2
0x610 mov x8, xzr                                                                     0x2c4 b 0x614
``` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSeal

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPoly2GlueOpen.W

/-! ## Arithmetic -/

/-- How many of the second iovec's bytes the byte loop handles, for first-input length `n0`. -/
def skipOf (n0 n1 : Nat) : Nat := if n0 % 64 = 0 then 0 else min n1 (64 - n0 % 64)

theorem and3f (n : Nat) : BitVec.ofNat 64 n &&& 0x3f#64 = BitVec.ofNat 64 (n % 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0x3f#64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem lsr6v (n : Nat) (h : n < 2 ^ 64) : BitVec.ofNat 64 n >>> 6 = BitVec.ofNat 64 (n / 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]

theorem ctr_val (n c : Nat) (hc : c < 4096) :
    (((BitVec.ofNat 64 n).truncate 32 + (BitVec.ofNat 12 c).zeroExtend 32).zeroExtend 64 : BitVec 64).truncate 32 =
      BitVec.ofNat 32 n + BitVec.ofNat 32 c := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem xorBytes_zeros (b : List (BitVec 8)) : ∀ n, b.length = n → xorBytes (zeros n) b = b := by
  induction b with
  | nil => intro n h; subst h; simp [xorBytes, zeros]
  | cons x b ih =>
    intro n h
    cases n with
    | zero => simp at h
    | succ n =>
      simp only [zeros, List.replicate_succ, xorBytes, List.zipWith_cons_cons, BitVec.zero_xor]
      congr 1
      exact ih n (by simpa using h)

theorem chacha_zeros (key nonce : List (BitVec 8)) (c : BitVec 32) :
    chacha20Encrypt key c nonce (zeros 64) = chacha20Block key c nonce := by
  rw [chacha_short key nonce c _ (by simp [zeros]), xorBytes_zeros _ 64 (chacha20Block_length' _ _ _)]

theorem ext_eq0 (key nonce x1 : List (BitVec 8)) (n0 : Nat) (h : n0 % 64 = 0) :
    [] ++ chacha20Encrypt key (BitVec.ofNat 32 (n0 / 64) + BitVec.ofNat 32 1) nonce (x1.drop 0) =
      extraCt key nonce n0 x1 := by
  unfold extraCt extraCt'
  rw [if_pos h, List.nil_append, List.drop_zero, BitVec.add_comm]

theorem ext_eq1 (key nonce x1 : List (BitVec 8)) (n0 : Nat) (h : n0 % 64 ≠ 0) :
    xorBytes (x1.take (min x1.length (64 - n0 % 64)))
        ((chacha20Block key (BitVec.ofNat 32 (n0 / 64) + BitVec.ofNat 32 1) nonce).drop (n0 % 64)) ++
      chacha20Encrypt key (BitVec.ofNat 32 (n0 / 64) + BitVec.ofNat 32 2) nonce
        (x1.drop (min x1.length (64 - n0 % 64))) = extraCt key nonce n0 x1 := by
  unfold extraCt extraCt'
  rw [if_neg h]
  have e1 : BitVec.ofNat 32 (n0 / 64) + BitVec.ofNat 32 1 = 1#32 + BitVec.ofNat 32 (n0 / 64) := BitVec.add_comm _ _
  have e2 : BitVec.ofNat 32 (n0 / 64) + BitVec.ofNat 32 2 = 1#32 + BitVec.ofNat 32 (n0 / 64) + 1#32 := by
    bv_omega
  rw [e1, e2]
  by_cases hl : 64 - n0 % 64 ≤ x1.length
  · rw [Nat.min_eq_right hl]
  · rw [Nat.min_eq_left (by omega), List.take_of_length_le (le_refl _),
      List.take_of_length_le (show x1.length ≤ 64 - n0 % 64 by omega),
      List.drop_of_length_le (le_refl _), List.drop_of_length_le (show x1.length ≤ 64 - n0 % 64 by omega)]

end ChachaPoly2GlueSeal

end
end

section
section
/-! # The two-iovec assembly path from `0x234` to `0x364`: the first input's length splits into
`q = len0 / 64` blocks and `off = len0 % 64` bytes; with `off ≠ 0` the keystream block at counter
`q + 1` covers the second iovec's first `min(len1, 64 - off)` bytes (`0x24c`–`0x2b8`), and the rest
goes through `CRYPTO_chacha_20` at counter `q + 1` or `q + 2` (`0x614`–`0x63c`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSeal

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPoly2GlueOpen.W

section
variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

/-- The 64-byte in-place buffer of the first `CRYPTO_chacha_20` call. -/
def zio (p : BitVec 64) : IoBuf := ⟨.inPlace, p, p, 0#64, zeros 64, zeros 64, [], 64⟩

theorem zio_post (p : BitVec 64) (y : List (BitVec 8)) : (zio p).post y = (p ↦ₛ y) := rfl
theorem zio_pre (p : BitVec 64) : (zio p).pre = ⌜(zio p).Ok⌝ ∗ (p ↦ₛ zeros 64) := rfl
theorem zio_x (p : BitVec 64) : (zio p).x = zeros 64 := rfl
theorem zio_ok (p : BitVec 64) : (zio p).Ok := ⟨rfl, le_refl _, rfl⟩

set_option maxHeartbeats 8000000 in
/-- From `0x234` to `0x364`, the second iovec's output then holding its part of the ciphertext. -/
theorem s234 (S : SSibs) (hE : EnvOk cpu env ex) (hcpu : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu)
    {Q : State → Prop} {sp1 kp np iv : BitVec 64} {roK : Bool}
    {key nonce : List (BitVec 8)} {N G : SepProp} {ks0 c580 : List (BitVec 8)} {w0 w1 : IoBuf}
    (hal : sp1 &&& 0b1111#64 = 0#64) (hl0 : w0.x.length < 2 ^ 38) (hl1 : w1.x.length < 2 ^ 64)
    (hkey : key.length = 32) (hnl : nonce.length = 12) (hks0 : ks0.length = 64) (hc580 : c580.length = 8)
    (hol : w1.o.length = w1.x.length)
    (hRA : ∀ (m : Memory) (X : SepProp), m ⊨ G ∗ X → Readable m iv ([w0, w1].flatMap (·.iovecBytes)))
    (hRI : ∀ (m : Memory) (j : Nat) (L : List (BitVec 8)) (X : SepProp) (_ : j < w1.x.length),
      L.length = w1.x.length → L.drop j = w1.o.drop j → m ⊨ N ∗ (w1.out ↦ₛ L) ∗ X →
      m.canRead (w1.inp + BitVec.ofNat 64 j) 1 = true ∧ m.read8 (w1.inp + BitVec.ofNat 64 j) = w1.x[j])
    (hN1 : w0.x.length % 64 ≠ 0 → ∃ (roN : Bool) (R1 : SepProp), N = bytesIn roN np nonce ∗ R1)
    (hN2 : skipOf w0.x.length w1.x.length < w1.x.length → ∃ (io2 : IoBuf) (NR R2 : SepProp),
      io2.NoAlias ∧ io2.inp = w1.inp + BitVec.ofNat 64 (skipOf w0.x.length w1.x.length) ∧
      io2.out = w1.out + BitVec.ofNat 64 (skipOf w0.x.length w1.x.length) ∧
      io2.x = w1.x.drop (skipOf w0.x.length w1.x.length) ∧ io2.o = w1.o.drop (skipOf w0.x.length w1.x.length) ∧
      (N ∗ ((w1.out + BitVec.ofNat 64 (skipOf w0.x.length w1.x.length)) ↦ₛ
        w1.o.drop (skipOf w0.x.length w1.x.length)) = io2.pre ∗ NR ∗ R2) ∧
      (∀ y, io2.post y ∗ NR ∗ R2 =
        N ∗ ((w1.out + BitVec.ofNat 64 (skipOf w0.x.length w1.x.length)) ↦ₛ y)) ∧
      CallOk cpu env ex io2 np nonce NR)
    {s1 : State} (hrun : s1.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128}
    (h21 : r 21#5 = kp) (h22 : r 22#5 = iv) (h24 : r 24#5 ≠ 0#64) (h27 : r 27#5 = np)
    (hm : m ⊨ Mid env sp1 kp w1.out roK key N G (memRegion (sp1 + 0x2a0#64) 0x10) ks0 c580 w1.o)
    (K : ∀ (s2 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory) (v' : BitVec 5 → BitVec 128)
      (ks c58 : List (BitVec 8)),
      s2.status = .Running → ks.length = 64 → c58.length = 8 →
      r' 19#5 = r 19#5 → r' 20#5 = r 20#5 → r' 22#5 = r 22#5 → r' 25#5 = r 25#5 →
      r' 29#5 = r 29#5 →
      (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v' k).truncate 64 = (v k).truncate 64) →
      m' ⊨ Mid env sp1 kp w1.out roK key N G (dbCells sp1 w1.out w1.x.length) ks c58
        (extraCt key nonce w0.x.length w1.x) →
      Run cpu env.pl ex (mkS s2 (env.pl.base + BitVec.ofNat 64 0x364) r' sp1 ps' m' v') Q) :
    Run cpu env.pl ex (mkS s1 (env.pl.base + BitVec.ofNat 64 0x234) r sp1 ps m v) Q := by
  have hP := placeable hE
  obtain ⟨⟨c10, e10⟩, -, -, -⟩ := iov2_read (hRA m _ (mid_G hm)) (by omega) hl1
  refine Run.step hrun (sfw hP 0x234 _) (ex_ldr64_gpr 8#5 22#5 (by decide) (by decide) 0x10#64
    (by rw [h22]; exact c10)) ?_
  rw [pc4, h22, e10]
  refine Run.step hrun (sfw hP 0x238 _) (ex_mov 28#5 25#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step hrun (sfw hP 0x23c _) (ex_lsr6 23#5 8#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step hrun (sfw hP 0x240 _) (ex_ands_imm 25#5 8#5 (by decide) (by decide) 0x3f#64) ?_
  rw [pc4]
  refine Run.step hrun (sfw hP 0x244 _) (ex_add_imm32 5#5 23#5 (by decide) (by decide) 0x001#12) ?_
  rw [pc4]
  refine Run.step hrun (sfw hP 0x248 (.bCond .EQ 0x3c8#64)) (ex_bcond _ _) ?_
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, and3f, lsr6v _ (show w0.x.length < 2 ^ 64 by omega)]
  have hq : w0.x.length / 64 < 2 ^ 64 := by omega
  by_cases h0 : w0.x.length % 64 = 0
  · -- no partial block: straight to `0x614`
    have hz : (BitVec.ofNat 64 (w0.x.length % 64) == 0#64) = true := by simp [h0]
    simp only [ConditionHolds, hz, if_true]
    rw [show env.pl.base + BitVec.ofNat 64 (0x244 + 4) + 0x3c8#64 =
      env.pl.base + BitVec.ofNat 64 0x610 by rw [BitVec.add_assoc]; rfl]
    refine Run.step hrun (sfw hP 0x610 _) (ex_mov_xzr 8#5 (by decide)) ?_
    rw [pc4]
    have hsk : skipOf w0.x.length w1.x.length = 0 := by simp [skipOf, h0]
    rw [hsk] at hN2
    refine s614 (kp := kp) (np := np) (iv := iv) (P := []) (k := 0) S hE hal (by omega) hl1 hkey hnl hol (by omega) rfl hRA hN2 hrun
      (by simp) (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false]; exact ctr_val _ 1 (by norm_num))
      (by simp [h21]) (by simp [h22]) (by simp [h24]) (by simp [h27]) (by simpa using hm) ?_
    intro s2 r' ps' m' v' hr2 a19 a20 a22 a25 a29 av hm'
    refine K s2 r' ps' m' v' ks0 c580 hr2 hks0 hc580 (by rw [a19]; simp) (by rw [a20]; simp) (by rw [a22]; simp)
      (by rw [a25]; simp) (by rw [a29]; simp) av ?_
    rw [← ext_eq0 key nonce w1.x w0.x.length h0]
    exact hm'
  · -- the keystream block at `q + 1`
    have hz : (BitVec.ofNat 64 (w0.x.length % 64) == 0#64) = false := by
      have : BitVec.ofNat 64 (w0.x.length % 64) ≠ 0#64 := by
        intro e; have := congrArg BitVec.toNat e
        rw [tn64s _ (by omega)] at this; simp at this; omega
      simpa using this
    simp only [ConditionHolds, hz, Bool.false_eq_true, if_false]
    rw [pc4]
    have hoff : w0.x.length % 64 < 64 := Nat.mod_lt _ (by norm_num)
    obtain ⟨roN, R1, hN⟩ := hN1 h0
    refine Run.step hrun (sfw hP 0x24c _) ex_movi0 ?_
    rw [pc4]
    refine Run.step hrun (sfw hP 0x250 _) (ex_add_gpr_sp 0#5 (by decide) 0x70#12) ?_
    rw [pc4]
    refine Run.step hrun (sfw hP 0x254 _) (ex_add_gpr_sp 1#5 (by decide) 0x70#12) ?_
    rw [pc4]
    refine Run.step hrun (sfw hP 0x258 _) (ex_movz32 2#5 (by decide) 0x40#16) ?_
    rw [pc4, movz_val]
    refine Run.step hrun (sfw hP 0x25c _) (ex_mov 3#5 21#5 (by decide) (by decide)) ?_
    rw [pc4]
    refine Run.step hrun (sfw hP 0x260 _) (ex_mov 4#5 27#5 (by decide) (by decide)) ?_
    rw [pc4]
    -- `str x24, [sp, #0x58]`
    unfold Mid at hm
    have hm1 : m ⊨ memRegion (sp1 + 0x58#64) 8 ∗ (((sp1 + 0x70#64) ↦ₛ ks0) ∗
        memRegion (sp1 + 0x2a0#64) 0x10 ∗ (w1.out ↦ₛ w1.o) ∗ N ∗
        memRegion (sp1 - BitVec.ofNat 64 400) 400 ∗ bytesIn roK kp key ∗ Lent env.pl ∗ G) := by
      have := sat_sep_mono (Satisfies.of_eq hm (by ac_rfl : _ = ((sp1 + 0x58#64) ↦ₛ c580) ∗
        (((sp1 + 0x70#64) ↦ₛ ks0) ∗ memRegion (sp1 + 0x2a0#64) 0x10 ∗ (w1.out ↦ₛ w1.o) ∗ N ∗
        memRegion (sp1 - BitVec.ofNat 64 400) 400 ∗ bytesIn roK kp key ∗ Lent env.pl ∗ G)))
        (bytes_entails_memRegion _ _)
      rwa [hc580] at this
    obtain ⟨w58, hm2⟩ := region8_cell hm1
    have c58w := (sat64_read hm2).2.2
    have hm3 := sat64_write hm2 (r 24#5)
    rw [cell_bytes] at hm3
    refine Run.step hrun (sfw hP 0x264 _) (ex_str64_sp 24#5 (by decide) 0x58#64 hal c58w) ?_
    rw [pc4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
    refine Run.step hrun (sfw hP 0x268 _) (ex_movz32 26#5 (by decide) 0x40#16) ?_
    rw [pc4, movz_val]
    refine Run.step hrun (sfw hP 0x26c _) (ex_add_gpr_sp 24#5 (by decide) 0x70#12) ?_
    rw [pc4]
    -- the 64 zero bytes
    have hm4 : (m.write64 (sp1 + 0x58#64) (r 24#5)) ⊨ memRegion (sp1 + 0x70#64) 64 ∗
        (((sp1 + 0x58#64) ↦ₛ leN 8 (r 24#5).toNat) ∗ memRegion (sp1 + 0x2a0#64) 0x10 ∗
          (w1.out ↦ₛ w1.o) ∗ N ∗ memRegion (sp1 - BitVec.ofNat 64 400) 400 ∗ bytesIn roK kp key ∗
          Lent env.pl ∗ G) := by
      have := sat_sep_mono (Satisfies.of_eq hm3 (by ac_rfl : _ = ((sp1 + 0x70#64) ↦ₛ ks0) ∗
        (((sp1 + 0x58#64) ↦ₛ leN 8 (r 24#5).toNat) ∗ memRegion (sp1 + 0x2a0#64) 0x10 ∗
          (w1.out ↦ₛ w1.o) ∗ N ∗ memRegion (sp1 - BitVec.ofNat 64 400) 400 ∗ bytesIn roK kp key ∗
          Lent env.pl ∗ G))) (bytes_entails_memRegion _ _)
      rwa [hks0] at this
    obtain ⟨z1, z2, z3, z4, hm5⟩ := ks_zero hm4
    have ev : upd v 0#5 0#128 0#5 = 0#128 := by simp
    refine Run.step hrun (sfw hP 0x270 _) (ex_stpq_sp 0#5 0#5 0x70#64 hal z1 z2) ?_
    rw [pc4, ev]
    refine Run.step hrun (sfw hP 0x274 _) (ex_stpq_sp 0#5 0#5 0x90#64 hal z3 z4) ?_
    rw [pc4, ev]
    -- `bl CRYPTO_chacha_20` on the zeros
    rw [hN] at hm5
    have hm6g : ∀ {M : Memory}, M ⊨ ((sp1 + 0x70#64) ↦ₛ zeros 64) ∗ (((sp1 + 0x58#64) ↦ₛ leN 8 (r 24#5).toNat) ∗
        memRegion (sp1 + 0x2a0#64) 0x10 ∗ (w1.out ↦ₛ w1.o) ∗ (bytesIn roN np nonce ∗ R1) ∗
        memRegion (sp1 - BitVec.ofNat 64 400) 400 ∗ bytesIn roK kp key ∗ Lent env.pl ∗ G) →
        M ⊨ (zio (sp1 + 0x70#64)).pre ∗ bytesIn roK kp key ∗ bytesIn roN np nonce ∗
        memRegion (sp1 - BitVec.ofNat 64 400) 400 ∗ Lent env.pl ∗
        (((sp1 + 0x58#64) ↦ₛ leN 8 (r 24#5).toNat) ∗ memRegion (sp1 + 0x2a0#64) 0x10 ∗
          (w1.out ↦ₛ w1.o) ∗ R1 ∗ G) := by
      intro M hM
      rw [zio_pre, sepConj_assoc, sat_pure_sep]
      exact ⟨zio_ok _, Satisfies.of_eq hM (by ac_rfl)⟩
    have hm6 := hm6g hm5
    refine schacha S hE hrun 0x278 (Or.inl rfl) hal (zio (sp1 + 0x70#64)) roK roN key nonce
      (BitVec.ofNat 32 (w0.x.length / 64) + BitVec.ofNat 32 1) nofun hkey hnl rfl
      (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false]; rfl)
      (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false]; exact ctr_val _ 1 (by norm_num))
      (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false]; rfl)
      (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false]; rfl) _
      (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h21, h27]; exact hm6) ?_
    intro sf hA hsf
    refine Run.ofAfter hA ?_
    rw [pc4]
    have kk : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat < 30 → sf.regs.regs i = _ := fun i a b => hA.kept i a b
    refine Run.step hA.running (sfw hP 0x27c _) (ex_mov_xzr 8#5 (by decide)) ?_
    rw [pc4]
    refine Run.step hA.running (sfw hP 0x280 _) (ex_sub_shift0 9#5 26#5 25#5 (by decide) (by decide) (by decide)) ?_
    rw [pc4]
    refine Run.step hA.running (sfw hP 0x284 _) (ex_add_shift0 10#5 24#5 25#5 (by decide) (by decide) (by decide)) ?_
    rw [pc4]
    -- the keystream block
    let blk := chacha20Block key (BitVec.ofNat 32 (w0.x.length / 64) + BitVec.ofNat 32 1) nonce
    have hblk : blk.length = 64 := chacha20Block_length' _ _ _
    have hm7 : sf.mem ⊨ Mid env sp1 kp w1.out roK key N G (memRegion (sp1 + 0x2a0#64) 0x10) blk
        (leN 8 (r 24#5).toNat) (xorBytes (w1.x.take 0) (blk.drop (w0.x.length % 64)) ++ w1.o.drop 0) := by
      have e : xorBytes (w1.x.take 0) (blk.drop (w0.x.length % 64)) ++ w1.o.drop 0 = w1.o := by
        simp [xorBytes]
      rw [e]
      unfold Mid
      rw [hN]
      simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h21, h27] at hsf
      rw [zio_post, zio_x, chacha_zeros] at hsf
      rw [show blk = chacha20Block key (BitVec.ofNat 32 (w0.x.length / 64) + 1#32) nonce from rfl]
      exact Satisfies.of_eq hsf (by ac_rfl)
    -- registers for the loop
    have g22 : sf.regs.regs 22#5 = iv := by rw [kk 22#5 (by decide) (by decide)]; simp [h22]
    have g25 : sf.regs.regs 25#5 = BitVec.ofNat 64 (w0.x.length % 64) := by
      rw [kk 25#5 (by decide) (by decide)]; simp
    have g24 : sf.regs.regs 24#5 = sp1 + 0x70#64 := by rw [kk 24#5 (by decide) (by decide)]; simp
    have g26 : sf.regs.regs 26#5 = BitVec.ofNat 64 64 := by rw [kk 26#5 (by decide) (by decide)]; simp
    let rb := upd (upd (upd sf.regs.regs 8#5 0#64) 9#5 (sf.regs.regs 26#5 - sf.regs.regs 25#5)) 10#5
      (sf.regs.regs 24#5 + sf.regs.regs 25#5)
    have hk64 : skipOf w0.x.length w1.x.length = min w1.x.length (64 - w0.x.length % 64) := by
      simp [skipOf, h0]
    refine sloop hE sp1 kp iv roK key N G (memRegion (sp1 + 0x2a0#64) 0x10) blk (leN 8 (r 24#5).toNat) w0 w1
      (w0.x.length % 64) hblk hoff hol (by omega) hl1 hRA hRI rb sf.vregs.regs
      (by simp only [rb, upd_apply, BitVec.reduceEq, if_true, if_false]; rw [g26, g25]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub, tn64s _ (by omega), tn64s _ (by omega), tn64s _ (by omega)]
          omega)
      (by simp only [rb, upd_apply, BitVec.reduceEq, if_true, if_false]; rw [g24, g25])
      (by simp only [rb, upd_apply, BitVec.reduceEq, if_false]; exact g22)
      (by simp only [rb, upd_apply, BitVec.reduceEq, if_false]; exact g25) ?_
      (min w1.x.length (64 - w0.x.length % 64)) 0 (by omega) (by omega) sf rb sf.pstate sf.mem hA.running
      hm7 (by simp [rb]) (fun _ _ _ _ _ => rfl)
    -- after the loop, at `0x2bc`
    intro s3 r3 ps3 m3 hr3 hm8 h8 hs3
    have hcell : m3 ⊨ ((sp1 + 0x58#64) ↦ₛ leN 8 (r 24#5).toNat) ∗
        (((sp1 + 0x70#64) ↦ₛ blk) ∗ memRegion (sp1 + 0x2a0#64) 0x10 ∗
        (w1.out ↦ₛ (xorBytes (w1.x.take (min w1.x.length (64 - w0.x.length % 64))) (blk.drop (w0.x.length % 64)) ++
          w1.o.drop (min w1.x.length (64 - w0.x.length % 64)))) ∗ N ∗
        memRegion (sp1 - BitVec.ofNat 64 400) 400 ∗ bytesIn roK kp key ∗ Lent env.pl ∗ G) := by
      unfold Mid at hm8; exact Satisfies.of_eq hm8 (by ac_rfl)
    obtain ⟨e24, c24⟩ := leN8_toNat hcell
    refine Run.step hr3 (sfw hP 0x2bc _) (ex_ldr64_sp 24#5 (by decide) 0x58#64 hal c24) ?_
    rw [pc4, e24]
    refine Run.step hr3 (sfw hP 0x2c0 _) (ex_add_imm32 5#5 23#5 (by decide) (by decide) 0x002#12) ?_
    rw [pc4]
    refine Run.step hr3 (sfw hP 0x2c4 (.b 0x350#64)) (ex_b _) ?_
    rw [show env.pl.base + BitVec.ofNat 64 (0x2c0 + 4) + 0x350#64 = env.pl.base + BitVec.ofNat 64 0x614 by
      rw [BitVec.add_assoc]; rfl]
    have s23 : r3 23#5 = BitVec.ofNat 64 (w0.x.length / 64) := by
      rw [hs3 23#5 (by decide) (by decide) (by decide) (by decide)]
      simp only [rb, upd_apply, BitVec.reduceEq, if_false]
      rw [kk 23#5 (by decide) (by decide)]; simp
    have hP2 : (xorBytes (w1.x.take (min w1.x.length (64 - w0.x.length % 64)))
        (blk.drop (w0.x.length % 64))).length = min w1.x.length (64 - w0.x.length % 64) :=
      xb_length _ _ _ (by omega) (by rw [List.length_drop, hblk]; omega)
    rw [hk64] at hN2
    refine s614 S hE hal (by omega) hl1 hkey hnl hol (by omega) hP2 hRA hN2 hr3
      (by simp only [upd_apply, BitVec.reduceEq, if_false]; exact h8)
      (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false]; rw [s23])
      (by simp only [upd_apply, BitVec.reduceEq, if_false]
          rw [hs3 21#5 (by decide) (by decide) (by decide) (by decide)]
          simp only [rb, upd_apply, BitVec.reduceEq, if_false]
          rw [kk 21#5 (by decide) (by decide)]; simp [h21])
      (by simp only [upd_apply, BitVec.reduceEq, if_false]
          rw [hs3 22#5 (by decide) (by decide) (by decide) (by decide)]
          simp only [rb, upd_apply, BitVec.reduceEq, if_false]; exact g22)
      (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false]; exact h24)
      (by simp only [upd_apply, BitVec.reduceEq, if_false]
          rw [hs3 27#5 (by decide) (by decide) (by decide) (by decide)]
          simp only [rb, upd_apply, BitVec.reduceEq, if_false]
          rw [kk 27#5 (by decide) (by decide)]; simp [h27]) hm8 ?_
    intro s2 r' ps' m' v' hr2 a19 a20 a22 a25 a29 av hm'
    refine K s2 r' ps' m' v' blk (leN 8 (r 24#5).toNat) hr2 hblk (leN8_length _) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [a19]; simp only [upd_apply, BitVec.reduceEq, if_false]
      rw [hs3 19#5 (by decide) (by decide) (by decide) (by decide)]
      simp only [rb, upd_apply, BitVec.reduceEq, if_false]
      rw [kk 19#5 (by decide) (by decide)]; simp
    · rw [a20]; simp only [upd_apply, BitVec.reduceEq, if_false]
      rw [hs3 20#5 (by decide) (by decide) (by decide) (by decide)]
      simp only [rb, upd_apply, BitVec.reduceEq, if_false]
      rw [kk 20#5 (by decide) (by decide)]; simp
    · rw [a22]; simp only [upd_apply, BitVec.reduceEq, if_false]
      rw [hs3 22#5 (by decide) (by decide) (by decide) (by decide)]
      simp only [rb, upd_apply, BitVec.reduceEq, if_false]; rw [g22, h22]
    · rw [a25]; simp only [upd_apply, BitVec.reduceEq, if_false]
      rw [hs3 28#5 (by decide) (by decide) (by decide) (by decide)]
      simp only [rb, upd_apply, BitVec.reduceEq, if_false]
      rw [kk 28#5 (by decide) (by decide)]; simp
    · rw [a29]; simp only [upd_apply, BitVec.reduceEq, if_false]
      rw [hs3 29#5 (by decide) (by decide) (by decide) (by decide)]
      simp only [rb, upd_apply, BitVec.reduceEq, if_false]
      rw [kk 29#5 (by decide) (by decide)]; simp
    · intro j a b
      rw [av j a b, hA.vkept j a b]
      have : j ≠ 0#5 := by intro e; subst e; simp at a
      simp only [upd_apply, if_neg this]
    · rw [← ext_eq1 key nonce w1.x w0.x.length h0]
      rw [ctr_val _ 2 (by norm_num)] at hm'
      rw [show blk = chacha20Block key (BitVec.ofNat 32 (w0.x.length / 64) + 1#32) nonce from rfl] at hm'
      exact hm'

end

end ChachaPoly2GlueSeal

end
end

section
section
/-! # The two-iovec assembly path: the kernel (`0x364`–`0x374`, `0x660`–`0x66c`)

At `0x364` the data block holds the second iovec's output pointer and length (`kdata key nonce out1 xe`)
and the second output its ciphertext `xe = extraCt key nonce len0 x1`. The first iovec's pointers and
length go to `x0`–`x2`, the AAD chunk's to `x3`, `x4` (or zeros), and the kernel seals the first input
with `xe` as its extra ciphertext. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSeal

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPoly2GlueOpen.W

/-- Everything but the saves at `0x364` (two iovecs). -/
def TRest (env : LibEnv) (key : List (BitVec 8)) (roK : Bool) (tl : Nat) (g : VecG) (R : SepProp)
    (s0 : State) (av : BitVec 64) (d : Nat) (w1 : IoBuf) (xe : List (BitVec 8)) : SepProp :=
  Junk s0.sp (sp1Of s0.sp) d ∗ memRegion (sp1Of s0.sp - BitVec.ofNat 64 4256) 160 ∗
    memRegion (sp1Of s0.sp - BitVec.ofNat 64 4096) 4096 ∗
    memRegion (sp1Of s0.sp) 0x60 ∗ ((sp1Of s0.sp + 0x60#64) ↦ₛ leN 8 (s0.readReg64 .x5).toNat) ∗
    ((sp1Of s0.sp + 0x68#64) ↦ₛ leN 8 (s0.readReg64 .x3).toNat) ∗
    memRegion (sp1Of s0.sp + 0x70#64) 0x200 ∗ ((sp1Of s0.sp + 0x270#64) ↦ₛ kdata key g.nonce w1.out xe) ∗
    memRegion (sp1Of s0.sp + 0x2b0#64) 0xb0 ∗
    bytesIn roK (s0.readReg64 .x0) key ∗
    wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 tl] ∗
    arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as ∗
    iovecsPre (g.vs.take 1) ∗ (w1.out ↦ₛ xe) ∗ In1 g w1 ∗ aadPre s0 (sRs g s0) g.as ∗
    (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗ (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗
    argPre g.nonceAt s0 (sRs g s0) (s0.readReg64 .x6) g.nonce ∗
    libState repC env g.q ∗ Lent env.pl ∗ R

theorem eqT (env : LibEnv) (key : List (BitVec 8)) (roK : Bool) (tl : Nat) (g : VecG) (R : SepProp)
    (s0 : State) (av : BitVec 64) (d : Nat) (w1 : IoBuf) (xe : List (BitVec 8)) :
    TRest env key roK tl g R s0 av d w1 xe = iovecsPre (g.vs.take 1) ∗ aadPre s0 (sRs g s0) g.as ∗
      (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗
      (((sp1Of s0.sp + 0x270#64) ↦ₛ kdata key g.nonce w1.out xe) ∗
        memRegion (sp1Of s0.sp - BitVec.ofNat 64 80) 80 ∗ Lent env.pl ∗
        ((w1.out ↦ₛ xe) ∗ In1 g w1 ∗ argPre g.nonceAt s0 (sRs g s0) (s0.readReg64 .x6) g.nonce ∗
          SZr env key roK tl g R s0 av d)) := by
  unfold TRest SZr
  rw [low80]
  ac_rfl

theorem trest_rd {m : Memory} {fp : BitVec 64} {rr : BitVec 5 → BitVec 64} {env : LibEnv}
    {key : List (BitVec 8)} {roK : Bool} {tl : Nat} {g : VecG} {R : SepProp} {s0 : State}
    {av : BitVec 64} {d : Nat} {w1 : IoBuf} {xe : List (BitVec 8)}
    (h : m ⊨ Saves fp rr ∗ TRest env key roK tl g R s0 av d w1 xe) :
    Readable m (s0.readReg64 .x1) (g.vs.flatMap (·.iovecBytes)) ∧
    Readable m av (g.as.flatMap (·.ivecBytes)) := by
  unfold TRest at h
  have h1 : m ⊨ arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as ∗ (Saves fp rr ∗
      Junk s0.sp (sp1Of s0.sp) d ∗ memRegion (sp1Of s0.sp - BitVec.ofNat 64 4256) 160 ∗
      memRegion (sp1Of s0.sp - BitVec.ofNat 64 4096) 4096 ∗
      memRegion (sp1Of s0.sp) 0x60 ∗ ((sp1Of s0.sp + 0x60#64) ↦ₛ leN 8 (s0.readReg64 .x5).toNat) ∗
      ((sp1Of s0.sp + 0x68#64) ↦ₛ leN 8 (s0.readReg64 .x3).toNat) ∗
      memRegion (sp1Of s0.sp + 0x70#64) 0x200 ∗ ((sp1Of s0.sp + 0x270#64) ↦ₛ kdata key g.nonce w1.out xe) ∗
      memRegion (sp1Of s0.sp + 0x2b0#64) 0xb0 ∗
      bytesIn roK (s0.readReg64 .x0) key ∗
      wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 tl] ∗
      iovecsPre (g.vs.take 1) ∗ (w1.out ↦ₛ xe) ∗ In1 g w1 ∗ aadPre s0 (sRs g s0) g.as ∗
      (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗ (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗
      argPre g.nonceAt s0 (sRs g s0) (s0.readReg64 .x6) g.nonce ∗
      libState repC env g.q ∗ Lent env.pl ∗ R) := Satisfies.of_eq h (by ac_rfl)
  unfold arraysPre at h1
  have h4 := sat_left h1
  exact ⟨readable_of_bytesIn h4, readable_of_bytesIn (drop1 h4)⟩

theorem iov2_read0 {m : Memory} {iv : BitVec 64} {w0 w1 : IoBuf}
    (hrd : Readable m iv ([w0, w1].flatMap (·.iovecBytes))) (hl0 : w0.x.length < 2 ^ 64) :
    m.canRead (iv + 0#64) 8 = true ∧ m.canRead (iv + 0#64 + 8#64) 8 = true ∧
      m.canRead (iv + 0x10#64) 8 = true ∧
      m.read64 (iv + 0#64) = w0.out ∧ m.read64 (iv + 0#64 + 8#64) = w0.inp ∧
      m.read64 (iv + 0x10#64) = BitVec.ofNat 64 w0.x.length := by
  have hb : [w0, w1].flatMap (·.iovecBytes) = [w0].flatMap (·.iovecBytes) ++ [w1].flatMap (·.iovecBytes) := by
    simp
  rw [hb] at hrd
  have r0 : Readable m iv ([w0].flatMap (·.iovecBytes)) := fun j hj => by
    have := hrd j (by simp only [List.length_append]; omega)
    rwa [List.getElem_append_left hj] at this
  exact iov_read r0 hl0

section
variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

/-- `bl chacha20_poly1305_seal` at `0x66c` with two iovecs: the first as the kernel's buffer, the
second's ciphertext as its extra ciphertext. -/
theorem t668 (S : SSibs)
    {key : List (BitVec 8)} {roK : Bool} {tl : Nat} {g : VecG} {R : SepProp} {s0 : State}
    {av : BitVec 64} {d : Nat} (C : SCtx cpu env ex key tl g s0 av d)
    {sb : State} (hrun : sb.status = .Running)
    {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {w0 w1 : IoBuf} (hw : g.vs = [w0, w1]) (hol1 : w1.o.length = w1.x.length)
    (h0 : r 0#5 = w0.out) (h1 : r 1#5 = w0.inp) (h2 : (r 2#5).toNat = w0.x.length)
    (had0 : g.as = [] → r 3#5 = 0#64 ∧ (r 4#5).toNat = 0)
    (had1 : ∀ a, g.as = [a] → r 3#5 = a.addr ∧ (r 4#5).toNat = a.bytes.length)
    (h25 : r 25#5 = BitVec.ofNat 64 tl) (h29 : r 29#5 = s0.sp + 0xffffffffffffffa0#64)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (has : g.as.length ≤ 1) (hnl : g.nonce.length = 12)
    (hroom : tl ≤ g.tagBuf.length) (htot : (inputs g.vs).length < 2 ^ 38 - 64)
    (hm : m ⊨ Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗
      TRest env key roK tl g R s0 av d w1 (extraCt key g.nonce w0.x.length w1.x)) :
    Run cpu env.pl ex (mkS sb (env.pl.base + BitVec.ofNat 64 0x668) r (sp1Of s0.sp) ps m v)
      (SGoal cpu env (key, roK, tl, g) R s0) := by
  obtain ⟨hkey, htl1, htl16, hna, hshape, hsz, hx2, hx4, hlc, hx7⟩ := C.pre
  have hna1 : w1.NoAlias := hna w1 (by rw [hw]; simp)
  have htk : g.vs.take 1 = [w0] := take1_cons hw
  have hw1 : g.vs.head? = some w0 := by rw [hw]; rfl
  set xe := extraCt key g.nonce w0.x.length w1.x with hxe
  have hxel : xe.length = w1.x.length := extraCt_length _ _ _ _
  rw [eqT] at hm
  have h' : m ⊨ iovecsPre (g.vs.take 1) ∗ aadPre s0 (sRs g s0) g.as ∗ (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗
      (((sp1Of s0.sp + 0x270#64) ↦ₛ kdata key g.nonce w1.out xe) ∗
        memRegion (sp1Of s0.sp - BitVec.ofNat 64 80) 80 ∗ Lent env.pl ∗
        ((w1.out ↦ₛ xe) ∗ In1 g w1 ∗ argPre g.nonceAt s0 (sRs g s0) (s0.readReg64 .x6) g.nonce ∗
          Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ SZr env key roK tl g R s0 av d)) :=
    Satisfies.of_eq hm (by ac_rfl)
  have htot2 : w0.x.length + w1.x.length < 2 ^ 38 - 64 := by
    rw [hw, inputs2, List.length_append] at htot; exact htot
  have hcode : sealErrChacha g.tagBuf.length tl g.nonce.length (inputs g.vs).length = none := by
    unfold sealErrChacha; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rcases skargs key g.nonce (mkS sb (env.pl.base + BitVec.ofNat 64 12224)
      (upd (upd r 5#5 (sp1Of s0.sp + 0x270#64)) 30#5 (env.pl.base + BitVec.ofNat 64 0x66c + 4#64))
      (sp1Of s0.sp) ps m v) rfl hna hshape C.rng.2.2.1 C.rng.2.2.2.2.1 C.rng.2.2.2.2.2.1 C.rd0 C.rdT
      has hsz.2 (r 0#5) (r 1#5) (r 3#5) (r 2#5).toNat (r 4#5).toNat
      (fun h => by rw [hw] at h; cases h)
      (fun w h => by rw [hw1] at h; cases h; exact ⟨h0, h1, h2⟩) had0 had1 h' with hk
  · obtain ⟨io, adAt, ad, W, hx, hxo, hnaio, had, hout, hinp, hn2, hn4, hBio, hBad, hmK, hpost⟩ := hk
    rw [htk, inputs1] at hx
    rw [htk] at hpost
    have e : cutLike g.vs (chacha20Encrypt key 1#32 g.nonce (inputs g.vs)) =
        [chacha20Encrypt key 1#32 g.nonce w0.x, xe] := by rw [hw, cut2_ct]
    refine sk668 S C hrun (io := io) (adAt := adAt) (ad := ad) (xe := xe) (roE := false) (exPtr := w1.out)
      (Z := W ∗ (In1 g w1 ∗ argPre g.nonceAt s0 (sRs g s0) (s0.readReg64 .x6) g.nonce ∗
        Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ SZr env key roK tl g R s0 av d))
      hnaio hxo hn2 hn4 (by rw [hx, hxel]; exact htot2)
      hinp hout hBio hBad ?_ h25 h29 hv hroom hcode ?_ ?_ ?_
    · intro hpos
      have h1' := C.rng.2.2.2.1 w1 (by rw [hw]; rfl)
      rw [hxel, ← hol1] at hpos ⊢
      exact h1' hpos
    · rw [hx, had, ← chacha_split, ← inputs2, ← hw]
    · rw [bytesIn_false]
      exact Satisfies.of_eq hmK (by ac_rfl)
    · rw [bytesIn_false]
      refine Entails.trans (Entails.of_eq (by ac_rfl : _ =
        (io.post (chacha20Encrypt key 1#32 g.nonce io.x ++ io.o.drop io.x.length) ∗ argPost adAt (r 3#5) ad ∗ W) ∗
        ((w1.out ↦ₛ xe) ∗ In1 g w1 ∗ argPre g.nonceAt s0 (sRs g s0) (s0.readReg64 .x6) g.nonce ∗
          Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ SZr env key roK tl g R s0 av d))) ?_
      refine Entails.trans (sepConj_mono hpost (Entails.refl _)) ?_
      rw [cut1, inputs1, iovPost1, List.take_of_length_le (by rw [chacha20Encrypt_length'])]
      refine Entails.trans (Entails.of_eq (by ac_rfl : _ =
        (w0.post (chacha20Encrypt key 1#32 g.nonce w0.x) ∗ (w1.out ↦ₛ xe) ∗ In1 g w1) ∗
        (argPre g.nonceAt s0 (sRs g s0) (s0.readReg64 .x6) g.nonce ∗ (aadPost g.as ∗
          (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗ Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗
          SZr env key roK tl g R s0 av d)))) ?_
      refine Entails.trans (sepConj_mono (iov2_post hw hna1 _ _)
        (sepConj_mono (arg_pre_post _ _ _ _ _) (Entails.refl _))) ?_
      unfold KNeed SUPost SZr
      rw [e]
      exact Entails.of_eq (by ac_rfl)

/-- From `0x364` with two iovecs: `ldp x0, x1, [x22]; ldr x2, [x22, #0x10]; cbz x20`, then
`mov x3, xzr; mov x4, xzr` (`0x660`) or `ldp x3, x4, [x19]; b` (`0x370`), and the kernel. -/
theorem t364 (S : SSibs)
    {key : List (BitVec 8)} {roK : Bool} {tl : Nat} {g : VecG} {R : SepProp} {s0 : State}
    {av : BitVec 64} {d : Nat} (C : SCtx cpu env ex key tl g s0 av d)
    {sb : State} (hrun : sb.status = .Running)
    {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {w0 w1 : IoBuf} (hw : g.vs = [w0, w1]) (hol1 : w1.o.length = w1.x.length)
    (h19 : r 19#5 = av) (h20 : (r 20#5).toNat = g.as.length) (h22 : r 22#5 = s0.readReg64 .x1)
    (h25 : r 25#5 = BitVec.ofNat 64 tl) (h29 : r 29#5 = s0.sp + 0xffffffffffffffa0#64)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (has : g.as.length ≤ 1) (hnl : g.nonce.length = 12)
    (hroom : tl ≤ g.tagBuf.length) (htot : (inputs g.vs).length < 2 ^ 38 - 64)
    (hm : m ⊨ Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗
      TRest env key roK tl g R s0 av d w1 (extraCt key g.nonce w0.x.length w1.x)) :
    Run cpu env.pl ex (mkS sb (env.pl.base + BitVec.ofNat 64 0x364) r (sp1Of s0.sp) ps m v)
      (SGoal cpu env (key, roK, tl, g) R s0) := by
  have hP := placeable C.hE
  have hxl : w0.x.length < 2 ^ 64 := by
    have := htot; rw [hw, inputs2, List.length_append] at this; omega
  obtain ⟨hrdI, hrdA⟩ := trest_rd hm
  rw [hw] at hrdI
  obtain ⟨d1, d2, d3, e1, e2, e3⟩ := iov2_read0 hrdI hxl
  rw [← h22] at d1 d2 d3 e1 e2 e3
  refine Run.step hrun (sfw hP 0x364 _)
    (ex_ldp64_gpr 0#5 1#5 22#5 (by decide) (by decide) (by decide) 0#64 d1 d2) ?_
  rw [pc4, e1, e2]
  refine Run.step hrun (sfw hP 0x368 _) (ex_ldr64_gpr 2#5 22#5 (by decide) (by decide) 0x10#64 ?_) ?_
  · simp only [upd_apply, BitVec.reduceEq, if_false]; exact d3
  rw [pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false]
  rw [e3]
  refine Run.step hrun (sfw hP 0x36c (.cbz .W64 false (.gpr 20#5) 0x2f4#64)) (ex_cbz _ (by decide) _) ?_
  simp only [upd_apply, BitVec.reduceEq, if_false]
  have hx2 : (BitVec.ofNat 64 w0.x.length).toNat = w0.x.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxl]
  rcases as_cases has with ha0 | ⟨a, ha1⟩
  · have hz : r 20#5 = 0#64 := by
      apply BitVec.eq_of_toNat_eq; rw [h20, ha0]; rfl
    rw [if_pos hz, show env.pl.base + BitVec.ofNat 64 (0x368 + 4) + 0x2f4#64 =
      env.pl.base + BitVec.ofNat 64 0x660 by rw [BitVec.add_assoc]; rfl]
    refine Run.step hrun (sfw hP 0x660 _) (ex_mov_xzr 3#5 (by decide)) ?_
    rw [pc4]
    refine Run.step hrun (sfw hP 0x664 _) (ex_mov_xzr 4#5 (by decide)) ?_
    rw [pc4]
    refine t668 S C hrun hw hol1 ?_ ?_ ?_ (fun _ => ?_) (fun a h => ?_) ?_ ?_ hv has hnl hroom htot hm
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact hx2
    · simp
    · rw [ha0] at h; cases h
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h25
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h29
  · have hnz : r 20#5 ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h; rw [h20, ha1] at this; simp at this
    rw [if_neg hnz, pc4]
    rw [ha1] at hrdA
    have hl : a.bytes.length < 2 ^ 64 := by
      have := C.pre.2.2.2.2.2.1.2
      rw [ha1] at this
      simpa [aadOf] using this
    obtain ⟨c1, c2, f1, f2⟩ := aad_read hrdA hl
    rw [← h19] at c1 c2 f1 f2
    refine Run.step hrun (sfw hP 0x370 _)
      (ex_ldp64_gpr 3#5 4#5 19#5 (by decide) (by decide) (by decide) 0#64 ?_ ?_) ?_
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact c1
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact c2
    rw [pc4]
    simp only [upd_apply, BitVec.reduceEq, if_false]
    rw [f1, f2]
    refine Run.step hrun (sfw hP 0x374 (.b 0x2f4#64)) (ex_b _) ?_
    rw [show env.pl.base + BitVec.ofNat 64 (0x370 + 4) + 0x2f4#64 = env.pl.base + BitVec.ofNat 64 0x668 by
      rw [BitVec.add_assoc]; rfl]
    refine t668 S C hrun hw hol1 ?_ ?_ ?_ (fun h => ?_) (fun a' h => ?_) ?_ ?_ hv has hnl hroom htot hm
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact hx2
    · rw [ha1] at h; cases h
    · rw [ha1] at h
      obtain rfl : a = a' := by simpa using h
      simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
      exact ⟨trivial, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]⟩
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h25
    · simp only [upd_apply, BitVec.reduceEq, if_false]; exact h29

end

end ChachaPoly2GlueSeal

end
end

section
section
/-! # The two-iovec assembly path: the nonce and the second input for `CRYPTO_chacha_20`

Between `0x234` and `0x364` the resources of the nonce and of the iovecs not otherwise touched are
`NN g s0 w0 w1`: the nonce (`argPre`), the first iovec, and the second iovec's input when it owns it.
The two `CRYPTO_chacha_20` calls need the nonce owned (`bytesIn`), the second one also the rest of the
second input; both are carved out of `NN`. With the second input read inside the first output
(`in2Inside`) and the nonce inside it too, the two must not meet (`STwoGap` is that shape). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSeal

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPoly2GlueOpen.W

/-- The nonce and the iovecs' resources the code between `0x234` and `0x364` does not write. -/
def NN (g : VecG) (s0 : State) (w0 w1 : IoBuf) : SepProp :=
  argPre g.nonceAt s0 [(w0.out, w0.o.length)] (s0.readReg64 .x6) g.nonce ∗ iovecsPre [w0] ∗ In1 g w1

/-! ## Pieces -/

/-- The first iovec's facts and input. -/
def Y0 (w : IoBuf) : SepProp := ⌜w.o.length = w.x.length ∧ w.chk = w.x.length⌝ ∗ ⌜w.Ok⌝ ∗ inOwn w

theorem iov0_eq (w : IoBuf) (hna : w.NoAlias) : iovecsPre [w] = (w.out ↦ₛ w.o) ∗ Y0 w := by
  rw [iovPre1, pre_eq w hna]; unfold Y0; ac_rfl

theorem bytesIn_split (ro : Bool) (a : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (hn : n ≤ bs.length) :
    bytesIn ro a bs = bytesIn ro a (bs.take n) ∗ bytesIn ro (a + BitVec.ofNat 64 n) (bs.drop n) := by
  cases ro
  · exact pointsToBytes_split a bs n hn
  · exact pointsToBytesRO_split a bs n hn

theorem take_slice (o : List (BitVec 8)) (a na b : Nat) (h : a + na ≤ b) :
    ((o.take b).drop a).take na = (o.drop a).take na := by
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

theorem drop_slice (o x : List (BitVec 8)) (j0 k : Nat) (hs : (o.drop j0).take x.length = x) :
    x.drop k = (o.drop (j0 + k)).take (x.length - k) := by
  conv => lhs; rw [← hs]
  rw [List.drop_take, List.drop_drop]

theorem split2 (out : BitVec 64) (o : List (BitVec 8)) (a na b nb : Nat) (h1 : a + na ≤ b)
    (h2 : b + nb ≤ o.length) :
    ∃ Rest : SepProp, (out ↦ₛ o) = ((out + BitVec.ofNat 64 a) ↦ₛ (o.drop a).take na) ∗
      ((out + BitVec.ofNat 64 b) ↦ₛ (o.drop b).take nb) ∗ Rest := by
  refine ⟨((out ↦ₛ (o.take b).take a) ∗ ((out + BitVec.ofNat 64 (a + na)) ↦ₛ (o.take b).drop (a + na))) ∗
    ((out + BitVec.ofNat 64 (b + nb)) ↦ₛ o.drop (b + nb)), ?_⟩
  rw [out_split out o b nb h2, out_split out (o.take b) a na (by rw [List.length_take]; omega),
    take_slice o a na b h1]
  ac_rfl

theorem preSepL (ro : Bool) (inp out base : BitVec 64) (x o buf : List (BitVec 8)) (chk : Nat) :
    IoBuf.pre ⟨.separate ro, inp, out, base, x, o, buf, chk⟩ = bytesIn ro inp x ∗ (out ↦ₛ o) := by
  have h : IoBuf.Ok ⟨.separate ro, inp, out, base, x, o, buf, chk⟩ := trivial
  simp only [IoBuf.pre]
  rw [pure_true_eq h]

theorem postSepL (ro : Bool) (inp out base : BitVec 64) (x o buf : List (BitVec 8)) (chk : Nat)
    (y : List (BitVec 8)) :
    IoBuf.post ⟨.separate ro, inp, out, base, x, o, buf, chk⟩ y = bytesIn ro inp x ∗ (out ↦ₛ y) := rfl

theorem preInPlaceL (inp out base : BitVec 64) (x o buf : List (BitVec 8)) (chk : Nat)
    (h : IoBuf.Ok ⟨.inPlace, inp, out, base, x, o, buf, chk⟩) :
    IoBuf.pre ⟨.inPlace, inp, out, base, x, o, buf, chk⟩ = (out ↦ₛ o) := by
  simp only [IoBuf.pre]
  rw [pure_true_eq h]

theorem postInPlaceL (inp out base : BitVec 64) (x o buf : List (BitVec 8)) (chk : Nat)
    (y : List (BitVec 8)) :
    IoBuf.post ⟨.inPlace, inp, out, base, x, o, buf, chk⟩ y = (out ↦ₛ y) := rfl

theorem eq_via {L R U V : SepProp} (S : SepProp) (h : U = V) (h1 : L = S ∗ U) (h2 : S ∗ V = R) : L = R := by
  rw [h1, h, h2]

theorem rd1 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs) (j : Nat)
    (hj : j < bs.length) : m.canRead (a + BitVec.ofNat 64 j) 1 = true ∧ m.read8 (a + BitVec.ofNat 64 j) = bs[j] :=
  ⟨canRead_slice h j 1 (by omega), read8_of h j hj⟩

theorem slice_get (o x : List (BitVec 8)) (j0 j : Nat) (hs : (o.drop j0).take x.length = x) (hj : j < x.length)
    (hj0 : j0 + j < o.length) : o[j0 + j] = x[j] := by
  have e := List.getElem_of_eq hs.symm hj
  rw [e]
  simp only [List.getElem_take, List.getElem_drop]

/-! ## The second input's bytes, for the byte loop -/

theorem nRI {g : VecG} {s0 : State} {w0 w1 : IoBuf} (hna0 : w0.NoAlias) (hna1 : w1.NoAlias)
    (hOk : Ok1 g s0 w0 w1) (hrd0 : Readable s0.mem w0.out w0.o)
    (hR0 : 0 < w0.o.length → UserSpace.Range w0.out w0.o.length) (hl1 : w1.x.length < 2 ^ 63) :
    ∀ (m : Memory) (j : Nat) (L : List (BitVec 8)) (X : SepProp) (_ : j < w1.x.length),
      L.length = w1.x.length → L.drop j = w1.o.drop j → m ⊨ NN g s0 w0 w1 ∗ (w1.out ↦ₛ L) ∗ X →
      m.canRead (w1.inp + BitVec.ofNat 64 j) 1 = true ∧ m.read8 (w1.inp + BitVec.ofNat 64 j) = w1.x[j] := by
  intro m j L X hj hL hd hm
  obtain ⟨hol1, hc⟩ := hOk
  unfold NN at hm
  rw [iov0_eq w0 hna0] at hm
  by_cases hi : g.in2Inside = true
  · rw [if_pos hi] at hc
    obtain ⟨-, hRI⟩ := hc
    rw [outRegions1] at hRI
    obtain ⟨j0, hj0, hp, hs⟩ := carve hRI hrd0 hR0 (by omega) hl1
    have r0 : Readable m w0.out w0.o := readable_of_rw (Satisfies.of_eq hm (by ac_rfl :
      _ = (w0.out ↦ₛ w0.o) ∗ (argPre g.nonceAt s0 [(w0.out, w0.o.length)] (s0.readReg64 .x6) g.nonce ∗
        Y0 w0 ∗ In1 g w1 ∗ (w1.out ↦ₛ L) ∗ X)))
    obtain ⟨c, e⟩ := rd1 r0 (j0 + j) (by omega)
    rw [hp, add_add_ofNat]
    exact ⟨c, by rw [e]; exact slice_get w0.o w1.x j0 j hs hj (by omega)⟩
  · simp only [Bool.not_eq_true] at hi
    rw [if_neg (by simp [hi])] at hc
    unfold In1 at hm
    rw [if_neg (by simp [hi])] at hm
    unfold IoBuf.Ok at hc
    cases hmode : w1.mode with
    | inPlace =>
      rw [hmode] at hc
      obtain ⟨hio, -, hox⟩ := hc
      rw [List.take_of_length_le (by omega)] at hox
      have hI : inOwn w1 = emp := by unfold inOwn; rw [hmode]
      rw [hI] at hm
      have r1 : Readable m w1.out L := readable_of_rw (Satisfies.of_eq hm (by ac_rfl :
        _ = (w1.out ↦ₛ L) ∗ (argPre g.nonceAt s0 [(w0.out, w0.o.length)] (s0.readReg64 .x6) g.nonce ∗
          ((w0.out ↦ₛ w0.o) ∗ Y0 w0) ∗ emp ∗ X)))
      obtain ⟨c, e⟩ := rd1 r1 j (by omega)
      rw [hio]
      refine ⟨c, ?_⟩
      rw [e]
      have e2 := List.getElem_of_eq hd (show 0 < (L.drop j).length by rw [List.length_drop]; omega)
      simp only [List.getElem_drop, Nat.add_zero] at e2
      rw [e2]
      simp only [hox]
    | separate ro =>
      have hI : inOwn w1 = bytesIn ro w1.inp w1.x := by unfold inOwn; rw [hmode]
      rw [hI] at hm
      have r1 : Readable m w1.inp w1.x := readable_of_bytesIn (Satisfies.of_eq hm (by ac_rfl :
        _ = bytesIn ro w1.inp w1.x ∗ (argPre g.nonceAt s0 [(w0.out, w0.o.length)] (s0.readReg64 .x6) g.nonce ∗
          ((w0.out ↦ₛ w0.o) ∗ Y0 w0) ∗ (w1.out ↦ₛ L) ∗ X)))
      exact rd1 r1 j hj
    | overlap => exact absurd hmode hna1

/-! ## The nonce, for the first `CRYPTO_chacha_20` call -/

theorem nonce_carve {g : VecG} {s0 : State} {w0 : IoBuf}
    (hat : g.nonceAt = .inside) (hRIn : ReadInside s0 (s0.readReg64 .x6) g.nonce [(w0.out, w0.o.length)])
    (hrd0 : Readable s0.mem w0.out w0.o) (hR0 : 0 < w0.o.length → UserSpace.Range w0.out w0.o.length)
    (hnl : g.nonce.length = 12) :
    ∃ jn, jn + 12 ≤ w0.o.length ∧ s0.readReg64 .x6 = w0.out + BitVec.ofNat 64 jn ∧
      (w0.o.drop jn).take 12 = g.nonce := by
  have := carve hRIn hrd0 hR0 (by omega) (by omega)
  rw [hnl] at this
  exact this

theorem nN1 {g : VecG} {s0 : State} {w0 w1 : IoBuf} (hna0 : w0.NoAlias)
    (hRIn : g.nonceAt = .inside → ReadInside s0 (s0.readReg64 .x6) g.nonce [(w0.out, w0.o.length)])
    (hrd0 : Readable s0.mem w0.out w0.o) (hR0 : 0 < w0.o.length → UserSpace.Range w0.out w0.o.length)
    (hnl : g.nonce.length = 12) :
    ∃ (roN : Bool) (R1 : SepProp), NN g s0 w0 w1 = bytesIn roN (s0.readReg64 .x6) g.nonce ∗ R1 := by
  unfold NN
  cases hat : g.nonceAt with
  | own ro => exact ⟨ro, _, rfl⟩
  | inside =>
    obtain ⟨jn, hj, hp, hs⟩ := nonce_carve hat (hRIn hat) hrd0 hR0 hnl
    refine ⟨false, ⌜ReadInside s0 (s0.readReg64 .x6) g.nonce [(w0.out, w0.o.length)]⌝ ∗
      ((w0.out ↦ₛ w0.o.take jn) ∗ ((w0.out + BitVec.ofNat 64 (jn + 12)) ↦ₛ w0.o.drop (jn + 12))) ∗
      Y0 w0 ∗ In1 g w1, ?_⟩
    rw [iov0_eq w0 hna0, out_split w0.out w0.o jn 12 hj, hs, ← hp, bytesIn_false]
    simp only [argPre]
    ac_rfl

/-! ## The rest of the second input, for the second `CRYPTO_chacha_20` call -/

/-- The second input owned by the second iovec. -/
theorem inOwnPiece {g : VecG} {s0 : State} {w0 w1 : IoBuf} (hna1 : w1.NoAlias) (hi : g.in2Inside = false)
    (hOk : Ok1 g s0 w0 w1) (k : Nat) (hk : k ≤ w1.x.length) :
    ∃ (io2 : IoBuf) (Rin : SepProp),
      io2.NoAlias ∧ io2.inp = w1.inp + BitVec.ofNat 64 k ∧ io2.out = w1.out + BitVec.ofNat 64 k ∧
      io2.x = w1.x.drop k ∧ io2.o = w1.o.drop k ∧
      (In1 g w1 ∗ ((w1.out + BitVec.ofNat 64 k) ↦ₛ w1.o.drop k) = io2.pre ∗ Rin) ∧
      (∀ y, io2.post y ∗ Rin = In1 g w1 ∗ ((w1.out + BitVec.ofNat 64 k) ↦ₛ y)) := by
  obtain ⟨hol1, hc⟩ := hOk
  rw [if_neg (by simp [hi])] at hc
  unfold In1
  rw [if_neg (by simp [hi])]
  unfold IoBuf.Ok at hc
  cases hmode : w1.mode with
  | inPlace =>
    rw [hmode] at hc
    obtain ⟨hio, -, hox⟩ := hc
    rw [List.take_of_length_le (by omega)] at hox
    have hI : inOwn w1 = emp := by unfold inOwn; rw [hmode]
    have hok : IoBuf.Ok ⟨.inPlace, w1.inp + BitVec.ofNat 64 k, w1.out + BitVec.ofNat 64 k, w1.base, w1.x.drop k,
        w1.o.drop k, w1.buf, w1.chk⟩ :=
      ⟨by rw [hio], by simp only [List.length_drop]; omega,
        by rw [hox]; exact List.take_of_length_le (le_refl _)⟩
    refine ⟨⟨.inPlace, w1.inp + BitVec.ofNat 64 k, w1.out + BitVec.ofNat 64 k, w1.base, w1.x.drop k,
      w1.o.drop k, w1.buf, w1.chk⟩, emp, nofun, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · rw [hI, preInPlaceL _ _ _ _ _ _ _ hok]
      simp only [sepConj_emp, emp_sepConj]
    · intro y
      rw [hI, postInPlaceL]
      simp only [sepConj_emp, emp_sepConj]
  | separate ro =>
    have hI : inOwn w1 = bytesIn ro w1.inp w1.x := by unfold inOwn; rw [hmode]
    refine ⟨⟨.separate ro, w1.inp + BitVec.ofNat 64 k, w1.out + BitVec.ofNat 64 k, w1.base, w1.x.drop k,
      w1.o.drop k, w1.buf, w1.chk⟩, bytesIn ro w1.inp (w1.x.take k), nofun, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · rw [hI, preSepL, bytesIn_split ro w1.inp w1.x k hk]
      ac_rfl
    · intro y
      rw [hI, postSepL, bytesIn_split ro w1.inp w1.x k hk]
      ac_rfl
  | overlap => exact absurd hmode hna1

/-- The second input read inside the first output, the nonce owned on its own. -/
theorem inInsidePiece {g : VecG} {s0 : State} {w0 w1 : IoBuf} (hna0 : w0.NoAlias) (hi : g.in2Inside = true)
    (hOk : Ok1 g s0 w0 w1) (hrd0 : Readable s0.mem w0.out w0.o)
    (hR0 : 0 < w0.o.length → UserSpace.Range w0.out w0.o.length) (hl1 : w1.x.length < 2 ^ 63)
    (k : Nat) (hk : k < w1.x.length) :
    ∃ (io2 : IoBuf) (Rin : SepProp),
      io2.NoAlias ∧ io2.inp = w1.inp + BitVec.ofNat 64 k ∧ io2.out = w1.out + BitVec.ofNat 64 k ∧
      io2.x = w1.x.drop k ∧ io2.o = w1.o.drop k ∧
      (iovecsPre [w0] ∗ In1 g w1 ∗ ((w1.out + BitVec.ofNat 64 k) ↦ₛ w1.o.drop k) = io2.pre ∗ Rin) ∧
      (∀ y, io2.post y ∗ Rin = iovecsPre [w0] ∗ In1 g w1 ∗ ((w1.out + BitVec.ofNat 64 k) ↦ₛ y)) := by
  obtain ⟨hol1, hc⟩ := hOk
  rw [if_pos hi] at hc
  obtain ⟨-, hRI⟩ := hc
  rw [outRegions1] at hRI
  obtain ⟨j0, hj0, hp, hs⟩ := carve hRI hrd0 hR0 (by omega) hl1
  have hxs := drop_slice w0.o w1.x j0 k hs
  have hpk : w1.inp + BitVec.ofNat 64 k = w0.out + BitVec.ofNat 64 (j0 + k) := by rw [hp, add_add_ofNat]
  have hsp := out_split w0.out w0.o (j0 + k) (w1.x.length - k) (by omega)
  refine ⟨⟨.separate false, w1.inp + BitVec.ofNat 64 k, w1.out + BitVec.ofNat 64 k, w1.base, w1.x.drop k,
    w1.o.drop k, w1.buf, w1.chk⟩,
    ((w0.out ↦ₛ w0.o.take (j0 + k)) ∗
      ((w0.out + BitVec.ofNat 64 (j0 + k + (w1.x.length - k))) ↦ₛ w0.o.drop (j0 + k + (w1.x.length - k)))) ∗
      Y0 w0 ∗ In1 g w1, nofun, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [preSepL, iov0_eq w0 hna0, hsp, ← hxs, ← hpk, bytesIn_false]
    ac_rfl
  · intro y
    rw [postSepL, iov0_eq w0 hna0, hsp, ← hxs, ← hpk, bytesIn_false]
    ac_rfl

/-- The second input read inside the first output, the nonce inside it too, the two apart. -/
theorem bothInsidePiece {g : VecG} {s0 : State} {w0 w1 : IoBuf} (hna0 : w0.NoAlias)
    (hi : g.in2Inside = true) (hat : g.nonceAt = .inside)
    (hOk : Ok1 g s0 w0 w1) (hRIn : ReadInside s0 (s0.readReg64 .x6) g.nonce [(w0.out, w0.o.length)])
    (hrd0 : Readable s0.mem w0.out w0.o)
    (hR0 : 0 < w0.o.length → UserSpace.Range w0.out w0.o.length) (hl1 : w1.x.length < 2 ^ 63)
    (hnl : g.nonce.length = 12) (k : Nat) (hk : k < w1.x.length)
    (hng : ¬ ∃ i t, i < g.nonce.length ∧ k ≤ t ∧ t < w1.x.length ∧
      s0.readReg64 .x6 + BitVec.ofNat 64 i = w1.inp + BitVec.ofNat 64 t) :
    ∃ (io2 : IoBuf) (R2 : SepProp),
      io2.NoAlias ∧ io2.inp = w1.inp + BitVec.ofNat 64 k ∧ io2.out = w1.out + BitVec.ofNat 64 k ∧
      io2.x = w1.x.drop k ∧ io2.o = w1.o.drop k ∧
      (NN g s0 w0 w1 ∗ ((w1.out + BitVec.ofNat 64 k) ↦ₛ w1.o.drop k) =
        io2.pre ∗ bytesIn false (s0.readReg64 .x6) g.nonce ∗ R2) ∧
      (∀ y, io2.post y ∗ bytesIn false (s0.readReg64 .x6) g.nonce ∗ R2 =
        NN g s0 w0 w1 ∗ ((w1.out + BitVec.ofNat 64 k) ↦ₛ y)) := by
  obtain ⟨hol1, hc⟩ := hOk
  rw [if_pos hi] at hc
  obtain ⟨-, hRI⟩ := hc
  rw [outRegions1] at hRI
  obtain ⟨j0, hj0, hp, hs⟩ := carve hRI hrd0 hR0 (by omega) hl1
  obtain ⟨jn, hjn, hpn, hsn⟩ := nonce_carve hat hRIn hrd0 hR0 hnl
  have hxs := drop_slice w0.o w1.x j0 k hs
  have hpk : w1.inp + BitVec.ofNat 64 k = w0.out + BitVec.ofNat 64 (j0 + k) := by rw [hp, add_add_ofNat]
  have hdis : jn + 12 ≤ j0 + k ∨ j0 + w1.x.length ≤ jn := by
    by_contra hc
    apply hng
    refine ⟨max jn (j0 + k) - jn, max jn (j0 + k) - j0, by omega, by omega, by omega, ?_⟩
    rw [hpn, hp, add_add_ofNat, add_add_ofNat,
      show jn + (max jn (j0 + k) - jn) = j0 + (max jn (j0 + k) - j0) by omega]
  have hN : NN g s0 w0 w1 = ⌜ReadInside s0 (s0.readReg64 .x6) g.nonce [(w0.out, w0.o.length)]⌝ ∗
      (w0.out ↦ₛ w0.o) ∗ Y0 w0 ∗ In1 g w1 := by
    unfold NN; rw [hat, iov0_eq w0 hna0]; simp only [argPre]; ac_rfl
  have hI : In1 g w1 = emp := by unfold In1; rw [if_pos hi]
  obtain ⟨Rest, hsplit⟩ : ∃ Rest : SepProp, (w0.out ↦ₛ w0.o) =
      ((w0.out + BitVec.ofNat 64 (j0 + k)) ↦ₛ w1.x.drop k) ∗ (s0.readReg64 .x6 ↦ₛ g.nonce) ∗ Rest := by
    rcases hdis with h | h
    · obtain ⟨Rest, e⟩ := split2 w0.out w0.o jn 12 (j0 + k) (w1.x.length - k) h (by omega)
      refine ⟨Rest, ?_⟩
      rw [e, hsn, ← hpn, ← hxs]
      ac_rfl
    · obtain ⟨Rest, e⟩ := split2 w0.out w0.o (j0 + k) (w1.x.length - k) jn 12 (by omega) (by omega)
      refine ⟨Rest, ?_⟩
      rw [e, hsn, ← hpn, ← hxs]
  refine ⟨⟨.separate false, w1.inp + BitVec.ofNat 64 k, w1.out + BitVec.ofNat 64 k, w1.base, w1.x.drop k,
    w1.o.drop k, w1.buf, w1.chk⟩,
    ⌜ReadInside s0 (s0.readReg64 .x6) g.nonce [(w0.out, w0.o.length)]⌝ ∗ Rest ∗ Y0 w0 ∗ In1 g w1,
    nofun, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [preSepL, hN, hsplit, ← hpk, bytesIn_false, bytesIn_false]
    ac_rfl
  · intro y
    rw [postSepL, hN, hsplit, ← hpk, bytesIn_false, bytesIn_false]
    ac_rfl

/-- What the second `CRYPTO_chacha_20` call needs, outside the gap. -/
theorem nN2 {g : VecG} {s0 : State} {w0 w1 : IoBuf} (hna0 : w0.NoAlias) (hna1 : w1.NoAlias)
    (hOk : Ok1 g s0 w0 w1)
    (hRIn : g.nonceAt = .inside → ReadInside s0 (s0.readReg64 .x6) g.nonce [(w0.out, w0.o.length)])
    (hrd0 : Readable s0.mem w0.out w0.o)
    (hR0 : 0 < w0.o.length → UserSpace.Range w0.out w0.o.length) (hl1 : w1.x.length < 2 ^ 63)
    (hnl : g.nonce.length = 12) (k : Nat) (hk : k < w1.x.length)
    (hng : ¬ (g.in2Inside = true ∧ g.nonceAt = .inside ∧ ∃ i t, i < g.nonce.length ∧ k ≤ t ∧
      t < w1.x.length ∧ s0.readReg64 .x6 + BitVec.ofNat 64 i = w1.inp + BitVec.ofNat 64 t)) :
    ∃ (io2 : IoBuf) (roN : Bool) (R2 : SepProp),
      io2.NoAlias ∧ io2.inp = w1.inp + BitVec.ofNat 64 k ∧ io2.out = w1.out + BitVec.ofNat 64 k ∧
      io2.x = w1.x.drop k ∧ io2.o = w1.o.drop k ∧
      (NN g s0 w0 w1 ∗ ((w1.out + BitVec.ofNat 64 k) ↦ₛ w1.o.drop k) =
        io2.pre ∗ bytesIn roN (s0.readReg64 .x6) g.nonce ∗ R2) ∧
      (∀ y, io2.post y ∗ bytesIn roN (s0.readReg64 .x6) g.nonce ∗ R2 =
        NN g s0 w0 w1 ∗ ((w1.out + BitVec.ofNat 64 k) ↦ₛ y)) := by
  cases hat : g.nonceAt with
  | own ro =>
    have hN : NN g s0 w0 w1 = bytesIn ro (s0.readReg64 .x6) g.nonce ∗ iovecsPre [w0] ∗ In1 g w1 := by
      unfold NN; rw [hat]; rfl
    cases hi : g.in2Inside
    · obtain ⟨io2, Rin, h1, h2, h3, h4, h5, h6, h7⟩ := inOwnPiece (w0 := w0) hna1 hi hOk k (by omega)
      refine ⟨io2, ro, iovecsPre [w0] ∗ Rin, h1, h2, h3, h4, h5, ?_, fun y => ?_⟩
      · rw [hN]
        exact eq_via (bytesIn ro (s0.readReg64 .x6) g.nonce ∗ iovecsPre [w0]) h6 (by ac_rfl) (by ac_rfl)
      · rw [hN]
        exact eq_via (bytesIn ro (s0.readReg64 .x6) g.nonce ∗ iovecsPre [w0]) (h7 y) (by ac_rfl) (by ac_rfl)
    · obtain ⟨io2, Rin, h1, h2, h3, h4, h5, h6, h7⟩ :=
        inInsidePiece hna0 hi hOk hrd0 hR0 hl1 k hk
      refine ⟨io2, ro, Rin, h1, h2, h3, h4, h5, ?_, fun y => ?_⟩
      · rw [hN]
        exact eq_via (bytesIn ro (s0.readReg64 .x6) g.nonce) h6 (by ac_rfl) (by ac_rfl)
      · rw [hN]
        exact eq_via (bytesIn ro (s0.readReg64 .x6) g.nonce) (h7 y) (by ac_rfl) (by ac_rfl)
  | inside =>
    cases hi : g.in2Inside
    · obtain ⟨jn, hjn, hpn, hsn⟩ := nonce_carve hat (hRIn hat) hrd0 hR0 hnl
      have hN : NN g s0 w0 w1 = bytesIn false (s0.readReg64 .x6) g.nonce ∗
          (⌜ReadInside s0 (s0.readReg64 .x6) g.nonce [(w0.out, w0.o.length)]⌝ ∗
            ((w0.out ↦ₛ w0.o.take jn) ∗ ((w0.out + BitVec.ofNat 64 (jn + 12)) ↦ₛ w0.o.drop (jn + 12))) ∗
            Y0 w0) ∗ In1 g w1 := by
        unfold NN
        rw [hat, iov0_eq w0 hna0, out_split w0.out w0.o jn 12 hjn, hsn, ← hpn, bytesIn_false]
        simp only [argPre]
        ac_rfl
      obtain ⟨io2, Rin, h1, h2, h3, h4, h5, h6, h7⟩ := inOwnPiece (w0 := w0) hna1 hi hOk k (by omega)
      refine ⟨io2, false, (⌜ReadInside s0 (s0.readReg64 .x6) g.nonce [(w0.out, w0.o.length)]⌝ ∗
            ((w0.out ↦ₛ w0.o.take jn) ∗ ((w0.out + BitVec.ofNat 64 (jn + 12)) ↦ₛ w0.o.drop (jn + 12))) ∗
            Y0 w0) ∗ Rin, h1, h2, h3, h4, h5, ?_, fun y => ?_⟩
      · rw [hN]
        exact eq_via (bytesIn false (s0.readReg64 .x6) g.nonce ∗
          (⌜ReadInside s0 (s0.readReg64 .x6) g.nonce [(w0.out, w0.o.length)]⌝ ∗
            ((w0.out ↦ₛ w0.o.take jn) ∗ ((w0.out + BitVec.ofNat 64 (jn + 12)) ↦ₛ w0.o.drop (jn + 12))) ∗
            Y0 w0)) h6 (by ac_rfl) (by ac_rfl)
      · rw [hN]
        exact eq_via (bytesIn false (s0.readReg64 .x6) g.nonce ∗
          (⌜ReadInside s0 (s0.readReg64 .x6) g.nonce [(w0.out, w0.o.length)]⌝ ∗
            ((w0.out ↦ₛ w0.o.take jn) ∗ ((w0.out + BitVec.ofNat 64 (jn + 12)) ↦ₛ w0.o.drop (jn + 12))) ∗
            Y0 w0)) (h7 y) (by ac_rfl) (by ac_rfl)
    · obtain ⟨io2, R2, h⟩ := bothInsidePiece hna0 hi hat hOk (hRIn hat) hrd0 hR0 hl1 hnl k hk
        (fun h => hng ⟨hi, hat, h⟩)
      exact ⟨io2, false, R2, h⟩

/-! ## The second call's providers (q755): the nonce owned (`nN2c`), or read from the lent rest of the first
output (`gapN2`) -/

section
variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

/-- `nN2` with the call it allows. -/
theorem nN2c (S : SSibs) (hE : EnvOk cpu env ex) {g : VecG} {s0 : State} {w0 w1 : IoBuf} (hna0 : w0.NoAlias)
    (hna1 : w1.NoAlias) (hOk : Ok1 g s0 w0 w1)
    (hRIn : g.nonceAt = .inside → ReadInside s0 (s0.readReg64 .x6) g.nonce [(w0.out, w0.o.length)])
    (hrd0 : Readable s0.mem w0.out w0.o)
    (hR0 : 0 < w0.o.length → UserSpace.Range w0.out w0.o.length) (hl1 : w1.x.length < 2 ^ 63)
    (hnl : g.nonce.length = 12) (k : Nat) (hk : k < w1.x.length)
    (hng : ¬ (g.in2Inside = true ∧ g.nonceAt = .inside ∧ ∃ i t, i < g.nonce.length ∧ k ≤ t ∧
      t < w1.x.length ∧ s0.readReg64 .x6 + BitVec.ofNat 64 i = w1.inp + BitVec.ofNat 64 t)) :
    ∃ (io2 : IoBuf) (NR R2 : SepProp),
      io2.NoAlias ∧ io2.inp = w1.inp + BitVec.ofNat 64 k ∧ io2.out = w1.out + BitVec.ofNat 64 k ∧
      io2.x = w1.x.drop k ∧ io2.o = w1.o.drop k ∧
      (NN g s0 w0 w1 ∗ ((w1.out + BitVec.ofNat 64 k) ↦ₛ w1.o.drop k) = io2.pre ∗ NR ∗ R2) ∧
      (∀ y, io2.post y ∗ NR ∗ R2 = NN g s0 w0 w1 ∗ ((w1.out + BitVec.ofNat 64 k) ↦ₛ y)) ∧
      CallOk cpu env ex io2 (s0.readReg64 .x6) g.nonce NR := by
  obtain ⟨io2, roN, R2, h1, h2, h3, h4, h5, h6, h7⟩ := nN2 hna0 hna1 hOk hRIn hrd0 hR0 hl1 hnl k hk hng
  refine ⟨io2, bytesIn roN (s0.readReg64 .x6) g.nonce, R2, h1, h2, h3, h4, h5, h6, h7,
    callOk_own S hE h1 hnl ?_⟩
  rw [h4, h5, List.length_drop, List.length_drop, hOk.1]

theorem inRegion_off (out : BitVec 64) (a t n : Nat) (h1 : a ≤ t) (h2 : t < a + n) (h3 : t < 2 ^ 64) :
    InRegion (out + BitVec.ofNat 64 a) n (out + BitVec.ofNat 64 t) := by
  unfold InRegion
  rw [show out + BitVec.ofNat 64 t = out + BitVec.ofNat 64 a + BitVec.ofNat 64 (t - a) by
    rw [add_add_ofNat, show a + (t - a) = t by omega], BitVec.add_comm (out + BitVec.ofNat 64 a),
    BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

theorem readBytes_slice {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs) (j n : Nat)
    (hj : j + n ≤ bs.length) : m.readBytes (a + BitVec.ofNat 64 j) n = (bs.drop j).take n := by
  apply List.ext_getElem (by rw [readBytes_length', List.length_take, List.length_drop]; omega)
  intro i h1 h2
  rw [readBytes_length'] at h1
  rw [readBytes_getElem' m n _ i h1, add_add_ofNat, read8_of h (j + i) (by omega)]
  simp only [List.getElem_take, List.getElem_drop]

/-- The gap shape: the second input read inside the first output, the nonce inside it too (anywhere). The call
gets the rest of the second input as its input and the rest of the first output, lent, around it. -/
theorem gapN2 (S : SSibs) (hE : EnvOk cpu env ex) {g : VecG} {s0 : State} {w0 w1 : IoBuf} (hna0 : w0.NoAlias)
    (hi : g.in2Inside = true) (hat : g.nonceAt = .inside)
    (hOk : Ok1 g s0 w0 w1) (hRIn : ReadInside s0 (s0.readReg64 .x6) g.nonce [(w0.out, w0.o.length)])
    (hrd0 : Readable s0.mem w0.out w0.o)
    (hR0 : 0 < w0.o.length → UserSpace.Range w0.out w0.o.length) (hl1 : w1.x.length < 2 ^ 63)
    (hnl : g.nonce.length = 12) (k : Nat) (hk : k < w1.x.length) :
    ∃ (io2 : IoBuf) (NR R2 : SepProp),
      io2.NoAlias ∧ io2.inp = w1.inp + BitVec.ofNat 64 k ∧ io2.out = w1.out + BitVec.ofNat 64 k ∧
      io2.x = w1.x.drop k ∧ io2.o = w1.o.drop k ∧
      (NN g s0 w0 w1 ∗ ((w1.out + BitVec.ofNat 64 k) ↦ₛ w1.o.drop k) = io2.pre ∗ NR ∗ R2) ∧
      (∀ y, io2.post y ∗ NR ∗ R2 = NN g s0 w0 w1 ∗ ((w1.out + BitVec.ofNat 64 k) ↦ₛ y)) ∧
      CallOk cpu env ex io2 (s0.readReg64 .x6) g.nonce NR := by
  obtain ⟨hol1, hc⟩ := hOk
  rw [if_pos hi] at hc
  obtain ⟨-, hRI⟩ := hc
  rw [outRegions1] at hRI
  obtain ⟨j0, hj0, hp, hs⟩ := carve hRI hrd0 hR0 (by omega) hl1
  obtain ⟨jn, hjn, hpn, hsn⟩ := nonce_carve hat hRIn hrd0 hR0 hnl
  have hRg := hR0 (by omega)
  unfold UserSpace.Range at hRg
  have hxs := drop_slice w0.o w1.x j0 k hs
  have hpk : w1.inp + BitVec.ofNat 64 k = w0.out + BitVec.ofNat 64 (j0 + k) := by rw [hp, add_add_ofNat]
  have hsp := out_split w0.out w0.o (j0 + k) (w1.x.length - k) (by omega)
  have hN : NN g s0 w0 w1 = ⌜ReadInside s0 (s0.readReg64 .x6) g.nonce [(w0.out, w0.o.length)]⌝ ∗
      (w0.out ↦ₛ w0.o) ∗ Y0 w0 ∗ In1 g w1 := by
    unfold NN; rw [hat, iov0_eq w0 hna0]; simp only [argPre]; ac_rfl
  have hRd : ∀ (m : Memory) (X : SepProp),
      (m ⊨ IoBuf.pre ⟨.separate false, w1.inp + BitVec.ofNat 64 k, w1.out + BitVec.ofNat 64 k, w1.base,
          w1.x.drop k, w1.o.drop k, w1.buf, w1.chk⟩ ∗
        ((w0.out ↦ₛ w0.o.take (j0 + k)) ∗
          ((w0.out + BitVec.ofNat 64 (j0 + k + (w1.x.length - k))) ↦ₛ w0.o.drop (j0 + k + (w1.x.length - k)))) ∗
        X) → Readable m w0.out w0.o := by
    intro m X hm
    rw [preSepL, hxs, hpk, bytesIn_false] at hm
    exact readable_of_rw (Satisfies.of_eq hm (Q := (w0.out ↦ₛ w0.o) ∗ (((w1.out + BitVec.ofNat 64 k) ↦ₛ
      w1.o.drop k) ∗ X)) (by rw [hsp]; ac_rfl))
  refine ⟨⟨.separate false, w1.inp + BitVec.ofNat 64 k, w1.out + BitVec.ofNat 64 k, w1.base, w1.x.drop k,
    w1.o.drop k, w1.buf, w1.chk⟩,
    (w0.out ↦ₛ w0.o.take (j0 + k)) ∗
      ((w0.out + BitVec.ofNat 64 (j0 + k + (w1.x.length - k))) ↦ₛ w0.o.drop (j0 + k + (w1.x.length - k))),
    ⌜ReadInside s0 (s0.readReg64 .x6) g.nonce [(w0.out, w0.o.length)]⌝ ∗ Y0 w0 ∗ In1 g w1,
    nofun, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · rw [preSepL, hN, hsp, ← hxs, ← hpk, bytesIn_false]
    ac_rfl
  · intro y
    rw [postSepL, hN, hsp, ← hxs, ← hpk, bytesIn_false]
    ac_rfl
  · refine callOk_lent S hE nofun hnl (by simp only [List.length_drop]; omega) fun s X hm => ?_
    have hrd := hRd s.mem X hm
    refine ⟨?_, fun i hi => ?_⟩
    · rw [hpn, hnl, readBytes_slice hrd jn 12 hjn, hsn]
    · rw [hnl] at hi
      rw [hpn, add_add_ofNat]
      simp only [List.mem_cons, List.mem_nil_iff, or_false, exists_eq_or_imp, exists_eq_left,
        List.length_take, List.length_drop]
      by_cases c1 : jn + i < j0 + k
      · right; right; left
        have := inRegion_off w0.out 0 (jn + i) (min (j0 + k) w0.o.length) (by omega) (by omega) (by omega)
        simpa using this
      · by_cases c2 : jn + i < j0 + k + (w1.x.length - k)
        · left
          rw [hpk]
          exact inRegion_off w0.out (j0 + k) (jn + i) (w1.x.length - k) (by omega) (by omega) (by omega)
        · right; right; right
          exact inRegion_off w0.out _ (jn + i) _ (by omega) (by omega) (by omega)

end

end ChachaPoly2GlueSeal

end
end

section
section
/-! # The two-iovec assembly path: the nonce copy and the resources at `0x234` and `0x364`

`snonce2` is the nonce copy at `0x224` with two iovecs (the nonce owned, or inside the first output).
`toMid` cuts the resources after `0x230` into the shape of `s234` (`Mid`), `fromMid` puts them back
together at `0x364` for `t364`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSeal

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPoly2GlueOpen.W

theorem iovAt2 {g : VecG} (s0 : State) {w0 w1 : IoBuf} (hw : g.vs = [w0, w1]) :
    ∃ Rest1 : SepProp, g.iovecsPreAt s0 = iovecsPre [w0] ∗ Rest1 := by
  unfold VecG.iovecsPreAt
  rw [hw]
  cases hi : g.in2Inside
  · refine ⟨⌜w1.o.length = w1.x.length ∧ w1.chk = w1.x.length⌝ ∗ w1.pre, ?_⟩
    simp only [Bool.false_eq_true, if_false, iovecsPre, List.map_cons, List.map_nil, sepAll]
  · exact ⟨_, by simp only [if_true]; exact rfl⟩

theorem sRs2 {g : VecG} {s0 : State} {w0 w1 : IoBuf} (hw : g.vs = [w0, w1]) :
    sRs g s0 = [(w0.out, w0.o.length)] := by
  simp [VecG.sealRegions, hw, outRegions]

/-- `bl memmove` copying the nonce to `sp + 0x294` (two iovecs). -/
theorem snonce2 {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    {key : List (BitVec 8)} {roK : Bool} {tl : Nat} {g : VecG} {R : SepProp} {s0 : State}
    {av : BitVec 64} {d : Nat} (C : SCtx cpu env ex key tl g s0 av d)
    {sb : State} (hrun : sb.status = .Running)
    {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop}
    (h0 : r 0#5 = sp1Of s0.sp + 0x294#64) (h1 : r 1#5 = s0.readReg64 .x6)
    (h2 : r 2#5 = BitVec.ofNat 64 12) (hnl : g.nonce.length = 12) {w0 w1 : IoBuf} (hw : g.vs = [w0, w1])
    (hm : m ⊨ Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ SRest25 env key roK tl g R s0 av d)
    (K : ∀ sf : State, After r (env.pl.base + BitVec.ofNat 64 0x224) (sp1Of s0.sp) v sf →
      sf.mem ⊨ Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ SRest3 env key roK tl g R s0 av d →
      Run cpu env.pl ex sf Q) :
    Run cpu env.pl ex (mkS sb (env.pl.base + BitVec.ofNat 64 0x224) r (sp1Of s0.sp) ps m v) Q := by
  have hkey := C.pre.1
  rw [seq25] at hm
  rcases hat : g.nonceAt with ro | _
  · rw [hat] at hm
    simp only [argPre] at hm
    refine sRunMemcpy C hrun hnl ro h0 h1 h2 (g.iovecsPreAt s0 ∗ (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗
      SNFr env key roK tl g R s0 av d ∗ Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs)
      (Satisfies.of_eq hm (by ac_rfl)) (fun sf hA hsf => K sf hA ?_)
    rw [seq3 env roK tl g R s0 av d hkey, hat]
    simp only [argPre]
    exact Satisfies.of_eq hsf (by ac_rfl)
  · have hna0 : w0.NoAlias := C.pre.2.2.2.1 w0 (by rw [hw]; simp)
    have hw1 : g.vs.head? = some w0 := by rw [hw]; rfl
    obtain ⟨Rest1, hIA⟩ := iovAt2 s0 hw
    rw [hat, hIA, sRs2 hw, iov0_eq w0 hna0] at hm
    simp only [argPre] at hm
    have hm2 : m ⊨ ⌜ReadInside s0 (s0.readReg64 .x6) g.nonce [(w0.out, w0.o.length)]⌝ ∗
        ((w0.out ↦ₛ w0.o) ∗ (memRegion (sp1Of s0.sp + 0x294#64) 12 ∗
          memRegion (sp1Of s0.sp - BitVec.ofNat 64 4096) 4096 ∗ Y0 w0 ∗ Rest1 ∗
          (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗ SNFr env key roK tl g R s0 av d ∗
          Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs)) :=
      Satisfies.of_eq hm (by ac_rfl)
    obtain ⟨hRI, hm3⟩ := sat_pure_sep.mp hm2
    obtain ⟨jn, hj, hp, hs⟩ := nonce_carve hat hRI (C.rd0 w0 hw1) (C.rng.2.2.1 w0 hw1).1 hnl
    rw [out_split w0.out w0.o jn 12 hj, hs, ← hp] at hm3
    refine sRunMemcpy C hrun hnl false h0 h1 h2
      (((w0.out ↦ₛ w0.o.take jn) ∗ ((w0.out + BitVec.ofNat 64 (jn + 12)) ↦ₛ w0.o.drop (jn + 12))) ∗
        Y0 w0 ∗ Rest1 ∗ (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗ SNFr env key roK tl g R s0 av d ∗
        Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs)
      (by rw [bytesIn_false]; exact Satisfies.of_eq hm3 (by ac_rfl)) (fun sf hA hsf => K sf hA ?_)
    rw [seq3 env roK tl g R s0 av d hkey, hat, hIA, sRs2 hw, iov0_eq w0 hna0]
    simp only [argPre]
    have h5 : sf.mem ⊨ (w0.out ↦ₛ w0.o) ∗
        (((sp1Of s0.sp + 0x294#64) ↦ₛ g.nonce) ∗ memRegion (sp1Of s0.sp - BitVec.ofNat 64 4096) 4096 ∗
          Y0 w0 ∗ Rest1 ∗ (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗ SNFr env key roK tl g R s0 av d ∗
          Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs) := by
      rw [out_split w0.out w0.o jn 12 hj, hs, ← hp]
      rw [bytesIn_false] at hsf
      exact Satisfies.of_eq hsf (by ac_rfl)
    exact Satisfies.of_eq (sat_pure_intro hRI h5) (by ac_rfl)

/-! ## The resources at `0x234` -/

/-- What `0x234`–`0x364` does not touch, besides the nonce and the iovecs (`NN`). -/
def GR (env : LibEnv) (key : List (BitVec 8)) (tl : Nat) (g : VecG) (R : SepProp)
    (s0 : State) (av : BitVec 64) (d : Nat) : SepProp :=
  arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as ∗ Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗
    Junk s0.sp (sp1Of s0.sp) d ∗ memRegion (sp1Of s0.sp - BitVec.ofNat 64 4256) 160 ∗
    memRegion (sp1Of s0.sp - BitVec.ofNat 64 4096) 3696 ∗ memRegion (sp1Of s0.sp) 0x58 ∗
    ((sp1Of s0.sp + 0x60#64) ↦ₛ leN 8 (s0.readReg64 .x5).toNat) ∗
    ((sp1Of s0.sp + 0x68#64) ↦ₛ leN 8 (s0.readReg64 .x3).toNat) ∗
    memRegion (sp1Of s0.sp + 0xb0#64) 0x1c0 ∗ ((sp1Of s0.sp + 0x270#64) ↦ₛ ((key ++ zeros 4) ++ g.nonce)) ∗
    memRegion (sp1Of s0.sp + 0x2b0#64) 0xb0 ∗
    wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 tl] ∗ aadPre s0 (sRs g s0) g.as ∗
    (s0.readReg64 .x3 ↦ₛ g.tagBuf) ∗ (s0.readReg64 .x5 ↦ₛ g.lenCell) ∗ libState repC env g.q ∗ R

theorem m4096 (sp1 : BitVec 64) :
    memRegion (sp1 - BitVec.ofNat 64 4096) 4096 =
      memRegion (sp1 - BitVec.ofNat 64 4096) 3696 ∗ memRegion (sp1 - BitVec.ofNat 64 400) 400 :=
  mr_split _ _ 3696 400 4096 rfl (by norm_num) (by bv_omega)

theorem m60 (sp1 : BitVec 64) :
    memRegion sp1 0x60 = memRegion sp1 0x58 ∗ memRegion (sp1 + 0x58#64) 8 :=
  mr_split _ _ 0x58 8 0x60 rfl (by norm_num) rfl

theorem m70 (sp1 : BitVec 64) :
    memRegion (sp1 + 0x70#64) 0x200 = memRegion (sp1 + 0x70#64) 64 ∗ memRegion (sp1 + 0xb0#64) 0x1c0 :=
  mr_split _ _ 64 0x1c0 0x200 rfl (by norm_num) (by rw [BitVec.add_assoc]; rfl)

/-- The rest of `Mid` at `0x234`. -/
def Q2 (env : LibEnv) (key : List (BitVec 8)) (roK : Bool) (tl : Nat) (g : VecG) (R : SepProp)
    (s0 : State) (av : BitVec 64) (d : Nat) : SepProp :=
  memRegion (sp1Of s0.sp + 0x2a0#64) 0x10 ∗ argPre g.nonceAt s0 (sRs g s0) (s0.readReg64 .x6) g.nonce ∗
    memRegion (sp1Of s0.sp - BitVec.ofNat 64 400) 400 ∗ bytesIn roK (s0.readReg64 .x0) key ∗ Lent env.pl ∗
    GR env key tl g R s0 av d

theorem e3 (env : LibEnv) (key : List (BitVec 8)) (roK : Bool) (tl : Nat) (g : VecG) (R : SepProp)
    (s0 : State) (av : BitVec 64) (d : Nat) :
    Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ SRest3 env key roK tl g R s0 av d =
      g.iovecsPreAt s0 ∗ (memRegion (sp1Of s0.sp + 0x70#64) 64 ∗ (memRegion (sp1Of s0.sp + 0x58#64) 8 ∗
        Q2 env key roK tl g R s0 av d)) := by
  unfold SRest3 SBody Q2 GR
  rw [m4096, m60, m70]
  ac_rfl

theorem toMid {env : LibEnv} {key : List (BitVec 8)} {roK : Bool} {tl : Nat} {g : VecG} {R : SepProp}
    {s0 : State} {av : BitVec 64} {d : Nat} {m : Memory} {w0 w1 : IoBuf} (hw : g.vs = [w0, w1])
    (hna1 : w1.NoAlias)
    (h : m ⊨ Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ SRest3 env key roK tl g R s0 av d) :
    ∃ ks0 c580 : List (BitVec 8), ks0.length = 64 ∧ c580.length = 8 ∧ Ok1 g s0 w0 w1 ∧
      m ⊨ Mid env (sp1Of s0.sp) (s0.readReg64 .x0) w1.out roK key (NN g s0 w0 w1) (GR env key tl g R s0 av d)
        (memRegion (sp1Of s0.sp + 0x2a0#64) 0x10) ks0 c580 w1.o := by
  rw [e3] at h
  obtain ⟨hOk, h1⟩ := iov2_out hw hna1 h
  have h2 : m ⊨ memRegion (sp1Of s0.sp + 0x70#64) 64 ∗ (memRegion (sp1Of s0.sp + 0x58#64) 8 ∗
      (iovecsPre [w0] ∗ (w1.out ↦ₛ w1.o) ∗ In1 g w1 ∗ Q2 env key roK tl g R s0 av d)) :=
    Satisfies.of_eq h1 (by ac_rfl)
  obtain ⟨ks0, hk, h3⟩ := region_bytes (by norm_num) h2
  have h3' := Satisfies.of_eq h3 (by rw [sepConj_left_comm])
  obtain ⟨c580, hc, h4⟩ := region_bytes (by norm_num) h3'
  refine ⟨ks0, c580, hk, hc, hOk, ?_⟩
  unfold Q2 at h4
  rw [sRs2 hw] at h4
  unfold Mid NN
  exact Satisfies.of_eq h4 (by ac_rfl)

/-! ## The resources at `0x364` -/

theorem kdata_eq (sp1 p : BitVec 64) {key nonce xe : List (BitVec 8)} (hk : key.length = 32)
    (hnl : nonce.length = 12) (hxe : xe.length < 2 ^ 64) :
    ((sp1 + 0x270#64) ↦ₛ kdata key nonce p xe) = ((sp1 + 0x270#64) ↦ₛ ((key ++ zeros 4) ++ nonce)) ∗
      dbCells sp1 p xe.length := by
  have e : kdata key nonce p xe = ((key ++ zeros 4) ++ nonce) ++ (leN 8 p.toNat ++ leN 8 xe.length) := by
    simp only [kdata, List.append_assoc]
  have l1 : ((key ++ zeros 4) ++ nonce).length = 48 := by simp [hk, hnl, zeros]
  have e2 : (BitVec.ofNat 64 xe.length).toNat = xe.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxe]
  unfold dbCells
  rw [e, pointsToBytes_append (sp1 + 0x270#64) ((key ++ zeros 4) ++ nonce), l1,
    show sp1 + 0x270#64 + BitVec.ofNat 64 48 = sp1 + 0x2a0#64 by rw [BitVec.add_assoc]; rfl,
    pointsToBytes_append (sp1 + 0x2a0#64) (leN 8 p.toNat), leN8_length,
    show sp1 + 0x2a0#64 + BitVec.ofNat 64 8 = sp1 + 0x2a8#64 by rw [BitVec.add_assoc]; rfl, e2]

theorem fromMid {env : LibEnv} {key : List (BitVec 8)} {roK : Bool} {tl : Nat} {g : VecG} {R : SepProp}
    {s0 : State} {av : BitVec 64} {d : Nat} {m : Memory} {w0 w1 : IoBuf} (hw : g.vs = [w0, w1])
    {ks c58 xe : List (BitVec 8)} (hkey : key.length = 32) (hnl : g.nonce.length = 12)
    (hxe : xe.length = w1.x.length) (hl1 : w1.x.length < 2 ^ 64) (hks : ks.length = 64) (hc : c58.length = 8)
    (h : m ⊨ Mid env (sp1Of s0.sp) (s0.readReg64 .x0) w1.out roK key (NN g s0 w0 w1) (GR env key tl g R s0 av d)
        (dbCells (sp1Of s0.sp) w1.out w1.x.length) ks c58 xe) :
    m ⊨ Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ TRest env key roK tl g R s0 av d w1 xe := by
  unfold Mid at h
  have h0 := sat_sep_mono h (bytes_entails_memRegion _ _)
  have h1 := sat_sep_mono (Satisfies.of_eq h0 (by rw [sepConj_left_comm])) (bytes_entails_memRegion _ _)
  rw [hks, hc] at h1
  unfold NN GR at h1
  unfold TRest
  rw [m4096, m60, m70, kdata_eq _ _ hkey hnl (by omega), hxe, take1_cons hw, sRs2 hw]
  rw [sRs2 hw] at h1
  exact Satisfies.of_eq h1 (by ac_rfl)

end ChachaPoly2GlueSeal

end
end

section
section
/-! # The two-iovec assembly path from `0x200`

The key block (`0x200`–`0x220`), the nonce copy (`0x224`), `mov x24, x23; cmp x23, #2; b.lo` not taken
(`0x228`–`0x230`), then `s234` to `0x364` and `t364` to the kernel. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSeal

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPoly2GlueOpen.W

theorem gr_rd {m : Memory} {env : LibEnv} {key : List (BitVec 8)} {tl : Nat} {g : VecG} {R : SepProp}
    {s0 : State} {av : BitVec 64} {d : Nat} {X : SepProp} (h : m ⊨ GR env key tl g R s0 av d ∗ X) :
    Readable m (s0.readReg64 .x1) (g.vs.flatMap (·.iovecBytes)) := by
  unfold GR at h
  have h1 := sat_left h
  unfold arraysPre at h1
  exact readable_of_bytesIn (sat_left h1)

theorem nn_rin {m : Memory} {g : VecG} {s0 : State} {w0 w1 : IoBuf} {X : SepProp}
    (h : m ⊨ NN g s0 w0 w1 ∗ X) :
    g.nonceAt = .inside → ReadInside s0 (s0.readReg64 .x6) g.nonce [(w0.out, w0.o.length)] := by
  intro hat
  unfold NN at h
  rw [hat] at h
  simp only [argPre] at h
  rw [sepConj_assoc, sat_pure_sep] at h
  exact h.1

set_option maxHeartbeats 4000000 in
/-- The assembly path from `0x200` with two iovecs. -/
theorem stwo2 (S : SSibs) {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    {key : List (BitVec 8)} {roK : Bool} {tl : Nat} {g : VecG} {R : SepProp} {s0 : State}
    {av : BitVec 64} {d : Nat} (C : SCtx cpu env ex key tl g s0 av d)
    {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (h0 : r 0#5 = s0.readReg64 .x0) (h6 : r 6#5 = s0.readReg64 .x6) (h19 : r 19#5 = av)
    (h20 : (r 20#5).toNat = g.as.length) (h22 : r 22#5 = s0.readReg64 .x1)
    (h23 : (r 23#5).toNat = g.vs.length)
    (h25 : r 25#5 = BitVec.ofNat 64 tl) (h29 : r 29#5 = s0.sp + 0xffffffffffffffa0#64)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    {w0 w1 : IoBuf} (hw : g.vs = [w0, w1]) (has : g.as.length ≤ 1)
    (hnl : g.nonce.length = 12) (hroom : tl ≤ g.tagBuf.length)
    (htot : (inputs g.vs).length < 2 ^ 38 - 64)
    (hm : m ⊨ Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ SRest2 env key roK tl g R s0 av d) :
    Run cpu env.pl ex (mkS s0 (env.pl.base + BitVec.ofNat 64 0x200) r (sp1Of s0.sp) ps m v)
      (SGoal cpu env (key, roK, tl, g) R s0) := by
  have hP := placeable C.hE
  have hcpu : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    exacts [(cpuOk C.hE).1, (cpuOk C.hE).2]
  have hkey := C.pre.1
  have hna0 : w0.NoAlias := C.pre.2.2.2.1 w0 (by rw [hw]; simp)
  have hna1 : w1.NoAlias := C.pre.2.2.2.1 w1 (by rw [hw]; simp)
  have hw1 : g.vs.head? = some w0 := by rw [hw]; rfl
  have hlen : w0.x.length + w1.x.length < 2 ^ 38 - 64 := by
    rw [hw, inputs2, List.length_append] at htot; exact htot
  have hrdK : Readable m (r 0#5) key := by rw [h0]; exact (sbody_rd (srest2_body hm)).1
  obtain ⟨c1, c2, hw0, hw1'⟩ := key_reads hrdK hkey
  obtain ⟨cw, cw1, cw2, hm'⟩ := sblk_mem hkey hm _ _ hw0 hw1'
  refine Run.step C.run (sfw hP 0x200 _) (ex_ldpq_gpr 0#5 1#5 0#5 (by decide) 0#64 c1 c2) ?_
  rw [pc4]
  refine Run.step C.run (sfw hP 0x204 _) (ex_add_gpr_sp 8#5 (by decide) 0x270#12) ?_
  rw [pc4]
  refine Run.step C.run (sfw hP 0x208 _) (ex_mov 21#5 0#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step C.run (sfw hP 0x20c _) (ex_add_imm 0#5 8#5 (by decide) (by decide) 0x24#12) ?_
  rw [pc4]
  refine Run.step C.run (sfw hP 0x210 _) (ex_mov 1#5 6#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step C.run (sfw hP 0x214 _) (ex_movz32 2#5 (by decide) 12#16) ?_
  rw [pc4, movz_val]
  refine Run.step C.run (sfw hP 0x218 _) (ex_str32_xzr_sp 0x290#64 C.al1 cw) ?_
  rw [pc4]
  refine Run.step C.run (sfw hP 0x21c _) (ex_mov 27#5 6#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step C.run (sfw hP 0x220 _) (ex_stpq_sp 0#5 1#5 0x270#64 C.al1 cw1 cw2) ?_
  rw [pc4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
  refine snonce2 C C.run ?_ ?_ ?_ hnl hw hm' (fun sf hA hsf => ?_)
  · simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
    rw [BitVec.add_assoc]; rfl
  · simp only [upd_apply, BitVec.reduceEq, if_true, if_false]; exact h6
  · simp only [upd_apply, BitVec.reduceEq, if_true, if_false]; rfl
  have k : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat < 30 → i ≠ 21#5 → i ≠ 27#5 → sf.regs.regs i = r i := by
    intro i a b c e
    rw [hA.kept i a b]
    have : i ≠ 0#5 ∧ i ≠ 1#5 ∧ i ≠ 2#5 ∧ i ≠ 8#5 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp at a)
    simp only [upd_apply, this.1, this.2.1, this.2.2.1, this.2.2.2, c, e, if_false]
  have k21 : sf.regs.regs 21#5 = s0.readReg64 .x0 := by
    rw [hA.kept 21#5 (by decide) (by decide)]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false]; exact h0
  have k27 : sf.regs.regs 27#5 = s0.readReg64 .x6 := by
    rw [hA.kept 27#5 (by decide) (by decide)]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false]; exact h6
  have hv' : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat < 16 →
      (sf.vregs.regs i).truncate 64 = (s0.vregs.regs i).truncate 64 := by
    intro i a b; rw [hA.vkept i a b, vkeep a]; exact hv i a b
  have h23' : (sf.regs.regs 23#5).toNat = 2 := by
    rw [k 23#5 (by decide) (by decide) (by decide) (by decide), h23, hw]; rfl
  refine Run.ofAfter hA ?_
  rw [pc4]
  refine Run.step hA.running (sfw hP 0x228 _) (ex_mov 24#5 23#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step hA.running (sfw hP 0x22c _) (ex_cmp_imm 23#5 (by decide) 2#12) ?_
  rw [pc4]
  refine Run.step hA.running (sfw hP 0x230 (.bCond .CC 0x128#64)) (ex_bcond _ _) ?_
  rw [lo_cmp, upd_ne _ _ (by decide)]
  have hz2 : ((2#12).zeroExtend 64 : BitVec 64).toNat = 2 := rfl
  rw [hz2, h23', if_neg (by simp), pc4]
  -- the resources at `0x234`
  obtain ⟨ks0, c580, hks0, hc580, hOk, hmid⟩ := toMid hw hna1 hsf
  have hrd0 := C.rd0 w0 hw1
  have hR0 := (C.rng.2.2.1 w0 hw1).1
  have hRIn := nn_rin (mid_N hmid)
  refine s234 S C.hE hcpu (kp := s0.readReg64 .x0) (np := s0.readReg64 .x6) (iv := s0.readReg64 .x1)
    (w0 := w0) (w1 := w1) (key := key) (nonce := g.nonce)
    C.al1 (by omega) (by omega) hkey hnl hks0 hc580 hOk.1
    (fun m' X h => by rw [← hw]; exact gr_rd h)
    (nRI hna0 hna1 hOk hrd0 hR0 (by omega))
    (fun _ => nN1 hna0 hRIn hrd0 hR0 hnl)
    (fun hk => by
      by_cases hgap : g.in2Inside = true ∧ g.nonceAt = .inside
      · exact gapN2 S C.hE hna0 hgap.1 hgap.2 hOk (hRIn hgap.2) hrd0 hR0 (by omega) hnl _ hk
      · exact nN2c S C.hE hna0 hna1 hOk hRIn hrd0 hR0 (by omega) hnl _ hk (fun ⟨a, b, _⟩ => hgap ⟨a, b⟩))
    hA.running ?_ ?_ ?_ ?_ hmid ?_
  · simp only [upd_apply, BitVec.reduceEq, if_false]; exact k21
  · simp only [upd_apply, BitVec.reduceEq, if_false]
    rw [k 22#5 (by decide) (by decide) (by decide) (by decide)]; exact h22
  · simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
    intro h
    have := congrArg BitVec.toNat h
    rw [h23'] at this
    simp at this
  · simp only [upd_apply, BitVec.reduceEq, if_false]; exact k27
  -- at `0x364`
  intro s2 r' ps' m' v' ks c58 hr2 hks hc58 a19 a20 a22 a25 a29 av' hm2
  have hxe := extraCt_length key g.nonce w0.x.length w1.x
  refine t364 S C hr2 hw hOk.1 ?_ ?_ ?_ ?_ ?_ (fun i a b => ?_) has hnl hroom htot
    (fromMid hw hkey hnl hxe (by omega) hks hc58 hm2)
  · rw [a19]; simp only [upd_apply, BitVec.reduceEq, if_false]
    rw [k 19#5 (by decide) (by decide) (by decide) (by decide)]; exact h19
  · rw [a20]; simp only [upd_apply, BitVec.reduceEq, if_false]
    rw [k 20#5 (by decide) (by decide) (by decide) (by decide)]; exact h20
  · rw [a22]; simp only [upd_apply, BitVec.reduceEq, if_false]
    rw [k 22#5 (by decide) (by decide) (by decide) (by decide)]; exact h22
  · rw [a25]; simp only [upd_apply, BitVec.reduceEq, if_false]
    rw [k 25#5 (by decide) (by decide) (by decide) (by decide)]; exact h25
  · rw [a29]; simp only [upd_apply, BitVec.reduceEq, if_false]
    rw [k 29#5 (by decide) (by decide) (by decide) (by decide)]; exact h29
  · rw [av' i a b]; exact hv' i a b

end ChachaPoly2GlueSeal

end
end

section
section
/-! # The assembly path of `chacha20_poly1305_sealv` (from `0x200`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSeal

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPoly2GlueOpen.W

/-- The assembly path from `0x200` with two iovecs (at most one AAD chunk): the key block and the nonce
copy, the keystream block for the second iovec's first `64 - len0 % 64` bytes (`0x24c`–`0x2b8`), the
second `CRYPTO_chacha_20` call for the rest (`0x614`–`0x63c`), the extra ciphertext's pointer and
length in the data block (`0x640`), then the kernel from `0x364` with the first iovec and the second
iovec's ciphertext as its extra ciphertext (`stwo2`). -/
theorem stwo (S : SSibs) {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    {key : List (BitVec 8)} {roK : Bool} {tl : Nat} {g : VecG} {R : SepProp} {s0 : State}
    {av : BitVec 64} {d : Nat} (C : SCtx cpu env ex key tl g s0 av d)
    {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (h0 : r 0#5 = s0.readReg64 .x0) (h6 : r 6#5 = s0.readReg64 .x6) (h19 : r 19#5 = av)
    (h20 : (r 20#5).toNat = g.as.length) (h22 : r 22#5 = s0.readReg64 .x1)
    (h23 : (r 23#5).toNat = g.vs.length)
    (h25 : r 25#5 = BitVec.ofNat 64 tl) (h29 : r 29#5 = s0.sp + 0xffffffffffffffa0#64)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hvs : g.vs.length = 2) (has : g.as.length ≤ 1)
    (hnl : g.nonce.length = 12) (hroom : tl ≤ g.tagBuf.length)
    (htot : (inputs g.vs).length < 2 ^ 38 - 64)
    (hm : m ⊨ Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ SRest2 env key roK tl g R s0 av d) :
    Run cpu env.pl ex (mkS s0 (env.pl.base + BitVec.ofNat 64 0x200) r (sp1Of s0.sp) ps m v)
      (SGoal cpu env (key, roK, tl, g) R s0) := by
  obtain ⟨w0, w1, hw⟩ : ∃ w0 w1, g.vs = [w0, w1] := by
    rcases hl : g.vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
    all_goals rw [hl] at hvs
    · simp at hvs
    · simp at hvs
    · exact ⟨a, b, rfl⟩
    · simp at hvs
  exact stwo2 S C h0 h6 h19 h20 h22 h23 h25 h29 hv hw has hnl hroom htot hm

/-- The assembly path from `0x200` (at most two iovecs, at most one AAD chunk). -/
theorem sasm (S : SSibs) {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    {key : List (BitVec 8)} {roK : Bool} {tl : Nat} {g : VecG} {R : SepProp} {s0 : State}
    {av : BitVec 64} {d : Nat} (C : SCtx cpu env ex key tl g s0 av d)
    {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (h0 : r 0#5 = s0.readReg64 .x0) (h6 : r 6#5 = s0.readReg64 .x6) (h19 : r 19#5 = av)
    (h20 : (r 20#5).toNat = g.as.length) (h22 : r 22#5 = s0.readReg64 .x1)
    (h23 : (r 23#5).toNat = g.vs.length)
    (h25 : r 25#5 = BitVec.ofNat 64 tl) (h29 : r 29#5 = s0.sp + 0xffffffffffffffa0#64)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hvs : g.vs.length ≤ 2) (has : g.as.length ≤ 1)
    (hnl : g.nonce.length = 12) (hroom : tl ≤ g.tagBuf.length)
    (htot : (inputs g.vs).length < 2 ^ 38 - 64)
    (hm : m ⊨ Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ SRest2 env key roK tl g R s0 av d) :
    Run cpu env.pl ex (mkS s0 (env.pl.base + BitVec.ofNat 64 0x200) r (sp1Of s0.sp) ps m v)
      (SGoal cpu env (key, roK, tl, g) R s0) := by
  by_cases h2 : g.vs.length = 2
  · exact stwo S C h0 h6 h19 h20 h22 h23 h25 h29 hv h2 has hnl hroom htot hm
  · exact sasm1 S C h0 h6 h19 h20 h22 h23 h25 h29 hv (by omega) has hnl hroom htot hm

end ChachaPoly2GlueSeal

end
end

section
section
/-! # `chacha20_poly1305_sealv` after the prologue (offset `0x10c`): the three checks, the sum of the
lengths, the cells and the choice of path -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSeal

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPoly2GlueOpen.W

theorem toNat_ne_of {x : BitVec 64} {n k : Nat} (hx : x.toNat = n) (hk : k < 2 ^ 64) :
    x ≠ BitVec.ofNat 64 k ↔ n ≠ k := by
  constructor
  · intro h e; apply h; apply BitVec.eq_of_toNat_eq; rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, e]
  · intro h e; apply h; rw [← hx, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

theorem srest_body {m : Memory} {fp : BitVec 64} {rr : BitVec 5 → BitVec 64} {env : LibEnv}
    {key : List (BitVec 8)} {roK : Bool} {tl : Nat} {g : VecG} {R : SepProp} {s0 : State}
    {av : BitVec 64} {d : Nat} (h : m ⊨ Saves fp rr ∗ SRest env key roK tl g R s0 av d) :
    m ⊨ SBody key roK tl g s0 av ∗ (libState repC env g.q ∗ (Lent env.pl ∗ R)) := by
  unfold SRest at h
  exact drop1 (drop1 (drop1 (drop1 h)))

/-- The choice between the C path and the assembly path at `0x1e4` (`n ≥ 1` iovecs, total checked). -/
theorem satChoice1 (S : SSibs) {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    {key : List (BitVec 8)} {roK : Bool} {tl : Nat} {g : VecG} {R : SepProp} {s0 : State}
    {av : BitVec 64} {d : Nat} (C : SCtx cpu env ex key tl g s0 av d)
    {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    (h0 : r 0#5 = s0.readReg64 .x0) (h1 : r 1#5 = s0.readReg64 .x1) (h2 : r 2#5 = s0.readReg64 .x2)
    (h3 : r 3#5 = s0.readReg64 .x3) (h5 : r 5#5 = s0.readReg64 .x5) (h6 : r 6#5 = s0.readReg64 .x6)
    (h19 : r 19#5 = av) (h20 : r 20#5 = BitVec.ofNat 64 g.as.length)
    (h25 : r 25#5 = BitVec.ofNat 64 tl) (h29 : r 29#5 = s0.sp + 0xffffffffffffffa0#64)
    (hnl : g.nonce.length = 12) (hroom : tl ≤ g.tagBuf.length)
    (htot : (inputs g.vs).length < 2 ^ 38 - 64)
    (hm : m ⊨ Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ SRest env key roK tl g R s0 av d) :
    Run cpu env.pl ex (mkS s0 (env.pl.base + BitVec.ofNat 64 0x1e4) r (sp1Of s0.sp) ps m s0.vregs.regs)
      (SGoal cpu env (key, roK, tl, g) R s0) := by
  have hP := placeable C.hE
  obtain ⟨hkey, htl1, htl16, hna, hshape, hsz, hx2, hx4, hlc, hx7⟩ := C.pre
  have hv0 : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (s0.vregs.regs k).truncate 64 = (s0.vregs.regs k).truncate 64 := fun _ _ _ => rfl
  have hnA : g.as.length < 2 ^ 64 := C.rng.2.2.2.2.2.2.2
  have h20n : (r 20#5).toNat = g.as.length := by
    rw [h20, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnA]
  obtain ⟨c1, c2, hw⟩ := cells_write hm
  refine Run.step C.run (sfw hP 0x1e4 _) (ex_mov 22#5 1#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step C.run (sfw hP 0x1e8 _) (ex_mov 23#5 2#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step C.run (sfw hP 0x1ec _) (ex_cmp_imm 2#5 (by decide) 2#12) ?_
  rw [pc4]
  refine Run.step C.run (sfw hP 0x1f0 _) (ex_stp64_sp 5#5 3#5 (by decide) (by decide) 0x60#64 C.al1 c1 c2) ?_
  rw [pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, h5, h3]
  generalize hr' : upd (upd r 22#5 (r 1#5)) 23#5 (r 2#5) = r'
  have q : ∀ k : BitVec 5, k ≠ 22#5 → k ≠ 23#5 → r' k = r k := by
    intro k a b; rw [← hr']; simp only [upd_apply, a, b, if_false]
  have q22 : r' 22#5 = s0.readReg64 .x1 := by rw [← hr']; simp [upd_apply, h1]
  have q23 : (r' 23#5).toNat = g.vs.length := by rw [← hr']; simp [upd_apply, h2]; exact hx2
  refine Run.step C.run (sfw hP 0x1f4 (.bCond .HI 0xd4#64)) (ex_bcond _ _) ?_
  rw [hi_cmp, h2]
  have hz2 : ((2#12).zeroExtend 64 : BitVec 64).toNat = 2 := rfl
  rw [hz2, hx2]
  by_cases hn2 : 2 < g.vs.length
  · rw [if_pos (by simp only [decide_eq_true_eq]; exact hn2),
      show env.pl.base + BitVec.ofNat 64 (0x1f0 + 4) + 0xd4#64 = env.pl.base + BitVec.ofNat 64 0x2c8 by
        rw [BitVec.add_assoc]; rfl]
    exact scPath S C (by rw [q 0#5 (by decide) (by decide)]; exact h0)
      (by rw [q 6#5 (by decide) (by decide)]; exact h6) (by rw [q 19#5 (by decide) (by decide)]; exact h19)
      (by rw [q 20#5 (by decide) (by decide)]; exact h20n) q22 q23
      (by rw [q 25#5 (by decide) (by decide)]; exact h25) (by rw [q 29#5 (by decide) (by decide)]; exact h29)
      hv0 hnl hroom htot (Or.inl hn2) hw
  rw [if_neg (by simp only [decide_eq_true_eq]; exact hn2), pc4]
  refine Run.step C.run (sfw hP 0x1f8 _) (ex_cmp_imm 20#5 (by decide) 1#12) ?_
  rw [pc4]
  refine Run.step C.run (sfw hP 0x1fc (.bCond .HI 0xcc#64)) (ex_bcond _ _) ?_
  rw [hi_cmp, q 20#5 (by decide) (by decide), h20n]
  have hz1 : ((1#12).zeroExtend 64 : BitVec 64).toNat = 1 := rfl
  rw [hz1]
  by_cases hA : 1 < g.as.length
  · rw [if_pos (by simp only [decide_eq_true_eq]; exact hA),
      show env.pl.base + BitVec.ofNat 64 (0x1f8 + 4) + 0xcc#64 = env.pl.base + BitVec.ofNat 64 0x2c8 by
        rw [BitVec.add_assoc]; rfl]
    exact scPath S C (by rw [q 0#5 (by decide) (by decide)]; exact h0)
      (by rw [q 6#5 (by decide) (by decide)]; exact h6) (by rw [q 19#5 (by decide) (by decide)]; exact h19)
      (by rw [q 20#5 (by decide) (by decide)]; exact h20n) q22 q23
      (by rw [q 25#5 (by decide) (by decide)]; exact h25) (by rw [q 29#5 (by decide) (by decide)]; exact h29)
      hv0 hnl hroom htot (Or.inr hA) hw
  rw [if_neg (by simp only [decide_eq_true_eq]; exact hA), pc4]
  exact sasm S C (by rw [q 0#5 (by decide) (by decide)]; exact h0)
    (by rw [q 6#5 (by decide) (by decide)]; exact h6) (by rw [q 19#5 (by decide) (by decide)]; exact h19)
    (by rw [q 20#5 (by decide) (by decide)]; exact h20n) q22 q23
    (by rw [q 25#5 (by decide) (by decide)]; exact h25) (by rw [q 29#5 (by decide) (by decide)]; exact h29)
    hv0 (by omega) (by omega) hnl hroom htot hw

/-- The choice at `0x1cc` (no iovec). -/
theorem satChoice0 (S : SSibs) {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    {key : List (BitVec 8)} {roK : Bool} {tl : Nat} {g : VecG} {R : SepProp} {s0 : State}
    {av : BitVec 64} {d : Nat} (C : SCtx cpu env ex key tl g s0 av d)
    {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    (h0 : r 0#5 = s0.readReg64 .x0) (h1 : r 1#5 = s0.readReg64 .x1) (h2 : r 2#5 = s0.readReg64 .x2)
    (h3 : r 3#5 = s0.readReg64 .x3) (h5 : r 5#5 = s0.readReg64 .x5) (h6 : r 6#5 = s0.readReg64 .x6)
    (h19 : r 19#5 = av) (h20 : r 20#5 = BitVec.ofNat 64 g.as.length)
    (h25 : r 25#5 = BitVec.ofNat 64 tl) (h29 : r 29#5 = s0.sp + 0xffffffffffffffa0#64)
    (hvs : g.vs = []) (hnl : g.nonce.length = 12) (hroom : tl ≤ g.tagBuf.length)
    (hm : m ⊨ Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ SRest env key roK tl g R s0 av d) :
    Run cpu env.pl ex (mkS s0 (env.pl.base + BitVec.ofNat 64 0x1cc) r (sp1Of s0.sp) ps m s0.vregs.regs)
      (SGoal cpu env (key, roK, tl, g) R s0) := by
  have hP := placeable C.hE
  obtain ⟨hkey, htl1, htl16, hna, hshape, hsz, hx2, hx4, hlc, hx7⟩ := C.pre
  have hv0 : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (s0.vregs.regs k).truncate 64 = (s0.vregs.regs k).truncate 64 := fun _ _ _ => rfl
  have hnA : g.as.length < 2 ^ 64 := C.rng.2.2.2.2.2.2.2
  have h20n : (r 20#5).toNat = g.as.length := by
    rw [h20, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnA]
  have htot : (inputs g.vs).length < 2 ^ 38 - 64 := by rw [hvs]; simp [inputs]
  obtain ⟨c1, c2, hw⟩ := cells_write hm
  refine Run.step C.run (sfw hP 0x1cc _) (ex_mov 23#5 2#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step C.run (sfw hP 0x1d0 _) (ex_mov 22#5 1#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step C.run (sfw hP 0x1d4 _) (ex_cmp_imm 20#5 (by decide) 2#12) ?_
  rw [pc4]
  refine Run.step C.run (sfw hP 0x1d8 _) (ex_stp64_sp 5#5 3#5 (by decide) (by decide) 0x60#64 C.al1 c1 c2) ?_
  rw [pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, h5, h3]
  generalize hr' : upd (upd r 23#5 (r 2#5)) 22#5 (r 1#5) = r'
  have q : ∀ k : BitVec 5, k ≠ 22#5 → k ≠ 23#5 → r' k = r k := by
    intro k a b; rw [← hr']; simp only [upd_apply, a, b, if_false]
  have q22 : r' 22#5 = s0.readReg64 .x1 := by rw [← hr']; simp [upd_apply, h1]
  have q23 : (r' 23#5).toNat = g.vs.length := by rw [← hr']; simp [upd_apply, h2]; exact hx2
  refine Run.step C.run (sfw hP 0x1dc (.bCond .CC 0x24#64)) (ex_bcond _ _) ?_
  rw [lo_cmp, h20n]
  have hz2 : ((2#12).zeroExtend 64 : BitVec 64).toNat = 2 := rfl
  rw [hz2]
  by_cases hA : g.as.length < 2
  · rw [if_pos (by simp only [decide_eq_true_eq]; exact hA),
      show env.pl.base + BitVec.ofNat 64 (0x1d8 + 4) + 0x24#64 = env.pl.base + BitVec.ofNat 64 0x200 by
        rw [BitVec.add_assoc]; rfl]
    exact sasm S C (by rw [q 0#5 (by decide) (by decide)]; exact h0)
      (by rw [q 6#5 (by decide) (by decide)]; exact h6) (by rw [q 19#5 (by decide) (by decide)]; exact h19)
      (by rw [q 20#5 (by decide) (by decide)]; exact h20n) q22 q23
      (by rw [q 25#5 (by decide) (by decide)]; exact h25) (by rw [q 29#5 (by decide) (by decide)]; exact h29)
      hv0 (by rw [hvs]; simp) (by omega) hnl hroom htot hw
  rw [if_neg (by simp only [decide_eq_true_eq]; exact hA), pc4]
  refine Run.step C.run (sfw hP 0x1e0 (.b 0xe8#64)) (ex_b _) ?_
  rw [show env.pl.base + BitVec.ofNat 64 0x1e0 + 0xe8#64 = env.pl.base + BitVec.ofNat 64 0x2c8 by
    rw [BitVec.add_assoc]; rfl]
  exact scPath S C (by rw [q 0#5 (by decide) (by decide)]; exact h0)
    (by rw [q 6#5 (by decide) (by decide)]; exact h6) (by rw [q 19#5 (by decide) (by decide)]; exact h19)
    (by rw [q 20#5 (by decide) (by decide)]; exact h20n) q22 q23
    (by rw [q 25#5 (by decide) (by decide)]; exact h25) (by rw [q 29#5 (by decide) (by decide)]; exact h29)
    hv0 hnl hroom htot (Or.inr (by omega)) hw

/-- From `0x10c` (after the prologue). -/
theorem sbody (S : SSibs) {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    {key : List (BitVec 8)} {roK : Bool} {tl : Nat} {g : VecG} {R : SepProp} {s0 : State}
    {av : BitVec 64} {d : Nat} (C : SCtx cpu env ex key tl g s0 av d)
    {r : BitVec 5 → BitVec 64} {m : Memory}
    (hfp : r 29#5 = s0.sp + 0xffffffffffffffa0#64)
    (hr : ∀ k : BitVec 5, k ≠ 9#5 → k ≠ 29#5 → r k = s0.regs.regs k)
    (hm : m ⊨ Saves (s0.sp + 0xffffffffffffffa0#64) s0.regs.regs ∗ SRest env key roK tl g R s0 av d) :
    Run cpu env.pl ex (mkS s0 (env.pl.base + BitVec.ofNat 64 0x10c) r (sp1Of s0.sp) s0.pstate m
      s0.vregs.regs) (SGoal cpu env (key, roK, tl, g) R s0) := by
  have hP := placeable C.hE
  obtain ⟨hkey, htl1, htl16, hna, hshape, hsz, hx2, hx4, hlc, hx7⟩ := C.pre
  have hv0 : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (s0.vregs.regs k).truncate 64 = (s0.vregs.regs k).truncate 64 := fun _ _ _ => rfl
  have rs : ∀ k : BitVec 5, k ≠ 9#5 → k ≠ 29#5 → k ≠ 31#5 → r k = s0.readReg64 (.gpr k) := by
    intro k a b c; rw [hr k a b, readGpr_regs s0 k c]
  obtain ⟨rdK, rdW, rdI, rdA⟩ := sbody_rd (srest_body hm)
  have hnA : g.as.length < 2 ^ 64 := C.rng.2.2.2.2.2.2.2
  -- `ldr x25, [x29, #0x70]`
  have hw2 := words_get rdW 2 (by simp)
  have a70 : r 29#5 + 0x70#64 = s0.sp + BitVec.ofNat 64 (8 * 2) := by rw [hfp]; bv_omega
  refine Run.step C.run (sfw hP 0x10c _) (ex_ldr64_gpr 25#5 29#5 (by decide) (by decide) 0x70#64
    (by rw [a70]; exact hw2.2)) ?_
  rw [pc4, a70, show m.read64 (s0.sp + BitVec.ofNat 64 (8 * 2)) = BitVec.ofNat 64 tl from hw2.1]
  have htlb : (BitVec.ofNat 64 tl : BitVec 64).toNat = tl := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  -- `cmp x4, x25; b.hs`
  refine Run.step C.run (sfw hP 0x110 _) (ex_cmp_reg 4#5 25#5 (by decide) (by decide)) ?_
  rw [pc4]
  refine Run.step C.run (sfw hP 0x114 (.bCond .CS 0x20#64)) (ex_bcond _ _) ?_
  have hcs : ConditionHolds .CS (AddWithCarry64 (upd r 25#5 (BitVec.ofNat 64 tl) 4#5)
      (~~~(upd r 25#5 (BitVec.ofNat 64 tl) 25#5)) true).2 = decide (tl ≤ g.tagBuf.length) := by
    simp only [ConditionHolds, c_eq, upd_apply, BitVec.reduceEq, if_false, if_true, htlb]
    rw [rs 4#5 (by decide) (by decide) (by decide)]
    show decide (tl ≤ (s0.readReg64 .x4).toNat) = _
    rw [hx4]
  rw [hcs]
  by_cases hroom : tl ≤ g.tagBuf.length
  swap
  · rw [if_neg (by simp only [decide_eq_true_eq]; exact hroom), pc4]
    exact serrAt S C C.run 0x118 eBufferTooSmall (Or.inl ⟨rfl, rfl⟩)
      (by unfold sealErrChacha; rw [if_pos (by omega)])
      (by rw [upd_ne _ _ (by decide)]; exact hfp) hv0 hm
  rw [if_pos (by simp only [decide_eq_true_eq]; exact hroom),
    show env.pl.base + BitVec.ofNat 64 (0x110 + 4) + 0x20#64 = env.pl.base + BitVec.ofNat 64 0x134 by
      rw [BitVec.add_assoc]; rfl]
  -- `cmp x7, #12; b.ne`
  refine Run.step C.run (sfw hP 0x134 _) (ex_cmp_imm 7#5 (by decide) 12#12) ?_
  rw [pc4]
  refine Run.step C.run (sfw hP 0x138 (.bCond .NE 0x54#64)) (ex_bcond _ _) ?_
  rw [ne_cmp, upd_ne _ _ (by decide), rs 7#5 (by decide) (by decide) (by decide)]
  have hz12 : ((12#12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 12 := rfl
  rw [hz12]
  by_cases hnl : g.nonce.length = 12
  swap
  · rw [if_pos (decide_eq_true ((toNat_ne_of hx7 (by norm_num)).mpr hnl)),
      show env.pl.base + BitVec.ofNat 64 (0x134 + 4) + 0x54#64 = env.pl.base + BitVec.ofNat 64 0x18c by
        rw [BitVec.add_assoc]; rfl]
    exact serrAt S C C.run 0x18c eUnsupportedNonceSize (Or.inr (Or.inr ⟨rfl, rfl⟩))
      (by unfold sealErrChacha; rw [if_neg (by omega), if_pos hnl])
      (by rw [upd_ne _ _ (by decide)]; exact hfp) hv0 hm
  have heq7 : s0.readReg64 (.gpr 7#5) = BitVec.ofNat 64 12 := by
    apply BitVec.eq_of_toNat_eq
    rw [show (s0.readReg64 (.gpr 7#5)).toNat = g.nonce.length from hx7, hnl]; rfl
  rw [if_neg (fun h => (of_decide_eq_true h) heq7), pc4]
  -- `ldp x19, x20, [x29, #0x60]`
  have hw0 := words_get rdW 0 (by simp)
  have hw1 := words_get rdW 1 (by simp)
  have a60 : upd r 25#5 (BitVec.ofNat 64 tl) 29#5 + 0x60#64 = s0.sp + BitVec.ofNat 64 (8 * 0) := by
    rw [upd_ne _ _ (by decide), hfp]; bv_omega
  have a68 : upd r 25#5 (BitVec.ofNat 64 tl) 29#5 + 0x60#64 + 8#64 = s0.sp + BitVec.ofNat 64 (8 * 1) := by
    rw [a60]; bv_omega
  refine Run.step C.run (sfw hP 0x13c _) (ex_ldp64_gpr 19#5 20#5 29#5 (by decide) (by decide) (by decide)
    0x60#64 (by rw [a60]; exact hw0.2) (by rw [a68]; exact hw1.2)) ?_
  rw [pc4, a68, a60, show m.read64 (s0.sp + BitVec.ofNat 64 (8 * 0)) = av from hw0.1,
    show m.read64 (s0.sp + BitVec.ofNat 64 (8 * 1)) = BitVec.ofNat 64 g.as.length from hw1.1]
  generalize hr3 : upd (upd (upd r 25#5 (BitVec.ofNat 64 tl)) 19#5 av) 20#5
    (BitVec.ofNat 64 g.as.length) = r3
  have r3s : ∀ k : BitVec 5, k ≠ 9#5 → k ≠ 29#5 → k ≠ 31#5 → k ≠ 19#5 → k ≠ 20#5 → k ≠ 25#5 →
      r3 k = s0.readReg64 (.gpr k) := by
    intro k a b c e f h; rw [← hr3, upd_ne _ _ f, upd_ne _ _ e, upd_ne _ _ h]; exact rs k a b c
  have r3_19 : r3 19#5 = av := by rw [← hr3]; simp [upd_apply]
  have r3_20 : r3 20#5 = BitVec.ofNat 64 g.as.length := by rw [← hr3]; simp [upd_apply]
  have r3_25 : r3 25#5 = BitVec.ofNat 64 tl := by rw [← hr3]; simp [upd_apply]
  have r3_29 : r3 29#5 = s0.sp + 0xffffffffffffffa0#64 := by rw [← hr3]; simp [upd_apply, hfp]
  have r3_2 : (r3 2#5).toNat = g.vs.length := by
    rw [r3s 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx2
  -- `cbz x2`
  refine Run.step C.run (sfw hP 0x140 (.cbz .W64 false (.gpr 2#5) 0x8c#64)) (ex_cbz 2#5 (by decide) 0x8c#64) ?_
  by_cases hn0 : r3 2#5 = 0#64
  · have hvs : g.vs = [] := by
      rw [← List.length_eq_zero_iff, ← r3_2, hn0]; rfl
    rw [if_pos hn0, show env.pl.base + BitVec.ofNat 64 (0x13c + 4) + 0x8c#64 = env.pl.base + BitVec.ofNat 64 0x1cc by
      rw [BitVec.add_assoc]; rfl]
    exact satChoice0 S C (r3s 0#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (r3s 1#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (r3s 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (r3s 3#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (r3s 5#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (r3s 6#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      r3_19 r3_20 r3_25 r3_29 hvs hnl hroom hm
  · rw [if_neg hn0, pc4]
    have hpos : 0 < g.vs.length := by
      rw [← r3_2]; rcases Nat.eq_zero_or_pos (r3 2#5).toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [h]; rfl)) hn0
      · exact h
    have hR := (C.rng.2.1 hpos)
    unfold UserSpace.Range at hR
    have rd1 : Readable m (r3 1#5) (g.vs.flatMap (·.iovecBytes)) := by
      rw [r3s 1#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact rdI
    refine ssumLoop hP C.run g.vs rd1 r3_2 hpos (by omega) hsz.1 fun r4 ps4 hk h8 => ?_
    have r4s : ∀ k : BitVec 5, k ≠ 8#5 → k ≠ 9#5 → k ≠ 10#5 → k ≠ 11#5 → r4 k = r3 k := hk
    refine Run.step C.run (sfw hP 0x164 _) (ex_orr_imm_xzr 9#5 (by decide) 0x3fffffffc0#64) ?_
    rw [pc4]
    refine Run.step C.run (sfw hP 0x168 _) (ex_cmp_reg 8#5 9#5 (by decide) (by decide)) ?_
    rw [pc4]
    refine Run.step C.run (sfw hP 0x16c (.bCond .CC 0x78#64)) (ex_bcond _ _) ?_
    rw [lo_cmp, upd_ne _ _ (by decide), upd_apply, if_pos rfl, h8]
    have hlt : (BitVec.ofNat 64 (inputs g.vs).length).toNat = (inputs g.vs).length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz.1]
    have hc : (0x3fffffffc0#64 : BitVec 64).toNat = 2 ^ 38 - 64 := rfl
    rw [hlt, hc]
    by_cases htot : (inputs g.vs).length < 2 ^ 38 - 64
    · rw [if_pos (by simp only [decide_eq_true_eq]; exact htot),
        show env.pl.base + BitVec.ofNat 64 (0x168 + 4) + 0x78#64 = env.pl.base + BitVec.ofNat 64 0x1e4 by
          rw [BitVec.add_assoc]; rfl]
      have q : ∀ k : BitVec 5, k ≠ 8#5 → k ≠ 9#5 → k ≠ 10#5 → k ≠ 11#5 →
          upd r4 9#5 0x3fffffffc0#64 k = r3 k := by
        intro k a b c e; rw [upd_ne _ _ b]; exact r4s k a b c e
      refine satChoice1 S C ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hnl hroom htot hm
      · rw [q 0#5 (by decide) (by decide) (by decide) (by decide)]
        exact r3s 0#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · rw [q 1#5 (by decide) (by decide) (by decide) (by decide)]
        exact r3s 1#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · rw [q 2#5 (by decide) (by decide) (by decide) (by decide)]
        exact r3s 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · rw [q 3#5 (by decide) (by decide) (by decide) (by decide)]
        exact r3s 3#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · rw [q 5#5 (by decide) (by decide) (by decide) (by decide)]
        exact r3s 5#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · rw [q 6#5 (by decide) (by decide) (by decide) (by decide)]
        exact r3s 6#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · rw [q 19#5 (by decide) (by decide) (by decide) (by decide)]; exact r3_19
      · rw [q 20#5 (by decide) (by decide) (by decide) (by decide)]; exact r3_20
      · rw [q 25#5 (by decide) (by decide) (by decide) (by decide)]; exact r3_25
      · rw [q 29#5 (by decide) (by decide) (by decide) (by decide)]; exact r3_29
    · rw [if_neg (by simp only [decide_eq_true_eq]; exact htot), pc4]
      refine serrAt S C C.run 0x170 eTooLarge (Or.inr (Or.inl ⟨rfl, rfl⟩))
        (by unfold sealErrChacha; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]) ?_ hv0 hm
      rw [upd_ne _ _ (by decide), r4s 29#5 (by decide) (by decide) (by decide) (by decide)]
      exact r3_29

end ChachaPoly2GlueSeal

end
end

section
section
/-! # `chacha20_poly1305_sealv` from its C-path stub and the sibling contracts -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPoly2GlueSeal

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPoly2GlueOpen ChachaPoly2GlueOpen.W

/-- The first iovec of `iovecsPreAt`. -/
theorem iovAt_first (g : VecG) (s0 : State) {v0 : IoBuf} {rest : List IoBuf} (hv : g.vs = v0 :: rest) :
    ∃ X, g.iovecsPreAt s0 = iovecsPre [v0] ∗ X := by
  unfold VecG.iovecsPreAt
  rw [hv]
  rcases rest with _ | ⟨v1, _ | ⟨v2, rest⟩⟩
  · exact ⟨emp, by simp only [sepConj_emp]⟩
  · cases g.in2Inside
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- The second iovec's output in `iovecsPreAt`. -/
theorem iovAt_second (g : VecG) (s0 : State) {v0 v1 : IoBuf} {rest : List IoBuf}
    (hv : g.vs = v0 :: v1 :: rest) (hna : v1.NoAlias) :
    ∃ X, g.iovecsPreAt s0 = (v1.out ↦ₛ v1.o) ∗ X := by
  have hpre : ∃ Y, v1.pre = (v1.out ↦ₛ v1.o) ∗ Y := by
    obtain ⟨mode, inp, out, base, x, o, buf, chk⟩ := v1
    cases mode with
    | inPlace => exact ⟨_, by unfold IoBuf.pre; exact sepConj_comm _ _⟩
    | separate ro =>
      refine ⟨⌜IoBuf.Ok ⟨.separate ro, inp, out, base, x, o, buf, chk⟩⌝ ∗ bytesIn ro inp x, ?_⟩
      unfold IoBuf.pre; ac_rfl
    | overlap => exact absurd rfl hna
  obtain ⟨Y, hY⟩ := hpre
  unfold VecG.iovecsPreAt
  rw [hv]
  rcases rest with _ | ⟨v2, rest⟩
  · cases g.in2Inside
    · refine ⟨iovecsPre [v0] ∗ ⌜v1.o.length = v1.x.length ∧ v1.chk = v1.x.length⌝ ∗ Y, ?_⟩
      simp only [Bool.false_eq_true, if_false]
      show iovecsPre [v0, v1] = _
      simp only [iovecsPre, List.map_cons, List.map_nil, sepAll]
      rw [hY]; ac_rfl
    · refine ⟨iovecsPre [v0] ∗ ⌜v1.o.length = v1.x.length ∧ v1.chk = v1.x.length ∧
        (∃ ro, v1.mode = .separate ro) ∧ ReadInside s0 v1.inp v1.x (outRegions [v0])⌝, ?_⟩
      simp only [if_true]
      ac_rfl
  · refine ⟨(⌜v0.o.length = v0.x.length ∧ v0.chk = v0.x.length⌝ ∗ v0.pre) ∗
      ⌜v1.o.length = v1.x.length ∧ v1.chk = v1.x.length⌝ ∗ Y ∗ sepAll ((v2 :: rest).map fun v =>
      ⌜v.o.length = v.x.length ∧ v.chk = v.x.length⌝ ∗ v.pre), ?_⟩
    show iovecsPre (v0 :: v1 :: v2 :: rest) = _
    simp only [iovecsPre, List.map_cons, sepAll]
    rw [hY]; ac_rfl

theorem sealv_dev
    (hk : internalOk "chacha20_poly1305_seal" (fun _ _ => kernelSealSpec (fr "chacha20_poly1305_seal")))
    (he : internalOkAll "ERR_put_error" (putErrorSpec (fr "ERR_put_error") repC))
    (hc : internalOkAll "CRYPTO_chacha_20" (fun _ _ => chacha20Spec (fr "CRYPTO_chacha_20")))
    (hp : ∃ Rep : PolyRep,
      internalOkAll "CRYPTO_poly1305_init" (fun _ _ => polyInitSpec 0 Rep) ∧
      internalOkAll "CRYPTO_poly1305_update" (fun _ _ => polyUpdateSpec (fr "CRYPTO_poly1305_update") Rep) ∧
      internalOkAll "CRYPTO_poly1305_finish" (fun _ _ => polyFinishSpec (fr "CRYPTO_poly1305_finish") Rep))
    (hl : internalOkAll "CRYPTO_chacha_20" (fun _ _ => ChachaPoly2GlueGap.lentSpec (fr "CRYPTO_chacha_20"))) :
    internalOk glueSealvSym (gSealvSpec (fr "chacha20_poly1305_sealv") repC) := by
  refine internalOk_of 0xe8 (by decide +kernel) (by decide +kernel)
    (codeOk_of' fun cpu env ex x R s0 hent hw => ?_)
  obtain ⟨hE, hpc, hrun, hpre, hal, hCL⟩ := hent
  obtain ⟨key, roK, tl, g⟩ := x
  have hP := placeable hE
  simp only [gSealvSpec, Spec.allowOomWhen, fr_sealv] at hpre hw
  obtain ⟨hφ, hpre⟩ := sat_pure_sep.mp (sat_left hpre)
  obtain ⟨av, hpre⟩ := ex_mid hpre
  obtain ⟨d, hd, hsp1, hal1⟩ := align64 s0.sp hal
  have hna := hφ.2.2.2.1
  have hRng : SRngs env g s0 := by
    obtain ⟨F0, hL⟩ := wr hw
    obtain ⟨F1, h1⟩ := wl hw
    obtain ⟨F2, h2⟩ := wr h1
    obtain ⟨F3, h3⟩ := wr h2
    obtain ⟨F4, h4⟩ := wl h3
    obtain ⟨av', h4⟩ := within_exists h4
    obtain ⟨F5, h5⟩ := wr h4
    obtain ⟨F7, h7⟩ := wr h3
    obtain ⟨F8, hI⟩ := wl h7
    obtain ⟨F9, h9⟩ := wr h7
    obtain ⟨F10, hA⟩ := wl h9
    obtain ⟨F11, h11⟩ := wr h9
    obtain ⟨F15, hT⟩ := wl h11
    obtain ⟨F12, h12⟩ := wr h11
    obtain ⟨F13, h13⟩ := wr h12
    obtain ⟨F14, h14⟩ := wr h13
    obtain ⟨F16, hF⟩ := wr h14
    refine ⟨rng_memRegion hF (by norm_num), ?_, ?_, ?_, ?_, fun hn => rng_bytes hT hn, bnd_lent hL, ?_⟩
    · intro hn
      unfold arraysPre at h5
      obtain ⟨F6, h6⟩ := wl h5
      have := rng_bytesIn h6 (by rw [chunk_length _ 24 iovecBytes_length]; omega)
      rwa [chunk_length _ 24 iovecBytes_length] at this
    · intro v hv
      obtain ⟨rest, hvr⟩ : ∃ rest, g.vs = v :: rest := by
        rcases h : g.vs with _ | ⟨w, rest⟩
        · rw [h] at hv; cases hv
        · rw [h] at hv; obtain rfl : w = v := by simpa using hv
          exact ⟨rest, rfl⟩
      obtain ⟨X, hX⟩ := iovAt_first g s0 hvr
      rw [hX] at hI
      obtain ⟨F6, h6⟩ := wl hI
      simp only [iovecsPre, List.map_cons, List.map_nil, sepAll] at h6
      obtain ⟨F7, h7⟩ := wr h6
      exact rng_iov (hna v (by rw [hvr]; simp)) h7
    · intro v hv hn
      obtain ⟨v0, rest, hvr⟩ : ∃ v0 rest, g.vs = v0 :: v :: rest := by
        rcases h : g.vs with _ | ⟨w0, _ | ⟨w1, rest⟩⟩
        · rw [h] at hv; cases hv
        · rw [h] at hv; cases hv
        · rw [h] at hv; obtain rfl : w1 = v := by simpa using hv
          exact ⟨w0, rest, rfl⟩
      obtain ⟨X, hX⟩ := iovAt_second g s0 hvr (hna v (by rw [hvr]; simp))
      rw [hX] at hI
      obtain ⟨F6, h6⟩ := wl hI
      exact rng_bytes h6 hn
    · intro a ha ro hro hn
      rw [ha] at hA
      simp only [aadPre, List.map_cons, List.map_nil, sepAll, hro, argPre] at hA
      exact rng_bytesIn hA hn
    · unfold arraysPre at h5
      obtain ⟨F6, h6⟩ := wr h5
      rcases Nat.eq_zero_or_pos g.as.length with h0 | h0
      · rw [h0]; norm_num
      · have := rng_bytesIn h6 (by rw [chunk_length _ 16 ivecBytes_length]; omega)
        rw [chunk_length _ 16 ivecBytes_length] at this
        unfold UserSpace.Range at this
        omega
  have hav : s0.mem.read64 s0.sp = av := by
    have h1 := sat_left (sat_left (sat_right hpre))
    have := (wordsAt_read h1 0 (by simp)).1
    simpa using this
  have hrd : ∀ v, g.vs.head? = some v → Readable s0.mem v.out v.o := by
    intro v hv
    obtain ⟨rest, hvr⟩ : ∃ rest, g.vs = v :: rest := by
      rcases h : g.vs with _ | ⟨w, rest⟩
      · rw [h] at hv; cases hv
      · rw [h] at hv; obtain rfl : w = v := by simpa using hv
        exact ⟨rest, rfl⟩
    have h1 := sat_left (sat_right (sat_right hpre))
    obtain ⟨X, hX⟩ := iovAt_first g s0 hvr
    rw [hX] at h1
    exact rd_iov (hna v (by rw [hvr]; simp)) (sat_left h1)
  have hrdT : Readable s0.mem (s0.readReg64 .x3) g.tagBuf := by
    have h1 := sat_left (sat_right (sat_right (sat_right (sat_right hpre))))
    exact readable_of_rw h1
  have hfr : frame s0 5264 = memRegion (s0.sp - BitVec.ofNat 64 5264) 5264 := rfl
  rw [hfr, sframe_eq s0.sp (sp1Of s0.sp) d hd hsp1] at hpre
  have hm0 : s0.mem ⊨ memRegion (s0.sp + 0xffffffffffffffa0#64) 96 ∗ SRest env key roK tl g R s0 av d :=
    Satisfies.of_eq hpre (by unfold SRest SBody; ac_rfl)
  have hR : Run cpu env.pl ex (mkS s0 (env.pl.base + BitVec.ofNat 64 0xe8) s0.regs.regs s0.sp s0.pstate
      s0.mem s0.vregs.regs) (SGoal cpu env (key, roK, tl, g) R s0) :=
    sprologue hP hrun hal hm0 fun r m hfp hr hm =>
      sbody ⟨hk, he, hc, hl, hp⟩ ⟨hE, hrun, hal, hd, hsp1, hal1, hφ, hRng, hav, hrd, hrdT⟩ hfp hr hm
  have e : mkS s0 (env.pl.base + BitVec.ofNat 64 0xe8) s0.regs.regs s0.sp s0.pstate s0.mem
      s0.vregs.regs = s0 := by
    rw [show env.pl.base + BitVec.ofNat 64 0xe8 = s0.pc from hpc.symm]; rfl
  rw [e] at hR
  exact hR hCL

end ChachaPoly2GlueSeal

end
end

section
section
/-! # A judgment split on a pure fact about the ghost and the entry state (q750)

`internalOk name spec` follows, at each entry, from `internalOk` of `spec` with `⌜φ x s0⌝` added to its
precondition when `φ x s0` holds: the outcome of a run depends only on the post, panic, exit and
out-of-memory fields, which the added fact leaves unchanged. Used for `chacha20_poly1305_sealv` with
`φ` = the nonce meets the second input (`NMeets`), the one shape the sibling contracts cannot take. -/

set_option autoImplicit false

namespace ChachaPoly2GlueSeal

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

/-- `spec` with the pure fact `φ x s0` added to its precondition. -/
def preWith {α : Type} (φ : α → State → Prop) (spec : V2.Cpu → LibEnv → Spec α) :
    V2.Cpu → LibEnv → Spec α :=
  fun cpu env => { spec cpu env with pre := fun x s0 => ⌜φ x s0⌝ ∗ (spec cpu env).pre x s0 }

theorem pure_true_sep {φ : Prop} (h : φ) (X : SepProp) : (⌜φ⌝ ∗ X) = X := by
  have e : (⌜φ⌝ : SepProp) = emp := by
    unfold SepProp.pure emp
    congr 1
    funext hh
    exact propext ⟨fun h' => h'.1, fun h' => ⟨h', h⟩⟩
  rw [e, emp_sepConj]

end ChachaPoly2GlueSeal

end
end

section
section
/-! # The leaf `internalOk_chacha20_poly1305_sealv_v2_nonce_overlaps_in2` (q755)

The glue's contract with one more pure fact in its precondition follows from the contract itself: a pure fact
added to a precondition only narrows the entries, and the outcome fields are unchanged. -/

set_option autoImplicit false

namespace ChachaPoly2GlueSeal

open Arm64 Arm64.Obj ChachaPoly2Fw ChachaPolyBoringssl ChachaPolyBoringsslV2

/-- `internalOk` survives adding a pure fact to the precondition. -/
theorem preWith_of {α : Type} {name : String} {spec : V2.Cpu → LibEnv → Spec α} (φ : α → State → Prop)
    (h : internalOk name spec) : internalOk name (preWith φ spec) := by
  refine ⟨h.1, fun cpu env ex hE => ?_⟩
  intro x R s0 hpc hrun hpre hal hCL
  have hφ : φ x s0 := by
    have h1 : s0.mem ⊨ (⌜φ x s0⌝ ∗ (spec cpu env).pre x s0 ∗ roData env.pl ∗ weakGot env.pl) ∗ R := by
      refine sat_sep_mono hpre ?_
      intro hh hp
      have := hp.1
      simp only [withData, preWith] at this
      rwa [sepConj_assoc] at this
    rw [sepConj_assoc, sat_pure_sep] at h1
    exact h1.1
  have hpre' : s0.mem ⊨ (UserSpace.Spec.within (withData env.pl (spec cpu env))).pre x s0 ∗ R := by
    simp only [UserSpace.Spec.within, withData, preWith] at hpre ⊢
    rw [sepConj_assoc, pure_true_sep hφ] at hpre
    exact hpre
  exact h.2 cpu env ex hE x R s0 hpc hrun hpre' hal hCL

end ChachaPoly2GlueSeal

end
end

section
section
set_option autoImplicit false

open ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem ChachaPolyBoringssl.internalOk_chacha20_poly1305_sealv_v2_nonce_overlaps_in2_dev :
    internalOk glueSealvSym (fun cpu env =>
      let S := gSealvSpec (fr "chacha20_poly1305_sealv") repC cpu env
      { S with
        pre := fun x s0 =>
          let g := x.2.2.2
          ⌜∃ w0 w1, g.vs = [w0, w1] ∧ g.in2Inside = true ∧ g.nonceAt = .inside ∧
            ∃ i t, i < g.nonce.length ∧ t < w1.x.length ∧
              s0.readReg64 .x6 + BitVec.ofNat 64 i = w1.inp + BitVec.ofNat 64 t⌝ ∗ S.pre x s0 }) :=
  ChachaPoly2GlueSeal.preWith_of (spec := gSealvSpec (fr "chacha20_poly1305_sealv") repC)
    (fun x s0 => ChachaPoly2GlueSeal.NMeets x.2.2.2 s0)
    (ChachaPoly2GlueSeal.sealv_dev ChachaPolyBoringssl.internalOk_chacha20_poly1305_seal_v2
      ChachaPolyBoringssl.internalOkAll_ERR_put_error_v2
      ChachaPolyBoringssl.internalOkAll_CRYPTO_chacha_20_v2
      ChachaPolyBoringssl.exists_polyRep_internalOkAll_CRYPTO_poly1305_v2
      ChachaPolyBoringssl.internalOkAll_CRYPTO_chacha_20_v2_nonce_lent)

end
end

section
open ChachaPolyBoringssl

open ChachaPolyBoringsslV2

theorem solution :
    internalOk glueSealvSym (fun cpu env =>
      let S := gSealvSpec (fr "chacha20_poly1305_sealv") repC cpu env
      { S with
        pre := fun x s0 =>
          let g := x.2.2.2
          ⌜∃ w0 w1, g.vs = [w0, w1] ∧ g.in2Inside = true ∧ g.nonceAt = .inside ∧
            ∃ i t, i < g.nonce.length ∧ t < w1.x.length ∧
              s0.readReg64 .x6 + BitVec.ofNat 64 i = w1.inp + BitVec.ofNat 64 t⌝ ∗ S.pre x s0 }) := by
  apply ChachaPolyBoringssl.internalOk_chacha20_poly1305_sealv_v2_nonce_overlaps_in2_dev <;> assumption

end
