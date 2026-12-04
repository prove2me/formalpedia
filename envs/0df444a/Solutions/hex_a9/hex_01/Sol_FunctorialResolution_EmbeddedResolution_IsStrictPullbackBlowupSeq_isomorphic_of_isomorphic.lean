-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.IsStrictPullbackBlowupSeq.isomorphic_of_isomorphic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:46:11.284607+00:00
-- url     : https://prove2.me/submissions/6f2a598d-0f6f-45ca-aa16-b6219eb1388b

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_9b.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceBasic
import Definitions.hex_f1.hex_d5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_IdealSheafFlatComapInjective
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_9f.hex_19.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_BlowupSequenceFlatDescent
import Theorems.hex_aa.hex_3a.Thm_FunctorialResolution_EmbeddedResolution_flat_and_surjective_of_isPullback_blowupMorphism
import Theorems.hex_f4.hex_a0.Thm_FunctorialResolution_EmbeddedResolution_comp_isoObjZero_trans_symm_eq
import Theorems.hex_76.hex_4a.Thm_FunctorialResolution_EmbeddedResolution_CompatibleBaseIsoAt_center_comap_eq
import Theorems.hex_9f.hex_3d.Thm_FunctorialResolution_EmbeddedResolution_CompatibleBaseIsoAt_exists_iso_succ_blowupMorphism_comm
import Theorems.hex_31.hex_fc.Thm_FunctorialResolution_EmbeddedResolution_CompatibleBaseIsoAt_blowupMorphism_square_comm
import Theorems.hex_95.hex_14.Thm_FunctorialResolution_Blowup_IsBlowupAlongIdealSheaf_hom_ext_of_comp_eq
import Theorems.hex_e4.hex_c9.Thm_FunctorialResolution_Blowup_reesDegreeZeroEquiv_apply
import Theorems.hex_52.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_isBlowupAlongIdealSheaf_blowupMorphism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] FunctorialResolution.Blowup.reesDegreeZeroEquiv_apply


section
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
variable {W Y : Scheme.{u}}
private theorem isoFamilyOfZero_zero {A B : ℕ → Scheme.{u}} (x : A 0 ≅ B 0) {hi : (0 : ℕ) ≤ 0} :
    isoFamilyOfZero x 0 hi = x := rfl
private theorem extendIsoFamilySucc_of_le {A B : ℕ → Scheme.{u}} (N : ℕ)
    (e : ∀ i : ℕ, i ≤ N → (A i ≅ B i)) (x : A (N + 1) ≅ B (N + 1)) {i : ℕ} {hi : i ≤ N + 1}
    (h : i ≤ N) : extendIsoFamilySucc N e x i hi = e i h := dif_pos h
private theorem extendIsoFamilySucc_self {A B : ℕ → Scheme.{u}} (N : ℕ)
    (e : ∀ i : ℕ, i ≤ N → (A i ≅ B i)) (x : A (N + 1) ≅ B (N + 1)) {hi : N + 1 ≤ N + 1} :
    extendIsoFamilySucc N e x (N + 1) hi = x := dif_neg (Nat.not_succ_le_self N)
private theorem exists_compatible_isos_of_le {g : W ⟶ Y} {t₁ t₂ : SequenceOfBlowups W} {s₁ s₂ : SequenceOfBlowups Y} {L : ℕ}
    {γ₁ : ∀ i : ℕ, i ≤ L → (t₁.schemeAt i ⟶ s₁.schemeAt i)}
    {γ₂ : ∀ i : ℕ, i ≤ L → (t₂.schemeAt i ⟶ s₂.schemeAt i)}
    {φ : ∀ i : ℕ, i ≤ L → (t₁.schemeAt i ≅ t₂.schemeAt i)}
    (hd : BlowupDescentData g t₁ t₂ s₁ s₂ L γ₁ γ₂ φ) (N : ℕ) :
    ∀ hN : N ≤ L, ∃ e : ∀ i : ℕ, i ≤ N → (s₁.schemeAt i ≅ s₂.schemeAt i),
      ((e 0 (Nat.zero_le _)).hom ≫ s₂.isoZero.hom = s₁.isoZero.hom) ∧
      (∀ i : ℕ, ∀ hi : i < N,
        (e (i + 1) hi).hom ≫ s₂.transitionMapSucc i = s₁.transitionMapSucc i ≫ (e i hi.le).hom) ∧
      (∀ i : ℕ, ∀ hi : i ≤ N,
        γ₁ i (hi.trans hN) ≫ (e i hi).hom
          = (φ i (hi.trans hN)).hom ≫ γ₂ i (hi.trans hN)) := by
  induction N with
  | zero =>
    intro hN
    refine ⟨isoFamilyOfZero (A := fun i : ℕ => s₁.schemeAt i) (B := fun i : ℕ => s₂.schemeAt i)
      (s₁.isoZero ≪≫ s₂.isoZero.symm), ?_, ?_, ?_⟩
    · rw [isoFamilyOfZero_zero]
      simp
    · intro i hi
      exact absurd hi (Nat.not_lt_zero i)
    · intro i hi
      obtain rfl : i = 0 := Nat.le_zero.mp hi
      rw [isoFamilyOfZero_zero]
      exact comp_isoObjZero_trans_symm_eq hd (hi.trans hN)
  | succ N ih =>
    intro hN
    have hNlt : N < L := hN
    obtain ⟨e, h0, hsqe, hc⟩ := ih hNlt.le
    have hstN : γ₁ N hNlt.le ≫ (e N (Nat.le_refl N)).hom
        = (φ N hNlt.le).hom ≫ γ₂ N hNlt.le := hc N (Nat.le_refl N)
    let st : CompatibleBaseIsoAt t₁ t₂ s₁ s₂ L γ₁ γ₂ φ N :=
      { iso := e N (Nat.le_refl N)
        compat := fun _ => hstN }
    obtain ⟨x, hx⟩ := CompatibleBaseIsoAt.exists_iso_succ_blowupMorphism_comm hd hNlt st
    have hxsq : x.hom ≫ s₂.transitionMapSucc N = s₁.transitionMapSucc N ≫ (e N (Nat.le_refl N)).hom :=
      CompatibleBaseIsoAt.blowupMorphism_square_comm st x hx
    refine ⟨extendIsoFamilySucc (A := fun i : ℕ => s₁.schemeAt i) (B := fun i : ℕ => s₂.schemeAt i) N e x,
      ?_, ?_, ?_⟩
    · rw [extendIsoFamilySucc_of_le N e x (Nat.zero_le N)]
      exact h0
    · intro i hi
      rcases Nat.lt_or_ge i N with h | h
      · rw [extendIsoFamilySucc_of_le N e x (Nat.succ_le_of_lt h), extendIsoFamilySucc_of_le N e x h.le]
        exact hsqe i h
      · obtain rfl : i = N := Nat.le_antisymm (Nat.lt_succ_iff.mp hi) h
        rw [extendIsoFamilySucc_self, extendIsoFamilySucc_of_le _ _ _ (Nat.le_refl _)]
        exact hxsq
    · intro i hi
      rcases Nat.lt_or_ge i (N + 1) with h | h
      · have hiN : i ≤ N := Nat.lt_succ_iff.mp h
        rw [extendIsoFamilySucc_of_le N e x hiN]
        exact hc i hiN
      · obtain rfl : i = N + 1 := Nat.le_antisymm hi h
        rw [extendIsoFamilySucc_self]
        have ha : (γ₁ (N + 1) hNlt ≫ x.hom) ≫ s₂.transitionMapSucc N
            = t₁.transitionMapSucc N ≫ (φ N hNlt.le).hom ≫ γ₂ N hNlt.le := by
          rw [Category.assoc, hxsq, ← Category.assoc, (hd.pullback_γ₁ N hNlt).w,
            Category.assoc, hstN]
        have hb : ((φ (N + 1) hNlt).hom ≫ γ₂ (N + 1) hNlt) ≫ s₂.transitionMapSucc N
            = t₁.transitionMapSucc N ≫ (φ N hNlt.le).hom ≫ γ₂ N hNlt.le := by
          rw [Category.assoc, (hd.pullback_γ₂ N hNlt).w, ← Category.assoc,
            hd.step_φ N hNlt, Category.assoc]
        have hide : (s₂.center N).comap
            (t₁.transitionMapSucc N ≫ (φ N hNlt.le).hom ≫ γ₂ N hNlt.le)
            = (t₁.center N).comap (t₁.transitionMapSucc N) := by
          rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
            ← hd.center_t₂ N hNlt, hd.center_φ N hNlt]
        have hcart : Blowup.IsLocallyGeneratedByNonZeroDivisor ((s₂.center N).comap
            (t₁.transitionMapSucc N ≫ (φ N hNlt.le).hom ≫ γ₂ N hNlt.le)) := by
          rw [hide]
          exact (hd.isBlowup_t₁ N hNlt).1
        exact (hd.isBlowup_s₂ N hNlt).hom_ext_of_comp_eq hcart ha hb
end FunctorialResolution.EmbeddedResolution
end
end

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
variable {W Y : Scheme.{u}}
namespace FunctorialResolution.EmbeddedResolution
namespace IsStrictPullbackBlowupSeq
theorem _root_.solution {g : W ⟶ Y} [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.Surjective g] {t₁ t₂ : SequenceOfBlowups W} {s₁ s₂ : SequenceOfBlowups Y}
    (h₁ : IsStrictPullbackBlowupSeq g t₁ s₁) (h₂ : IsStrictPullbackBlowupSeq g t₂ s₂)
    (he : t₁.Isomorphic t₂) : s₁.Isomorphic s₂ := by
  obtain ⟨hlen₁, σ₁, hσ₁0, hσ₁sq, hσ₁c⟩ := h₁
  obtain ⟨hlen₂, σ₂, hσ₂0, hσ₂sq, hσ₂c⟩ := h₂
  obtain ⟨hlent, φ, hφ0, hφstep, hφc⟩ := he
  have hfs := flat_and_surjective_of_isPullback_blowupMorphism g t₁ s₁ t₁.length σ₁ hσ₁0 hσ₁sq
  have hd : BlowupDescentData g t₁ t₂ s₁ s₂ t₁.length σ₁
      (fun i hi => σ₂ i (le_of_le_of_eq hi hlent)) φ := by
    refine ⟨fun i hi => s₁.isBlowupAlongIdealSheaf_blowupMorphism i (by omega),
      fun i hi => s₂.isBlowupAlongIdealSheaf_blowupMorphism i (by omega),
      hσ₁c, fun i hi => hσ₂c i (by omega),
      fun i hi => (hfs i hi).1, hσ₁sq, fun i hi => hσ₂sq i (by omega),
      hσ₁0, hσ₂0, fun i hi => (hfs i hi).2,
      fun i hi => t₁.isBlowupAlongIdealSheaf_blowupMorphism i hi, hφc, hφ0, hφstep⟩
  obtain ⟨e, h0, hsqe, hc⟩ := exists_compatible_isos_of_le hd t₁.length (Nat.le_refl _)
  refine ⟨by omega, fun i hi => e i (by omega), h0, ?_, ?_⟩
  · intro i hi
    exact hsqe i (by omega)
  · intro i hi
    have hiT : i < t₁.length := by omega
    exact CompatibleBaseIsoAt.center_comap_eq hd hiT
      { iso := e i hiT.le, compat := fun _ => hc i hiT.le }
end IsStrictPullbackBlowupSeq
end FunctorialResolution.EmbeddedResolution
