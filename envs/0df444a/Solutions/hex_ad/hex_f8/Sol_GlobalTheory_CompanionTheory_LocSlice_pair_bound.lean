-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocSlice.pair_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:45:41.102913+00:00
-- url     : https://prove2.me/submissions/e1e4460a-5844-43a7-ab2a-62db9e676e2c

import Mathlib
import Definitions.hex_83.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_InterpolationL2Bound
import Definitions.hex_4e.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SetLIntegralLeMulFundamentalDomainDiff
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_10.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralCompactLe
import Theorems.hex_ed.hex_26.Thm_GlobalTheory_CompanionTheory_LocSlice_lintegral_compact_le
import Theorems.hex_b7.hex_b1.Thm_Formalism_FrobeniusOrbits_Decomp_restrict_smul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E.E3
open scoped ENNReal GlobalTheory.CuspRep.CuspidalL2GL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocSlice
namespace GlobalTheory.CompanionTheory.LocSlice
theorem _root_.solution {X Y : Type} [Group X] [Group Y] [TopologicalSpace X] [TopologicalSpace Y]
    [IsTopologicalGroup X] [IsTopologicalGroup Y] [T2Space X] [T2Space Y]
    [LocallyCompactSpace X] [LocallyCompactSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] (μ₁ : Measure X) (μ₂ : Measure Y)
    [μ₁.IsHaarMeasure] [μ₂.IsHaarMeasure] (m : MeasurableSpace (X × Y)) (e : Prod.instMeasurableSpace = m)
    (Γ : Subgroup (X × Y)) [Countable Γ] (μ : @Measure (X × Y) m)
    (hL : @Measure.IsMulLeftInvariant _ m _ μ) (hO : @Measure.IsOpenPosMeasure _ _ m μ)
    (hLF : @IsLocallyFiniteMeasure _ m _ μ) (Fd : Set (X × Y))
    (hF : @IsFundamentalDomain Γ (X × Y) _ _ m Fd μ) (f : X × Y → ℂ) (hf : Continuous f)
    (hinv : ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x) (w : X × Y → ℝ) (K : ℕ) (hw1 : ∀ x, 1 ≤ w x) :
    ∃ c : NNReal, ∀ (A : Set X) (B : Set Y) (W : ℝ) (N : ℕ), IsCompact A → IsCompact B →
      (∀ γ ∈ Γ, ∀ p ∈ A ×ˢ B, w (γ * p) ≤ W) →
      (∀ x, {γ : Γ | (γ : X × Y) * x ∈ A ×ˢ B}.encard ≤ N) →
      (∫⁻ x in A, ∫⁻ y in B, ‖f (x, y)‖ₑ ^ 2 ∂μ₂ ∂μ₁ ≤ c * (N * (ENNReal.ofReal (W ^ (2 * K)) *
        @lintegral _ m (@Measure.restrict _ m μ Fd)
          fun x => ENNReal.ofReal (w x ^ (-(2 * K : ℤ))) * ‖f x‖ₑ ^ 2))) ∧
      (∫⁻ y in B, ∫⁻ x in A, ‖f (x, y)‖ₑ ^ 2 ∂μ₁ ∂μ₂ ≤ c * (N * (ENNReal.ofReal (W ^ (2 * K)) *
        @lintegral _ m (@Measure.restrict _ m μ Fd)
          fun x => ENNReal.ofReal (w x ^ (-(2 * K : ℤ))) * ‖f x‖ₑ ^ 2))) := by
  subst e
  haveI : SigmaFinite μ₁ := sigmaFinite_of_locallyFinite
  haveI : SigmaFinite μ₂ := sigmaFinite_of_locallyFinite
  haveI := hL
  haveI := hO
  haveI := hLF
  haveI : μ.IsHaarMeasure := {}
  obtain ⟨c, hc⟩ : ∃ c : NNReal, μ₁.prod μ₂ = c • μ := ⟨_, Measure.isMulLeftInvariant_eq_smul _ _⟩
  refine ⟨c, fun A B W N hA hB hw hN => ?_⟩
  have hmeas : Measurable fun p : X × Y => ‖f p‖ₑ ^ 2 := hf.measurable.enorm.pow_const 2
  have h1 : ∫⁻ x in A, ∫⁻ y in B, ‖f (x, y)‖ₑ ^ 2 ∂μ₂ ∂μ₁ =
      c * ∫⁻ p in A ×ˢ B, ‖f p‖ₑ ^ 2 ∂μ := by
    have e1 : ∫⁻ x in A, ∫⁻ y in B, ‖f (x, y)‖ₑ ^ 2 ∂μ₂ ∂μ₁ =
        ∫⁻ p in A ×ˢ B, ‖f p‖ₑ ^ 2 ∂(μ₁.prod μ₂) := by
      rw [← Measure.prod_restrict, lintegral_prod _ hmeas.aemeasurable]
    rw [e1, hc, Measure.restrict_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
  have h2 := lintegral_compact_le Γ μ Fd (A ×ˢ B) hF (hA.prod hB) f hf hinv w W K hw1 hw N hN
  have h3 : ∫⁻ x in A, ∫⁻ y in B, ‖f (x, y)‖ₑ ^ 2 ∂μ₂ ∂μ₁ ≤ c * (N * (ENNReal.ofReal (W ^ (2 * K)) *
      ∫⁻ x in Fd, ENNReal.ofReal (w x ^ (-(2 * K : ℤ))) * ‖f x‖ₑ ^ 2 ∂μ)) := by
    rw [h1]; gcongr
  refine ⟨h3, ?_⟩
  have h4 : ∫⁻ y in B, ∫⁻ x in A, ‖f (x, y)‖ₑ ^ 2 ∂μ₁ ∂μ₂ = ∫⁻ x in A, ∫⁻ y in B, ‖f (x, y)‖ₑ ^ 2 ∂μ₂ ∂μ₁ :=
    (lintegral_lintegral_swap (f := fun x y => ‖f (x, y)‖ₑ ^ 2) hmeas.aemeasurable).symm
  rw [h4]
  exact h3
end GlobalTheory.CompanionTheory.LocSlice
