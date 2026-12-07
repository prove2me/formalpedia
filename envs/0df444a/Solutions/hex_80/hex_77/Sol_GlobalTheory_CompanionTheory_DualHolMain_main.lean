-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DualHolMain.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:45:49.10109+00:00
-- url     : https://prove2.me/submissions/e31ec706-b84e-4707-8d72-9d3f365d34cc

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_89.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalRankinSelbergBasicFacts
import Definitions.hex_8a.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnZetaGL3GL2DualStatement
import Definitions.hex_01.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalEquationGenericStatement
import Definitions.hex_47.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerInducedOfFunctionalEquationStatement
import Definitions.hex_95.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL3LiftedWhittakerStatement
import Definitions.hex_cc.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2OfInducedStatement
import Definitions.hex_bd.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactWhittakerEqGodementLocalStatement
import Definitions.hex_f9.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2QuadraticWhittakerStatement
import Definitions.hex_02.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NontrivialGaloisPlaceDegreeTwoStatement
import Definitions.hex_cf.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HolomorphyGlobal
import Theorems.hex_b6.hex_fb.Thm_GlobalTheory_CompanionTheory_DualHolMain_isStd_inv
import Theorems.hex_ff.hex_3b.Thm_GlobalTheory_CompanionTheory_DualHolMain_isUnit1_cAt
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_89.hex_6b.Thm_GlobalTheory_CompanionTheory_DualHol_TemperedBoundGL2_span
import Theorems.hex_e8.hex_10.Thm_GlobalTheory_CompanionTheory_RankinQ_isStd_local
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_5b.hex_5d.Thm_GlobalTheory_T_compact_whittaker_eq_godement_local
import Theorems.hex_25.hex_0f.Thm_GlobalTheory_T_differentiableOn_zetaGL3GL2_dual
import Theorems.hex_5e.hex_cb.Thm_GlobalTheory_T_functional_equation_generic
import Theorems.hex_3a.hex_80.Thm_GlobalTheory_T_nontrivial_galois_place_degree_two
import Theorems.hex_8e.hex_38.Thm_GlobalTheory_T_temperedBoundGL2_of_induced
import Theorems.hex_9d.hex_f3.Thm_GlobalTheory_T_temperedBoundGL2_quadratic_whittaker
import Theorems.hex_af.hex_ae.Thm_GlobalTheory_T_temperedBoundGL3_lifted_whittaker
import Theorems.hex_bf.hex_3f.Thm_GlobalTheory_T_whittaker_induced_of_functional_equation
import Theorems.hex_ac.hex_50.Thm_GroundTheory_Automorphic_FourierWhittaker_IsLastRowUnit_inv
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
import Theorems.hex_c7.hex_a7.Thm_GroundTheory_Automorphic_GodementSection_continuous_localChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GodementSection.coe_localChar



set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DualHolMain
namespace GlobalTheory.CompanionTheory.DualHolMain
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K], Ad3.K.QuadraticBaseChangeGL3.HOLV K := by
  intro K _ _ hK D c v W hW Wt e hT
  have hψ : IsStd (GP.psiF v) := GlobalTheory.CompanionTheory.RankinQ.isStd_local v
  have hν := D.unit v
  have hνi : IsUnit1 (D.ν v)⁻¹ := ⟨hν.1.inv, fun x => by
    rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, norm_inv, hν.2, inv_one]⟩
  have hV := GlobalTheory.T.whittaker_induced_of_functional_equation GlobalTheory.T.functional_equation_generic (Qv v) (GP.psiF v) hψ (D.ν v) (D.ν v)⁻¹ hν hνi
  have h3 : TemperedBoundGL3 W := by
    refine TemperedBoundGL3.span ?_ hW
    rintro _ ⟨W', hW', Φ, hΦ, rfl⟩
    exact GlobalTheory.T.temperedBoundGL3_lifted_whittaker _ _ (D.ν v) _ _ ⟨hψ, hν, ⟨_, hV, hW'⟩, hΦ⟩
  have h2 : TemperedBoundGL2 Wt := by
    rcases hT with ⟨w₁, w₂, i₁, i₂, -, hm, -⟩ | ⟨w, i, -, σ, η, hσ, -, hm, -⟩
    · have hχ := isStd_inv _ _ hψ
      have u₁ := isUnit1_cAt c v w₁
      have u₂ := isUnit1_cAt c v w₂
      have hV' := GlobalTheory.T.whittaker_induced_of_functional_equation GlobalTheory.T.functional_equation_generic (Qv v) (GP.psiF v)⁻¹ hχ _ _ u₂ u₁
      refine TemperedBoundGL2.span ?_ hm
      rintro _ ⟨Φ, h1, h2, h₀, rfl⟩
      obtain ⟨φ, hφ, e⟩ := GlobalTheory.T.compact_whittaker_eq_godement_local _ _ hχ _ _ u₁ u₂ Φ h1 h2
      rw [e]
      exact GlobalTheory.T.temperedBoundGL2_of_induced _ _ _ _ _ u₂ u₁ hV' _ (hV'.stable _ (Submodule.subset_span ⟨φ, hφ, rfl⟩) h₀)
    · refine TemperedBoundGL2.span ?_ hm
      rintro _ ⟨Φ, hΦ, h₀, rfl⟩
      have hc : IsUnit1 (localChar c w) := ⟨GroundTheory.Automorphic.GodementSection.continuous_localChar c w, fun x => by
        rw [GroundTheory.Automorphic.GodementSection.coe_localChar]; exact Circle.norm_coe _⟩
      have hχ := isStd_inv _ _ hψ
      exact GlobalTheory.T.temperedBoundGL2_quadratic_whittaker _ _ hχ.1 hχ.2.1 _ (GlobalTheory.T.nontrivial_galois_place_degree_two K hK v w i σ hσ)
        (continuous_adicCompletionMap v w) σ hσ _ _ hc Φ hΦ h₀
  exact GlobalTheory.T.differentiableOn_zetaGL3GL2_dual _ _ _ _ h3 h2
end GlobalTheory.CompanionTheory.DualHolMain
