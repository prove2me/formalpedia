-- Prove2me | solution 2 for GlobalTheory.EtaVal.phiC_le_normalized_valuation_local_model_base_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T12:49:10.530702+00:00
-- url     : https://prove2.me/submissions/ff4e2797-f33e-4b43-b105-a016332da737

import Mathlib
import Definitions.hex_7b.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_ExistsSecTie
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_9a.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_DataAtPointN3
import Definitions.hex_0d.hex_b6.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiesOverBaseChange
import Definitions.hex_5d.hex_73.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETPoint
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Definitions.hex_a6.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenOfRangeGenericSubset
import Definitions.hex_8f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_EtaProductRuleValueEqProductFormOfTestRing
import Definitions.hex_a9.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_DegenerationDataAtModelPointOfUniformisationStatement
import Definitions.hex_2e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_FiniteExtensionRamificationEmbeddingStatement
import Definitions.hex_5b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ValuationFormPsiBalancedSymmetricPeriodFormStatement
import Definitions.hex_6f.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_IntegralThetaSectionExistsAndBaseChangeStatement
import Definitions.hex_ad.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_PhiCSmulPullStatement
import Definitions.hex_17.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_CardMulPhiLeValuationProductFormStatement
import Definitions.hex_53.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_LogbNormUniformizerNormalisationStatement
import Definitions.hex_38.hex_43.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_PhiCLeNormalizedValuationProductFormAlgebraic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_16.hex_64.Thm_Formalism_L2_Pj_nval_bc
import Theorems.hex_a4.hex_bc.Thm_Formalism_L2_Pj_nval_of_ne
import Theorems.hex_87.hex_1d.Thm_Formalism_L2_Pj_nval_zero
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_ec.hex_37.Thm_GlobalTheory_EtaForm_etaValAt_evR_of_fromTest
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_d0.hex_be.Thm_GlobalTheory_FramedBaseChange_exists_frMap
import Theorems.hex_e5.hex_26.Thm_GlobalTheory_Frames_FramedBaseChange_exists_frMap
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_91.hex_2f.Thm_GlobalTheory_T_card_mul_phi_le_valuation_productForm
import Theorems.hex_d3.hex_82.Thm_GlobalTheory_T_degeneration_data_at_model_point_of_uniformisation
import Theorems.hex_16.hex_2a.Thm_GlobalTheory_T_exists_injective_intO_embedding_of_norm_lt_one
import Theorems.hex_7b.hex_eb.Thm_GlobalTheory_T_exists_symB_phiC_eq_mul_of_pullback
import Theorems.hex_f2.hex_36.Thm_GlobalTheory_T_integralThetaSection_exists_and_baseChange
import Theorems.hex_90.hex_8b.Thm_GlobalTheory_T_logb_norm_uniformizer_normalisation
import Theorems.hex_b9.hex_d5.Thm_GlobalTheory_T_valuationForm_psi_balanced_symmetric_periodForm
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_db.hex_91.Thm_GlobalTheory_UnifAfterExt_exists_finite_ext_uniformised
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj GlobalTheory.EtaForm GlobalTheory.EtaVal
open Formalism.MainNotions.DIV.Cons (SCF intO)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EtaVal
namespace GlobalTheory.EtaVal
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Geo.Tor.Host E) (Dw : Datum H)
    (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (la : HeightOneSpectrum (𝓞 c.F)) (O : Type) [CommRing O]
    (β₀ : O →+* c.F) (Y : Model Xo c β₀) (hB : PointsOfFlagModel.BaseAt la β₀) (T : CDVR) (io : c.F →+* T.Fr) (e : ℕ)
    (y : IntFr Xo c T io) (C : SCF (Formalism.MainNotions.WeightAlgebra.resCh la)) (Pc : PointsOfFlagModel.PtC Y C) (hO : OverLa la T.V io e)
    (hAlg : T.FinRes) (eF : T.Fr →+* ↥C.S) (heF : eF.comp io = Pc.fK)
    (hle : ∀ a : T.V, ‖eF (algebraMap T.V T.Fr a)‖ ≤ 1)
    (hlt : ∀ a ∈ maximalIdeal T.V, ‖eF (algebraMap T.V T.Fr a)‖ < 1)
    (hy : letI := io.toAlgebra; Pc.y ≫ pullback.fst _ _ = spMap eF ≫ y.1.x)
    (cj : E → E) (hcj : ∀ a, cj a = IsCMField.complexConj E a) :
    ∃ (A : DatAt Y Pc) (bA : Formalism.MainNotions.ModuliIntegralCharts.SymB cj A.Ylat), (∀ a b, (bA : _ →ₗ[ℤ] _ →ₗ[ℤ] ℝ) a b = A.beta a b) ∧
      ∀ (R : ℕ), Odd R → 1 < R → ∀ (J : Type) [Fintype J] (n : ℕ) (cf : J → ℤ)
        (xs : J → Fin n → LatMod Dw (R ^ 4)) (f : Rul Xo c), GlobalTheory.EtaAn.Spans xs → IsEtaRule Xo c R cf xs f →
        ((((Nat.card (LevGrp Dw (R ^ 4)) : ℝ) / (R : ℝ) ^ 4 *
          (Formalism.BasicNotions.eWL c.F la * Formalism.MainNotions.ModuliIntegralCharts.phiC cj bA) : ℝ)) : EReal) ≤ nval T.V e (evI y f) := by
  letI := io.toAlgebra
  obtain ⟨G, ⟨I⟩⟩ := (GlobalTheory.T.integralThetaSection_exists_and_baseChange E H Dw l Xo c).1 T io y
  obtain ⟨T', φ, G', m, hφi, hφf, -, -, U, hU, hUt⟩ :=
    GlobalTheory.UnifAfterExt.exists_finite_ext_uniformised E H Dw l Xo T G I.t' I.m2 y.1.x I.m1 hAlg
  obtain ⟨i, ρ, hρ, hi, hiv, hf⟩ := GlobalTheory.T.exists_injective_intO_embedding_of_norm_lt_one T T' φ hφi hφf
  obtain ⟨f, hfi, hfφ, hfm⟩ := hf _ C eF hle hlt
  obtain ⟨A, e', hA⟩ := GlobalTheory.T.degeneration_data_at_model_point_of_uniformisation E H Dw l Xo c O β₀ Y la hB
    T io e hO y.1.x y.1.s G I y.1.x_over T' φ G' m U hU hUt _ C Pc eF f heF hy hfφ hfm
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible T'.V
  obtain ⟨Q, β, hQ, hQ0, -, hβQ, hβ⟩ := GlobalTheory.T.valuationForm_psi_balanced_symmetric_periodForm E H T'.V G' U ϖ hϖ cj hcj
  have hf1 : ∀ a, ‖((intO ↥C.S).subtype.comp f) a‖ ≤ 1 := fun a => (f a).2
  have hfi' : Function.Injective ((intO ↥C.S).subtype.comp f) :=
    (intO ↥C.S).subtype_injective.comp hfi
  have hO' := hO.bc i hρ hiv
  obtain ⟨hun, hew⟩ := GlobalTheory.T.logb_norm_uniformizer_normalisation c.F la T' (i.comp io) (ρ * e) hO' ϖ hϖ C _ hf1
  set t : ℝ := -Real.logb (Formalism.MainNotions.WeightAlgebra.resCh la) ‖((intO ↥C.S).subtype.comp f) ϖ‖ with ht
  have hρe : (0 : ℝ) < ((ρ * e : ℕ) : ℝ) := by exact_mod_cast hO'.1
  have hew' : (0 : ℝ) < (Formalism.BasicNotions.eWL c.F la : ℝ) := by exact_mod_cast hew
  have ht0 : 0 ≤ t := by
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.1 hneg) (mul_pos hρe hew')
    linarith
  obtain ⟨bA, hbA, hφ⟩ := GlobalTheory.T.exists_symB_phiC_eq_mul_of_pullback E cj A.Ylat U.D.toPre.X e' β t ht0
  refine ⟨A, bA, fun a b => ?_, ?_⟩
  · rw [hbA, hA, hβ _ _ _ hfi' hf1]
  intro R hR hR1 J _ n cf xs g hsp hg
  letI : Algebra c.F T'.Fr := (i.comp io).toAlgebra
  let ψ : T.Fr →ₐ[c.F] T'.Fr := { i with commutes' := fun _ => rfl }
  obtain ⟨y', hy'⟩ := GlobalTheory.FramedBaseChange.exists_frMap GlobalTheory.firstFiveLaws.1 E H Dw l Xo c T.Fr T'.Fr ψ y.1
  obtain ⟨I'⟩ := (GlobalTheory.T.integralThetaSection_exists_and_baseChange E H Dw l Xo c).2 T.V T'.V φ ψ y.1 y' G G' m I hi hy'
  have hval := (GlobalTheory.EtaForm.etaValAt_evR_of_fromTest E H Dw l Xo c R hR J n cf xs g hg T.Fr y.1 y.2.1).2
    T'.Fr ψ y' hy'
  by_cases h0 : evI y g = 0
  · rw [h0, nval_zero]; exact le_top
  have h0' : i (evI y g) ≠ 0 := (map_ne_zero i).2 h0
  have hpt := GlobalTheory.T.card_mul_phi_le_valuation_productForm E H Dw l Xo c T'.V y' G' I' U ϖ hϖ Q hQ hQ0 cj hcj β hβQ R hR hR1 J n cf xs
    (i (evI y g)) hsp hval h0'
  rw [← nval_bc (V' := T'.V) i hρ hiv e, nval_of_ne h0', EReal.coe_le_coe_iff, le_div_iff₀ hρe, hφ]
  refine le_trans (le_of_eq ?_) hpt
  calc _ = (Nat.card (LevGrp Dw (R ^ 4)) : ℝ) / (R : ℝ) ^ 4 * Formalism.MainNotions.ModuliIntegralCharts.phiC cj β *
        (t * (((ρ * e : ℕ) : ℝ) * Formalism.BasicNotions.eWL c.F la)) := by ring
    _ = _ := by rw [hun, _root_.mul_one]
end GlobalTheory.EtaVal
