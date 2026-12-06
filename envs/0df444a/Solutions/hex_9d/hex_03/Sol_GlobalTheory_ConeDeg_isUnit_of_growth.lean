-- Prove2me | solution 1 for GlobalTheory.ConeDeg.isUnit_of_growth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T22:27:40.891487+00:00
-- url     : https://prove2.me/submissions/d4fd966b-0ae1-4176-9762-dd0881831480

import Mathlib
import Definitions.hex_84.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Multiplier
import Definitions.hex_a3.hex_30.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsAlgebraicIndependentGenericPoint
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjPointIdealMemProjComponentsOfIsProjPureDim
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFormDegreeLeHilbertDegreeEvalNeZero
import Definitions.hex_62.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearSystemHilbertFunctionEqFinrankConePieceStatement
import Definitions.hex_a6.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankGrowthLimsupOfEventuallyPolynomialStatement
import Definitions.hex_5d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChowFormOfHomogeneousPrimeKrullDimStatement
import Definitions.hex_48.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealQuotientHilbertPolyConeIdealEqFieldDegreeStatement
import Definitions.hex_66.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FieldDegreeLeChowFormDegreeAlgebraicPointStatement
import Definitions.hex_61.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormDegreeLeFieldDegreeAlgebraicPointStatement
import Definitions.hex_2b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealQuotientHilbertPolyMapBaseChangeStatement
import Definitions.hex_5d.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimeMapRationalFunctionsGenericLinearFormNotMStatement
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeSaturationGenericHyperplaneSectionStatement
import Definitions.hex_2c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousAndHilbertPolyEqOfPrimeInSaturationStatement
import Definitions.hex_37.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChowFormGenericHyperplaneSectionStatement
import Definitions.hex_47.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConductorNeZeroFiniteTypeCharZeroStatement
import Definitions.hex_41.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLinearSystemConeAlgebraIffCoeffStatement
import Definitions.hex_14.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankGrowthLimsupShiftLeStatement
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroForallComplexPointExtendStatement
import Definitions.hex_b4.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplexPointNormLtOfNotIsUnitStatement
import Definitions.hex_e9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeDegreeGrowthChowFormIntegrality
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_68.hex_f9.Thm_P2M_GlobalTheory_T_exists_complex_point_norm_lt_of_not_isUnit__38ea7e46a2be
import Theorems.hex_6e.hex_8e.Thm_P2M_GlobalTheory_T_exists_ne_zero_forall_complexPoint_extend__162726fcb73a
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConeDeg
open MvPolynomial GlobalTheory.ChowHt GlobalTheory.CompHt GlobalTheory.DegCmp Filter
open scoped ENNReal
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.ConeDeg
theorem _root_.solution {K A B A' : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [IsDomain B] [Algebra K B]
    [Algebra.FiniteType K B] [CommRing A'] [IsDomain A'] [Algebra B A'] [Algebra.FiniteType B A'] (ι : A →+* A')
    (hinj : Function.Injective (algebraMap B A')) (σ : K →+* ℂ) {n k : ℕ} {w : Fin n → A} {s : A} {C : ℝ}
    (h : ∀ φ : A →+* ℂ, φ.comp (algebraMap K A) = σ → ‖φ s‖ ≤ C * (1 + ∑ i, ‖φ (w i)‖) ^ k)
    (w' : Fin n → B) (u : B) (hK : ∀ c, ι (algebraMap K A c) = algebraMap B A' (algebraMap K B c))
    (hw : ∀ i, ι (w i) = algebraMap B A' (w' i)) (hs : ι s * algebraMap B A' u = 1) : IsUnit u := by
  by_contra hu
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  obtain ⟨q, hq, hext⟩ := GlobalTheory.T.exists_ne_zero_forall_complexPoint_extend' B A' hinj
  obtain ⟨M, hM⟩ := GlobalTheory.T.exists_complex_point_norm_lt_of_not_isUnit' K B σ n w' u q hu hq
  obtain ⟨T, hT⟩ : ∃ T, T = |C| * (1 + ∑ _i : Fin n, |M|) ^ k := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  obtain ⟨φ, h1, h2, h3, h4⟩ := hM (1 / (T + 1)) (by positivity)
  obtain ⟨ψ, rfl⟩ := hext φ h2
  have h5 := h (ψ.comp ι) (h1 ▸ RingHom.ext fun c => congrArg ψ (hK c))
  have h6 : ‖ψ (ι s)‖ ≤ T := h5.trans (by
    rw [hT]
    refine mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity) (abs_nonneg C)
    refine add_le_add_right (Finset.sum_le_sum fun i _ => ?_) 1
    rw [RingHom.comp_apply, hw]
    exact (h4 i).trans (le_abs_self M))
  have h8 : ‖ψ (ι s)‖ * ‖ψ (algebraMap B A' u)‖ = 1 := by
    rw [← norm_mul, ← map_mul, hs, map_one, norm_one]
  rw [RingHom.comp_apply, lt_div_iff₀ (by positivity)] at h3
  nlinarith [norm_nonneg (ψ (algebraMap B A' u))]
end GlobalTheory.ConeDeg
