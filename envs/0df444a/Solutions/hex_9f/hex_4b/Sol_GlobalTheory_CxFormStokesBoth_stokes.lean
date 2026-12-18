-- Prove2me | solution 1 for GlobalTheory.CxFormStokesBoth.stokes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T10:40:25.260074+00:00
-- url     : https://prove2.me/submissions/b4751d3e-0216-4eb1-95a8-4a8a2790726a

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
import Definitions.hex_e3.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSmoothPartitionUnityHolAtlasStatement
import Definitions.hex_8a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIntegralFinSumCompactStatement
import Definitions.hex_38.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDelChartSupportedMulFormEqZeroStatement
import Definitions.hex_ef.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasDelFinsetSumStatement
import Definitions.hex_ef.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDbarCutoffMulFormEqZeroLocalStokesStatement
import Definitions.hex_bb.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDelDbarZero
import Theorems.hex_65.hex_6c.Thm_GlobalTheory_CxFormStokesBoth_eq_sum_fn_mul
import Theorems.hex_77.hex_0d.Thm_GlobalTheory_CxFormStokesBoth_dbar_sum
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_89.hex_1c.Thm_GlobalTheory_CxForm_HolAtlas_isForm_fn
import Theorems.hex_68.hex_d2.Thm_GlobalTheory_IntegralCombination_sum_eq_zero
import Theorems.hex_f8.hex_67.Thm_GlobalTheory_PeriodSymm_dbar_sum
import Theorems.hex_5b.hex_06.Thm_GlobalTheory_T_exists_finite_smooth_partition_unity_holAtlas
import Theorems.hex_21.hex_c4.Thm_GlobalTheory_T_holAtlas_del_finset_sum
import Theorems.hex_5f.hex_4e.Thm_GlobalTheory_T_holAtlas_integral_fin_sum_compact
import Theorems.hex_13.hex_15.Thm_GlobalTheory_T_integral_dbar_cutoff_mul_form_eq_zero_local_stokes
import Theorems.hex_17.hex_3e.Thm_GlobalTheory_T_integral_del_chartSupported_mul_form_eq_zero
import Theorems.hex_8c.hex_f2.Thm_GlobalTheory_T_smoothForms_calculus_holomorphicAtlas
import Theorems.hex_fd.hex_68.Thm_GlobalTheory_UU_TwistNonvan_sum_eq_zero
import Theorems.hex_51.hex_8c.Thm_GlobalTheory_ZJ_TestNorm_IsRigNorm_integral
import Theorems.hex_48.hex_8c.Thm_GlobalTheory_dbar_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
open GlobalTheory GlobalTheory.CxFormStokesBoth
open Set
namespace GlobalTheory.CxFormStokesBoth
theorem _root_.solution : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (n : ℕ) (A : HolAtlas M n),
    ∀ η : A.Fld, A.IsForm η → A.integral (A.del η) = 0 ∧ A.integral (A.dbar η) = 0 := by
  intro M _ _ _ _ _ _ n A η hη
  have C := GlobalTheory.T.smoothForms_calculus_holomorphicAtlas M n A
  obtain ⟨N, c, χ, hs, hsupp, hone⟩ := GlobalTheory.T.exists_finite_smooth_partition_unity_holAtlas A
  have hf : ∀ j, A.IsForm (A.fn (χ j) * η) := fun j =>
    (C.2.1 0 _ _ (HolAtlas.isForm_fn A (hs j)) hη).2.1
  have hdec := eq_sum_fn_mul A χ hone η
  constructor
  · rw [hdec, GlobalTheory.T.holAtlas_del_finset_sum A _ hf, GlobalTheory.T.holAtlas_integral_fin_sum_compact A _ (fun j => (C.2.1 0 _ _ (hf j) (hf j)).2.2.2.1)]
    exact Finset.sum_eq_zero fun j _ => GlobalTheory.T.integral_del_chartSupported_mul_form_eq_zero A η (χ j) (c j) hη (hs j) (hsupp j)
  · rw [hdec, dbar_sum A _ hf, GlobalTheory.T.holAtlas_integral_fin_sum_compact A _ (fun j => (C.2.1 0 _ _ (hf j) (hf j)).2.2.2.2.1)]
    exact Finset.sum_eq_zero fun j _ => GlobalTheory.T.integral_dbar_cutoff_mul_form_eq_zero_local_stokes A η (χ j) (c j) hη (hs j) (hsupp j)
end GlobalTheory.CxFormStokesBoth
