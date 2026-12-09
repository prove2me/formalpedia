-- Prove2me | solution 1 for GlobalTheory.HtWitt.quotHeight_witt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T00:04:10.346465+00:00
-- url     : https://prove2.me/submissions/f0555f64-8960-4f7a-ac15-7319b6b5f0e0

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_dc.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittAnisotropicGroupNormalizesFlagUnipotent
import Definitions.hex_00.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAdelicHeightWittEmbeddingLeConstMulStatement
import Definitions.hex_f2.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalTranslateFlagUnipotentHeightLeStatement
import Definitions.hex_9b.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryQuotientHeightWittLeviLePowOfBoundedUnipoStatement
import Definitions.hex_c9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryQuotientHeightComparableWittDecomposition
import Theorems.hex_d2.hex_be.Thm_GlobalTheory_HtWitt_main
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_67.hex_1d.Thm_GlobalTheory_HermitianFormFacts_main
import Theorems.hex_02.hex_8f.Thm_GlobalTheory_IntegralMultiples_main
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_LocalNormNegOne_main
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_f0.hex_a8.Thm_GlobalTheory_NormInf_main
import Theorems.hex_dc.hex_b0.Thm_GlobalTheory_OrbitGrowth_main
import Theorems.hex_4f.hex_d7.Thm_GlobalTheory_PolynomialCoeffEq_main
import Theorems.hex_c3.hex_b5.Thm_GlobalTheory_ProductLeftMaps_main
import Theorems.hex_24.hex_34.Thm_GlobalTheory_SmoothForms_SecondKind_main
import Theorems.hex_07.hex_36.Thm_GlobalTheory_T_exists_rational_translate_flagUnipotent_height_le
import Theorems.hex_b7.hex_f4.Thm_GlobalTheory_T_unitaryAdelicHeight_wittEmbedding_le_const_mul
import Theorems.hex_9f.hex_23.Thm_GlobalTheory_T_unitaryQuotientHeight_wittLevi_le_pow_of_boundedUnipotent
import Theorems.hex_df.hex_ed.Thm_GlobalTheory_UpperUnipotentMul_main
import Theorems.hex_55.hex_a3.Thm_P2M_GlobalTheory_ExistsNatMulIsIntegral__main_38cfb947c5e1
import Theorems.hex_41.hex_5e.Thm_PI_IntAdCpctOpenWork_main
import Theorems.hex_00.hex_f7.Thm_PI_LocGlobInclWork_main
import Theorems.hex_8a.hex_6c.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_QRG_main
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
open GlobalTheory GlobalTheory.HtWitt
namespace GlobalTheory.HtWitt
theorem _root_.solution : ∀ (D : D7) (S S₀ : HSp D) (ρ : ℕ) (d : HypDec S S₀ ρ), ∃ (C : ℝ) (a : ℕ), ∀ n ∈ flagN d, ∀ h, quotHeight S₀ h ≤ C * quotHeight S (n * d.emb0 h) ^ a ∧ quotHeight S (n * d.emb0 h) ≤ C * quotHeight S₀ h ^ a :=
  main GlobalTheory.T.unitaryAdelicHeight_wittEmbedding_le_const_mul GlobalTheory.T.exists_rational_translate_flagUnipotent_height_le GlobalTheory.T.unitaryQuotientHeight_wittLevi_le_pow_of_boundedUnipotent
end GlobalTheory.HtWitt
