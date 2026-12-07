-- Prove2me | solution 1 for GlobalTheory.LevTransl.low_top_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:50:34.049753+00:00
-- url     : https://prove2.me/submissions/b9a5ecb8-3e8f-404e-93a1-d0b98b2f31de

import Definitions.hex_c5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelLiftIsLiftPrincipalLevelDatumRealisation
import Definitions.hex_74.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualTypePlacesIsSplitNonconjugateOfAdmissible
import Definitions.hex_84.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumSmallerLevel
import Definitions.hex_81.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralEqVolMulSum
import Definitions.hex_10.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaSeriesTypeUnderSupportedLifts
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_64.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpecialisedUniversalSeriesEqTwistedThetaSeries
import Definitions.hex_b9.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsConstTwistedSumFockVectorsPrincipalDatum
import Theorems.hex_e1.hex_19.Thm_GlobalTheory_AdjDatumMove_lowZero_mul_iff
import Theorems.hex_72.hex_65.Thm_GlobalTheory_AdjDatumMove_topL_mul
import Theorems.hex_8e.hex_21.Thm_GlobalTheory_ExportSeries_topL_mul
import Theorems.hex_56.hex_70.Thm_GlobalTheory_ParabolicDatum_topL_mul
import Theorems.hex_e6.hex_5f.Thm_GlobalTheory_StepLaw_TypeDatum_topL_mul
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField GlobalTheory.ExportSeries
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1600000
noncomputable section
open GlobalTheory GlobalTheory.LevTransl
variable {D : D7} {S T : HSp D}
open GlobalTheory.ExportSeries.DualType Matrix
namespace GlobalTheory.LevTransl
theorem _root_.solution {κ : Type} [CommRing κ] {n r : ℕ} (hr : r ≤ n) {K : GL (Fin n) κ} (hK : K ∈ blockTri (blk2 r))
    (u : Matrix (Fin n) (Fin r) κ) :
    LowZero r ((K⁻¹).val * u) ∧ topL r ((K⁻¹).val * u) = 1 ↔ LowZero r u ∧ (upperLeftBlock hr K).val = topL r u := by
  have eK : (K⁻¹).val * u = (K⁻¹).val * u * ((1 : GL (Fin r) κ)).val := by rw [Units.val_one, Matrix.mul_one]
  rw [eK, GlobalTheory.AdjDatumMove.lowZero_mul_iff (inv_mem hK)]
  refine and_congr_right fun hu => ?_
  rw [GlobalTheory.AdjDatumMove.topL_mul hr (inv_mem hK) _ hu, Units.val_one, Matrix.mul_one,
    show upperLeftBlock hr K⁻¹ = (upperLeftBlock hr K)⁻¹ from extendOne_inv _ hK, Units.inv_mul_eq_one]
end GlobalTheory.LevTransl
