-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBL.loe_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:05:10.192286+00:00
-- url     : https://prove2.me/submissions/0239f65e-2b82-46a8-8cb0-0929e409ef70

import Definitions.hex_1f.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfChoices
import Definitions.hex_96.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LoeZeroOfPsd
import Theorems.hex_89.hex_4a.Thm_Formalism_FourierDecayAlt_P_PBL_loe_zero_of_psd
import Theorems.hex_d5.hex_77.Thm_Formalism_FourierDecayAlt_P_PBL_loe_smul
import Theorems.hex_af.hex_0d.Thm_Formalism_FourierDecayAlt_P_DensitySumsAndDomination_psd_congr
import Theorems.hex_ad.hex_df.Thm_Formalism_FourierDecayAlt_P_FiniteClassesPositiveSums_psd_congr
import Theorems.hex_23.hex_1a.Thm_Formalism_FourierDecayAlt_P_GrowthPolynomialOperator_psd_congr
import Theorems.hex_35.hex_c4.Thm_Formalism_FourierDecayAlt_P_Jx7_psd_congr
import Theorems.hex_71.hex_f1.Thm_Formalism_FourierDecayAlt_P_Jx8_psd_congr
import Theorems.hex_85.hex_77.Thm_Formalism_FourierDecayAlt_P_Jx9_psd_congr
import Theorems.hex_e8.hex_ab.Thm_Formalism_FourierDecayAlt_P_MeanPositiveSemidefinite_psd_congr
import Theorems.hex_e6.hex_bb.Thm_Formalism_FourierDecayAlt_P_PBB_psd_congr
import Theorems.hex_ee.hex_d3.Thm_Formalism_FourierDecayAlt_P_PBL_psd_congr
import Theorems.hex_f6.hex_a8.Thm_Formalism_FourierDecayAlt_P_PositiveSemidefiniteClosure_psd_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ca.hex_d2.Thm_Formalism_FourierDecayAlt_P_RecursionWithDensities_A1_psd_congr
import Theorems.hex_af.hex_a6.Thm_Formalism_FourierDecayAlt_P_RecursionWithDensities_B1_psd_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Finset
open scoped ComplexConjugate ComplexOrder InnerProductSpace
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {α : Type}
namespace Formalism.FourierDecayAlt.P.PBL
theorem _root_.solution {Y : Finset α} {K : α → α → ℂ} (hK : TB.PSDOn Y K) {r r' : ℝ} (hr : 0 ≤ r' - r) :
    Loe Y (fun x y => (r : ℂ) * K x y) (fun x y => (r' : ℂ) * K x y) := by
  have h := loe_smul (r' - r) hr (loe_zero_of_psd hK)
  unfold Loe at h ⊢
  refine psd_congr (fun x _ y _ => ?_) h
  push_cast; ring
end Formalism.FourierDecayAlt.P.PBL
