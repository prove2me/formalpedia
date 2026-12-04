-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.GermRateSplit.normSq_det_wMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:35:33.633338+00:00
-- url     : https://prove2.me/submissions/352e94d9-a7a5-490a-8823-86ed125f8516

import Definitions.hex_36.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Lam1
import Definitions.hex_29.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeightProductGermIndep
import Theorems.hex_77.hex_49.Thm_Formalism_FourierDecayAlt_P_G5_norm_det_wMat
import Theorems.hex_a8.hex_ae.Thm_Formalism_FourierDecayAlt_P_G7_norm_det_wMat
import Theorems.hex_e6.hex_1d.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L3_Lam1
import Theorems.hex_68.hex_a9.Thm_Formalism_FourierDecayAlt_P_Mx6_L3_Lam1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.GermRateSplit
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace Formalism.FourierDecayAlt.P.GermRateSplit
theorem _root_.solution (n : ℕ) : Complex.normSq (G.wMat n).det = 1 := by
  rw [Complex.normSq_eq_norm_sq, G5.norm_det_wMat]; norm_num
end Formalism.FourierDecayAlt.P.GermRateSplit
