-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.GermRateSplit.det_low_Px
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:52:31.156352+00:00
-- url     : https://prove2.me/submissions/da3bdcf3-c832-4d7e-9f3f-24c318b8f4e7

import Definitions.hex_36.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Lam1
import Definitions.hex_29.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeightProductGermIndep
import Theorems.hex_91.hex_f5.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_det_congr_size
import Theorems.hex_58.hex_71.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_det_append
import Theorems.hex_1f.hex_e7.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_det_single
import Theorems.hex_e0.hex_9e.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_ptMatN_drop_last
import Theorems.hex_e6.hex_1d.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L3_Lam1
import Theorems.hex_68.hex_a9.Thm_Formalism_FourierDecayAlt_P_Mx6_L3_Lam1
import Theorems.hex_b8.hex_46.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_ptSize_single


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
theorem _root_.solution (H : C.LPt) (n : ℕ) (r : ℕ) (hr : D.ptSize H + n + 1 = r + 1) (t c : ℂ) :
    (D.ptMatN (H ++ [(n, t), (1, c)]) r).det = (D.ptMatN H (D.ptSize H)).det * (t ^ n * (G.wMat n).det) := by
  rw [ptMatN_drop_last H n t c r (by omega),
    det_congr_size _ (show r = D.ptSize H + D.ptSize [(n, t)] by rw [PBJ.Asm.ptSize_single]; omega), det_append, det_single]
end Formalism.FourierDecayAlt.P.GermRateSplit
