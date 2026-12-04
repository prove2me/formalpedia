-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.GermRateSplit.det_append
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:35:31.024166+00:00
-- url     : https://prove2.me/submissions/885e4f9a-7874-401b-8d5c-31e4d24d8164

import Definitions.hex_36.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Lam1
import Definitions.hex_29.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeightProductGermIndep
import Theorems.hex_c8.hex_9a.Thm_Formalism_FourierDecayAlt_P_GermRateSplit_det_block_diagonal_two
import Theorems.hex_e6.hex_1d.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L3_Lam1
import Theorems.hex_68.hex_a9.Thm_Formalism_FourierDecayAlt_P_Mx6_L3_Lam1
import Theorems.hex_45.hex_b1.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_ptMatN_append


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
theorem _root_.solution (H L : C.LPt) :
    (D.ptMatN (H ++ L) (D.ptSize H + D.ptSize L)).det = (D.ptMatN H (D.ptSize H)).det * (D.ptMatN L (D.ptSize L)).det := by
  rw [PBJ.Asm.ptMatN_append, det_block_diagonal_two]
end Formalism.FourierDecayAlt.P.GermRateSplit
