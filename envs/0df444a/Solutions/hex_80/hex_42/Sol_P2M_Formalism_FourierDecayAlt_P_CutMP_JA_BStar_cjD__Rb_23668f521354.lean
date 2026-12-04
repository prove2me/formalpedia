-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_cjD__Rb_23668f521354
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:32:48.197371+00:00
-- url     : https://prove2.me/submissions/4c3d87e0-2764-4b26-95db-021f32fa1a86

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Theorems.hex_b4.hex_1f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_cjD_cjD
import Theorems.hex_ba.hex_0a.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_cjD__R_d6fbb53f416f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.BStar
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx2.Adj Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable (P : M.Par)
variable {P}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.BStar
theorem _root_.solution (hTT : 0 ≤ P.TT) : cjD P (βRb P) = βR P := by rw [← cjD_βR hTT, cjD_cjD]
end Formalism.FourierDecayAlt.P.CutMP.JA.BStar
