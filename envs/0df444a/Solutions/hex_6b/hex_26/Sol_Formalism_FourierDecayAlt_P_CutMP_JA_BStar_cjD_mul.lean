-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.BStar.cjD_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:59:51.646737+00:00
-- url     : https://prove2.me/submissions/7107ac62-f9eb-477e-a2a6-507f02fea50d

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Theorems.hex_4a.hex_51.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_cj_mul
import Theorems.hex_11.hex_8e.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_cj_mul
import Theorems.hex_50.hex_1b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_cj_mul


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
namespace Formalism.FourierDecayAlt.P.CutMP.JA.BStar
theorem _root_.solution (f g : (DQ P).R) : cjD P (f * g) = cjD P f * cjD P g := cj_mul f g
end Formalism.FourierDecayAlt.P.CutMP.JA.BStar
