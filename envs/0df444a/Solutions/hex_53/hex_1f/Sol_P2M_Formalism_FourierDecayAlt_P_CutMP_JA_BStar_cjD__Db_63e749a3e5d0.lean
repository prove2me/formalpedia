-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_cjD__Db_63e749a3e5d0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:31:19.189776+00:00
-- url     : https://prove2.me/submissions/595a3ee3-dbcc-4ca3-926e-70f3a5b6d560

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Theorems.hex_b4.hex_1f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_cjD_cjD
import Theorems.hex_d2.hex_82.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_cjD__D_2cc7bbe7e03d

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
theorem _root_.solution (hTT : 0 ≤ P.TT) : cjD P (βDb P) = βD P := by rw [← cjD_βD hTT, cjD_cjD]
end Formalism.FourierDecayAlt.P.CutMP.JA.BStar
