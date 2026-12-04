-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.BStar.rep_zbi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:22:19.210353+00:00
-- url     : https://prove2.me/submissions/08da3e93-d6eb-4cff-ad4e-c0ee4d28edf4

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Theorems.hex_e0.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_scalar
import Theorems.hex_f8.hex_18.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_scalar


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
variable {P} {L : LevelData (A P (DQ P)) P.r}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.BStar
theorem _root_.solution (hz : L.ζbi = zbiA P (DQ P)) :
    L.ζbi = Matrix.scalar (M.Ty P) ((DQ P).fnP ((DQ P).inv ((DQ P).x M.vzb)) ((DQ P).inv ((DQ P).x M.vz))) := by
  rw [hz]; rfl
end Formalism.FourierDecayAlt.P.CutMP.JA.BStar
