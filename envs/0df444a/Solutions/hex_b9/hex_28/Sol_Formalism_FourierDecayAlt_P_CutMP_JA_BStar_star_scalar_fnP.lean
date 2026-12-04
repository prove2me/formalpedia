-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.BStar.star_scalar_fnP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:48:41.398159+00:00
-- url     : https://prove2.me/submissions/2e1c5201-f335-460f-b6cd-8ee2399a676f

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar
import Theorems.hex_66.hex_d5.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_BStar_star_fnP
import Theorems.hex_e0.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_scalar
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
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
namespace Formalism.FourierDecayAlt.P.CutMP.JA.BStar
theorem _root_.solution (a b : (DQ P).R) :
    star (Matrix.scalar (M.Ty P) ((DQ P).fnP a b)) = Matrix.scalar (M.Ty P) ((DQ P).fnP b a) := by
  ext i j
  rw [Matrix.star_apply, Matrix.scalar_apply, Matrix.scalar_apply]
  by_cases h : i = j
  · subst h; rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, star_fnP]
  · rw [Matrix.diagonal_apply_ne _ (Ne.symm h), Matrix.diagonal_apply_ne _ h, star_zero]
end Formalism.FourierDecayAlt.P.CutMP.JA.BStar
