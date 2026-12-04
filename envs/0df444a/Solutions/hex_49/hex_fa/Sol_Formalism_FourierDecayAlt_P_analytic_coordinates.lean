-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.analytic_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:51:14.409457+00:00
-- url     : https://prove2.me/submissions/6dcb615a-f4fb-482c-be2a-714de1b85a61

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_d3.hex_ae.Thm_Formalism_FourierDecayAlt_P_MAx1_An_ext_comp_ev
import Theorems.hex_f0.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_An_wirt_congr
import Theorems.hex_f6.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_An_wirt_coord
import Theorems.hex_e7.hex_9f.Thm_Formalism_FourierDecayAlt_P_MAx1_An_eulerQ_apply
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt MAx1.An
open scoped ComplexConjugate
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.MA.AnCoord := by
  intro r TT v w
  apply Subtype.ext; funext q
  rw [eulerQ_apply]
  have h1 : ext ((coordQ w : SmQ r TT) : Qp r TT → ℂ) =ᶠ[nhds q.1] coordE w :=
    ext_comp_ev (coordE w) q.2
  rw [wirt_congr v h1, wirt_coord]
  by_cases h : v = w
  · subst h; simp; rfl
  · simp [h]
end Formalism.FourierDecayAlt.P
