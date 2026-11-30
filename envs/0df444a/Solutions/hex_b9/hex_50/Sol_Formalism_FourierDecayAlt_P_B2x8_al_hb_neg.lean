-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.B2x8.al_hb_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T16:04:54.629394+00:00
-- url     : https://prove2.me/submissions/7360384c-0f8b-4849-a9fd-23abce39d27f

import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_33.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmHalfIntegralGeneratorMemAlgebraicClosure
import Theorems.hex_c4.hex_73.Thm_Formalism_FourierDecayAlt_P_B2x8_hb_re
import Theorems.hex_57.hex_24.Thm_Formalism_FourierDecayAlt_P_B2x8_hb_im
import Theorems.hex_c3.hex_ab.Thm_Formalism_FourierDecayAlt_P_B2x8_al_herm_neg_left
import Theorems.hex_b8.hex_a7.Thm_Formalism_FourierDecayAlt_P_B2x8_al_herm_neg_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal NNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.B2x8
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r' : ℕ}
namespace Formalism.FourierDecayAlt.P.B2x8
theorem _root_.solution (y : Fin (2 * r' + k + 1) → ℂ) (s : ℝ) : hb k r' (-y) (-s) = conj (hb k r' y s) := by
  apply Complex.ext
  · rw [Complex.conj_re, hb_re, hb_re, al_herm_neg_left, al_herm_neg_right, neg_neg]
  · rw [Complex.conj_im, hb_im, hb_im]
end Formalism.FourierDecayAlt.P.B2x8
