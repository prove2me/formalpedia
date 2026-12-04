-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMK.psi_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:46:30.833462+00:00
-- url     : https://prove2.me/submissions/5c6cd7c0-37be-4bdc-9a61-60dc3abb3402

import Definitions.hex_c7.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMK2
import Definitions.hex_15.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMkTopBump
import Definitions.hex_9b.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMTC
import Definitions.hex_06.hex_9d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMkCpt
import Definitions.hex_2e.hex_93.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMKTop
import Theorems.hex_57.hex_99.Thm_Formalism_FourierDecayAlt_P_JCTx5_castM_rfl
import Theorems.hex_c9.hex_90.Thm_Formalism_FourierDecayAlt_P_JCTx5_castV_rfl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMK
namespace Formalism.FourierDecayAlt.P.CutMK
theorem _root_.solution {k a b : ℕ} (e : a = b) (v : Fin (2 * a + k + 1) → ℂ) (c : ℂ) (g : B.Mat k a) :
    psi k b (D.castV e v) c (D.castM e g) = psi k a v c g := by
  subst e
  rw [Formalism.FourierDecayAlt.P.Dx2.Tower.castV_rfl, Formalism.FourierDecayAlt.P.Dx2.MN.castM_rfl]
end Formalism.FourierDecayAlt.P.CutMK
