-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.L1.ins_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:26:22.735705+00:00
-- url     : https://prove2.me/submissions/e6a84e9c-7ae8-4c3d-adc7-8690778b0a28

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_16.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinusId

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.L1
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.TLA.L1
theorem _root_.solution (a : S) (m00 m10 m11 : SlopeTestRemainingChoices S A) :
    ins a (!![m00, 0; m10, m11] : M2 (SlopeTestRemainingChoices S A)) = eU a 0 0 * m00 + eU a 1 0 * m10 + eU a 1 1 * m11 := by
  simp [ins, Fin.sum_univ_two, add_assoc]
end Formalism.FourierDecayAlt.P.TLA.L1
