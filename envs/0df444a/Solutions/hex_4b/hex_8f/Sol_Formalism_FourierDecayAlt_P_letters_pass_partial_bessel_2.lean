-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.letters_pass_partial_bessel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:47:36.440125+00:00
-- url     : https://prove2.me/submissions/6ff858cf-2ef3-4535-a162-286ecf4d0c1f

import Definitions.hex_bb.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VanishKr
import Definitions.hex_58.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutoffExists
import Definitions.hex_c4.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDminNe
import Definitions.hex_ad.hex_34.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LettersPassPartialBessel
import Theorems.hex_3f.hex_8d.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_pbWords_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PartialBesselProperness
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.PartialBesselProperness
namespace _root_.Formalism.FourierDecayAlt.P
theorem _root_.solution : PbWords := by
  intro k p ρ n Wp Wq _ _ _ _ _ _ Bj B0 e hzS i hi H Cs hL hCs hS U hU hD hP w ew y hyU hy
  exact pbWords_core Bj B0 e hzS i hi H Cs hL hCs hS U hU hD hP w ew y hyU hy
end _root_.Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P.PartialBesselProperness
