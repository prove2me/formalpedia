-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBE.auser_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:31:16.864894+00:00
-- url     : https://prove2.me/submissions/8bf9d70a-c765-4529-a9e5-7e889a9f3e13

import Definitions.hex_17.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplySub
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Definitions.hex_4e.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FormLevLimit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBE
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.JCTx6.Lev0
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.PBE
theorem _root_.solution (P0 : M.Par) {L N : ℕ} (h : L ≤ N) : P5.Auser P0 L ≤ P5.Auser P0 N := by
  unfold P5.Auser
  have : (L : ℝ) ≤ N := by exact_mod_cast h
  gcongr
end Formalism.FourierDecayAlt.P.PBE
