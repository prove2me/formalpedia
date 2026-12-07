-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.Wd2.liftMatrix_eq_map_scalar
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:39:41.021598+00:00
-- url     : https://prove2.me/submissions/728027b5-22e0-43d7-8ddb-b1b93f07ab21

import Definitions.hex_b5.hex_47.Def_Formalism_HermitianCurvature_StatementWd
import Definitions.hex_fe.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KroneckerEmbedMulApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Wd2
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.W Formalism.FourierDecayAlt.Wd
variable {K A S : Type} [Field K] [Ring A] [Algebra K A] [Fintype S] [DecidableEq S]
theorem solution (M : M2 A) : (lift0 M : M2 (SlopeTestRemainingChoices S A)) = M.map (Matrix.scalar (Ix S)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
