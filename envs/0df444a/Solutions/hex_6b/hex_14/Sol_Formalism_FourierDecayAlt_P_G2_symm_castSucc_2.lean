-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.G2.symm_castSucc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:43:06.656742+00:00
-- url     : https://prove2.me/submissions/e65bee8f-e156-4602-86b4-b0fef5a2e3f6

import Definitions.hex_52.hex_3f.Def_Formalism_HermitianCurvature_StatementG
import Definitions.hex_cf.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdditiveCharacterPsi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.G2
open Formalism.FourierDecayAlt.G
theorem solution {n : ℕ} (i : Fin n) :
    finSumFinEquiv.symm (i.castSucc : Fin (n + 1)) = Sum.inl i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
