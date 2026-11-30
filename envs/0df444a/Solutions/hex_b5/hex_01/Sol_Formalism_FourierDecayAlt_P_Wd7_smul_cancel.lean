-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Wd7.smul_cancel
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T02:35:08.475292+00:00
-- url     : https://prove2.me/submissions/2eb7304f-05f4-4479-88fa-edb2a2a26faf

import Definitions.hex_b5.hex_47.Def_Formalism_HermitianCurvature_StatementWd
import Definitions.hex_9c.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EntryCommuteTransposedRMatrix
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Wd7
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.W Formalism.FourierDecayAlt.Wd
variable {K A S : Type} [Field K] [StarRing K] [Ring A] [StarRing A] [Algebra K A] [StarModule K A]
  [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.Wd7
theorem _root_.solution (D : K) (hD : D ≠ 1) (x : A) : (D - 1)⁻¹ • (D • x - x) = x := by
  have h : D • x - x = (D - 1) • x := by rw [sub_smul, one_smul]
  rw [h, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hD), one_smul]
end Formalism.FourierDecayAlt.P.Wd7
