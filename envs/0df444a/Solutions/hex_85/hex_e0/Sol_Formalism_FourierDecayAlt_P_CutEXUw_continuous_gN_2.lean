-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutEXUw.continuous_gN
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:25:09.057145+00:00
-- url     : https://prove2.me/submissions/00601265-e55a-4606-a012-1f9e761410ab

import Definitions.hex_ed.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX2
import Definitions.hex_cd.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGLet
import Definitions.hex_dc.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX_UwTop
import Theorems.hex_68.hex_3b.Thm_Formalism_FourierDecayAlt_P_Ux10_continuous_gN
import Theorems.hex_26.hex_ff.Thm_Formalism_FourierDecayAlt_P_Ux1_continuous_gN
import Theorems.hex_7f.hex_b9.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_continuous_gN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEXUw
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
theorem solution {k r : ℕ} : Continuous (fun g : B.Mat k r => B.gN g) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold B.Mat; try unfold B.gN; first | fun_prop | continuity | measurability | simp_all | aesop)
