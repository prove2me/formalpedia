-- Prove2me | solution 3 for Formalism.FourierDecayAlt.P.Rec.Pp_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:39:11.169027+00:00
-- url     : https://prove2.me/submissions/c74d5e3f-f898-487a-b6af-0cd524b28e1e

import Definitions.hex_54.hex_4d.Def_Formalism_HermitianCurvature_Statement
import Mathlib
import Definitions.hex_b1.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SharpRecursion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Rec
open Finset Real
theorem solution (e : ℕ → ℝ) : Pp e 0 = 1 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
