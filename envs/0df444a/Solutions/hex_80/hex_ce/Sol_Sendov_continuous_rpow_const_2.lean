-- Prove2me | solution 2 for Sendov.continuous_rpow_const
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:47:38.760116+00:00
-- url     : https://prove2.me/submissions/78140ed9-5a38-44ea-9444-6fd9e54495e1

import Definitions.hex_4f.hex_fb.Def_Sendov_Common_Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Definitions.hex_27.hex_c6.Def_Sendov_Common_Rpow
set_option autoImplicit false
open Sendov
open MeasureTheory
theorem solution {e : ℝ} (he : 0 ≤ e) : Continuous fun x : ℝ => x ^ e := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
