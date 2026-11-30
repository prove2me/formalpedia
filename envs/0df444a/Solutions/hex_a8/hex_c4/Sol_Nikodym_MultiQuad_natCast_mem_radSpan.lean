-- Prove2me | solution 1 for Nikodym.MultiQuad.natCast_mem_radSpan
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:59:21.98319+00:00
-- url     : https://prove2.me/submissions/ce54d4c2-fa2d-45ea-955e-f8395c13402b

import Mathlib
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer

set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
namespace Nikodym.MultiQuad
theorem _root_.solution (s : Finset ℕ) (n : ℕ) : (n : ℝ) ∈ radSpan s := by
  have := (radSpan s).smul_mem (n : ℚ) (one_mem_radSpan s)
  simpa [Rat.smul_def] using this
end Nikodym.MultiQuad
