-- Prove2me | solution 1 for Nikodym.MultiQuad.isAlgebraic_of_mem_radSpan
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:01:57.35343+00:00
-- url     : https://prove2.me/submissions/0c7892d3-aab5-4c0a-a004-2f1625c23345

import Mathlib
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer

set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
namespace Nikodym.MultiQuad
theorem _root_.solution {s : Finset ℕ} {x : ℝ} (hx : x ∈ radSpan s) :
    IsAlgebraic ℚ x := by
  have hfg : (Subalgebra.toSubmodule (radSubalgebra s)).FG :=
    Submodule.fg_span ((s.powerset.finite_toSet).image _)
  exact (IsIntegral.of_mem_of_fg (radSubalgebra s) hfg x hx).isAlgebraic
end Nikodym.MultiQuad
