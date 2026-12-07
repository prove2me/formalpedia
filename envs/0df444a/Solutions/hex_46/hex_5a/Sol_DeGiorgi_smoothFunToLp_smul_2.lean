-- Prove2me | solution 2 for DeGiorgi.smoothFunToLp_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:35:10.842497+00:00
-- url     : https://prove2.me/submissions/a5a1d8ae-c602-4b03-8436-b2617f5db7f6

import Definitions.hex_f4.hex_45.Def_DeGiorgi_WeakFormulation_SolutionInterfaces
import Definitions.hex_fd.hex_99.Def_DeGiorgi_WeakFormulation_SmoothTests
import Theorems.hex_51.hex_32.Thm_DeGiorgi_MemW01p_smul

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
theorem solution
    {Ω : Set E} (hΩ : IsOpen Ω) (c : ℝ) {u : E → ℝ}
    (hu : IsSmoothTestOn Ω u) :
    smoothFunToLp hΩ (hu.smul c) = c • smoothFunToLp hΩ hu := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
