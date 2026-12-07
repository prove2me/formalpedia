-- Prove2me | solution 2 for DeGiorgi.smoothFunToLp_sub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:28:47.589007+00:00
-- url     : https://prove2.me/submissions/ee73927a-637a-4b38-8a72-bb119d091b3a

import Definitions.hex_f4.hex_45.Def_DeGiorgi_WeakFormulation_SolutionInterfaces
import Definitions.hex_fd.hex_99.Def_DeGiorgi_WeakFormulation_SmoothTests
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
theorem solution
    {Ω : Set E} (hΩ : IsOpen Ω) {u v : E → ℝ}
    (hu : IsSmoothTestOn Ω u) (hv : IsSmoothTestOn Ω v) :
    smoothFunToLp hΩ (hu.sub hv) = smoothFunToLp hΩ hu - smoothFunToLp hΩ hv := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
