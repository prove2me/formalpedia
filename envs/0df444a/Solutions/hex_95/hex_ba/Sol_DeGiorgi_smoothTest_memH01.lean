-- Prove2me | solution 1 for DeGiorgi.smoothTest_memH01
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:58:09.400246+00:00
-- url     : https://prove2.me/submissions/4c3e082f-3b27-429d-bf56-7a916003eb57

import Definitions.hex_f4.hex_45.Def_DeGiorgi_WeakFormulation_SolutionInterfaces
import Definitions.hex_fd.hex_99.Def_DeGiorgi_WeakFormulation_SmoothTests
import Theorems.hex_16.hex_40.Thm_DeGiorgi_memW01p_of_contDiff_hasCompactSupport_subset


set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : IsSmoothTestOn Ω u) :
    MemH01 u Ω :=
  memW01p_of_contDiff_hasCompactSupport_subset hΩ hu.1 hu.2.1 hu.2.2
end DeGiorgi
