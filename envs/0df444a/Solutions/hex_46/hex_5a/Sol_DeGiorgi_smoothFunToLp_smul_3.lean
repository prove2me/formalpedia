-- Prove2me | solution 3 for DeGiorgi.smoothFunToLp_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:53:19.47268+00:00
-- url     : https://prove2.me/submissions/bbc34c11-5a5a-49ed-aa7d-dabc8717f73f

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold smoothFunToLp; try unfold hu.smul; first | rfl | ring | abel | norm_num | simp_all | grind)
