-- Prove2me | solution 1 for DeGiorgi.smoothFunToLp_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:55:29.567428+00:00
-- url     : https://prove2.me/submissions/10c72e55-84d7-463d-b06b-88a071f23e25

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
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} (hΩ : IsOpen Ω) (c : ℝ) {u : E → ℝ}
    (hu : IsSmoothTestOn Ω u) :
    smoothFunToLp hΩ (hu.smul c) = c • smoothFunToLp hΩ hu := by
  let _ := (inferInstance : NeZero d)
  let huLp := (smoothTestWitness hΩ hu).memLp
  let hcuLp := (smoothTestWitness hΩ (hu.smul c)).memLp
  change hcuLp.toLp (fun x => c * u x) = c • huLp.toLp u
  exact (MemLp.toLp_const_smul c huLp).symm
end DeGiorgi
