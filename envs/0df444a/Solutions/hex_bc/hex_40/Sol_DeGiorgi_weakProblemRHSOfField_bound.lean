-- Prove2me | solution 1 for DeGiorgi.weakProblemRHSOfField_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:53:13.213878+00:00
-- url     : https://prove2.me/submissions/cc5c4302-9c1a-4698-b98d-7db3f6f41bd2

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_18.hex_7b.Def_DeGiorgi_WeakFormulation_BilinearForm
import Theorems.hex_69.hex_bf.Thm_DeGiorgi_divergenceRHSOfField_bound
import Theorems.hex_94.hex_41.Thm_DeGiorgi_weakProblemRHSOfField_eq_of_memH01

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} (hΩ : IsOpen Ω) {F : E → E}
    (hF : MemLp F 2 (volume.restrict Ω))
    (v : E → ℝ) (hv0 : MemH01 v Ω) (hv : MemW1pWitness 2 v Ω) :
    |weakProblemRHSOfField (Ω := Ω) F v| ≤
      (∫ x, ‖F x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ)) *
        (∫ x, ‖hv.weakGrad x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ)) := by
  rw [weakProblemRHSOfField_eq_of_memH01 hΩ hv0 hv]
  exact divergenceRHSOfField_bound hF hv
end DeGiorgi
