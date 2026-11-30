-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.CA.sum_sq_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:22:54.709158+00:00
-- url     : https://prove2.me/submissions/ebec3456-8538-41e8-b4f6-b2f646985d21

import Mathlib
import Definitions.hex_c4.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_AssemblyAlt
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
import Theorems.hex_9b.hex_ee.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_ofReal_sum_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open scoped Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.FFTSteps PositivityTheory.Rg.Sw.FFTSteps.CA
variable {m n : ℕ}
namespace PositivityTheory.Rg.Sw.FFTSteps.CA
theorem _root_.solution (u : Matrix (Fin m) (Fin m) ℂ) (hu : uᴴ * u = 1) (z : Fin m → ℂ) :
    ∑ a, ‖(u *ᵥ z) a‖ ^ 2 = ∑ a, ‖z a‖ ^ 2 := by
  have h : star (u *ᵥ z) ⬝ᵥ (u *ᵥ z) = star z ⬝ᵥ z := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hu, Matrix.vecMul_one]
  rw [← ofReal_sum_sq, ← ofReal_sum_sq] at h
  exact_mod_cast h
end PositivityTheory.Rg.Sw.FFTSteps.CA
