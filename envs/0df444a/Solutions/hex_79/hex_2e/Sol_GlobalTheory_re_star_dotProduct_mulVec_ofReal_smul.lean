-- Prove2me | solution 1 for GlobalTheory.re_star_dotProduct_mulVec_ofReal_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:29:49.338868+00:00
-- url     : https://prove2.me/submissions/745fef52-ee77-42de-a670-b6e8b61ee2ea

import Mathlib
import Definitions.hex_cb.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosDefUniformBoundsNearPoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Topology ComplexOrder
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {n : Type} [Fintype n] (A : Matrix n n ℂ) (t : ℝ)
    (w : n → ℂ) :
    (star ((t : ℂ) • w) ⬝ᵥ A *ᵥ ((t : ℂ) • w)).re = t ^ 2 * (star w ⬝ᵥ A *ᵥ w).re := by
  rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal, Complex.re_ofReal_mul]
  ring
end GlobalTheory
