-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.Y.uniLat_det_one_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:07:10.615939+00:00
-- url     : https://prove2.me/submissions/5e683733-5408-4f60-a6bc-b5ae1a64e317

import Mathlib
import Definitions.hex_87.hex_0a.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_UniLatA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y
open Matrix
open scoped MatrixOrder
namespace ReciprocityTheory.L2DbarEstimates.Y
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (hQ : Q.PosSemidef) : (1 + Q).det = ∏ i, (1 + hQ.1.eigenvalues i) := by
  have hs := hQ.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  set U := hQ.1.eigenvectorUnitary with hU
  have hUU : (U : Matrix ι ι ℝ) * star (U : Matrix ι ι ℝ) = 1 := Unitary.coe_mul_star_self U
  have hUU' : star (U : Matrix ι ι ℝ) * (U : Matrix ι ι ℝ) = 1 := Unitary.coe_star_mul_self U
  have e : 1 + Q = (U : Matrix ι ι ℝ) * (1 + diagonal (RCLike.ofReal ∘ hQ.1.eigenvalues))
      * star (U : Matrix ι ι ℝ) := by
    conv_lhs => rw [hs]
    rw [mul_add, add_mul, mul_one, hUU]
  have hd : ((U : Matrix ι ι ℝ)).det * (star (U : Matrix ι ι ℝ)).det = 1 := by
    rw [← det_mul, hUU, det_one]
  rw [e, det_mul, det_mul, mul_comm ((U : Matrix ι ι ℝ).det), mul_assoc, hd, mul_one,
    ← diagonal_one, diagonal_add, det_diagonal]
  simp [RCLike.ofReal_real_eq_id]
end ReciprocityTheory.L2DbarEstimates.Y
