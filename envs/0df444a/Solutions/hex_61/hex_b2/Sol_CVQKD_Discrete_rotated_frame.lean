-- Prove2me | solution 1 for CVQKD.Discrete.rotated_frame
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:25:13.67923+00:00
-- url     : https://prove2.me/submissions/31d0c0ac-3906-4cc5-b8ca-19bcf206a103

import Definitions.hex_3e.hex_c9.Def_CVQKD_Discrete_Gaussian_Input
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Theorems.hex_fc.hex_2e.Thm_CVQKD_Discrete_bare_frame

noncomputable section

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {m n : ℕ} {M H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

private theorem conjugate_inner (v w : Space M) :
    inner ℂ (star v) w = inner ℂ (star w) v := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro d
  simp only [lp.star_apply,RCLike.inner_apply,starRingEnd_apply,star_star,mul_comm]
end CVQKD.Discrete
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {m n : ℕ} {M H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem solution (L : Levels m →L[ℂ] Levels m)
    (U : Space (Fin n) ≃ₗᵢ[ℂ] Space (Fin n)) (W : Space (Fin n) →L[ℂ] H) (x : H) :
    ∑ r : Words n m, ‖inner ℂ (W (star (U (aliceSample L r)))) x‖^2 ≤
      (‖L‖^2)^n * ‖adjoint W x‖^2 := by
  let v := star (adjoint W x)
  have he (r : Words n m) : ‖inner ℂ (W (star (U (aliceSample L r)))) x‖ =
      ‖inner ℂ (aliceSample L r) (U.symm v)‖ := by
    rw [← adjoint_inner_right,conjugate_inner, norm_inner_symm]
    change ‖inner ℂ (U _) v‖ = _
    rw [← U.inner_map_map (aliceSample L r) (U.symm v),U.apply_symm_apply]
  simp_rw [he]
  refine (bare_frame L (U.symm v)).trans_eq ?_
  rw [U.symm.norm_map,show ‖v‖ = ‖adjoint W x‖ from norm_star _]
