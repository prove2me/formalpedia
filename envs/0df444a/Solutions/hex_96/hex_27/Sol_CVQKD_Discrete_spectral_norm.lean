-- Prove2me | solution 1 for CVQKD.Discrete.spectral_norm
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:24:46.473215+00:00
-- url     : https://prove2.me/submissions/d7c3c594-eb50-40da-86db-f9db98764e06

import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_19.hex_0c.Def_CVQKD_Discrete_Gaussian_Recovered
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Theorems.hex_1d.hex_a5.Thm_CVQKD_Discrete_spectral_action

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem solution (A : G →L[ℂ] H) {ρ : HermitianTC H}
    (hρ : operator ρ = A ∘L adjoint A) (q : J → ℝ) (hq : ∀ j, 0 ≤ q j) (e : J → H)
    (ht : HasSum (fun j => q j • rankOneHermitian (e j)) ρ) (x : H) :
    ENNReal.ofReal (‖adjoint A x‖^2) = ∑' j, ENNReal.ofReal (q j) *
      ENNReal.ofReal (‖inner ℂ (e j) x‖^2) := by
  have t := Complex.reCLM.hasSum ((innerSL ℂ x).hasSum (spectral_action q e ht x))
  have hs : HasSum (fun j => q j * ‖inner ℂ (e j) x‖^2) (‖adjoint A x‖^2) := by
    have hz (v : H) (a : ℝ) :
        (inner ℂ x (a • (inner ℂ v x • v))).re = a * ‖inner ℂ v x‖^2 := by
      rw [← Complex.coe_smul,inner_smul_right,inner_smul_right,
        ← inner_conj_symm x v,Complex.mul_conj,Complex.re_ofReal_mul,
        Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    simp only [innerSL_apply_apply,Complex.reCLM_apply,hz,hρ,comp_apply] at t
    rw [← adjoint_inner_left,show (inner ℂ (adjoint A x) (adjoint A x)).re = _ from
      (norm_sq_eq_re_inner (𝕜 := ℂ) (adjoint A x)).symm] at t
    exact t
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (hq j)
    (sq_nonneg _)) hs.summable]
  exact tsum_congr fun j => ENNReal.ofReal_mul (hq j)
