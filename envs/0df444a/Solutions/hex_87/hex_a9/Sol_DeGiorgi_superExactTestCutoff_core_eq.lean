-- Prove2me | solution 1 for DeGiorgi.superExactTestCutoff_core_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:13:58.741329+00:00
-- url     : https://prove2.me/submissions/12416359-0808-4e5c-bc6f-32c06d3e43b8

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_f1.hex_b5.Def_DeGiorgi_MoserIteration
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Theorems.hex_c1.hex_00.Thm_DeGiorgi_superFderivVec_apply
import Theorems.hex_0f.hex_46.Thm_DeGiorgi_superExactTestCutoffWitness_grad
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
namespace DeGiorgi
theorem _root_.solution
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η : E → ℝ} {ε a Cη : ℝ}
    (hε : 0 < ε) (ha : a < 1)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_support_unit : tsupport η ⊆ Metric.ball (0 : E) 1)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x) :
    let hwφ := superExactTestCutoffWitness (d := d) (u := u) (η := η) (ε := ε) (a := a)
      (s := 1) (Cη := Cη) hε ha hu1 hη hη_bound hη_grad_bound hη_support_unit
    let ψ := fun x => superExactShiftPow ε a (u x)
    let Equad := bilinFormIntegrandOfCoeff A.1 hu1 hu1
    let crossInner : E → ℝ := fun x =>
      (2 * η x * ψ x) *
        inner ℝ (matMulE (A.1.a x) (hu1.weakGrad x)) (superFderivVec η x)
    let coreIntegrand : E → ℝ := fun x =>
      η x ^ 2 * deriv (superExactShiftReg ε a) (u x) * Equad x + crossInner x
    ∀ x, coreIntegrand x = bilinFormIntegrandOfCoeff A.1 hu1 hwφ x := by
  intro hwφ ψ Equad crossInner coreIntegrand x
  by_cases hx : x ∈ tsupport η
  · have hux_pos : 0 < u x := hu_pos x (hη_support_unit hx)
    have hφformula :
        hwφ.weakGrad x =
          (2 * η x * ψ x) • superFderivVec η x +
            (η x ^ 2 * deriv (superExactShiftReg ε a) (u x)) • hu1.weakGrad x := by
      apply PiLp.ext
      intro i
      change
        (superExactTestCutoffWitness (d := d) (u := u) (η := η) (ε := ε) (a := a)
          (s := 1) (Cη := Cη) hε ha hu1 hη hη_bound hη_grad_bound hη_support_unit).weakGrad x i =
          (2 * η x * ψ x) * superFderivVec η x i +
            (η x ^ 2 * deriv (superExactShiftReg ε a) (u x)) * hu1.weakGrad x i
      simpa [ψ, superFderivVec_apply, mul_assoc, mul_left_comm, mul_comm] using
        (superExactTestCutoffWitness_grad (d := d) (u := u) (η := η) (ε := ε) (a := a)
          (s := 1) (Cη := Cη) hε ha hu1 hη hη_bound hη_grad_bound hη_support_unit x i)
    calc
      coreIntegrand x
          = η x ^ 2 * deriv (superExactShiftReg ε a) (u x) * Equad x + crossInner x := by
              rfl
      _ = bilinFormIntegrandOfCoeff A.1 hu1 hwφ x := by
            dsimp [crossInner, Equad, ψ]
            change
              η x ^ 2 * deriv (superExactShiftReg ε a) (u x) *
                  inner ℝ (matMulE (A.1.a x) (hu1.weakGrad x)) (hu1.weakGrad x) +
                (2 * η x * superExactShiftPow ε a (u x)) *
                  inner ℝ (matMulE (A.1.a x) (hu1.weakGrad x)) (superFderivVec η x) =
              inner ℝ (matMulE (A.1.a x) (hu1.weakGrad x)) (hwφ.weakGrad x)
            rw [hφformula, inner_add_right, inner_smul_right, inner_smul_right]
            ring
  · have hηx : η x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hφgrad_zero : hwφ.weakGrad x = 0 := by
      apply PiLp.ext
      intro i
      have hformula :
          hwφ.weakGrad x i =
            2 * η x * (fderiv ℝ η x) (EuclideanSpace.single i 1) *
              superExactShiftPow ε a (u x) +
            η x ^ 2 * deriv (superExactShiftReg ε a) (u x) * hu1.weakGrad x i := by
        simpa [hwφ, mul_assoc, mul_left_comm, mul_comm] using
          (superExactTestCutoffWitness_grad (d := d) (u := u) (η := η) (ε := ε) (a := a)
            (s := 1) (Cη := Cη) hε ha hu1 hη hη_bound hη_grad_bound hη_support_unit x i)
      rw [hformula]
      have hfdi_zero :
          (fderiv ℝ η x) (EuclideanSpace.single i 1) = 0 := by
        exact fderiv_apply_zero_outside_of_tsupport_subset
          (Ω := tsupport η) (hf := hη) (hsub := subset_rfl) hx i
      simp [hηx, hfdi_zero]
    calc
      coreIntegrand x = 0 := by
        dsimp [coreIntegrand, crossInner, Equad]
        rw [hηx]
        ring
      _ = bilinFormIntegrandOfCoeff A.1 hu1 hwφ x := by
            rw [bilinFormIntegrandOfCoeff, hφgrad_zero]
            simp
end DeGiorgi
