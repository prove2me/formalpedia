-- Prove2me | solution 1 for CVQKD.Discrete.row_residual
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:19:58.263508+00:00
-- url     : https://prove2.me/submissions/e063ea02-ea6e-4dee-8c9a-84fbc49dd352

import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_19.hex_0c.Def_CVQKD_Discrete_Gaussian_Recovered
import Definitions.hex_91.hex_7b.Def_CVQKD_Discrete_Protocol_JointFilter
import Theorems.hex_49.hex_89.Thm_CVQKD_Discrete_joint_equation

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
variable {S : H →L[ℂ] H} (hS : S.IsPositive) (A : G →L[ℂ] H)

theorem solution (u : H) {s : ℝ} (hs : 0 < s) (hu : S u = (s:ℂ) • u) :
    ∃ z : H, adjoint A u - jointAdjoint hS A u = adjoint A z ∧
      ∀ e : H, ∀ q : ℝ, 0 ≤ q → A (adjoint A e) = (q:ℂ) • e →
        inner ℂ e z = ((q/(s+q) : ℝ):ℂ) * inner ℂ e u := by
  let V := jointAdjoint hS A
  let z := (s:ℂ)⁻¹ • A (V u)
  have hn : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hz : (s:ℂ) • z = A (V u) := smul_inv_smul₀ hn _
  have hv : adjoint A u - V u = adjoint A z := by
    have h : V (S u) = adjoint A (S u - A (V u)) := joint_equation hS A u
    rw [hu,← hz,← smul_sub,map_smul,map_smul,map_sub] at h
    rw [smul_right_injective _ hn h,sub_sub_cancel]
  refine ⟨z,hv,?_⟩
  intro e q hq he
  have hh : (s:ℂ) • z = A (adjoint A u) - A (adjoint A z) := by
    rw [hz,← map_sub,← hv,sub_sub_cancel]
  have hi (w : H) : inner ℂ e (A (adjoint A w)) = (q:ℂ) * inner ℂ e w := by
    rw [← adjoint_inner_left,adjoint_inner_right,he,inner_smul_left,Complex.conj_ofReal]
  have h := congrArg (fun w : H => inner ℂ e w) hh
  simp only [inner_smul_right,inner_sub_right,hi] at h
  have hn' : ((s+q:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  apply mul_left_cancel₀ hn'
  rw [← mul_assoc,Complex.ofReal_div,mul_div_cancel₀ _ hn',Complex.ofReal_add]
  linear_combination h
