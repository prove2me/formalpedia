-- Prove2me | solution 1 for Auto.aux_integralFctKernel_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T19:56:08.088404+00:00
-- url     : https://prove2.me/submissions/7162f47d-2a3c-4f1c-8c2b-032ebfc731dd

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Theorems.hex_1b.hex_fe.Thm_Auto_aux_integralFctKernelAtScale_triple_integrable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
universe u
namespace Auto
theorem _root_.solution (psi : SchwartzMap ℝ ℝ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin 2) =>
      (integralFctKernel (fun x => psi x) u : ℂ)) := by
  let k : ℝ → EuclideanSpace ℝ (Fin 2) → ℂ := fun t u =>
    (aux_bf_realRescaled t (fun x => psi x) (u 0) *
      aux_bf_realRescaled t (fun x => psi x) (u 1) * t⁻¹ : ℂ)
  have hk : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => k q.1 q.2)
      ((volume.restrict (Icc (1 : ℝ) 2)).prod volume) := by
    simpa [k] using aux_integralFctKernelAtScale_triple_integrable psi 1 (by norm_num)
  have hkernel :
      (fun u : EuclideanSpace ℝ (Fin 2) =>
        (integralFctKernel (fun x => psi x) u : ℂ)) =
        fun u => ∫ t : ℝ in Icc (1 : ℝ) 2, k t u := by
    funext u
    change (↑(∫ t : ℝ in Icc (1 : ℝ) 2,
      aux_bf_realRescaled t (fun x => psi x) (u 0) *
        aux_bf_realRescaled t (fun x => psi x) (u 1) * t⁻¹) : ℂ) = _
    simpa [k] using
      (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Icc (1 : ℝ) 2))
        (f := fun t : ℝ =>
          aux_bf_realRescaled t (fun x => psi x) (u 0) *
            aux_bf_realRescaled t (fun x => psi x) (u 1) * t⁻¹)).symm
  rw [hkernel]
  exact hk.integral_prod_right
end Auto
