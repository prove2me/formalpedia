-- Prove2me | solution 1 for DeGiorgi.exists_smooth_W12_approx_on_unitBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:56:44.944163+00:00
-- url     : https://prove2.me/submissions/5a6e462b-4317-4edf-afd1-bc8656636c7e

import Definitions.hex_76.hex_e6.Def_DeGiorgi_UnitBallApproximationCore_Dilation
import Definitions.hex_74.hex_33.Def_DeGiorgi_UnitBallApproximationCore_Approximation
import Theorems.hex_0e.hex_97.Thm_DeGiorgi_exists_smooth_W1p_approx_on_unitBall

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ}
    (hw : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    ∃ ψ : ℕ → E → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n)) ∧
      (∀ n, HasCompactSupport (ψ n)) ∧
      Tendsto
        (fun n => eLpNorm (fun x => ψ n x - u x)
          2 (volume.restrict (Metric.ball (0 : E) 1)))
        atTop (nhds 0) ∧
      (∀ i : Fin d,
        Tendsto
          (fun n => eLpNorm
            (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
            2 (volume.restrict (Metric.ball (0 : E) 1)))
          atTop (nhds 0)) := by
  let hw' : MemW1pWitness (ENNReal.ofReal (2 : ℝ)) u (Metric.ball (0 : E) 1) :=
    { memLp := by
        simpa using hw.memLp
      weakGrad := hw.weakGrad
      weakGrad_component_memLp := by
        intro i
        simpa using hw.weakGrad_component_memLp i
      isWeakGrad := hw.isWeakGrad }
  rcases exists_smooth_W1p_approx_on_unitBall (d := d) (p := (2 : ℝ)) (by norm_num) hw' with
    ⟨ψ, hψ_smooth, hψ_compact, hψ_fun, hψ_grad⟩
  refine ⟨ψ, hψ_smooth, hψ_compact, ?_, ?_⟩
  · simpa [hw'] using hψ_fun
  · intro i
    simpa [hw'] using hψ_grad i
end DeGiorgi
