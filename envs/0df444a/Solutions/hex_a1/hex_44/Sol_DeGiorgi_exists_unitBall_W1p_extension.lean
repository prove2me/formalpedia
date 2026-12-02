-- Prove2me | solution 1 for DeGiorgi.exists_unitBall_W1p_extension
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:31:42.743359+00:00
-- url     : https://prove2.me/submissions/c79af2c8-ea29-4368-ab56-145d308e6420

import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_80.hex_0f.Def_DeGiorgi_LpFunctionToolkit
import Definitions.hex_f3.hex_4f.Def_DeGiorgi_BallExtensionEstimates
import Theorems.hex_42.hex_31.Thm_DeGiorgi_hasWeakPartials_of_global_smoothApprox
import Theorems.hex_21.hex_91.Thm_DeGiorgi_unitBallExtension_eq_of_mem_ball
import Theorems.hex_26.hex_d4.Thm_DeGiorgi_unitBallExtension_hasCompactSupport


set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {p : ℝ} (hp : 1 < p) {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u (Metric.ball (0 : E) 1)) :
    ∃ hwExt : MemW1pWitness (ENNReal.ofReal p) (unitBallExtension (d := d) u) Set.univ,
      HasCompactSupport (unitBallExtension (d := d) u) ∧
      (∀ x ∈ Metric.ball (0 : E) 1, unitBallExtension (d := d) u x = u x) ∧
      (∫⁻ x, (ENNReal.ofReal |unitBallExtension (d := d) u x|) ^ p ∂volume)
        ≤ C_unitBallExtensionFun d *
          ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume ∧
      (∫⁻ x, (ENNReal.ofReal ‖hwExt.weakGrad x‖) ^ p ∂volume)
        ≤ (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖hw.weakGrad x‖) ^ p ∂volume) +
          C_unitBallExtensionGrad d p *
            (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume +
             ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖hw.weakGrad x‖) ^ p ∂volume) := by
  -- Build the witness directly from exists_smooth_global_approx (single Classical.choose)
  rcases exists_smooth_global_approx_of_unitBallExtension (d := d) hp hw with
    ⟨Gext, huExt_memLp, hGext_comp_memLp, hfun_bound, hgrad_bound,
     Φ, hΦ_smooth, hΦ_cpt, hΦ_fun, hΦ_grad⟩
  let hwExt : MemW1pWitness (ENNReal.ofReal p) (unitBallExtension (d := d) u) Set.univ :=
    { memLp := by rw [Measure.restrict_univ]; exact huExt_memLp
      weakGrad := Gext
      weakGrad_component_memLp := by
        intro i; rw [Measure.restrict_univ]; exact hGext_comp_memLp i
      isWeakGrad :=
        hasWeakPartials_of_global_smoothApprox (d := d) hp
          huExt_memLp hGext_comp_memLp hΦ_smooth hΦ_cpt hΦ_fun hΦ_grad }
  exact ⟨hwExt,
    unitBallExtension_hasCompactSupport (d := d) u,
    fun x hx => unitBallExtension_eq_of_mem_ball (d := d) hx,
    hfun_bound, hgrad_bound⟩
end DeGiorgi
