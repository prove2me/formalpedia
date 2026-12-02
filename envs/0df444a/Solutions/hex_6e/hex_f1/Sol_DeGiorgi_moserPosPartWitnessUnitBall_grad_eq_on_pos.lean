-- Prove2me | solution 1 for DeGiorgi.moserPosPartWitnessUnitBall_grad_eq_on_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:43:33.499019+00:00
-- url     : https://prove2.me/submissions/70d8ffd6-ae20-403d-b5e4-977f76394cdc

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_f1.hex_d5.Thm_DeGiorgi_positivePartSub_grad_eq_on_superlevel
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ}
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) 1)),
      0 < u x →
        (moserPosPartWitnessUnitBall (d := d) (u := u) hu1).weakGrad x = hu1.weakGrad x := by
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E) 1)) := by
    rw [isFiniteMeasure_restrict]
    exact measure_ball_lt_top.ne
  let happrox0 :=
    moser_shiftApprox_on_ball_of_unitBall (d := d) (u := u) (s := (1 : ℝ)) (θ := 0)
      (by norm_num) (by norm_num) hu1
  let hw0 : MemW1pWitness 2 (positivePartSub u 0) (Metric.ball (0 : E) 1) :=
    positivePartSub_memW1pWitness_on_ball (d := d) (x₀ := (0 : E)) (s := (1 : ℝ))
      (by norm_num) hu1 0 happrox0
  have hEq : positivePartSub u 0 = fun x => max (u x) 0 := by
    funext x
    simp [positivePartSub]
  have hgrad_eq :=
    positivePartSub_grad_eq_on_superlevel (d := d) Metric.isOpen_ball hu1 hw0
  filter_upwards [hgrad_eq] with x hx hxpos
  simpa [moserPosPartWitnessUnitBall, happrox0, hw0, hEq] using (hx hxpos).symm
end DeGiorgi
