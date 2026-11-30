-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.BaseEtale.exists_analytic_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:45:56.20849+00:00
-- url     : https://prove2.me/submissions/da45ae77-9c74-4390-a515-65f95e547f60

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_5b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsValueAtOfTorus
import Definitions.hex_a3.hex_df.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AevalNeZeroOfNotMem
import Definitions.hex_ec.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Values
import Definitions.hex_27.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticSeventh
import Theorems.hex_eb.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseEtale_exists_analytic_zero
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BaseEtale
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
namespace GlobalTheory.CompanionTheory.Ar.PB.BaseEtale
theorem _root_.solution (a : ℕ → W → ℂ) (n : ℕ) (w₀ : W) (θ₀ : ℂ)
    (ha : ∀ e < n, AnalyticAt ℂ (a e) w₀)
    (h0 : (∑ e ∈ Finset.range n, Polynomial.C (a e w₀) * Polynomial.X ^ e).eval θ₀ = 0)
    (h1 : (Polynomial.derivative (∑ e ∈ Finset.range n, Polynomial.C (a e w₀) * Polynomial.X ^ e)).eval θ₀ ≠ 0) :
    ∃ (U : Set W) (ε : ℝ) (r : W → ℂ), IsOpen U ∧ w₀ ∈ U ∧ 0 < ε ∧ AnalyticOnNhd ℂ r U ∧
      ∀ w ∈ U, ∀ θ : ℂ, ‖θ - θ₀‖ < ε →
        (∑ e ∈ Finset.range n, Polynomial.C (a e w) * Polynomial.X ^ e).eval θ = 0 → θ = r w := by
  let f : W × ℂ → ℂ := fun x => (∑ e ∈ Finset.range n, Polynomial.C (a e x.1) * Polynomial.X ^ e).eval x.2
  have hfe : f = fun x => ∑ e ∈ Finset.range n, a e x.1 * x.2 ^ e := by
    funext x
    simp [f, Polynomial.eval_finset_sum]
  have hf : AnalyticAt ℂ f (w₀, θ₀) := by
    rw [hfe]
    refine Finset.analyticAt_fun_sum _ fun e he => ?_
    have h2 : AnalyticAt ℂ (fun x : W × ℂ => a e x.1) (w₀, θ₀) :=
      AnalyticAt.comp (f := fun x : W × ℂ => x.1) (ha e (Finset.mem_range.1 he)) analyticAt_fst
    exact h2.mul (analyticAt_snd.pow e)
  have hline : HasDerivAt (fun θ => f (w₀, θ)) (fderiv ℂ f (w₀, θ₀) ((0 : W), (1 : ℂ))) θ₀ :=
    hf.differentiableAt.hasFDerivAt.comp_hasDerivAt θ₀
      ((hasDerivAt_const θ₀ w₀).prodMk (hasDerivAt_id θ₀))
  have hpoly := (∑ e ∈ Finset.range n, Polynomial.C (a e w₀) * Polynomial.X ^ e).hasDerivAt θ₀
  have hd : fderiv ℂ f (w₀, θ₀) ((0 : W), (1 : ℂ)) ≠ 0 := by
    rw [hline.unique hpoly]
    exact h1
  exact exists_analytic_zero f (w₀, θ₀) hf h0 hd
end GlobalTheory.CompanionTheory.Ar.PB.BaseEtale
