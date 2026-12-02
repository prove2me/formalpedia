-- Prove2me | solution 1 for DeGiorgi.moser_tendsto_eLpNorm_zero_of_dominated
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:38:06.269775+00:00
-- url     : https://prove2.me/submissions/105469c6-36ef-4acd-90f4-28ff793947e2

import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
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
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {μ : Measure E}
    {F : ℕ → E → ℝ} {H : E → ℝ}
    (hH_memLp : MemLp H 2 μ)
    (hF_meas : ∀ n, AEStronglyMeasurable (F n) μ)
    (hdom : ∀ n, ∀ᵐ x ∂μ, |F n x| ≤ H x)
    (hF_ae : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (nhds 0)) :
    Tendsto (fun n => eLpNorm (F n) 2 μ) atTop (nhds 0) := by
  have huiH : UnifIntegrable (fun _ : ℕ => H) 2 μ := by
    simpa using
      (MeasureTheory.unifIntegrable_const (p := (2 : ENNReal))
        (by norm_num) (by simp) hH_memLp)
  have huiF : UnifIntegrable F 2 μ := by
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := huiH hε
    refine ⟨δ, hδ, fun n s hs hμs => ?_⟩
    calc
      eLpNorm (s.indicator (F n)) 2 μ ≤ eLpNorm (s.indicator H) 2 μ := by
        refine eLpNorm_mono_ae_real ?_
        filter_upwards [hdom n] with x hx
        by_cases hxs : x ∈ s
        · simpa [Set.indicator_of_mem, hxs] using hx
        · simp [Set.indicator_of_notMem, hxs]
      _ ≤ ENNReal.ofReal ε := hδ' 0 s hs hμs
  have hutH : UnifTight (fun _ : ℕ => H) 2 μ := by
    exact MeasureTheory.unifTight_const (p := (2 : ENNReal)) (by simp) hH_memLp
  have hutF : UnifTight F 2 μ := by
    intro ε hε
    obtain ⟨s, hμs, hs'⟩ := hutH hε
    refine ⟨s, hμs, fun n => ?_⟩
    calc
      eLpNorm (sᶜ.indicator (F n)) 2 μ ≤ eLpNorm (sᶜ.indicator H) 2 μ := by
        refine eLpNorm_mono_ae_real ?_
        filter_upwards [hdom n] with x hx
        by_cases hxs : x ∈ sᶜ
        · simpa [Set.indicator_of_mem, hxs] using hx
        · simp [Set.indicator_of_notMem, hxs]
      _ ≤ ε := hs' 0
  have hLpF0 :
      Tendsto (fun n => eLpNorm (F n - fun _ => (0 : ℝ)) 2 μ) atTop (nhds 0) := by
    exact
      MeasureTheory.tendsto_Lp_of_tendsto_ae
        (μ := μ) (p := (2 : ENNReal)) (hp := by norm_num) (hp' := by simp)
        (haef := hF_meas) (hg' := MeasureTheory.MemLp.zero' (p := (2 : ENNReal)) (μ := μ))
        huiF hutF hF_ae
  have hEq0 :
      (fun n => eLpNorm (F n - fun _ => (0 : ℝ)) 2 μ) =
        (fun n => eLpNorm (F n) 2 μ) := by
    funext n
    congr 1
    ext x
    simp
  rw [hEq0] at hLpF0
  exact hLpF0
end DeGiorgi
