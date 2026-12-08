-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.classicalScaleDerivativePositiveFromMixture
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:31:52.133518+00:00
-- url     : https://prove2.me/submissions/0decde85-853e-4746-8a57-0aa652c69a0b

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_e6.hex_fb.Thm_Noba2018_Periodic_cmScaleMixture
import Theorems.hex_e9.hex_72.Thm_Noba2018_Periodic_laplaceMixtureCurve
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hcm : KLP2012.CompletelyMonotoneDensity L) :
    (∀ x > 0, 0 < deriv W x) ∧ 0 < derivZeroPlus W := by
  obtain ⟨hφ,hroot,hdom⟩ := Noba2018.Periodic.Bridges.positive_root_and_scale_transform_domain
    L hL q hq
  obtain ⟨hψ,μ,hμ,_,_⟩ := cmScaleMixture L q hq W hW hcm hφ hroot.1.2
    (fun s hs => (hdom s (hφ.trans hs).le).1 hs)
  letI : IsFiniteMeasure μ := hμ.1
  let α := phi L q
  let A := (deriv L.ψ α)⁻¹
  have hA : 0 < A := inv_pos.mpr hψ
  have hMix (x : ℝ) (hx : 0 < x) : W x = A*Real.exp (α*x)-
      ∫ t in Ioi (0 : ℝ), Real.exp (-x*t) ∂μ := by
    rw [hμ.2.2 x hx]
    simp only [A,α,div_eq_mul_inv]
    ring
  have hCurve := (laplaceMixtureCurve μ A α W hMix).1
  have hLower (t : ℝ) (ht : 0 < t) : A*α ≤ deriv W t := by
    have H := hCurve 1 t ht
    simp only [iteratedDeriv_one,pow_one,neg_one_mul,sub_neg_eq_add] at H
    have hi : 0 ≤ ∫ s in Ioi (0 : ℝ), s*Real.exp (-t*s) ∂μ :=
      setIntegral_nonneg measurableSet_Ioi (fun s hs => mul_nonneg (show 0 ≤ s from hs.le) (Real.exp_nonneg _))
    have he := Real.one_le_exp_iff.2 (mul_nonneg hφ.le ht.le)
    rw [H]
    exact (le_mul_of_one_le_right (mul_nonneg hA.le hφ.le) he).trans (le_add_of_nonneg_right hi)
  have hAα : 0 < A*α := mul_pos hA hφ
  have hZeroPos : 0 < derivZeroPlus W := by
    unfold derivZeroPlus
    have H : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ((A*α : ℝ) : EReal) ≤ ((deriv W t : ℝ) : EReal) :=
      by
        filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with t ht
        exact EReal.coe_le_coe_iff.2 (hLower t ht)
    exact (EReal.coe_pos.mpr hAα).trans_le (le_liminf_of_le (h := H))
  exact ⟨fun x hx => hAα.trans_le (hLower x hx),hZeroPos⟩
