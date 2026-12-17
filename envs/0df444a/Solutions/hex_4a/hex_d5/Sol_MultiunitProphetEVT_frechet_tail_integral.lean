-- Prove2me | solution 1 for MultiunitProphetEVT.frechet_tail_integral
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:47:32.90109+00:00
-- url     : https://prove2.me/submissions/f28510eb-028d-4124-a6c6-d2316e835e42

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Theorems.hex_d6.hex_30.Thm_MultiunitProphetEVT_frechet_tail_regVar
import Theorems.hex_ac.hex_9e.Thm_monotoneRegularVariationIntegratedTailV1

open MultiunitProphetEVT MeasureTheory ProbabilityTheory Filter Set

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (γ : ℝ)
    (hγ : γ ∈ Ioo (0 : ℝ) 1) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) :
    (∀ x : ℝ, IntegrableOn (tailF μ) (Ioi x)) ∧
      (∀ x : ℝ, 0 < ∫ u in Ioi x, tailF μ u) ∧
      Tendsto (fun x : ℝ => (∫ u in Ioi x, tailF μ u) / (x * tailF μ x)) atTop
        (nhds (γ / (1 - γ))) ∧
      ∀ c : ℝ, 0 < c → Tendsto (fun x : ℝ => (∫ u in Ioi (c * x), tailF μ u) /
        (∫ u in Ioi x, tailF μ u)) atTop (nhds (c ^ (1 - 1 / γ))) := by
  obtain ⟨hγ0, hγ1⟩ := hγ
  obtain ⟨hpos, hrv⟩ := frechet_tail_regVar μ γ hγ0 hD
  have hmono : ∀ x y : ℝ, 0 < x → x ≤ y → tailF μ y ≤ tailF μ x := by
    intro x y _ hxy; unfold tailF; linarith [(cdf μ).mono hxy]
  have hmeas : Measurable (tailF μ) := by
    have : Measurable (fun x => cdf μ x) := (cdf μ).mono.measurable
    unfold tailF; exact measurable_const.sub this
  have hrho : -1 / γ < -1 := by
    rw [div_lt_iff₀ hγ0]; linarith
  have hR : Kyprianou.Ch05.RegularlyVaryingAtInfinity (tailF μ) (-1 / γ) :=
    ⟨fun x _ => hpos x, hrv⟩
  obtain ⟨hK, hRV⟩ := monotoneRegularVariationIntegratedTailV1 (tailF μ) (-1 / γ) hrho hR hmono hmeas
  have hle1 : ∀ x, tailF μ x ≤ 1 := fun x => by unfold tailF; linarith [cdf_nonneg μ x]
  have hnn : ∀ x, 0 ≤ tailF μ x := fun x => (hpos x).le
  -- integrability on Ioi x for x > 0
  have hint_pos : ∀ x : ℝ, 0 < x → IntegrableOn (tailF μ) (Ioi x) := by
    intro x hx
    by_contra h
    have := hRV.1 x hx
    simp only at this
    rw [integral_undef h] at this
    exact lt_irrefl _ this
  have hint : ∀ x : ℝ, IntegrableOn (tailF μ) (Ioi x) := by
    intro x
    have h1 : IntegrableOn (tailF μ) (Ioc x 1) := by
      refine Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne
        hmeas.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn y)]; exact hle1 y
    have h2 := hint_pos 1 one_pos
    rcases le_or_gt x 1 with hx | hx
    · rw [← Ioc_union_Ioi_eq_Ioi hx]; exact h1.union h2
    · exact h2.mono_set (Ioi_subset_Ioi hx.le)
  refine ⟨hint, fun x => ?_, ?_, ?_⟩
  · -- positivity for all x
    have h1 := hRV.1 (max x 1) (lt_of_lt_of_le one_pos (le_max_right _ _))
    calc (0 : ℝ) < ∫ u in Ioi (max x 1), tailF μ u := h1
      _ ≤ ∫ u in Ioi x, tailF μ u :=
          setIntegral_mono_set (hint x) (Eventually.of_forall fun y => hnn y)
            (Eventually.of_forall (Ioi_subset_Ioi (le_max_left x 1)))
  · have h1 : (1 : ℝ) - γ ≠ 0 := by linarith
    have h2 : -1 / γ + 1 ≠ 0 := by
      intro h; field_simp at h; linarith
    have : -1 / (-1 / γ + 1) = γ / (1 - γ) := by
      rw [div_eq_div_iff h2 h1]
      field_simp
      ring
    rw [← this]; exact hK
  · intro c hc
    have := hRV.2 c hc
    rw [show (1 : ℝ) - 1 / γ = -1 / γ + 1 by ring]; exact this
