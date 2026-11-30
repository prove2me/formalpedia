-- Prove2me | solution 1 for JLPotAB.ab_density
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:13:28.679858+00:00
-- url     : https://prove2.me/submissions/2695ac1c-b5ef-4d89-a976-fd6c30e05f4a

import Mathlib
import Definitions.hex_1f.hex_c7.Def_JLPot_Framework
import Definitions.hex_e0.hex_60.Def_JLPot_AB

open MeasureTheory Set

namespace ADAux
open JLPot

variable {n : ℕ}

theorem bidCDF_mono (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ i, IsFiniteMeasure (μ i)]
    (w : Fin (n + 1)) : Monotone (bidCDF μ w) := by
  intro a b hab
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (fun p (hp : p.2 ≤ a) => show p.2 ≤ b from le_trans hp hab))

/-- The bid marginal of an interval. -/
theorem map_Ioc (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ i, IsFiniteMeasure (μ i)]
    (w : Fin (n + 1)) (c b : ℝ) (hcb : c ≤ b) :
    ((μ w).map Prod.snd) (Ioc c b) = ENNReal.ofReal (bidCDF μ w b - bidCDF μ w c) := by
  have hIic : ∀ t, ((μ w).map Prod.snd) (Iic t) = ENNReal.ofReal (bidCDF μ w t) := by
    intro t
    rw [Measure.map_apply measurable_snd measurableSet_Iic, bidCDF,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rfl
  have hu : ((μ w).map Prod.snd) (Iic b) =
      ((μ w).map Prod.snd) (Iic c) + ((μ w).map Prod.snd) (Ioc c b) := by
    conv_lhs => rw [← Iic_union_Ioc_eq_Iic hcb]
    exact measure_union (Set.disjoint_left.2 (fun x hx hx' => not_lt.2 hx hx'.1))
      measurableSet_Ioc
  rw [hIic, hIic] at hu
  have hc0 : 0 ≤ bidCDF μ w c := ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_sub _ hc0, hu, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]

/-- FTC on an interval strictly above `g`. -/
theorem ftc (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (g V : ℝ) (h : Reg μ g V)
    (w : Fin (n + 1)) (c b : ℝ) (hgc : g < c) (hcb : c ≤ b) :
    ∫⁻ x in Ioc c b, ENNReal.ofReal (deriv (bidCDF μ w) x) =
      ENNReal.ofReal (bidCDF μ w b - bidCDF μ w c) := by
  have := h.prob
  obtain ⟨K, hK⟩ := h.lip w c b hgc
  have hK' : LipschitzOnWith K (bidCDF μ w) (uIcc c b) := by rwa [uIcc_of_le hcb]
  have hAC := hK'.absolutelyContinuousOnInterval
  have hI := hAC.integral_deriv_eq_sub
  have hint := hAC.intervalIntegrable_deriv
  rw [intervalIntegral.integral_of_le hcb] at hI
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcb] at hint
  rw [← hI, ofReal_integral_eq_lintegral_ofReal hint]
  exact Filter.Eventually.of_forall (fun x => (bidCDF_mono μ w).deriv_nonneg)

end ADAux

open JLPot JLPotAB MeasureTheory Set in
theorem solution {n : ℕ} (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (g V : ℝ) (h : Reg μ g V)
    (w : Fin (n + 1)) (f : ℝ → ENNReal) (hf : Measurable f) :
    ∫⁻ p, (if g < p.2 then f p.2 else 0) ∂(μ w) =
      ∫⁻ b in Ioi g, ENNReal.ofReal (deriv (bidCDF μ w) b) * f b := by
  have := h.prob
  set ν : Measure ℝ := (μ w).map Prod.snd with hν
  have : IsFiniteMeasure ν := by rw [hν]; infer_instance
  set d : ℝ → ENNReal := fun x => ENNReal.ofReal (deriv (bidCDF μ w) x) with hd
  have hdm : Measurable d := ENNReal.measurable_ofReal.comp (measurable_deriv _)
  set m2 : Measure ℝ := volume.withDensity d with hm2
  -- agreement on intervals strictly above g
  have hagree : ∀ c b, g < c → ν (Ioc c b) = m2 (Ioc c b) := by
    intro c b hgc
    rw [hm2, withDensity_apply _ measurableSet_Ioc]
    rcases le_or_gt c b with hcb | hcb
    · rw [hν, ADAux.map_Ioc μ w c b hcb, ADAux.ftc μ g V h w c b hgc hcb]
    · rw [Ioc_eq_empty (not_lt.2 hcb.le)]; simp
  -- the interval with lower endpoint truncated above g
  have hUnion : ∀ c b, Ioc c b ∩ Ioi g = ⋃ k : ℕ, Ioc (max c (g + 1 / ((k : ℝ) + 1))) b := by
    intro c b
    ext x
    simp only [mem_inter_iff, mem_Ioc, mem_Ioi, mem_iUnion, max_lt_iff]
    constructor
    · rintro ⟨⟨hcx, hxb⟩, hgx⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hgx)
      exact ⟨k, ⟨hcx, by linarith⟩, hxb⟩
    · rintro ⟨k, ⟨hcx, hgx⟩, hxb⟩
      have : (0:ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      exact ⟨⟨hcx, hxb⟩, by linarith⟩
  have hmono : ∀ c b, Monotone (fun k : ℕ => Ioc (max c (g + 1 / ((k : ℝ) + 1))) b) := by
    intro c b k l hkl
    apply Ioc_subset_Ioc_left
    apply max_le_max le_rfl
    have hk : (0:ℝ) < (k : ℝ) + 1 := by positivity
    have : (k : ℝ) + 1 ≤ (l : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hkl 1
    have := one_div_le_one_div_of_le hk this
    linarith
  have hres : ν.restrict (Ioi g) = m2.restrict (Ioi g) := by
    refine Measure.ext_of_Ioc' _ _ (fun a b _ => measure_ne_top _ _) ?_
    intro c b _
    rw [Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
      hUnion, (hmono c b).measure_iUnion, (hmono c b).measure_iUnion]
    congr 1
    funext k
    have : (0:ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact hagree _ _ (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  have hL : ∫⁻ p, (if g < p.2 then f p.2 else 0) ∂(μ w) = ∫⁻ b, (Ioi g).indicator f b ∂ν := by
    rw [hν, lintegral_map (hf.indicator measurableSet_Ioi) measurable_snd]
    rfl
  rw [hL, lintegral_indicator measurableSet_Ioi, hres, hm2,
    restrict_withDensity measurableSet_Ioi, lintegral_withDensity_eq_lintegral_mul _ hdm hf]
  rfl
