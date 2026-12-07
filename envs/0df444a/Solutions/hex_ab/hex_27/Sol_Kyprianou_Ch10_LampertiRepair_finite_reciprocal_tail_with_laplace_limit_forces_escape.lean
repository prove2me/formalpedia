-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.finite_reciprocal_tail_with_laplace_limit_forces_escape
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T14:57:52.094316+00:00
-- url     : https://prove2.me/submissions/1b53b0c4-ab37-4ee8-ad5a-5e908297014c

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10

theorem solution (f : ℝ → ℝ) (q : ℝ) (hq : 0 < q) (L : ℝ)
    (hL : Tendsto (fun t => Real.exp (-(q * f t))) atTop (𝓝 L))
    (hFin : (∫⁻ t in Ioi (0 : ℝ), Clock.positiveReciprocal (f t)) < ⊤) :
    Tendsto f atTop atTop := by
  have hL0 : 0 ≤ L := ge_of_tendsto hL (Eventually.of_forall fun _ => Real.exp_nonneg _)
  have he : L = 0 := by
    by_contra hNe
    have hLp : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hNe)
    have hLarge : Tendsto (fun b : ℝ => Real.exp (-(q*b))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        ((tendsto_const_mul_atTop_of_pos hq).mpr tendsto_id))
    obtain ⟨b,hb,hbE⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      (hLarge.eventually_lt_const (half_pos hLp))).exists
    obtain ⟨r,hr⟩ := eventually_atTop.1 (Filter.Tendsto.eventually_const_lt (half_lt_self hLp) hL)
    let R : ℝ := max r 1
    have hR : Ici R ⊆ Ioi (0 : ℝ) := fun t ht =>
      (show (0 : ℝ) < 1 by norm_num).trans_le ((le_max_right r 1).trans ht)
    have hLim (t : ℝ) (ht : t ∈ Ici R) : f t ≤ b := by
      have hh := hr t ((le_max_left r 1).trans ht)
      change L / 2 < Real.exp (-(q * f t)) at hh
      have h := Real.exp_lt_exp.mp (hbE.trans hh)
      by_contra! hnew
      nlinarith
    let a := ENNReal.ofReal b⁻¹
    have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hb)).ne'
    have hComp : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ici R), a ≤ Clock.positiveReciprocal (f t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      by_cases hp : 0 < f t
      · have hInv : b⁻¹ ≤ (f t)⁻¹ := by
          simpa only [one_div] using one_div_le_one_div_of_le hp (hLim t ht)
        simpa [Clock.positiveReciprocal,hp,a] using ENNReal.ofReal_le_ofReal hInv
      · simp [Clock.positiveReciprocal,hp]
    have hInf : (∫⁻ t in Ici R, a) = ⊤ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ici, ENNReal.mul_top ha]
    have hh := (lintegral_mono_ae hComp).trans (lintegral_mono_set hR)
    rw [hInf] at hh
    exact hFin.not_ge hh
  rw [he] at hL
  apply tendsto_atTop.2
  intro b
  filter_upwards [hL.eventually_lt_const (Real.exp_pos (-(q*b)))] with t ht
  have hh := Real.exp_lt_exp.mp ht
  nlinarith
