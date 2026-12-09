-- Prove2me | solution 1 for Noba2021.Bridges.cashLimitOrder
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:05:27.05933+00:00
-- url     : https://prove2.me/submissions/53635168-266d-46f2-93aa-bef095ef9cfa

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (l r : ℕ → ℝ≥0∞) (L R : ℝ≥0∞)
    (hl : Tendsto l atTop (𝓝 L)) (hr : ∀ n, r n ≤ R) (hR : R < ⊤)
    (β B : ℝ) (hβ : 0 ≤ β) (z : ℕ → ℝ) (hz : Tendsto z atTop (𝓝 0))
    (hf : ∀ n, (l n : EReal) - (β : EReal)*(r n : EReal) + (z n : EReal) ≤ (B : EReal)) :
    (L : EReal) - (β : EReal)*(R : EReal) ≤ (B : EReal) := by
  let c := β*R.toReal
  have hc : (c : EReal) = (β : EReal)*(R : EReal) := by
    change ((β*R.toReal : ℝ) : EReal) = _
    rw [EReal.coe_mul,EReal.coe_ennreal_toReal hR.ne]
  have hb (n : ℕ) : (l n : EReal) ≤ ((B-z n+c : ℝ) : EReal) := by
    have hrt : r n < ⊤ := (hr n).trans_lt hR
    have hreal : (r n).toReal ≤ R.toReal := ENNReal.toReal_mono hR.ne (hr n)
    have hcost : β*(r n).toReal ≤ c := mul_le_mul_of_nonneg_left hreal hβ
    have hcost' : (β : EReal)*(r n : EReal) ≤ (c : EReal) := by
      rw [← EReal.coe_ennreal_toReal hrt.ne,← EReal.coe_mul]
      exact EReal.coe_le_coe_iff.mpr hcost
    have hm : (l n : EReal) - (c : EReal) + (z n : EReal) ≤ (B : EReal) := by
      apply le_trans _ (hf n)
      simp only [sub_eq_add_neg]
      gcongr
      exact EReal.neg_le_neg_iff.mpr hcost' 
    have hm' := (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _))
      (Or.inl (EReal.coe_ne_top _))).2 hm
    have hv := (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _))
      (Or.inl (EReal.coe_ne_top _))).1 hm'
    simpa only [EReal.coe_sub,EReal.coe_add] using hv
  have hL : Tendsto (fun n => (l n : EReal)) atTop (𝓝 (L : EReal)) :=
    (continuous_coe_ennreal_ereal.tendsto L).comp hl
  have hB : Tendsto (fun n => ((B-z n+c : ℝ) : EReal)) atTop (𝓝 ((B+c : ℝ) : EReal)) := by
    have ht : Tendsto (fun n => B-z n+c) atTop (𝓝 (B+c)) := by
      simpa only [sub_zero] using ((tendsto_const_nhds.sub hz).add_const c)
    exact (continuous_coe_real_ereal.tendsto _).comp ht
  rw [← hc]
  apply EReal.sub_le_of_le_add
  rw [← EReal.coe_add]
  exact le_of_tendsto_of_tendsto' hL hB hb
