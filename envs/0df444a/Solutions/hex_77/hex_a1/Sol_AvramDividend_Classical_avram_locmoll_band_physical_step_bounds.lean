-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_physical_step_bounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:37:01.884359+00:00
-- url     : https://prove2.me/submissions/bce3c88c-916d-4029-bc18-f16d20f3daf4

import Mathlib
import Theorems.hex_99.hex_0d.Thm_AvramDividend_Classical_avram_locmoll_band_frozen_reserve_bounds
import Theorems.hex_a3.hex_a9.Thm_AvramDividend_Classical_avram_p4_d_dividend_original_paymentTimes_measurableSet
import Theorems.hex_95.hex_3f.Thm_AvramDividend_Classical_dividendStrategy_le_rightLimit
import Theorems.hex_6e.hex_3b.Thm_AvramDividend_Classical_avram_gledger87_original_strict_rightlimit_le_later_dividend
import Theorems.hex_f7.hex_ee.Thm_AvramDividend_Classical_avram_wave3_03_dividendStrategy_rightLimit_monotone
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hGen : ∀ y : ℝ, δ ≤ y → ENNReal.ofReal y ≤ C →
      X.GeneratorIntegrable g y ∧ X.generator g y - q * g y ≤ 0)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (ω : Ω) (a b c : ℕ → ℝ → ℝ) :
    let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0) + 1)
    let k : ℕ → ℕ := fun n => m n + 1
    let Q : ℝ → ℝ → ℝ := fun a b => if a = b then deriv g a else (g a - g b) / (a - b)
    let μ := (dividendMeasure D ω).restrict
      (paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ))
    let A : ℝ → ℝ := fun t => riskProcess X x D t.toNNReal ω
    let B : ℝ → ℝ := fun t => x + X.X t.toNNReal ω - rightLimit D t.toNNReal ω
    let E : ℝ → ℝ := fun t => Real.exp (-(q * t))
    let F : ℕ → ℝ → ℝ := fun n t => E t - c n t * Q (a n t) (b n t)
    (∀ n t, t ∈ paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ) →
        (t = 0 → a n t = x ∧ b n t = x - rightLimit D 0 ω ∧ c n t = 1) ∧
        (0 < t → ∃ i < k n,
          let l := min (u n i) (θ ω)
          let r := min (u n (i + 1)) (θ ω)
          (l : ℝ) < t ∧ t ≤ (r : ℝ) ∧
          a n t = x + X.X r ω - rightLimit D l ω ∧
          b n t = (if r = θ ω ∧ ¬ (r = 0 ∨ (r : ℝ≥0∞) < ruinTime X x D ω)
            then riskProcess X x D r ω else x + X.X r ω - rightLimit D r ω) ∧
          c n t = Real.exp (-(q * (r : ℝ))))) →
    ∃ L : ℝ, (∀ᵐ t ∂μ, B t ≤ A t ∧ ∀ n, b n t ≤ a n t) ∧
      ∀ n, ∀ᵐ t ∂μ, a n t ∈ Icc (-L) L ∧ b n t ∈ Icc (-L) L ∧
        b n t ≤ a n t ∧ |c n t| ≤ 1 ∧ |E t| ≤ 1 := by 
  dsimp only
  intro hcell
  let S := paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ)
  have hS : MeasurableSet S := (avram_p4_d_dividend_original_paymentTimes_measurableSet _).inter measurableSet_Iic
  obtain ⟨L,hL,hxL,hzero,hf,hpre⟩ :=
    avram_locmoll_band_frozen_reserve_bounds X x D hD.1.1 ω (θ ω)
  have hpoint : ∀ n t, t ∈ S → a n t ∈ Icc (-L) L ∧ b n t ∈ Icc (-L) L ∧
      b n t ≤ a n t ∧ |c n t| ≤ 1 ∧ |Real.exp (-(q * t))| ≤ 1 := by
    intro n t ht
    have hE : |Real.exp (-(q * t))| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [ht.1.1])
    by_cases hz : t = 0
    · subst t
      obtain ⟨ha,hb,hc⟩ := (hcell n 0 ht).1 rfl
      rw [ha,hb,hc]
      have h := dividendStrategy_le_rightLimit D hD.1.1 ω 0
      rw [hD.1.1.1 ω] at h
      exact ⟨hxL,hzero,by linarith,by simp,hE⟩
    · have hp : 0 < t := lt_of_le_of_ne ht.1.1 (Ne.symm hz)
      obtain ⟨i,hi,hl,hr,ha,hb,hc⟩ := (hcell n t ht).2 hp
      let l := min ((i : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0) + 1)) (θ ω)
      let r := min (((i+1 : ℕ) : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0) + 1)) (θ ω)
      have hlr : l < r := NNReal.coe_lt_coe.mp (hl.trans_le hr)
      have hlt : l ≤ θ ω := min_le_right _ _
      have hrt : r ≤ θ ω := min_le_right _ _
      rw [ha,hb,hc]
      change (x + X.X r ω - rightLimit D l ω) ∈ Icc (-L) L ∧ _ 
      refine ⟨hf l r hlt hrt,?_,?_,?_,hE⟩
      · split
        · exact hpre r hrt
        · exact hf r r hrt hrt
      · split
        · have h := avram_gledger87_original_strict_rightlimit_le_later_dividend D hD.1.1 ω l r hlr
          change x + X.X r ω - D r ω ≤ x + X.X r ω - rightLimit D l ω
          linarith
        · have h := avram_wave3_03_dividendStrategy_rightLimit_monotone D hD.1.1 ω hlr.le
          linarith
      · rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq.le r.2))
  refine ⟨L,?_,fun n => (ae_restrict_mem hS).mono (hpoint n)⟩
  filter_upwards [ae_restrict_mem hS] with t ht
  refine ⟨?_,fun n => (hpoint n t ht).2.2.1⟩
  have h := dividendStrategy_le_rightLimit D hD.1.1 ω t.toNNReal
  change x + X.X t.toNNReal ω - rightLimit D t.toNNReal ω ≤ x + X.X t.toNNReal ω - D t.toNNReal ω
  linarith
