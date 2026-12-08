-- Prove2me | solution 1 for BOLDSelect.Balance.gammaRate_le_mul_count_bernoulli
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:15:11.731744+00:00
-- url     : https://prove2.me/submissions/952e11cc-3750-4a57-9752-b92ee732b410

import Theorems.hex_5c.hex_03.Thm_BOLDSelect_Balance_gammaRate_le_of_mem_uIcc
import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma fb_ber_meas (θ : ℝ) (hθ : 0 < θ ∧ θ < 1) :
    let μ : Measure ℝ := ENNReal.ofReal (1 - θ) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal θ • Measure.dirac (1 : ℝ)
    IsProbabilityMeasure μ ∧ Integrable id μ ∧ ∫ t, t ∂μ = θ := by
  intro μ
  have hi : ∀ (a : ℝ) (r : ℝ≥0∞), r ≠ ⊤ → Integrable (fun t : ℝ => t) (r • Measure.dirac a) := fun a r hr =>
    (integrable_dirac (by simp)).smul_measure hr
  refine ⟨⟨?_⟩, (hi 0 _ ENNReal.ofReal_ne_top).add_measure (hi 1 _ ENNReal.ofReal_ne_top), ?_⟩
  · simp only [μ, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith [hθ.2]) hθ.1.le]
    simp
  · simp only [μ]
    rw [integral_add_measure (hi 0 _ ENNReal.ofReal_ne_top) (hi 1 _ ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal (by linarith [hθ.2]), ENNReal.toReal_ofReal hθ.1.le]
    simp

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (x y : Fin M) (μx μy : ℝ) (hμx : 0 < μx ∧ μx < 1)
    (hμy : 0 < μy ∧ μy < 1)
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 μx))
    (hθy : Tendsto (fun n => θ n y) atTop (𝓝 μy)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      gammaRate Fam (N n) (θ n) x y ≤ (N n y : ℝ≥0∞) * ENNReal.ofReal C := by
  set κ : ℝ × ℝ → ℝ := fun q => q.1 * Real.log (q.1 / q.2) +
    (1 - q.1) * Real.log ((1 - q.1) / (1 - q.2)) with hκ
  have hc : ContinuousAt κ (μx, μy) := by
    have h1 : ContinuousAt (fun q : ℝ × ℝ => q.1 / q.2) (μx, μy) :=
      continuousAt_fst.div continuousAt_snd hμy.1.ne'
    have h2 : ContinuousAt (fun q : ℝ × ℝ => (1 - q.1) / (1 - q.2)) (μx, μy) :=
      (continuousAt_const.sub continuousAt_fst).div (continuousAt_const.sub continuousAt_snd)
        (show (1 : ℝ) - μy ≠ 0 by linarith [hμy.2])
    exact (continuousAt_fst.mul (h1.log (div_ne_zero hμx.1.ne' hμy.1.ne'))).add
      ((continuousAt_const.sub continuousAt_fst).mul (h2.log (div_ne_zero
        (show (1 : ℝ) - μx ≠ 0 by linarith [hμx.2]) (show (1 : ℝ) - μy ≠ 0 by linarith [hμy.2]))))
  have hκ0 : 0 ≤ κ (μx, μy) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hμy.1 hμx.1)
    have h2 := Real.log_le_sub_one_of_pos (div_pos (show (0:ℝ) < 1 - μy by linarith [hμy.2])
      (show (0:ℝ) < 1 - μx by linarith [hμx.2]))
    have f1 : Real.log (μy / μx) = - Real.log (μx / μy) := by rw [← Real.log_inv, inv_div]
    have f2 : Real.log ((1 - μy) / (1 - μx)) = - Real.log ((1 - μx) / (1 - μy)) := by
      rw [← Real.log_inv, inv_div]
    rw [f1] at h1; rw [f2] at h2
    have g1 : μx * (-Real.log (μx / μy)) ≤ μx * (μy / μx - 1) :=
      mul_le_mul_of_nonneg_left h1 hμx.1.le
    have g2 : (1 - μx) * (-Real.log ((1 - μx) / (1 - μy))) ≤ (1 - μx) * ((1 - μy) / (1 - μx) - 1) :=
      mul_le_mul_of_nonneg_left h2 (by linarith [hμx.2])
    have k1 : μx * (μy / μx - 1) = μy - μx := by field_simp [hμx.1.ne']
    have k2 : (1 - μx) * ((1 - μy) / (1 - μx) - 1) = μx - μy := by
      field_simp [show (1 : ℝ) - μx ≠ 0 by linarith [hμx.2]]; ring
    show 0 ≤ μx * Real.log (μx / μy) + (1 - μx) * Real.log ((1 - μx) / (1 - μy))
    linarith
  refine ⟨κ (μx, μy) + 1, by linarith, ?_⟩
  have e1 : ∀ᶠ n in atTop, κ (θ n x, θ n y) < κ (μx, μy) + 1 :=
    (hc.tendsto.comp (hθx.prodMk_nhds hθy)) (Iio_mem_nhds (by linarith))
  have e2 : ∀ᶠ n in atTop, θ n x ∈ Ioo 0 1 := hθx (Ioo_mem_nhds hμx.1 hμx.2)
  have e3 : ∀ᶠ n in atTop, θ n y ∈ Ioo 0 1 := hθy (Ioo_mem_nhds hμy.1 hμy.2)
  filter_upwards [e1, e2, e3] with n h1 h2 h3
  have hs : 0 < θ n x ∧ θ n x < 1 := ⟨h2.1, h2.2⟩
  have hz : 0 < θ n y ∧ θ n y < 1 := ⟨h3.1, h3.2⟩
  have hF : ∀ z, 0 < θ n z ∧ θ n z < 1 → Fam z (θ n z) =
      ENNReal.ofReal (1 - θ n z) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (θ n z) • Measure.dirac (1 : ℝ) := by
    intro z hz
    rw [hFam, min_eq_right hz.2.le, max_eq_right hz.1.le]
  have hdom : ∀ z (u t : ℝ), (0 < u ∧ u < 1) → (0 < t ∧ t < 1) → (u, t) ∈ effDom Fam z := by
    intro z u t hu ht
    unfold effDom
    have hopen : IsOpen {p : ℝ × ℝ | (0 < p.1 ∧ p.1 < 1) ∧ (0 < p.2 ∧ p.2 < 1)} :=
      ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)).inter
        ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
    refine interior_maximal ?_ hopen ⟨hu, ht⟩
    intro p hp
    simp only [Set.mem_ofPred_eq]
    rw [rateI_bernoulli Fam hFam z p.1 p.2 hp.1 hp.2]
    exact EReal.coe_ne_top _
  have hmem : ∀ u ∈ uIcc (θ n x) (θ n y), 0 < u ∧ u < 1 := by
    intro u hu
    rcases le_total (θ n x) (θ n y) with h | h
    · rw [uIcc_of_le h] at hu
      exact ⟨lt_of_lt_of_le hs.1 hu.1, lt_of_le_of_lt hu.2 hz.2⟩
    · rw [uIcc_of_ge h] at hu
      exact ⟨lt_of_lt_of_le hz.1 hu.1, lt_of_le_of_lt hu.2 hs.2⟩
  obtain ⟨px, ix, mx⟩ := fb_ber_meas (θ n x) hs
  obtain ⟨py, iy, my⟩ := fb_ber_meas (θ n y) hz
  rw [← hF x hs] at px ix mx
  rw [← hF y hz] at py iy my
  have hle := gammaRate_le_of_mem_uIcc Fam (N n) (θ n) x y px ix mx py iy my
    (fun u hu => hdom x u _ (hmem u hu) hs) (fun u hu => hdom y u _ (hmem u hu) hz)
    (θ n x) left_mem_uIcc
  have r1 : rateE Fam x (θ n x) (θ n x) = 0 := by
    unfold rateE
    rw [rateI_bernoulli Fam hFam x _ _ hs hs, div_self hs.1.ne',
      div_self (show (1 : ℝ) - θ n x ≠ 0 by linarith [hs.2]), Real.log_one]
    simp
  have r2 : rateE Fam y (θ n x) (θ n y) = ENNReal.ofReal (κ (θ n x, θ n y)) := by
    unfold rateE
    rw [rateI_bernoulli Fam hFam y _ _ hs hz]
    exact EReal.real_coe_toENNReal _
  rw [r1, r2, mul_zero, zero_add] at hle
  refine hle.trans ?_
  gcongr


