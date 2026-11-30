-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_capped_source_pathwise_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T10:33:22.915781+00:00
-- url     : https://prove2.me/submissions/4af2317e-fa39-4789-8a71-93dc14936406

import Mathlib
import Theorems.hex_7e.hex_06.Thm_AvramDividend_Classical_avram_locmoll_band_source_pathwise_limit
import Theorems.hex_db.hex_cd.Thm_AvramDividend_Classical_avram_locmoll_band_uniform_grid_properties
import Theorems.hex_4a.hex_76.Thm_AvramDividend_Classical_avram_p2_34dbea70_uniform_time_mesh_width_tendsto_zero
import Theorems.hex_09.hex_e1.Thm_AvramDividend_Classical_avram_p2_a_zero_rate_original_cadlag_regular_all_times
import Theorems.hex_a4.hex_4e.Thm_AvramDividend_Classical_avram_locmoll_cadlag_no_upward_fine_cells
import Theorems.hex_e9.hex_5f.Thm_AvramDividend_Classical_avram_wave4_04a_actual_levy_jumpmark_nonpositive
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
    (hNonneg : ∀ y : ℝ, 0 ≤ g y) (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hGen : ∀ y : ℝ, δ ≤ y → ENNReal.ofReal y ≤ C →
      X.GeneratorIntegrable g y ∧ X.generator g y - q * g y ≤ 0)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a → a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a → a - b ≤ g a - g b + δ) :
    let Cash : Ω → ℝ := (fun ω : Ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal)
    let Term : Ω → ℝ := fun ω => Real.exp (-(q * (θ ω : ℝ))) *
      g (if θ ω = 0 ∨ (θ ω : ℝ≥0∞) < ruinTime X x D ω then
        x + X.X (θ ω) ω - rightLimit D (θ ω) ω
        else riskProcess X x D (θ ω) ω)
    let J : Ω → ℝ≥0 → ℝ := fun ω s =>
      if s ≤ θ ω ∧ (s = 0 ∨ (s : ℝ≥0∞) < ruinTime X x D ω) then
        Real.exp (-(q * (s : ℝ))) *
          ((rightLimit D s ω - D s ω) +
            g (x + X.X s ω - rightLimit D s ω) - g (riskProcess X x D s ω))
      else 0
    let Diff : Ω → ℝ := fun ω =>
      ∫ t in (paymentTimes (ruinTime X x D ω) ∩ Ioc (0 : ℝ) (θ ω : ℝ)),
        Real.exp (-(q * t)) *
          (1 - deriv g (Function.leftLim
            (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal))
        ∂((dividendMeasure D ω).restrict
          {t : ℝ | rightLimit D t.toNNReal ω = D t.toNNReal ω})
    let L : Ω → ℝ := fun ω => Term ω + Cash ω - g x - (Diff ω + ∑' s : ℝ≥0, J ω s)
    let f : ℝ → ℝ := fun y => g (min y (R + 1))
    let Source : ℕ → Ω → ℝ := fun n ω =>
      let v : ℕ → ℝ≥0 := fun i => min ((i : ℝ≥0) * T.toNNReal / ((n : ℝ≥0) + 1)) (θ ω)
      let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      let Z : ℕ → ℝ := fun i => x + X.X (v (i + 1)) ω - rightLimit D (v i) ω
      ∑ i ∈ Finset.range (n + 1),
        ((E (v (i + 1)) - E (v i)) * f (Y (v i)) +
          E (v (i + 1)) * (f (Z i) - f (Y (v i))))
    ∀ᵐ ω ∂P, Tendsto (fun n => Source n ω) atTop (𝓝 (L ω)) := by 
  dsimp only
  have hpath := avram_locmoll_band_source_pathwise_limit X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hGen hSec hLoss id tendsto_id
  filter_upwards [hpath] with ω hω
  let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0) * T.toNNReal / ((n : ℝ≥0)+1)
  let v : ℕ → ℕ → ℝ≥0 := fun n i => min (u n i) (θ ω)
  have hmono := (avram_locmoll_band_uniform_grid_properties T.toNNReal id).1
  have hv : ∀ n, Monotone (v n) := fun n i j hij => min_le_min (hmono n hij) le_rfl
  have hstep (n i : ℕ) : (u n (i+1) : ℝ) = (u n i : ℝ) +
      ((T.toNNReal : ℝ) / ((n : ℝ)+1)) := by
    dsimp [u]; push_cast; ring
  have hgap (n i : ℕ) : (v n (i+1) : ℝ) - (v n i : ℝ) ≤
      ((T.toNNReal : ℝ) / ((n : ℝ)+1)) := by
    change min (u n (i+1) : ℝ) (θ ω : ℝ) - min (u n i : ℝ) (θ ω : ℝ) ≤ _
    rw [hstep]
    have hn : 0 ≤ (T.toNNReal : ℝ)/((n : ℝ)+1) := by positivity
    simp only [min_def]
    split_ifs <;> linarith
  have hw : Tendsto (fun n : ℕ => ((T.toNNReal : ℝ)/((n : ℝ)+1))) atTop (𝓝 0) := by
    have h := NNReal.continuous_coe.continuousAt.tendsto.comp (avram_p2_34dbea70_uniform_time_mesh_width_tendsto_zero T.toNNReal)
    change Tendsto (fun n : ℕ => ((T.toNNReal / ((n : ℝ≥0)+1) : ℝ≥0) : ℝ)) atTop (𝓝 0) at h
    simpa only [NNReal.coe_div,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one] using h
  have hwidth (is ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop) :
      Tendsto (fun k => (v (ns k) (is k+1) : ℝ) - (v (ns k) (is k) : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun k => sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hv _ (Nat.le_succ _))))
      (fun k => hgap (ns k) (is k)) (hw.comp hns)
  obtain ⟨hL,hR⟩ := avram_p2_a_zero_rate_original_cadlag_regular_all_times X ω
  have hup := avram_locmoll_cadlag_no_upward_fine_cells (fun t => X.X t ω) (θ ω)
    v (fun n i => v n (i+1)) (fun n i => hv n (Nat.le_succ i))
    (fun n i => min_le_right _ _) hwidth (fun t _ => hL t) (fun t _ => hR t)
    (fun t ht _ => avram_wave4_04a_actual_levy_jumpmark_nonpositive X ω t ht) 1 one_pos
  apply hω.congr'
  filter_upwards [hup] with n hn
  apply Finset.sum_congr rfl
  intro i hi
  change ((Real.exp (-(q*(v n (i+1) : ℝ))) - Real.exp (-(q*(v n i : ℝ)))) * g (x + X.X (v n i) ω - rightLimit D (v n i) ω) + Real.exp (-(q*(v n (i+1) : ℝ))) * (g (x + X.X (v n (i+1)) ω - rightLimit D (v n i) ω) - g (x + X.X (v n i) ω - rightLimit D (v n i) ω))) = _
  by_cases he : v n i = v n (i+1)
  · change _ = (Real.exp (-(q*(v n (i+1) : ℝ))) - Real.exp (-(q*(v n i : ℝ)))) * g (min (x + X.X (v n i) ω - rightLimit D (v n i) ω) (R+1)) + Real.exp (-(q*(v n (i+1) : ℝ))) * (g (min (x + X.X (v n (i+1)) ω - rightLimit D (v n i) ω) (R+1)) - g (min (x + X.X (v n i) ω - rightLimit D (v n i) ω) (R+1)))
    simp only [← he,sub_self,zero_mul,mul_zero,add_zero]
  · have hlt : v n i < θ ω := (lt_of_le_of_ne (hv n (Nat.le_succ i)) he).trans_le (min_le_right _ _)
    have hy := (hprefix ω (v n i) hlt).2
    have hz : x + X.X (v n (i+1)) ω - rightLimit D (v n i) ω ≤ R+1 := by linarith [hn i]
    have hyy : x + X.X (v n i) ω - rightLimit D (v n i) ω ≤ R+1 := by linarith
    change _ = (Real.exp (-(q*(v n (i+1) : ℝ))) - Real.exp (-(q*(v n i : ℝ)))) *
      g (min (x + X.X (v n i) ω - rightLimit D (v n i) ω) (R+1)) +
      Real.exp (-(q*(v n (i+1) : ℝ))) *
        (g (min (x + X.X (v n (i+1)) ω - rightLimit D (v n i) ω) (R+1)) -
          g (min (x + X.X (v n i) ω - rightLimit D (v n i) ω) (R+1)))
    rw [min_eq_left hz,min_eq_left hyy]
