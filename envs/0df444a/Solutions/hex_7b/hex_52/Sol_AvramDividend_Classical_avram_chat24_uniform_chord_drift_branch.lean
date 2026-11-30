-- Prove2me | solution 1 for AvramDividend.Classical.avram_chat24_uniform_chord_drift_branch
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-13T21:47:55.246208+00:00
-- url     : https://prove2.me/submissions/2825bbb8-a52d-4b72-852a-b8d51b80e15b

import Mathlib
import Theorems.hex_7c.hex_1f.Thm_AvramDividend_Classical_avram_chat24_uniform_mesh_cell_geometry
import Theorems.hex_68.hex_87.Thm_AvramDividend_Classical_avram_chat24_source_cell_drift_bound
import Theorems.hex_cd.hex_ab.Thm_AvramDividend_Classical_avram_chat24_disjoint_cell_step_bound
import Theorems.hex_e4.hex_37.Thm_AvramDividend_Classical_avram_chat24_bounded_ae_limit_integrable
import Theorems.hex_13.hex_b3.Thm_AvramDividend_Classical_avram_chat24_nnreal_window_measure_finite_atomless
import Theorems.hex_aa.hex_7e.Thm_AvramDividend_Classical_avram_chat24_uniform_drift_chord_ae_limit
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution
    (f K Y : ℝ≥0 → ℝ) (v d a b q T : ℝ) (hT : 0 ≤ T)
    (B : ℝ≥0) (hB : 0 < B) (hBT : B ≤ (⟨T, hT⟩ : ℝ≥0))
    (hd : 0 < d) (ha : 0 < a) (hq : 0 ≤ q)
    (hf_right : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hf_left : ∀ t : ℝ≥0, 0 < t → ∃ l, Tendsto f (𝓝[<] t) (nhds l))
    (hf_down : ∀ t : ℝ≥0, 0 < t → f t ≤ Function.leftLim f t)
    (hK : Monotone K)
    (hsum : Summable (fun t : ℝ≥0 =>
      if 0 < t ∧ t ≤ B then Function.leftLim f t - f t else 0))
    (hsource : ∀ t : ℝ≥0, t ≤ B → f t = (t : ℝ) * d -
      ∑' u : ℝ≥0, if 0 < u ∧ u ≤ t then Function.leftLim f u - f u else 0)
    (hband : ∀ t : ℝ≥0, t ≤ B → v + f t - K t ∈ Icc a b)
    (hpre : ∀ t : ℝ≥0, 0 < t → t ≤ B →
      Y t ∈ Icc a b ∧ Tendsto (fun s => v + f s - K s) (𝓝[<] t) (nhds (Y t)))
    (w : ℝ → ℝ) (hw : ContDiffOn ℝ 1 w (Ioi 0))
    (n0 : ℕ) (L : ℝ≥0)
    (hLip : LipschitzOnWith L w (Icc (a / 2) (b + 1)))
    (hsmall : ∀ n : ℕ, n0 ≤ n →
      d * ((B : ℝ) / ((n + 1 : ℕ) : ℝ)) < min (a / 2) 1) :
    let NX : Measure (ℝ≥0 × ℝ) :=
      ((Measure.count.restrict {u : ℝ≥0 | 0 < u ∧ f u - Function.leftLim f u ≠ 0}).map
        (fun u : ℝ≥0 => (u, f u - Function.leftLim f u)))
    let μ : Measure ℝ≥0 := (((volume : Measure ℝ).restrict (Icc 0 T)).map Real.toNNReal)
    let u : ℕ → ℕ → ℝ≥0 := fun n i => B * (i : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)
    let h : ℕ → ℝ := fun n => (B : ℝ) / ((n + 1 : ℕ) : ℝ)
    let V : ℕ → ℕ → ℝ := fun n i => v + f (u n i) - K (u n i)
    let m : ℕ → ℕ → ℝ := fun n i =>
      d * h n - (f (u n (i + 1)) - f (u n i))
    let J : ℝ≥0 × ℝ → ℝ := fun p =>
      if (p.1 : ℝ≥0∞) ≤ (B : ℝ≥0∞) ∧ Y p.1 ∈ Icc a b ∧ p.2 < 0 then
        Real.exp (-(q * (p.1 : ℝ))) * (w (Y p.1 + p.2) - w (Y p.1)) else 0
    let A : ℝ≥0 → ℝ := fun t =>
      if (t : ℝ≥0∞) ≤ (B : ℝ≥0∞) ∧ Y t ∈ Icc a b then
        Real.exp (-(q * (t : ℝ))) * (d * deriv w (Y t)) else 0
    let F : ℕ → ℝ≥0 × ℝ → ℝ := fun n p => if n0 ≤ n then
      ∑ i ∈ Finset.range (n + 1),
        if u n i < p.1 ∧ p.1 ≤ u n (i + 1) then
          Real.exp (-(q * (u n (i + 1) : ℝ))) *
            ((w (V n i - m n i) - w (V n i)) / m n i) * (-p.2) else 0
      else 0
    let G : ℕ → ℝ≥0 → ℝ := fun n t => if n0 ≤ n then
      ∑ i ∈ Finset.range (n + 1),
        if u n i < t ∧ t ≤ u n (i + 1) then
          Real.exp (-(q * (u n (i + 1) : ℝ))) *
            ((w (V n i + d * h n - m n i) - w (V n i - m n i)) / h n) else 0
      else 0
    let Jdom : ℝ≥0 × ℝ → ℝ := fun p =>
      if 0 < p.1 ∧ p.1 ≤ B ∧ p.2 < 0 then (L : ℝ) * (-p.2) else 0
    Integrable A μ ∧
      (∀ n, AEStronglyMeasurable (G n) μ) ∧
      (∀ n, ∀ᵐ t ∂μ, ‖G n t‖ ≤ (L : ℝ) * d) ∧
      (∀ᵐ t ∂μ, Tendsto (fun n => G n t) atTop (nhds (A t)))  := by
  intro NX μ u h V m J A F G Jdom
  obtain ⟨hu, hpos, hnode⟩ :=
    AvramDividend.Classical.avram_chat24_uniform_mesh_cell_geometry B hB
  have hsteps : (∀ n, AEStronglyMeasurable (G n) μ) ∧
      (∀ n t, ‖G n t‖ ≤ (L : ℝ) * d) := by
    apply AvramDividend.Classical.avram_chat24_disjoint_cell_step_bound μ u hu
      (fun n i => Real.exp (-(q * (u n (i + 1) : ℝ))) *
        ((w (V n i + d * h n - m n i) - w (V n i - m n i)) / h n))
      ((L : ℝ) * d) (mul_nonneg L.property hd.le) n0
    intro n hn i hi
    have hs := hnode n i hi
    exact AvramDividend.Classical.avram_chat24_source_cell_drift_bound
      f K v d a b q B ha hd.le hq hf_down hK hsum hsource
      (u n i) (u n (i + 1)) ((hu n).monotone (Nat.le_succ i)) hs.2.1
      (hband (u n i) hs.1) (hband (u n (i + 1)) hs.2.1)
      (h n) (m n i) (hpos n) hs.2.2 rfl (hsmall n hn) w L hLip
  have hμ := AvramDividend.Classical.avram_chat24_nnreal_window_measure_finite_atomless T
  letI : IsFiniteMeasure μ := hμ.1
  have hlim : ∀ᵐ t ∂μ, Tendsto (fun n => G n t) atTop (nhds (A t)) :=
    AvramDividend.Classical.avram_chat24_uniform_drift_chord_ae_limit
      f (fun t => v + f t - K t) Y d a b q ha B hB hf_right hf_left
      hsum hpre w hw n0 μ hμ.2
  have hAint := AvramDividend.Classical.avram_chat24_bounded_ae_limit_integrable
    μ G A ((L : ℝ) * d) hsteps.1 hsteps.2 hlim
  exact ⟨hAint, hsteps.1, fun n => Filter.Eventually.of_forall (hsteps.2 n), hlim⟩

end
