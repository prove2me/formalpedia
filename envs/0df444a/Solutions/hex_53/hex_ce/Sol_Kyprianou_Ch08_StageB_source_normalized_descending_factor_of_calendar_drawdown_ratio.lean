-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_normalized_descending_factor_of_calendar_drawdown_ratio
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:08:27.51434+00:00
-- url     : https://prove2.me/submissions/938a5362-ff40-4fb8-ad7e-f96a2121fa41

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_2f.hex_b4.Thm_AvramDividend_Classical_avram_ws01e_bt_new_original_clock_descending_real_finite_strip
import Theorems.hex_fc.hex_8b.Thm_AvramDividend_Classical_avram_ws01e_bt_new_levy_psi_analytic_on_positive
import Theorems.hex_50.hex_07.Thm_Kyprianou_Ch08_StageB_descending_factor_normalization_from_real_calendar_strips
import Theorems.hex_eb.hex_4f.Thm_Kyprianou_Ch08_StageB_phi_tendsto_zero_from_scale_domain
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical

/-- An actual exponential-clock factor ratio for the terminal drawdown
determines a proportional zero-calendar-rate descending factor.
Only the real positive strip of the drawdown law is needed. -/
theorem solution
    {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} (A : SpectrallyNegativeLevy P F)
    (ψ : ℝ → ℝ) (hψ : ∀ s : ℝ, 0 ≤ s → A.ψ s = ψ s)
    (hD : ∀ p : ℝ, 0 ≤ p → IsScaleTransformDomainBridge ψ p)
    (k : ℂ → ℂ → ℂ)
    (hHol : ∀ p : ℝ, 0 < p → DifferentiableOn ℂ (k (p : ℂ)) {z | 0 < z.re})
    (h0 : ∀ β : ℝ, 0 < β →
      Tendsto (fun p : ℝ => (k (p : ℂ) (β : ℂ)).re) (𝓝[>] (0 : ℝ)) (𝓝 ((k 0 (β : ℂ)).re)))
    (hPos : ∀ β : ℝ, Phi ψ 0 < β → 0 < (k 0 (β : ℂ)).re)
    (hRatio : ∀ p : ℝ, 0 < p → ∀ β : ℝ, 0 < β → β < Phi ψ p →
      (mgf (fun z : Ω × ℝ => -(AvramDividend.Classical.runningSup A (Real.toNNReal z.2) z.1 -
        A.X (Real.toNNReal z.2) z.1)) (P.prod (expMeasure p)) β) *
        (k (p : ℂ) (β : ℂ)).re = (k (p : ℂ) 0).re) :
    ∃ c : ℝ, 0 < c ∧ ∀ β : ℝ, Phi ψ 0 < β →
      (k 0 (β : ℂ)).re = c * (ψ β / (β - Phi ψ 0)) := by
  let K : ℝ → ℝ → ℝ := fun p β => (k (p : ℂ) (β : ℂ)).re
  have hA0 : A.ψ 0 = 0 := by simp [SpectrallyNegativeLevy.ψ, laplaceExponent]
  have hψ0 : ψ 0 = 0 := (hψ 0 le_rfl).symm.trans hA0
  have hAanal := avram_ws01e_bt_new_levy_psi_analytic_on_positive A
  have hψanal : AnalyticOnNhd ℝ ψ (Ioi 0) := by
    intro x hx
    exact (hAanal x hx).congr
      (Filter.mem_of_superset (Ioi_mem_nhds hx) fun y hy =>
        hψ y (show 0 < y from hy).le)
  have hKa (p : ℝ) (hp : 0 < p) : AnalyticOnNhd ℝ (K p) (Ioi 0) := by
    intro x hx
    have hC := (hHol p hp).analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
    exact (hC (x : ℂ) (by simpa using hx)).re_ofReal
  have hΦ0 : 0 ≤ Phi ψ 0 := (hD 0 le_rfl).1.2.1.1
  refine descending_factor_normalization_from_real_calendar_strips ψ (Phi ψ) K
    hψanal hKa hΦ0
    (phi_tendsto_zero_from_scale_domain ψ (Phi ψ) hΦ0
      (hD 0 le_rfl).1.2.1.2 (fun p hp => (hD p hp).2))
    h0 ?_ (fun β h => ((hD 0 le_rfl).2 β (hΦ0.trans h.le)).mp h) hPos
  intro p hp
  let l := Phi ψ p
  obtain ⟨hl0, hlroot⟩ := (hD p hp.le).1.2.1
  have hl : 0 < l := by
    by_contra! hle
    have hh : l = 0 := le_antisymm hle hl0
    change ψ l = p at hlroot
    rw [hh, hψ0] at hlroot
    exact hp.ne' hlroot.symm
  refine ⟨l, hl, ?_⟩
  intro β hβ
  let M := mgf (fun z : Ω × ℝ => -(AvramDividend.Classical.runningSup A (Real.toNNReal z.2) z.1 -
        A.X (Real.toNNReal z.2) z.1)) (P.prod (expMeasure p)) β
  have hR : M * K p β = K p 0 := hRatio p hp β hβ.1 hβ.2
  have hstrip := avram_ws01e_bt_new_original_clock_descending_real_finite_strip
    A p hp l hl ((hψ l hl.le).trans hlroot) β hβ.1 hβ.2
  rw [hψ β hβ.1.le] at hstrip
  change M * (p - ψ β) = (p / l) * (l - β) at hstrip
  change p * (β - l) * K p β = l * (ψ β - p) * K p 0
  calc
    p * (β - l) * K p β = -l * (M * (p - ψ β)) * K p β := by
      rw [hstrip]
      field_simp [hl.ne']
      <;> ring
    _ = l * (ψ β - p) * K p 0 := by rw [← hR]; ring
