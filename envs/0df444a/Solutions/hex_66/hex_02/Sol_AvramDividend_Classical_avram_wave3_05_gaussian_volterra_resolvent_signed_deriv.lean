-- Prove2me | solution 1 for AvramDividend.Classical.avram_wave3_05_gaussian_volterra_resolvent_signed_deriv
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-30T01:01:48.493004+00:00
-- url     : https://prove2.me/submissions/509752fa-fc8d-4eb4-a549-21f592586e45

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Theorems.hex_02.hex_f8.Thm_AvramDividend_Classical_causal_damped_antitone_envelope_quadratic
import Theorems.hex_eb.hex_72.Thm_AvramDividend_Classical_causal_weighted_antitone_kernel
import Theorems.hex_51.hex_61.Thm_AvramDividend_Classical_causal_weighted_kernel_continuous_positive
import Theorems.hex_a1.hex_d5.Thm_AvramDividend_Classical_causal_gaussian_signed_damped_kernel_data
import Theorems.hex_43.hex_22.Thm_AvramDividend_Classical_causal_neumann_C1_with_power_domination
import Theorems.hex_2e.hex_93.Thm_AvramDividend_Classical_causal_gaussian_envelope_volterra_resolvent
import Theorems.hex_98.hex_2e.Thm_AvramDividend_Classical_avram_wave3_05_ioc_neumann_powers_mass_summable
import Theorems.hex_4a.hex_55.Thm_AvramDividend_Classical_avram_wave3_05_signed_gaussian_positive_l1
import Theorems.hex_a3.hex_35.Thm_AvramDividend_Classical_causal_signed_power_continuity_from_envelope
import Theorems.hex_bb.hex_a1.Thm_AvramDividend_Classical_causal_scaled_primitive_mass_bound
import Theorems.hex_94.hex_24.Thm_AvramDividend_Classical_causal_scaled_primitive_derivative_from_positive_L1
import Theorems.hex_61.hex_7e.Thm_AvramDividend_Classical_renewal_density_series_summable_of_geometric_power_bound
import Theorems.hex_5b.hex_32.Thm_AvramDividend_Classical_avram_wave3_05_gaussian_neumann_termwise_derivative
import Theorems.hex_52.hex_d8.Thm_AvramDividend_Classical_avram_wave3_05_gaussian_exponential_derivative_cancel
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open AvramDividend.Classical MeasureTheory Set
/-- Native Gaussian Volterra resolvent has an integrable signed Neumann density and exact derivative. -/
theorem solution
    (K : ℝ → ℝ) (a β : ℝ) (ha : 0 < a)
    (hK : IntegrableOn K (Ioi (0 : ℝ)) volume)
    (hKpos : ∀ t : ℝ, 0 ≤ t → 0 ≤ K t)
    (hKanti : AntitoneOn K (Ioi (0 : ℝ)))
    (hKcont : ContinuousOn K (Ioi (0 : ℝ))) :
    ∃ (P : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (w : ℝ),
      (g = fun y : ℝ => 1 / a + Real.exp (w * y) *
        (∑' n : ℕ, (Real.exp (-w * y) *
          (∫ s in Ioc (0 : ℝ) y,
            Real.exp (w * s) * P n s ∂volume)) / a)) ∧
      ContinuousOn g (Ici (0 : ℝ)) ∧ ContDiffOn ℝ 1 g (Ioi (0 : ℝ)) ∧
      (∀ x : ℝ, 0 < x →
        a * g x + (∫ s in Ioc (0 : ℝ) x,
          (β + K (x - s)) * g s ∂volume) = 1) ∧
      IntegrableOn (fun x : ℝ => ∑' n : ℕ, P n x) (Ioi (0 : ℝ)) volume ∧
      (∀ x : ℝ, 0 < x →
        HasDerivAt g (Real.exp (w * x) *
          ((∑' n : ℕ, P n x) / a)) x) := by
  obtain ⟨w, κ, F, hw, hκeq, hκL1, hρ0, hρ1,
      hF0, hFrec, hFL1, hFnonneg, hFmass, hFpoint⟩ :=
    causal_damped_antitone_envelope_quadratic
      K a β ha hK hKpos hKanti hKcont
  let ρ : ℝ := ∫ t in Ioi (0 : ℝ), κ t ∂volume
  have hκanti : AntitoneOn κ (Ioi (0 : ℝ)) := by
    have hbase := causal_weighted_antitone_kernel K β w hw.le hKanti (fun t ht => hKpos t ht.le)
    rw [hκeq]
    intro s hs t ht hst
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (hbase hs ht hst) (inv_nonneg.mpr ha.le)
  have hκcont : ContinuousOn κ (Ioi (0 : ℝ)) := by
    rw [hκeq]
    have hc := causal_weighted_kernel_continuous_positive K w |β| hKcont
    have hconst : ContinuousOn (fun _ : ℝ => a⁻¹) (Ioi (0 : ℝ)) := continuousOn_const
    have hproduct : ContinuousOn
        (fun t : ℝ => a⁻¹ * (Real.exp (-w * t) * (|β| + K t)))
        (Ioi (0 : ℝ)) := hconst.mul hc
    simpa only [mul_assoc] using hproduct
  have hκpos : ∀ t : ℝ, 0 < t → 0 ≤ κ t := by
    intro t ht
    rw [hκeq]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr ha.le) (Real.exp_nonneg _))
      (add_nonneg (abs_nonneg _) (hKpos t ht.le))
  obtain ⟨k, hkdef, hkL1, hkmeas, hkcont, hkzero, hkdom0⟩ :=
    causal_gaussian_signed_damped_kernel_data
      K a β w ha hKcont hKpos (by simpa only [hκeq] using hκL1)
  have hkdom : ∀ t : ℝ, 0 ≤ t → |k t| ≤ κ t := by
    simpa only [hκeq] using hkdom0
  obtain ⟨P, g, hP0, hPrec, hPL1, hPdom, hg, hgc, hgC1⟩ :=
    causal_neumann_C1_with_power_domination
      k κ F a ρ w ha hρ0 hρ1 hw.le
      hkL1 hkmeas hkcont hkzero hκL1 hκanti hκcont hκpos
      hkdom hF0 hFrec hFL1 hFnonneg hFmass hFpoint
  have hge := causal_gaussian_envelope_volterra_resolvent
    K k P F g a β w ρ ha hw.le hρ0 hρ1 hK
    hkdef hkL1 hPL1 hPrec hP0 hFL1 hPdom hFmass hg
  have hMass : Summable (fun n : ℕ => ∫ x in Ioi (0 : ℝ), F n x ∂volume) :=
    (avram_wave3_05_ioc_neumann_powers_mass_summable
      κ F hκL1 hF0 hFrec hρ0 hρ1).2
  have hSignedL1 : IntegrableOn
      (fun x : ℝ => ∑' n : ℕ, P n x) (Ioi (0 : ℝ)) volume :=
    avram_wave3_05_signed_gaussian_positive_l1
      P F ρ hρ0 hρ1 hPL1 hFL1
      (fun n x hx => hFnonneg n x hx.le)
      (fun n x hx => hPdom n x hx.le)
      hFpoint hMass
  let H : ℕ → ℝ → ℝ := fun n y => (Real.exp (-w * y) *
    (∫ s in Ioc (0 : ℝ) y, Real.exp (w * s) * P n s ∂volume)) / a
  have hPcont : ∀ n : ℕ, ContinuousOn (P n) (Ioi (0 : ℝ)) :=
    causal_signed_power_continuity_from_envelope k P F ρ hρ0 hkL1
      hkcont hkzero hP0 hPrec hPL1 hPdom hFpoint
  have hHbound : ∀ n : ℕ, ∀ x : ℝ, 0 < x → |H n x| ≤ ρ ^ (n + 1) / a := by
    intro n x hx
    exact causal_scaled_primitive_mass_bound
      (P n) (F n) a w x (ρ ^ (n + 1)) ha hw.le hx
      (hPL1 n) (hFL1 n) (hPdom n) (hFmass n x hx.le)
  have hρnorm : ‖ρ‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hρ0]; exact hρ1
  have hHgeom : Summable (fun n : ℕ => ρ ^ (n + 1) / a) := by
    have hbase := summable_geometric_of_norm_lt_one hρnorm
    simpa only [pow_succ, mul_comm] using (hbase.mul_left ρ).div_const a
  have hHsum : ∀ x : ℝ, 0 < x → Summable (fun n : ℕ => H n x) := by
    intro x hx
    exact hHgeom.of_norm_bounded (by
      intro n; simpa only [Real.norm_eq_abs] using hHbound n x hx)
  have hPsum : ∀ x : ℝ, 0 < x → Summable (fun n : ℕ => P n x) := by
    intro x hx
    have hFsum : Summable (fun n : ℕ => F n x) :=
      renewal_density_series_summable_of_geometric_power_bound
        ρ x hρ0 hρ1 hx (fun n : ℕ => F n x)
        (fun n => hFnonneg n x hx.le) (fun n => hFpoint n x hx)
    exact hFsum.of_norm_bounded (by
      intro n; simpa only [Real.norm_eq_abs] using hPdom n x hx.le)
  have hHder : ∀ n : ℕ, ∀ x : ℝ, 0 < x → HasDerivAt (H n)
      (P n x / a - w * H n x) x := by
    intro n x hx
    simpa only [H] using (causal_scaled_primitive_derivative_from_positive_L1
      (P n) a w (hPL1 n) (hPcont n) x hx)
  have hSeries : ∀ x : ℝ, 0 < x → HasDerivAt
      (fun y : ℝ => ∑' n : ℕ, H n y)
      (∑' n : ℕ, (P n x / a - w * H n x)) x := by
    intro x hx
    let ε : ℝ := x / 2
    let R : ℝ := x + 1
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hxI : x ∈ Ioo ε R := by
      change ε < x ∧ x < R
      dsimp [ε, R]; constructor <;> linarith
    exact avram_wave3_05_gaussian_neumann_termwise_derivative
      P H a ε R ρ w ha hε hρ0 hρ1 hw.le
      (by
        intro n z hz
        exact (hPdom n z (le_trans hε.le hz)).trans
          (hFpoint n z (lt_of_lt_of_le hε hz)))
      (by intro n z hz; exact hHbound n z (lt_of_lt_of_le hε hz))
      (by intro n z hz; exact hHder n z (lt_of_lt_of_le hε hz))
      x hxI (hHsum x hx) x hxI
  have hGder : ∀ x : ℝ, 0 < x → HasDerivAt g
      (Real.exp (w * x) * ((∑' n : ℕ, P n x) / a)) x := by
    intro x hx
    rw [hg]
    simpa only [H] using (avram_wave3_05_gaussian_exponential_derivative_cancel
      P H a w hSeries hPsum hHsum x hx)
  exact ⟨P, g, w, hg, hgc, hgC1, (fun x _ => hge x), hSignedL1, hGder⟩
