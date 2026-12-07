-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.exercise_10_3_i
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T14:20:33.853036+00:00
-- url     : https://prove2.me/submissions/61cad758-5185-4b33-bb6c-b33b5ad8c5d9

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Theorems.hex_f3.hex_34.Thm_Kyprianou_Ch10_Grey_population_conditioned_laplace_on_history
import Theorems.hex_10.hex_14.Thm_Kyprianou_Ch10_Grey_tilted_population_laplace_integral
import Theorems.hex_8e.hex_83.Thm_Kyprianou_Ch10_Grey_actual_population_first_moment
import Theorems.hex_de.hex_dc.Thm_Kyprianou_Ch10_Grey_actual_cumulant_derivative_from_size_bias
import Theorems.hex_4f.hex_8f.Thm_Kyprianou_Ch10_Grey_positive_cumulant_derivative_ratio
import Theorems.hex_0a.hex_b2.Thm_Kyprianou_Ch10_Grey_positive_cumulant_at_finite_time
import Theorems.hex_21.hex_f1.Thm_Kyprianou_Ch10_Grey_non_supercritical_mechanism_zero_or_grows
import Theorems.hex_84.hex_61.Thm_Kyprianou_Ch10_Grey_positive_root_iff_supercritical
import Theorems.hex_6c.hex_87.Thm_Kyprianou_Ch10_Grey_largest_mechanism_root_exists_and_tail_positive
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Theorems.hex_5f.hex_5e.Thm_Kyprianou_Ch10_Grey_supercritical_iff_negative_mechanism_value

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey
open Kyprianou.Ch10.StageDExercises (conditionedQuotient)
open Kyprianou.Ch10.StageDConditioning (populationDensity)

theorem solution : Kyprianou.Ch10.StageD1Certificates.certExercise10_3_i := by
  intro Ω m Y T ρ hB hM hCad hCon hT hρ hn hk hGrow hGrey x hx C U hC hProb hU
  obtain ⟨u,hu,hL⟩ := hT
  have hIdent (t θ : Time) : U t θ = (u t θ).toNNReal := by
    have h := (hU 1 t θ).symm.trans (hL 1 t θ)
    simp only [expNegMass,ENNReal.one_ne_top,if_false,ENNReal.toReal_one,mul_one] at h
    have he := (ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le).mp h
    exact NNReal.eq (neg_injective (Real.exp_injective (by simpa using he)))
  have h0 : Mechanism.psi T 0 = 0 := by simp [Mechanism.psi,Mechanism.jumpIntegrand,hk]
  have hnot : ¬SupercriticalMechanism (Mechanism.psi T) := by
    rintro ⟨s,hs,hneg⟩
    rw [tendsto_nhds_unique hs hρ] at hneg
    exact hneg.not_ge (EReal.coe_nonneg.mpr hn)
  have hψ (q : Time) : 0 ≤ Mechanism.psi T q := by
    by_contra! H
    have hq : 0 < q := by by_contra! h; rw [le_antisymm h zero_le,h0] at H; exact lt_irrefl _ H
    exact hnot ((supercritical_iff_negative_mechanism_value T hk).mpr ⟨q,hq,H⟩)
  have hPos (q : Time) (hq : 0 < q) : 0 < Mechanism.psi T q := by
    rcases non_supercritical_mechanism_zero_or_grows T hk hnot with hZ | hG
    · have ht : ∀ᶠ a : Time in atTop, (1 : ℝ) ≤
          deriv (fun r => Mechanism.psi T r.toNNReal) (a : ℝ) :=
        (tendsto_atTop.1 hGrow) 1
      obtain ⟨a,ha⟩ := (eventually_atTop.1 ht)
      exact False.elim ((not_le_of_gt (zero_lt_one : (0 : ℝ) < 1)) (by simpa [hZ] using ha a le_rfl))
    · obtain ⟨r,hr,hroot,hpos⟩ := largest_mechanism_root_exists_and_tail_positive T hk hG
      have hr0 : r = 0 := by
        apply le_antisymm _ zero_le
        by_contra! H
        exact hnot ((positive_root_iff_supercritical T hk hG).mp (by rw [hroot]; exact ENNReal.coe_pos.mpr H))
      exact hpos q (hr0.symm ▸ hq)
  have hxR : 0 < (x : ℝ) := by exact_mod_cast hx
  constructor
  · intro t θ ht hθ
    have hI := (actual_population_first_moment Y T ⟨u,hu,hL⟩ hk ρ hρ hn x t hx).1
    rw [population_conditioned_laplace_on_history Y ρ x C hC t θ ht,
      tilted_population_laplace_integral Y ρ x t θ hx hI]
    let A := ∫ w, (Y.process t w).toReal * Real.exp (-(θ : ℝ) * (Y.process t w).toReal) ∂Y.law x
    have hD := actual_cumulant_derivative_from_size_bias Y T u hu hL hk ρ hρ hn x t θ hx hθ
    have hratio := positive_cumulant_derivative_ratio T u hu
      (((branching_psi_continuous_convex T).2.1.comp continuous_real_toNNReal).continuousOn)
      (fun r hr => hPos _ (Real.toNNReal_pos.mpr hr))
      (positive_cumulant_at_finite_time T u hu h0 hψ)
      (t : ℝ) t.coe_nonneg (θ : ℝ)
      (A / ((x : ℝ) * Real.exp (-(u t θ * (x : ℝ)))))
      (show 0 < (θ : ℝ) by exact_mod_cast hθ) hD
    rw [Real.toNNReal_coe] at hratio
    have hA := (div_eq_iff (mul_ne_zero hxR.ne' (Real.exp_pos _).ne')).mp hratio
    change ENNReal.ofReal (Real.exp (ρ * (t : ℝ)) / (x : ℝ) * A) = _
    rw [hA]
    unfold conditionedQuotient
    rw [hIdent t θ,Real.coe_toNNReal _ (hu.2 _ t.coe_nonneg θ).1,Real.exp_add]
    congr 1
    field_simp [hxR.ne',(hPos θ hθ).ne'] <;> ring
  · intro t ht
    have hM := actual_population_first_moment Y T ⟨u,hu,hL⟩ hk ρ hρ hn x t hx
    rw [population_conditioned_laplace_on_history Y ρ x C hC t 0 ht,
      tilted_population_laplace_integral Y ρ x t 0 hx hM.1]
    simp only [NNReal.coe_zero,neg_zero,zero_mul,Real.exp_zero,mul_one]
    rw [hM.2,← mul_assoc,div_mul_cancel₀ _ hxR.ne',← Real.exp_add]
    simp
