-- Prove2me | solution 1 for FiniteEnergyPlane.exists_admissible_le_deriv
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-03T18:01:32.513846+00:00
-- url     : https://prove2.me/submissions/41f763c2-fb34-46de-ac2d-ae018b04795b

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Mathlib

open FiniteEnergyPlane

set_option linter.all false
set_option autoImplicit false


namespace FiniteEnergyPlane.BPHL

noncomputable def phiC (m : ℝ) (t : ℝ) : ℝ := Real.arctan (t - m) / Real.pi + 1 / 2

lemma phiC_adm (m : ℝ) : Admissible (phiC m) := by
  refine ⟨?_, ?_, fun t => ⟨?_, ?_⟩⟩
  · unfold phiC
    exact ((Real.contDiff_arctan.comp (contDiff_id.sub contDiff_const)).div_const _).add contDiff_const
  · intro s t hst
    unfold phiC
    have := Real.arctan_strictMono.monotone (sub_le_sub_right hst m)
    gcongr
  · unfold phiC
    have := Real.neg_pi_div_two_lt_arctan (t - m)
    have hp := Real.pi_pos
    rw [div_add' _ _ _ hp.ne']; apply div_nonneg _ hp.le; linarith
  · unfold phiC
    have := Real.arctan_lt_pi_div_two (t - m)
    have hp := Real.pi_pos
    rw [div_add' _ _ _ hp.ne', div_le_one hp]; linarith

lemma deriv_phiC (m t : ℝ) : deriv (phiC m) t = 1 / (1 + (t - m) ^ 2) / Real.pi := by
  have h := ((((hasDerivAt_id' t).sub_const m).arctan).div_const Real.pi).add_const (1/2 : ℝ)
  unfold phiC
  rw [h.deriv]; simp

lemma deriv_phiC_ge (m t : ℝ) (h : |t - m| < 1) : 1 / (2 * Real.pi) ≤ deriv (phiC m) t := by
  rw [deriv_phiC]
  have hp := Real.pi_pos
  have h2 : (t - m) ^ 2 ≤ 1 := by
    have := sq_abs (t - m); nlinarith [abs_nonneg (t - m)]
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith



open Set Metric Filter Topology MeasureTheory
open FiniteEnergyPlane
open scoped ContDiff ENNReal


theorem adm_main :
    ∃ φ : ℝ → ℝ, Admissible φ ∧ ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| < 1 → c ≤ deriv φ t :=
  ⟨phiC 0, phiC_adm 0, 1 / (2 * Real.pi), by positivity,
    fun t ht => deriv_phiC_ge 0 t (by simpa using ht)⟩

end FiniteEnergyPlane.BPHL

open FiniteEnergyPlane

theorem solution :
    ∃ φ : ℝ → ℝ, Admissible φ ∧ ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| < 1 → c ≤ deriv φ t :=
  FiniteEnergyPlane.BPHL.adm_main
