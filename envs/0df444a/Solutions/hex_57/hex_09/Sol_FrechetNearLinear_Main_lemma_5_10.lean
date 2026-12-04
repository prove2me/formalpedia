-- Prove2me | solution 1 for FrechetNearLinear.Main.lemma_5_10
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T20:34:29.440696+00:00
-- url     : https://prove2.me/submissions/8cde637f-3306-4f2b-882c-572671c5d37e

import Mathlib
import Definitions.hex_dc.hex_95.Def_FrechetNearLinear_Main_Recurrences

open Filter Topology

namespace FrechetNearLinear.Main.L510

theorem pos (δ : ℝ) (hδ0 : 0 ≤ δ) : ∀ t : ℕ, 0 < queryExp δ t
  | 0 => by simp [queryExp]
  | t + 1 => by
    have h := pos δ hδ0 t
    simp only [queryExp]
    positivity

theorem inv_succ (δ : ℝ) (hδ0 : 0 ≤ δ) (t : ℕ) :
    (queryExp δ (t + 1))⁻¹ = ((queryExp δ t)⁻¹ + 1) / (1 + δ) := by
  have h := pos δ hδ0 t
  simp only [queryExp]
  field_simp

theorem inv_zero_case (t : ℕ) : (queryExp 0 t)⁻¹ = (t : ℝ) + 1 := by
  induction t with
  | zero => simp [queryExp]
  | succ t ih => rw [inv_succ 0 le_rfl, ih]; push_cast; ring

theorem inv_pos_case (δ : ℝ) (hδ : 0 < δ) (t : ℕ) :
    (queryExp δ t)⁻¹ = (1 - (1 - δ) * ((1 + δ) ^ t)⁻¹) / δ := by
  induction t with
  | zero => simp [queryExp]; field_simp
  | succ t ih =>
    rw [inv_succ δ hδ.le, ih, pow_succ]
    field_simp
    ring

theorem gt_delta (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (t : ℕ) : δ < queryExp δ t := by
  rcases hδ0.lt_or_eq with hδ | hδ
  · have hb := pos δ hδ0 t
    have hq : 0 < (1 - δ) * ((1 + δ) ^ t)⁻¹ := by
      have : 0 < 1 - δ := by linarith
      positivity
    have h1 : (queryExp δ t)⁻¹ < δ⁻¹ := by
      rw [inv_pos_case δ hδ t, div_eq_mul_inv]
      have : 0 < δ⁻¹ := inv_pos.mpr hδ
      nlinarith
    exact (inv_lt_inv₀ hb hδ).mp h1
  · subst hδ; exact pos 0 le_rfl t

end FrechetNearLinear.Main.L510

open FrechetNearLinear.Main FrechetNearLinear.Main.L510 in
theorem solution (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (δ = 0 → ∀ t : ℕ, queryExp δ t = 1 / ((t : ℝ) + 1)) ∧
    (0 < δ → ∀ t : ℕ, queryExp δ t = δ / (1 - (1 - δ) * ((1 + δ) ^ t)⁻¹)) ∧
    (∀ t : ℕ, δ < queryExp δ t) ∧
    StrictAnti (queryExp δ) ∧
    Tendsto (queryExp δ) atTop (𝓝 δ) := by
  have h0 : δ = 0 → ∀ t : ℕ, queryExp δ t = 1 / ((t : ℝ) + 1) := by
    rintro rfl t
    rw [one_div, ← inv_zero_case t, inv_inv]
  have h1 : 0 < δ → ∀ t : ℕ, queryExp δ t = δ / (1 - (1 - δ) * ((1 + δ) ^ t)⁻¹) := by
    intro hδ t
    rw [← inv_div, ← inv_pos_case δ hδ t, inv_inv]
  refine ⟨h0, h1, gt_delta δ hδ0 hδ1, ?_, ?_⟩
  · refine strictAnti_nat_of_succ_lt fun t => ?_
    have hb := pos δ hδ0 t
    have hb' := pos δ hδ0 (t + 1)
    have hg := gt_delta δ hδ0 hδ1 t
    rw [← inv_lt_inv₀ hb hb', inv_succ δ hδ0, lt_div_iff₀ (by linarith)]
    have : δ * (queryExp δ t)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one hb]; exact hg
    nlinarith
  · rcases hδ0.lt_or_eq with hδ | hδ
    · have hq : Tendsto (fun t : ℕ => ((1 + δ) ^ t)⁻¹) atTop (𝓝 0) := by
        simp_rw [← inv_pow]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (inv_lt_one_of_one_lt₀ (by linarith))
      have : Tendsto (fun t : ℕ => δ / (1 - (1 - δ) * ((1 + δ) ^ t)⁻¹)) atTop
          (𝓝 (δ / (1 - (1 - δ) * 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.sub (tendsto_const_nhds.mul hq)) (by simp)
      simp only [mul_zero, sub_zero, div_one] at this
      exact this.congr fun t => (h1 hδ t).symm
    · subst hδ
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      exact this.congr fun t => (h0 rfl t).symm
