-- Prove2me | solution 1 for DetParamSVP.eq_11_parameters
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T15:38:48.475596+00:00
-- url     : https://prove2.me/submissions/c326754d-3b35-4c25-aff3-67b0a86e4814

import Mathlib

open Filter Topology

lemma detParamSVP_eq11_ratio (p : ℝ) (hp : 0 < p) (γ : ℝ) (hγ : 0 < γ) :
    (γ ^ p / 2 + 8) ^ (1 / p) / γ = (1 / 2 + 8 * (γ ^ p)⁻¹) ^ (1 / p) := by
  have hgp : 0 < γ ^ p := Real.rpow_pos_of_pos hγ p
  have hsplit : γ ^ p / 2 + 8 = γ ^ p * (1 / 2 + 8 * (γ ^ p)⁻¹) := by
    field_simp
  rw [hsplit, Real.mul_rpow hgp.le (by positivity), one_div p, Real.rpow_rpow_inv hγ.le hp.ne']
  field_simp

theorem solution (p γ' : ℝ) (hp : 1 ≤ p) (hγ'₁ : 1 ≤ γ') (hγ' : γ' < 2 ^ (1 / p)) :
    Filter.Tendsto (fun γ : ℕ => (⌈((γ : ℝ) ^ p / 2 + 8) ^ (1 / p)⌉₊ : ℝ) / γ) Filter.atTop
        (nhds ((2 : ℝ) ^ (-1 / p))) ∧
      (2 : ℝ) ^ (-1 / p) < 1 / γ' ∧
      ∀ᶠ γ : ℕ in Filter.atTop,
        2 ≤ γ ∧ 1 ≤ ⌈((γ : ℝ) ^ p / 2 + 8) ^ (1 / p)⌉₊ ∧
        (γ : ℝ) ^ p / 2 + 8 ≤ (⌈((γ : ℝ) ^ p / 2 + 8) ^ (1 / p)⌉₊ : ℝ) ^ p ∧
        γ' * ⌈((γ : ℝ) ^ p / 2 + 8) ^ (1 / p)⌉₊ < γ := by
  have hp0 : 0 < p := by linarith
  have h2 : (2 : ℝ) ^ (-1 / p) = ((2 : ℝ) ^ (1 / p))⁻¹ := by
    rw [neg_div, Real.rpow_neg (by norm_num)]
  have hhalf : ((1 : ℝ) / 2) ^ (1 / p) = (2 : ℝ) ^ (-1 / p) := by
    rw [h2, one_div (2 : ℝ), Real.inv_rpow (by norm_num)]
  set x : ℕ → ℝ := fun γ => ((γ : ℝ) ^ p / 2 + 8) ^ (1 / p) with hx
  have hxpos : ∀ γ : ℕ, 0 < x γ := fun γ =>
    Real.rpow_pos_of_pos (by positivity) _
  have hpow : Tendsto (fun γ : ℕ => (γ : ℝ) ^ p) atTop atTop :=
    (tendsto_rpow_atTop hp0).comp tendsto_natCast_atTop_atTop
  have hinner : Tendsto (fun γ : ℕ => 1 / 2 + 8 * ((γ : ℝ) ^ p)⁻¹) atTop (𝓝 (1 / 2)) := by
    have := (tendsto_inv_atTop_zero.comp hpow).const_mul 8
    simpa using this.const_add (1 / 2 : ℝ)
  have hlimx' : Tendsto (fun γ : ℕ => (1 / 2 + 8 * ((γ : ℝ) ^ p)⁻¹) ^ (1 / p)) atTop
      (𝓝 ((2 : ℝ) ^ (-1 / p))) := by
    rw [← hhalf]
    exact hinner.rpow_const (Or.inl (by norm_num))
  have hlimx : Tendsto (fun γ : ℕ => x γ / γ) atTop (𝓝 ((2 : ℝ) ^ (-1 / p))) := by
    refine hlimx'.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with γ hγ
    have hγ0 : (0 : ℝ) < γ := by exact_mod_cast hγ
    simp only [hx]
    rw [detParamSVP_eq11_ratio p hp0 γ hγ0]
  have hinvγ : Tendsto (fun γ : ℕ => 1 / (γ : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlimc : Tendsto (fun γ : ℕ => (⌈x γ⌉₊ : ℝ) / γ) atTop (𝓝 ((2 : ℝ) ^ (-1 / p))) := by
    have hup : Tendsto (fun γ : ℕ => x γ / γ + 1 / (γ : ℝ)) atTop
        (𝓝 ((2 : ℝ) ^ (-1 / p))) := by simpa using hlimx.add hinvγ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlimx hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with γ hγ
      have hγ0 : (0 : ℝ) < γ := by exact_mod_cast hγ
      exact div_le_div_of_nonneg_right (Nat.le_ceil _) hγ0.le
    · filter_upwards [eventually_ge_atTop 1] with γ hγ
      have hγ0 : (0 : ℝ) < γ := by exact_mod_cast hγ
      rw [← add_div]
      exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (hxpos γ).le).le hγ0.le
  have hlt : (2 : ℝ) ^ (-1 / p) < 1 / γ' := by
    rw [h2, ← one_div]
    exact one_div_lt_one_div_of_lt (by linarith) hγ'
  refine ⟨hlimc, hlt, ?_⟩
  have hγ'0 : 0 < γ' := by linarith
  have hprod : γ' * (2 : ℝ) ^ (-1 / p) < 1 := by
    have := mul_lt_mul_of_pos_left hlt hγ'0
    rwa [mul_one_div_cancel hγ'0.ne'] at this
  have hev := (hlimc.const_mul γ').eventually (gt_mem_nhds hprod)
  filter_upwards [eventually_ge_atTop 2, hev] with γ hγ2 hγlt
  have hγ0 : (0 : ℝ) < γ := by exact_mod_cast (by omega : 0 < γ)
  refine ⟨hγ2, Nat.one_le_ceil_iff.mpr (hxpos γ), ?_, ?_⟩
  · have hbase : (γ : ℝ) ^ p / 2 + 8 = x γ ^ p := by
      simp only [hx]
      rw [one_div, Real.rpow_inv_rpow (by positivity) hp0.ne']
    calc (γ : ℝ) ^ p / 2 + 8 = x γ ^ p := hbase
      _ ≤ (⌈x γ⌉₊ : ℝ) ^ p := Real.rpow_le_rpow (hxpos γ).le (Nat.le_ceil _) hp0.le
  · have : γ' * (⌈x γ⌉₊ : ℝ) / γ < 1 := by rwa [mul_div_assoc]
    rw [div_lt_one hγ0] at this
    exact this
