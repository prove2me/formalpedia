-- Prove2me | solution 1 for DimFreeShadow.Supplement.theorem_3_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:45:42.484768+00:00
-- url     : https://prove2.me/submissions/4c1ca5a4-16e1-411f-9e12-ae36187e683f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_8c.hex_8e.Def_DimFreeShadow_Supplement_seqPGMLaw
import Theorems.hex_fa.hex_8f.Thm_DimFreeShadow_Supplement_theorem_3_1

set_option autoImplicit false

open DimFreeShadow
open DimFreeShadow.Supplement

theorem solution :
    ∃ C : ℝ, ∀ (X d : Type) [Fintype X] [Fintype d] [DecidableEq d] (p : X → ℝ),
      (∀ x, 0 < p x) → ∑ x, p x = 1 → ∀ ρ : X → Matrix d d ℂ,
      (∀ x, WildeQIT.IsDensityOperator (ρ x)) → ∀ E : Matrix d d ℂ, QAlgorithms.IsEffect E →
      ∀ η τ : ℝ, 0 < η → η ≤ 1 → 0 < τ → τ < 1 →
      ∀ r n : ℕ, r = ⌈Real.logb 2 (1 / τ)⌉₊ → n = ⌈18 * (r : ℝ) ^ 2 / η ^ 2⌉₊ →
        (∃ dE : (Fin r → X) → ℝ, (∀ h, 0 ≤ dE h ∧ dE h ≤ 1) ∧
          ∑ x, ∑ h ∈ Finset.univ.filter
              (fun h : Fin r → X => η < |dE h - (E * ρ x).trace.re|),
            seqPGMLaw p ρ n r x h ≤ τ) ∧
        ((r * n : ℕ) : ℝ) ≤ C * (1 + Real.log (1 / τ)) ^ 3 / η ^ 2 := by
  refine ⟨19 / Real.log 2 ^ 3, ?_⟩
  intro X d _ _ _ p hp hp1 ρ hρ E hE η τ hη0 hη1 hτ0 hτ1 r n hr hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hinv : 1 < 1 / τ := by rw [lt_div_iff₀ hτ0]; linarith
  have hlogτ : 0 < Real.log (1 / τ) := Real.log_pos hinv
  have hlb : 0 < Real.logb 2 (1 / τ) := Real.logb_pos (by norm_num) hinv
  have hr1 : 1 ≤ r := by rw [hr]; exact Nat.one_le_iff_ne_zero.mpr (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hη2 : 0 < η ^ 2 := by positivity
  have hn1 : 1 ≤ n := by
    rw [hn]; exact Nat.one_le_iff_ne_zero.mpr (by
      intro h; rw [Nat.ceil_eq_zero] at h
      have : 0 < 18 * (r : ℝ) ^ 2 / η ^ 2 := by positivity
      linarith)
  have hnR : 18 * (r : ℝ) ^ 2 / η ^ 2 ≤ n := by rw [hn]; exact Nat.le_ceil _
  refine ⟨?_, ?_⟩
  · obtain ⟨dE, hdE, hbound⟩ :=
      DimFreeShadow.Supplement.theorem_3_1 p hp hp1 ρ hρ E hE r n hr1 hn1 η hη0 hη1
    refine ⟨dE, hdE, hbound.trans ?_⟩
    have hbase0 : 0 ≤ 9 * (r : ℝ) ^ 2 / ((n : ℝ) * η ^ 2) := by positivity
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hbase : 9 * (r : ℝ) ^ 2 / ((n : ℝ) * η ^ 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : 18 * (r : ℝ) ^ 2 ≤ n * η ^ 2 := by
        rw [div_le_iff₀ hη2] at hnR; linarith
      linarith
    calc (9 * (r : ℝ) ^ 2 / ((n : ℝ) * η ^ 2)) ^ r ≤ (1 / 2 : ℝ) ^ r :=
          pow_le_pow_left₀ hbase0 hbase r
      _ ≤ τ := by
          have hge : Real.logb 2 (1 / τ) ≤ r := by rw [hr]; exact Nat.le_ceil _
          have h2 : (1 / τ) ≤ (2 : ℝ) ^ (r : ℝ) := by
            rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)] at hge
            exact hge
          rw [Real.rpow_natCast] at h2
          rw [one_div_pow]
          rw [div_le_iff₀ (by positivity)] at h2
          rw [div_le_iff₀ (by positivity)]
          linarith
  · -- copy count
    have hrlt : (r : ℝ) < Real.logb 2 (1 / τ) + 1 := by
      rw [hr]; exact Nat.ceil_lt_add_one hlb.le
    have hlogb : Real.logb 2 (1 / τ) = Real.log (1 / τ) / Real.log 2 := rfl
    set Lg := 1 + Real.log (1 / τ) with hLg
    have hrL : (r : ℝ) ≤ Lg / Real.log 2 := by
      rw [hlogb] at hrlt
      rw [le_div_iff₀ hlog2]
      have : (r : ℝ) * Real.log 2 < Real.log (1 / τ) + Real.log 2 := by
        have := mul_lt_mul_of_pos_right hrlt hlog2
        rw [add_mul, div_mul_cancel₀ _ hlog2.ne', one_mul] at this
        exact this
      linarith
    have hnlt : (n : ℝ) < 18 * (r : ℝ) ^ 2 / η ^ 2 + 1 := by
      rw [hn]; exact Nat.ceil_lt_add_one (by positivity)
    have hη2le : η ^ 2 ≤ 1 := by nlinarith
    have hone : (1 : ℝ) ≤ (r : ℝ) ^ 2 / η ^ 2 := by
      rw [le_div_iff₀ hη2]; nlinarith
    push_cast
    have hrn : (r : ℝ) * n ≤ 19 * (r : ℝ) ^ 3 / η ^ 2 := by
      have h1 : (r : ℝ) * n ≤ (r : ℝ) * (18 * (r : ℝ) ^ 2 / η ^ 2 + (r : ℝ) ^ 2 / η ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : (r : ℝ) * (18 * (r : ℝ) ^ 2 / η ^ 2 + (r : ℝ) ^ 2 / η ^ 2) = 19 * (r : ℝ) ^ 3 / η ^ 2 := by
        field_simp; ring
      linarith
    have hr3 : (r : ℝ) ^ 3 ≤ (Lg / Real.log 2) ^ 3 := pow_le_pow_left₀ (by positivity) hrL 3
    calc (r : ℝ) * n ≤ 19 * (r : ℝ) ^ 3 / η ^ 2 := hrn
      _ ≤ 19 * (Lg / Real.log 2) ^ 3 / η ^ 2 := by
          apply div_le_div_of_nonneg_right _ hη2.le
          linarith
      _ = 19 / Real.log 2 ^ 3 * Lg ^ 3 / η ^ 2 := by
          field_simp
