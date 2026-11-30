-- Prove2me | solution 1 for GlobalTheory.KExp.uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:11:11.110751+00:00
-- url     : https://prove2.me/submissions/abbf6be7-5591-430f-b49a-f88e9e493d73

import Mathlib
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_b7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplexStatement
import Definitions.hex_a2.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegralStatement
import Definitions.hex_db.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficients
import Theorems.hex_74.hex_16.Thm_GlobalTheory_KExp_norm_cexp_real
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_e6.hex_04.Thm_GlobalTheory_QFam_HasQ_const_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
open GlobalTheory.KZ GlobalTheory.Sieg
open GlobalTheory GlobalTheory.KExp
namespace GlobalTheory.KExp
theorem _root_.solution (d : ℚ → ℂ) (hwf : (Function.support d).IsWF) (S : Set ℂ)
    (hz : ∀ z ∈ S, HasSum (fun r : ℚ => d r * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * z)) 0)
    (z1 : ℂ) (h1 : Summable (fun r : ℚ => d r * Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * z1)))
    (hS : ∀ y : ℝ, ∃ z ∈ S, y < z.im) : d = 0 := by
  by_contra hne
  have hnon : (Function.support d).Nonempty := by
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hne
    exact ⟨r, hr⟩
  set r0 := hwf.min hnon with hr0def
  have hr0 : d r0 ≠ 0 := hwf.min_mem hnon
  have hle : ∀ r, d r ≠ 0 → r0 ≤ r := fun r hr => hwf.min_le hnon hr
  choose zs hzS hzim using fun j : ℕ => hS (max z1.im 0 + j)
  set y1 := z1.im with hy1
  have hnorm : ∀ (r : ℚ) (z : ℂ), ‖d r * Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) - r0) * z)‖
      = ‖d r‖ * Real.exp (-2 * Real.pi * ((r : ℝ) - r0) * z.im) := by
    intro r z
    rw [norm_mul]
    have := norm_cexp_real ((r : ℝ) - r0) z
    push_cast at this
    rw [this]
  let f : ℕ → ℚ → ℂ := fun j r => d r * Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) - r0) * zs j)
  let g : ℚ → ℂ := fun r => if r = r0 then d r0 else 0
  let bound : ℚ → ℝ := fun r => ‖d r‖ * Real.exp (-2 * Real.pi * ((r : ℝ) - r0) * y1)
  have hb : Summable bound := by
    have h2 := ((summable_norm_iff (E := ℂ)).mpr h1).mul_right (Real.exp (2 * Real.pi * r0 * y1))
    refine h2.congr fun r => ?_
    simp only [bound]
    have hn := norm_cexp_real (r : ℝ) z1
    rw [Complex.ofReal_ratCast] at hn
    rw [norm_mul, hn, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hlim := tendsto_tsum_of_dominated_convergence (𝓕 := Filter.atTop) (f := f) (g := g) hb ?_ ?_
  · have hf0 : ∀ j, ∑' r, f j r = 0 := by
      intro j
      have h := (hz (zs j) (hzS j)).mul_left (Complex.exp (-(2 * Real.pi * Complex.I * (r0 : ℂ) * zs j)))
      rw [mul_zero] at h
      refine Eq.trans (tsum_congr fun r => ?_) h.tsum_eq
      simp only [f]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      ring
    have hg : ∑' r, g r = d r0 := by
      rw [tsum_eq_single r0 (fun r hr => by simp [g, hr])]
      simp [g]
    simp only [hf0, hg] at hlim
    exact hr0 (tendsto_nhds_unique hlim tendsto_const_nhds)
  · intro r
    by_cases hr : r = r0
    · subst hr
      simp only [f, g, if_pos rfl, sub_self, mul_zero, zero_mul, Complex.exp_zero, mul_one]
      exact tendsto_const_nhds
    by_cases hd : d r = 0
    · simp only [f, g, hd, zero_mul, if_neg hr]
      exact tendsto_const_nhds
    have hlt : (r0 : ℝ) < r := by exact_mod_cast lt_of_le_of_ne (hle r hd) (Ne.symm hr)
    simp only [g, if_neg hr]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpos : 0 < 2 * Real.pi * ((r : ℝ) - r0) := by have := Real.pi_pos; nlinarith
    have hT : Filter.Tendsto (fun j : ℕ => ‖d r‖ * Real.exp (-(2 * Real.pi * ((r : ℝ) - r0) * j))) Filter.atTop (nhds 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hpos)).const_mul ‖d r‖
      simpa using this
    refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) hT
    simp only [f]
    rw [hnorm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have : (j : ℝ) ≤ (zs j).im := by
      have := hzim j
      have : (0 : ℝ) ≤ max y1 0 := le_max_right _ _
      linarith
    nlinarith
  · refine Filter.Eventually.of_forall fun j r => ?_
    simp only [f, bound]
    rw [hnorm]
    by_cases hd : d r = 0
    · simp [hd]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have h1 : (r0 : ℝ) ≤ r := by exact_mod_cast hle r hd
    have : y1 ≤ (zs j).im := by
      have := hzim j
      have : y1 ≤ max y1 0 := le_max_left _ _
      have : (0:ℝ) ≤ j := by positivity
      linarith
    have hp : 0 ≤ 2 * Real.pi * ((r : ℝ) - r0) := mul_nonneg (by positivity) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left this hp]
end GlobalTheory.KExp
