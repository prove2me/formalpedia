-- Prove2me | solution 1 for LeeYangGap.SpectralGap.log_partition_modulus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:19:11.641548+00:00
-- url     : https://prove2.me/submissions/a001cfef-c16a-419f-9d42-e39cc5db3f36

import Mathlib
import Definitions.hex_fc.hex_60.Def_LeeYangGap_SpectralGap_Analytic
import Theorems.hex_68.hex_38.Thm_LeeYangGap_SpectralGap_logPartition_ray
import Theorems.hex_78.hex_33.Thm_LeeYangGap_SpectralGap_partition_size_bounds
import Theorems.hex_84.hex_6e.Thm_LeeYangGap_SpectralGap_partition_zero_free
import Theorems.hex_d6.hex_41.Thm_LeeYangGap_SpectralGap_partition_zero_pos
import Theorems.hex_62.hex_8e.Thm_LeeYangGap_SpectralGap_field_basic
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section
open LeeYangGap.SpectralGap

namespace LRModAux

lemma one_sub_exp_neg_ge (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have hq : 0 < Real.exp (-x) := Real.exp_pos _
  have h3 : Real.exp (-x) * (1 + x) ≤ 1 := by nlinarith
  have h4 : Real.exp (-x) ≤ 1 := by nlinarith
  nlinarith

/-- the arithmetic of the final bound -/
lemma final_arith (q a Mb V C : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a)
    (h1q : a / 4 ≤ 1 - q) (hV : 0 ≤ V) (hMb : 0 < Mb) (hsum : Mb + V ≤ 2 * C)
    (F0 : ℝ) (hF0 : F0 ≤ V) (hF0' : 0 ≤ F0) :
    2 * Mb * q ^ 2 / (q - q ^ 2) + F0 * (q + q ^ 2) / (q - q ^ 2) ≤ 16 * C / a := by
  have hd : 0 < q - q ^ 2 := by nlinarith
  rw [← add_div, div_le_div_iff₀ hd ha]
  have e1 : (2 * Mb * q ^ 2 + F0 * (q + q ^ 2)) ≤ 2 * q * (Mb + V) := by nlinarith
  have e2 : 2 * q * (Mb + V) * a ≤ 2 * q * (Mb + V) * (4 * (1 - q)) := by
    apply mul_le_mul_of_nonneg_left (by linarith); positivity
  have e3 : 2 * q * (Mb + V) * (4 * (1 - q)) ≤ 16 * C * (q - q ^ 2) := by
    have : 0 ≤ q * (1 - q) := by nlinarith
    nlinarith
  calc (2 * Mb * q ^ 2 + F0 * (q + q ^ 2)) * a ≤ 2 * q * (Mb + V) * a := by
        apply mul_le_mul_of_nonneg_right e1 ha.le
    _ ≤ _ := e2
    _ ≤ _ := e3

end LRModAux

open LRModAux in
theorem solution {n : ℕ} (hn : 0 < n) (B : System n) (hLY : IsLeeYang B)
    (h : ℝ) (hh : 0 < h) (β : ℝ) (hβ : 0 < β) (M : ℕ) (hM : 1 ≤ M)
    (hε : stepSize β M * h ≤ 2) (y : LayerVariables n M)
    (hy : ∀ l, ‖y l‖ ≤ Real.exp (-stepSize β M * h / 2)) :
    ‖logPartition B β M y‖ ≤ 16 * cStar B β / (stepSize β M * h) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hεpos : 0 < stepSize β M := by unfold stepSize; positivity
  set ε := stepSize β M with hε_def
  set a := ε * h with ha_def
  have ha : 0 < a := mul_pos hεpos hh
  set q := Real.exp (-(a / 2)) with hq_def
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by rw [hq_def, Real.exp_lt_one_iff]; linarith
  have hqq : Real.exp (-a) = q ^ 2 := by
    rw [hq_def, sq, ← Real.exp_add]; congr 1; ring
  have hW : 0 ≤ weight B := ((field_basic B h).2 hLY).1
  -- rescaled point
  set w : LayerVariables n M := fun l => (Real.exp a : ℂ) * y l with hw_def
  have hwb : ∀ l, ‖w l‖ ≤ Real.exp (a / 2) := by
    intro l
    simp only [hw_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos a)]
    calc Real.exp a * ‖y l‖ ≤ Real.exp a * Real.exp (-a / 2) := by
          gcongr; have := hy l; rwa [show -stepSize β M * h / 2 = -a / 2 by
            rw [ha_def, hε_def]; ring] at this
      _ = Real.exp (a / 2) := by rw [← Real.exp_add]; congr 1; ring
  have hqe : q * Real.exp (a / 2) = 1 := by
    rw [hq_def, ← Real.exp_add]; simp
  have hsmall : ∀ z : ℂ, ‖z‖ < q → ∀ l, ‖z * w l‖ < 1 := by
    intro z hz l
    rw [norm_mul]
    calc ‖z‖ * ‖w l‖ ≤ ‖z‖ * Real.exp (a / 2) := by gcongr; exact hwb l
      _ < q * Real.exp (a / 2) := by gcongr
      _ = 1 := hqe
  have hZ : ∀ z : ℂ, ‖z‖ < q → trotterPartition B β M (fun l => z * w l) ≠ 0 := fun z hz =>
    (partition_zero_free hn B hLY β hβ M hM (fun l => z * w l) (hsmall z hz)).2
  obtain ⟨h0re, h0im⟩ := partition_zero_pos B β M
  obtain ⟨hdiff, hexp⟩ := logPartition_ray B β M w q hZ h0re h0im
  obtain ⟨-, hlog0, hsize⟩ := partition_size_bounds hn B hLY β hβ M hM
  set f : ℂ → ℂ := fun z => logPartition B β M (fun l => z * w l) with hf_def
  set Mb : ℝ := n * Real.log 2 + 3 * β * weight B with hMb_def
  have hMb : 0 < Mb := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  have hmaps : Set.MapsTo f (Metric.ball 0 q) {z | z.re ≤ Mb} := by
    intro z hz
    have hz' : ‖z‖ < q := by simpa using hz
    simp only [Set.mem_ofPred_eq]
    have e := hexp z hz'
    have hn1 : ‖trotterPartition B β M (fun l => z * w l)‖ ≤ 2 ^ n * Real.exp (3 * β * weight B) :=
      hsize _ (fun l => (hsmall z hz' l).le)
    rw [← e, Complex.norm_exp] at hn1
    have h2n : (2 : ℝ) ^ n * Real.exp (3 * β * weight B) = Real.exp Mb := by
      rw [hMb_def, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h2n, Real.exp_le_exp] at hn1
    exact hn1
  have hz0 : ((q ^ 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) q := by
    simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]; nlinarith
  have hbc := Complex.borelCaratheodory hMb hdiff hmaps hq0 hz0
  have hnorm : ‖((q ^ 2 : ℝ) : ℂ)‖ = q ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hnorm] at hbc
  -- identify the evaluation point
  have hfy : f ((q ^ 2 : ℝ) : ℂ) = logPartition B β M y := by
    simp only [hf_def, hw_def]
    congr 1; funext l
    rw [← mul_assoc, ← Complex.ofReal_mul, ← hqq, ← Real.exp_add]; simp
  -- value at the centre
  have hf0 : f 0 = (Real.log (trotterPartition B β M 0).re : ℂ) := by
    simp only [hf_def]
    have : (fun l => (0 : ℂ) * w l) = (0 : LayerVariables n M) := by funext l; simp
    rw [this]; unfold logPartition
    simp
  have hF0 : ‖f 0‖ ≤ 3 * β * weight B := by
    rw [hf0, Complex.norm_real, Real.norm_eq_abs]; exact hlog0
  rw [hfy] at hbc
  have hstar : Mb + 3 * β * weight B ≤ 2 * cStar B β := by
    have h1 : (n : ℝ) * Real.log 2 ≤ n := by
      have := Real.log_two_lt_d9
      have : (0 : ℝ) ≤ n := by positivity
      nlinarith
    have h2 : (n : ℝ) ≤ cStar B β := le_max_left _ _
    have h3 : 6 * β * weight B ≤ cStar B β := le_max_right _ _
    rw [hMb_def]; linarith
  have h1q : a / 4 ≤ 1 - q := by
    have := one_sub_exp_neg_ge (a / 2) (by positivity) (by rw [ha_def]; linarith)
    rw [hq_def]; linarith
  have hfin := final_arith q a Mb (3 * β * weight B) (cStar B β) hq0 hq1 ha h1q
    (by positivity) hMb hstar ‖f 0‖ hF0 (norm_nonneg _)
  have hqd : q - q ^ 2 = q - q ^ 2 := rfl
  calc ‖logPartition B β M y‖ ≤ 2 * Mb * q ^ 2 / (q - q ^ 2) + ‖f 0‖ * (q + q ^ 2) / (q - q ^ 2) :=
        hbc
    _ ≤ 16 * cStar B β / a := hfin
