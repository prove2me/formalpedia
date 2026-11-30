-- Prove2me | solution 1 for Formalism.MainNotions.N.LocalShareBounds.Wk_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:31:28.696108+00:00
-- url     : https://prove2.me/submissions/f3116c3f-3a05-462a-bdb3-61b5286071a0

import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_05.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalShareBounds
import Theorems.hex_b3.hex_1c.Thm_Formalism_MainNotions_N_LocalShareBounds_ranks_facts
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.LocalShareBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Polynomial Filter Topology
variable {D : D7}
set_option maxHeartbeats 2000000
namespace Formalism.MainNotions.N.LocalShareBounds
theorem _root_.solution (D : D7) (CL : ℝ) (k : Fin 2) (hCL : 0 ≤ CL) (hr : (100 : ℝ) ≤ D.R.r)
    (hg : (2 : ℝ) ^ 12 ≤ D.host.g k) (hCLg : CL * (D.R.r : ℝ) ^ 2 ≤ D.host.g k) :
    Wk D CL k ≤ 65 * br2 D (1 / 5) 0 := by
  have hrf := ranks_facts D
  have hf_le : (D.R.f : ℝ) ≤ D.R.r := by exact_mod_cast hrf.1
  have hm_le : (D.R.m : ℝ) ≤ D.R.r := by exact_mod_cast hrf.2.1
  have hlogs : ∀ i : Fin 2, 0 ≤ Real.log (D.host.g i) := fun i =>
    Real.log_nonneg (by exact_mod_cast (D.host.g_prime i).one_lt.le)
  unfold Wk br2
  have hB1 : (D.R.f : ℝ) * (D.R.r : ℝ) ^ 5 * Real.log (D.host.g k) * (D.host.g k : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      ∑ i : Fin 2, (D.R.f : ℝ) * (D.R.r : ℝ) ^ 5 * Real.log (D.host.g i) * (D.host.g i : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Finset.single_le_sum (f := fun i : Fin 2 => (D.R.f : ℝ) * (D.R.r : ℝ) ^ 5 * Real.log (D.host.g i) *
      (D.host.g i : ℝ) ^ (-(1 / 2 : ℝ))) (fun i _ => by have := hlogs i; positivity) (Finset.mem_univ k)
  set r : ℝ := (D.R.r : ℝ) with hr_def
  set f : ℝ := (D.R.f : ℝ) with hf_def
  set m : ℝ := (D.R.m : ℝ) with hm_def
  set g : ℝ := (D.host.g k : ℝ) with hg_def
  set μ : ℝ := ((min D.host.q D.host.d : ℕ) : ℝ) with hμ_def
  have hf0 : 0 ≤ f := by positivity
  have hm0 : 0 ≤ m := by positivity
  have hμ0 : 0 ≤ μ := by positivity
  have he1 := Real.exp_one_lt_d9
  have he3 : Real.exp 1 ≤ 3 := by linarith
  have hg0 : 0 < g := by linarith
  have hg1 : 1 ≤ g := by linarith
  have hL8 : 1 ≤ Real.log g := by
    rw [Real.le_log_iff_exp_le hg0]
    linarith
  set s : ℝ := g ^ (-(1 / 2 : ℝ)) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hg0 _
  have hsg : 1 / g ≤ s := by
    rw [hs, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hg1 (by norm_num)
  have hlr : 1 ≤ Real.log r := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith
  have hlr_le : Real.log r ≤ r := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hr5 : (10 : ℝ) ^ 10 ≤ r ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hr 5
    norm_num at this ⊢
    linarith
  have hr3 : (10 : ℝ) ^ 6 ≤ r ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hr 3
    norm_num at this ⊢
    linarith
  set u : ℝ := 1 + CL * r / g with hu
  have hcr : CL * r / g ≤ 1 / r := by
    rw [div_le_div_iff₀ hg0 (by linarith)]
    nlinarith
  have hcr0 : 0 ≤ CL * r / g := by positivity
  have hu1 : 1 ≤ u := by linarith
  have hr1 : 1 / r ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hu2 : u ≤ 2 := by linarith
  have huf : u ^ D.R.f ≤ Real.exp 1 := by
    calc u ^ D.R.f ≤ (Real.exp (CL * r / g)) ^ D.R.f :=
          pow_le_pow_left₀ (by linarith) (by rw [hu]; linarith [Real.add_one_le_exp (CL * r / g)]) _
      _ = Real.exp (f * (CL * r / g)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp 1 := by
        apply Real.exp_le_exp.2
        have h1 : f * (CL * r / g) ≤ f * (1 / r) := mul_le_mul_of_nonneg_left hcr hf0
        have h2 : f * (1 / r) ≤ 1 := by rw [mul_one_div, div_le_one (by linarith)]; exact hf_le
        linarith
  have hT0 : 0 ≤ f * r ^ 5 * Real.log g * s := by positivity
  have hW1 : 3 * f / g ≤ f * r ^ 5 * Real.log g * s := by
    have h2 : 3 * f * (1 / g) ≤ 3 * f * s := mul_le_mul_of_nonneg_left hsg (by positivity)
    have h3 : (3 : ℝ) ≤ r ^ 5 * Real.log g := by nlinarith
    have h4 : 3 * f * s ≤ f * r ^ 5 * Real.log g * s := by
      calc 3 * f * s = 3 * (f * s) := by ring
        _ ≤ (r ^ 5 * Real.log g) * (f * s) := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = f * r ^ 5 * Real.log g * s := by ring
    have h1 : 3 * f / g = 3 * f * (1 / g) := by ring
    linarith
  have hW2 : 23 * u * f * Real.log g * s ≤ f * r ^ 5 * Real.log g * s := by
    have hB : 0 ≤ f * Real.log g * s := by positivity
    have h46 : 23 * u ≤ r ^ 5 := by nlinarith
    calc 23 * u * f * Real.log g * s = (23 * u) * (f * Real.log g * s) := by ring
      _ ≤ r ^ 5 * (f * Real.log g * s) := mul_le_mul_of_nonneg_right h46 hB
      _ = f * r ^ 5 * Real.log g * s := by ring
  have hW3a : 2 * f * m * u * (1 / (4 * μ)) ≤ f * m / μ := by
    have hfm : 0 ≤ f * m / μ := by positivity
    calc 2 * f * m * u * (1 / (4 * μ)) = (u / 2) * (f * m / μ) := by ring
      _ ≤ 1 * (f * m / μ) := mul_le_mul_of_nonneg_right (by linarith) hfm
      _ = f * m / μ := one_mul _
  have hg1' : 0 < g - 1 := by linarith
  have hW3b : 2 * f * m * u * ((1 + Real.log r) / (g - 1)) ≤ f * r ^ 5 * Real.log g * s := by
    have h3 : 0 ≤ 1 + Real.log r := by linarith
    have hnum : 2 * f * m * u * (1 + Real.log r) ≤ 8 * f * r ^ 2 := by
      have h1 : m * u ≤ r * 2 := mul_le_mul hm_le hu2 (by linarith) (by linarith)
      have h2 : 1 + Real.log r ≤ 2 * r := by linarith
      calc 2 * f * m * u * (1 + Real.log r) = (2 * f) * (m * u) * (1 + Real.log r) := by ring
        _ ≤ (2 * f) * (r * 2) * (1 + Real.log r) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) h3
        _ ≤ (2 * f) * (r * 2) * (2 * r) := mul_le_mul_of_nonneg_left h2 (by nlinarith)
        _ = 8 * f * r ^ 2 := by ring
    have hden : 1 / (g - 1) ≤ 2 * s := by
      have h1 : 1 / (g - 1) ≤ 2 / g := by rw [div_le_div_iff₀ hg1' hg0]; linarith
      have h2 : 2 / g = 2 * (1 / g) := by ring
      have h3' := mul_le_mul_of_nonneg_left hsg (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have hr3L : (16 : ℝ) ≤ r ^ 3 * Real.log g := by
      have := mul_le_mul_of_nonneg_left hL8 (by positivity : (0 : ℝ) ≤ r ^ 3)
      linarith
    calc 2 * f * m * u * ((1 + Real.log r) / (g - 1)) = (2 * f * m * u * (1 + Real.log r)) * (1 / (g - 1)) := by ring
      _ ≤ (8 * f * r ^ 2) * (2 * s) := mul_le_mul hnum hden (div_nonneg zero_le_one hg1'.le) (by positivity)
      _ = 16 * (f * r ^ 2 * s) := by ring
      _ ≤ (r ^ 3 * Real.log g) * (f * r ^ 2 * s) := mul_le_mul_of_nonneg_right hr3L (by positivity)
      _ = f * r ^ 5 * Real.log g * s := by ring
  have hW3 : 2 * f * m * u * (1 / (4 * μ) + (1 + Real.log r) / (g - 1)) ≤
      f * m / μ + f * r ^ 5 * Real.log g * s := by
    rw [mul_add]
    linarith
  have hW4 : r / 2 * (7 / 8 * u) ^ D.R.f ≤ 3 / 2 * (r * (7 / 8 + 0) ^ D.R.f) := by
    rw [mul_pow, add_zero]
    have h78 : (0 : ℝ) ≤ (7 / 8) ^ D.R.f := by positivity
    have h1 : (7 / 8 : ℝ) ^ D.R.f * u ^ D.R.f ≤ (7 / 8) ^ D.R.f * 3 :=
      mul_le_mul_of_nonneg_left (huf.trans he3) h78
    calc r / 2 * ((7 / 8) ^ D.R.f * u ^ D.R.f) ≤ r / 2 * ((7 / 8) ^ D.R.f * 3) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = 3 / 2 * (r * (7 / 8) ^ D.R.f) := by ring
  have hx0 : 0 ≤ 1 - 1 / (5 * Real.log r) := by
    have : 1 / (5 * Real.log r) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hpow : (1 - 1 / (5 * Real.log r)) ^ D.R.f ≤ Real.exp (-(1 / 5 * f / Real.log r)) := by
    calc (1 - 1 / (5 * Real.log r)) ^ D.R.f ≤ (Real.exp (-(1 / (5 * Real.log r)))) ^ D.R.f :=
          pow_le_pow_left₀ hx0 (by linarith [Real.add_one_le_exp (-(1 / (5 * Real.log r)))]) _
      _ = Real.exp (-(1 / 5 * f / Real.log r)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
  have hW5 : (u * (1 - 1 / (5 * Real.log r))) ^ D.R.f ≤ 3 * Real.exp (-(1 / 5 * f / Real.log r)) := by
    rw [mul_pow]
    have h1 : 0 ≤ (1 - 1 / (5 * Real.log r)) ^ D.R.f := pow_nonneg hx0 _
    calc u ^ D.R.f * (1 - 1 / (5 * Real.log r)) ^ D.R.f ≤ 3 * (1 - 1 / (5 * Real.log r)) ^ D.R.f :=
          mul_le_mul_of_nonneg_right (huf.trans he3) h1
      _ ≤ 3 * Real.exp (-(1 / 5 * f / Real.log r)) := mul_le_mul_of_nonneg_left hpow (by norm_num)
  have hB2 : 0 ≤ f * m / μ := by positivity
  have hB3 : 0 ≤ r * (7 / 8 + 0) ^ D.R.f := by positivity
  have hB4 : 0 < Real.exp (-(1 / 5 * f / Real.log r)) := Real.exp_pos _
  linarith
end Formalism.MainNotions.N.LocalShareBounds
