-- Prove2me | solution 1 for GRH.primitive_nonprincipal_prime_only_fourth_power_ramp_windows
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T02:59:34.132772+00:00
-- url     : https://prove2.me/submissions/c5c3da95-36d2-4310-8f2b-445b0333067d

import Theorems.hex_c4.hex_a7.Thm_GRH_nonprincipal_damped_prime_mass_tracks_corrected_ramp
import Theorems.hex_67.hex_6d.Thm_GRH_damped_prime_mass_has_uniform_finite_cutoff
import Theorems.hex_d1.hex_73.Thm_GRH_primitive_nonprincipal_damped_prime_mass_lower_windows
import Mathlib
open Finset Filter ArithmeticFunction
open scoped Topology

theorem solution :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
      ∀ θ : ℝ, 1/2 < θ → θ ≤ (0.8749570698:ℝ) → ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
        ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ 1 ≤ K ∧
          ∀ j : ℕ, K ≤ j → (j-1)^4 ≤ ⌊((K^4 : ℕ):ℝ)^(1+δ)⌋₊+1 →
          let k := j^4
          (∑ n ∈ range (k+1) with n.Prime, Real.log n * (χ (n:ZMod q)).re *
            max ((k:ℝ)/(n:ℝ)-1) 0) +
            (k:ℝ) * ((deriv χ.LFunction 1 / χ.LFunction 1).re +
              ∑' n : ℕ, (if n.Prime then 0 else vonMangoldt n) * (χ (n:ZMod q)).re / n) ≤
              C*(k:ℝ)^θ := by
  intro q _ χ hp hn θ hθ hmax
  obtain ⟨E,hE,hbound⟩ := GRH.nonprincipal_damped_prime_mass_tracks_corrected_ramp q χ hn
  obtain ⟨B,hB⟩ := eventually_atTop.1 hbound
  obtain ⟨δ,C,hδ,hC,hwin⟩ := GRH.primitive_nonprincipal_damped_prime_mass_lower_windows q χ hp hn θ hθ hmax
  refine ⟨δ,C+E+4,hδ,by positivity,?_⟩
  intro K₀
  obtain ⟨K,hK₀,hK,hvals⟩ := hwin (max K₀ (max B 2))
  refine ⟨K,(le_max_left ..).trans hK₀,hK,?_⟩
  intro j hj hlast
  let k := j^4
  have hjk : j ≤ k := Nat.le_self_pow (by decide) _
  have hbk : B ≤ k := (le_max_left B 2).trans ((le_max_right ..).trans (hK₀.trans (hj.trans hjk)))
  have hk : 2 ≤ k := (le_max_right B 2).trans ((le_max_right ..).trans (hK₀.trans (hj.trans hjk)))
  let b (n : ℕ) := (χ (n:ZMod q)).re
  have hb (n : ℕ) : |b n| ≤ 1 := (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
  have hr := (hB k hbk).2
  have hf := (GRH.damped_prime_mass_has_uniform_finite_cutoff k hk b hb).2.2
  have hw := hvals j hj hlast
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1≤k by omega)
  have hpow : Real.sqrt (k:ℝ) ≤ (k:ℝ)^θ := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hk1 hθ.le
  have hkθ : 1 ≤ (k:ℝ)^θ := Real.one_le_rpow hk1 (by linarith)
  have hfour : 4/(k:ℝ) ≤ 4*(k:ℝ)^θ := (div_le_self (by norm_num) hk1).trans
    (le_mul_of_one_le_right (by norm_num) hkθ)
  dsimp only at hr hf hw ⊢
  change _ ≤ (C+E+4)*(k:ℝ)^θ
  linarith only [(abs_le.mp hr).2,(abs_le.mp hf).1,hw,mul_le_mul_of_nonneg_left hpow hE,hfour]
