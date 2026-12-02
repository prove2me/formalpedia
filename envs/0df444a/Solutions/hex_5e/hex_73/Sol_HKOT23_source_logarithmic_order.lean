-- Prove2me | solution 1 for HKOT23.source_logarithmic_order
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:20:14.930309+00:00
-- url     : https://prove2.me/submissions/9572aead-7a2c-4401-90be-75a606df12ea

import Mathlib
set_option autoImplicit false
namespace HKOT23
end HKOT23
open HKOT23

theorem solution (d : ℕ) (hd : 0 < d) :
    let p := ⌈204*(Real.log (d:ℝ)+1)⌉₊
    0 < p ∧ p ≤ 204*d ∧
      Real.log (4*(d:ℝ)/(1/(d:ℝ)^100)) ≤ (p:ℝ)*Real.log 16 := by
  let p := ⌈204*(Real.log (d:ℝ)+1)⌉₊
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hl0 : 0 ≤ Real.log (d:ℝ) := Real.log_nonneg hd1
  have hceil : 204*(Real.log (d:ℝ)+1) ≤ (p:ℝ) := Nat.le_ceil _
  have hp : 0 < p := by
    have hpR : 0 < (p:ℝ) := by linarith
    exact_mod_cast hpR
  have hlinear : p ≤ 204*d := by
    apply Nat.ceil_le.mpr
    have hlog := Real.log_le_sub_one_of_pos hdR
    push_cast
    linarith
  have hlog16 : (1:ℝ)/2 ≤ Real.log 16 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/16)
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h
    linarith
  have hlog4 : Real.log (4:ℝ) ≤ 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have harg : 4*(d:ℝ)/(1/(d:ℝ)^100)=4*(d:ℝ)^101 := by
    field_simp
    <;> ring
  have hlogarg : Real.log (4*(d:ℝ)/(1/(d:ℝ)^100))=
      Real.log 4+101*Real.log (d:ℝ) := by
    rw [harg,Real.log_mul (by norm_num) (pow_ne_zero _ hdR.ne'),Real.log_pow]
    norm_num
  dsimp only
  change 0 < p ∧ p ≤ 204*d ∧ _
  refine ⟨hp,hlinear,?_⟩
  rw [hlogarg]
  have hm := mul_le_mul_of_nonneg_left hlog16 (Nat.cast_nonneg p : (0:ℝ) ≤ p)
  linarith
