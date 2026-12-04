-- Prove2me | solution 1 for PiPower.run_approximation
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:01:48.723481+00:00
-- url     : https://prove2.me/submissions/56354420-7bf4-4f0d-8e3e-830c9e43b1f0

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Theorems.hex_29.hex_b3.Thm_PiPower_fractionalDigit_bounds
namespace PiPower
open Filter



private theorem run_identity {x : ℝ} {b n : ℕ} {d : ℤ} (l : ℕ)
    (hr : ∀ j < l, fractionalDigit x b (n+j) = d) :
    ((b : ℤ)-1)*⌊(b : ℝ)^(n+l)*x⌋ + d =
      (b : ℤ)^l * (((b : ℤ)-1)*⌊(b : ℝ)^n*x⌋ + d) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h := hr l (Nat.lt_succ_self l)
    unfold fractionalDigit at h
    have hi := ih (fun j hj => hr j (Nat.lt_succ_of_lt hj))
    rw [pow_succ', Nat.add_succ]
    linear_combination ((b : ℤ)-1)*h + (b : ℤ)*hi





























end PiPower
open Filter
open scoped Topology BigOperators
open PiNormality PiPower
theorem solution {x : ℝ} {b : ℕ} (hb : 2 ≤ b) {n l : ℕ} (hl : 0 < l)
    {d : ℤ} (hr : ∀ j < l, fractionalDigit x b (n+j) = d) :
    ∃ p : ℤ, |x - (p : ℝ) / (((b : ℝ)-1)*(b : ℝ)^n)| ≤ 1/(b : ℝ)^(n+l) := by
  let p := ((b : ℤ)-1)*⌊(b : ℝ)^n*x⌋ + d
  refine ⟨p, ?_⟩
  have hid : ((b : ℝ)-1)*(⌊(b : ℝ)^(n+l)*x⌋ : ℝ) + d = (b : ℝ)^l*p := by
    dsimp [p]
    exact_mod_cast run_identity l hr
  have hd := fractionalDigit_bounds x hb n
  have hd0 : fractionalDigit x b n = d := by simpa using hr 0 hl
  rw [hd0] at hd
  have hd' : (0:ℝ) ≤ d := by exact_mod_cast hd.1
  have hd'' : (d:ℝ) ≤ (b:ℝ)-1 := by exact_mod_cast (show d ≤ (b:ℤ)-1 by omega)
  have hb' : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have h1 := Int.floor_le ((b:ℝ)^(n+l)*x)
  have h2 := Int.lt_floor_add_one ((b:ℝ)^(n+l)*x)
  have hp : (p:ℝ) / (((b:ℝ)-1)*(b:ℝ)^n) * (b:ℝ)^(n+l) =
      (⌊(b:ℝ)^(n+l)*x⌋ : ℝ) + d / ((b:ℝ)-1) := by
    nth_rw 1 [pow_add]
    field_simp [ne_of_gt (sub_pos.mpr hb'), ne_of_gt (lt_trans zero_lt_one hb')]
    linear_combination -hid
  have hfrac := div_le_one_of_le₀ hd'' (by positivity : 0 ≤ (b:ℝ)-1)
  rw [le_div_iff₀ (by positivity), ← abs_of_pos (show 0 < (b:ℝ)^(n+l) by positivity),
    ← abs_mul, sub_mul, hp, abs_le]
  constructor <;> linarith [div_nonneg hd' (sub_pos.mpr hb').le]
