-- Prove2me | solution 1 for Nikodym.Params.prod_D_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:25:59.170433+00:00
-- url     : https://prove2.me/submissions/a627c4b8-8622-4d14-8e94-a03f0e3e2793

import Mathlib
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Theorems.hex_f5.hex_e5.Thm_Nikodym_Params_ne_zero_of_one_le
import Theorems.hex_e0.hex_e8.Thm_P2M_Nikodym_Params_D_sq_le_rpow__d29a5d506181
import Theorems.hex_b1.hex_d7.Thm_Nikodym_Params_one_le_q_of_threshold

set_option autoImplicit true
noncomputable section
open Finset Real
open Nikodym
open Nikodym.Params
variable (n q : ℕ)
variable {n q}
namespace Nikodym.Params
theorem _root_.solution {h : ℕ} (hn : 1 ≤ n) (hh : 2 ≤ h)
    (hq : 2 ^ (n * 2 ^ (h - 1)) ≤ q) :
    ∏ i ∈ Ico 1 h, ((D n q (i + 1) : ℝ)) ^ 2 ≤ (q : ℝ) ^ (2 * (h - 1) / (n : ℝ)) := by
  have hq1 : 1 ≤ q := one_le_q_of_threshold hq
  have hh1 : 1 ≤ h := one_le_two.trans hh
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_zero_of_one_le hn)
  have hterm : ∀ i ∈ Ico 1 h, ((D n q (i + 1) : ℝ)) ^ 2 ≤ (q : ℝ) ^ (2 / (n : ℝ)) := by
    intro i hi
    have ⟨hi1, _⟩ := mem_Ico.1 hi
    exact D_sq_le_rpow' hn hq1 hi1
  have hprod := prod_le_prod (fun _ _ ↦ by positivity) hterm
  have hcard : #(Ico 1 h) = h - 1 := Nat.card_Ico _ _
  have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  calc
    ∏ i ∈ Ico 1 h, ((D n q (i + 1) : ℝ)) ^ 2 ≤
        ∏ i ∈ Ico 1 h, (q : ℝ) ^ (2 / (n : ℝ)) := hprod
    _ = ((q : ℝ) ^ (2 / (n : ℝ))) ^ (h - 1) := by rw [prod_const, hcard]
    _ = (q : ℝ) ^ (2 / (n : ℝ) * (h - 1 : ℕ)) := by
        rw [← rpow_natCast, rpow_mul hq0]
    _ = (q : ℝ) ^ (2 * (h - 1) / (n : ℝ)) := by
        congr 1
        rw [Nat.cast_sub hh1, Nat.cast_one]
        field [hn0]
end Nikodym.Params
