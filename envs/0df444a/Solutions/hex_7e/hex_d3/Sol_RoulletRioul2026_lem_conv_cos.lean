-- Prove2me | solution 1 for RoulletRioul2026.lem_conv_cos
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T18:15:52.912162+00:00
-- url     : https://prove2.me/submissions/a069813e-914e-4008-bcbc-2da42be4dd4a

import Definitions.hex_35.hex_c9.Def_RoulletRioul2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace RoulletRioul2026

open Real Set Filter Topology


theorem sum_zmod3 (f : ZMod 3 → ℝ) : ∑ j, f j = f 0 + f 1 + f 2 := Fin.sum_univ_three f

theorem zmod3_cases (g : ZMod 3) : g = 0 ∨ g = 1 ∨ g = 2 := by
  revert g; decide

theorem sub3_00 : (0 : ZMod 3) - 0 = 0 := by decide
theorem sub3_01 : (0 : ZMod 3) - 1 = 2 := by decide
theorem sub3_02 : (0 : ZMod 3) - 2 = 1 := by decide
theorem sub3_10 : (1 : ZMod 3) - 0 = 1 := by decide
theorem sub3_11 : (1 : ZMod 3) - 1 = 0 := by decide
theorem sub3_12 : (1 : ZMod 3) - 2 = 2 := by decide
theorem sub3_20 : (2 : ZMod 3) - 0 = 2 := by decide
theorem sub3_21 : (2 : ZMod 3) - 1 = 1 := by decide
theorem sub3_22 : (2 : ZMod 3) - 2 = 0 := by decide

theorem val3_0 : (0 : ZMod 3).val = 0 := rfl
theorem val3_1 : (1 : ZMod 3).val = 1 := rfl
theorem val3_2 : (2 : ZMod 3).val = 2 := rfl

theorem cos_2pi3 : cos (2 * π * 1 / 3) = -1 / 2 := by
  have : 2 * π * 1 / 3 = π - π / 3 := by ring
  rw [this, cos_pi_sub, cos_pi_div_three]; ring
theorem sin_2pi3 : sin (2 * π * 1 / 3) = √3 / 2 := by
  have : 2 * π * 1 / 3 = π - π / 3 := by ring
  rw [this, sin_pi_sub, sin_pi_div_three]
theorem cos_4pi3 : cos (2 * π * 2 / 3) = -1 / 2 := by
  have : 2 * π * 2 / 3 = π / 3 + π := by ring
  rw [this, cos_add_pi, cos_pi_div_three]; norm_num
theorem sin_4pi3 : sin (2 * π * 2 / 3) = -(√3 / 2) := by
  have : 2 * π * 2 / 3 = π / 3 + π := by ring
  rw [this, sin_add_pi, sin_pi_div_three]

theorem cos_j1 (a : ℝ) : cos (2 * π * ((1 : ℕ) : ℝ) / 3 + a) = -1 / 2 * cos a - √3 / 2 * sin a := by
  rw [Nat.cast_one, cos_add, cos_2pi3, sin_2pi3]
theorem cos_j2 (a : ℝ) : cos (2 * π * ((2 : ℕ) : ℝ) / 3 + a) = -1 / 2 * cos a + √3 / 2 * sin a := by
  rw [Nat.cast_ofNat, cos_add, cos_4pi3, sin_4pi3]; ring
theorem cos_j0 (a : ℝ) : cos (2 * π * ((0 : ℕ) : ℝ) / 3 + a) = cos a := by
  rw [Nat.cast_zero]; ring_nf

theorem lem_conv_cos_arch (A B θ ψ : ℝ) :
    conv (cosPert A θ) (cosPert B ψ) = cosPert (3 / 2 * A * B) (θ + ψ) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  funext g
  rcases zmod3_cases g with rfl | rfl | rfl <;>
  simp only [conv, cosPert, sum_zmod3, sub3_00, sub3_01, sub3_02, sub3_10, sub3_11, sub3_12, sub3_20, sub3_21, sub3_22, val3_0, val3_1, val3_2, cos_j0, cos_j1, cos_j2,
    cos_add θ ψ, sin_add θ ψ] <;>
  ring_nf <;> simp only [h3] <;> ring_nf



end RoulletRioul2026

open Real Set Filter Topology

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open RoulletRioul2026 in
theorem solution (A B θ ψ : ℝ) :
    conv (cosPert A θ) (cosPert B ψ) = cosPert (3 / 2 * A * B) (θ + ψ) := by
  apply RoulletRioul2026.lem_conv_cos_arch <;> assumption
