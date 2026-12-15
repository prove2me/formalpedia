-- Prove2me | solution 1 for ElliottHalberstam.totient_mul_E_le_four
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:26:26.531093+00:00
-- url     : https://prove2.me/submissions/22f19653-08aa-47a4-855b-233aba497697

import Mathlib
import Definitions.hex_f3.hex_69.Def_EH_ExceptionalModuli
import Theorems.hex_ae.hex_04.Thm_ElliottHalberstam_E_le_trivial

open Finset
open scoped Classical
open ElliottHalberstam
theorem solution {x q : ℕ} (hq : 1 ≤ q) (hqx : q ≤ x) :
    (q.totient : ℝ) * E x q ≤ 4 * x := by
  have hp : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have ht : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have ht' : (q.totient : ℝ) ≤ x := by exact_mod_cast (Nat.totient_le q).trans hqx
  have hb : (q.totient : ℝ) * ((x : ℝ) / q) ≤ x :=
    (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (x : ℝ) / q)).trans_eq
      (mul_div_cancel₀ _ hq0.ne')
  have he : (q.totient : ℝ) * (2 * x * (q.totient : ℝ)⁻¹) = 2 * x := by field_simp
  have h := mul_le_mul_of_nonneg_left (E_le_trivial x hq) hp.le
  linarith only [ht', hb, he, h]
