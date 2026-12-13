-- Prove2me | solution 1 for ElliottHalberstam.EPsi_le_primitive
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:23:10.282281+00:00
-- url     : https://prove2.me/submissions/e51ac880-d329-48a6-ae2a-0d54d1027870

import Mathlib
import Definitions.hex_02.hex_0f.Def_EH_Conductor
import Theorems.hex_9a.hex_90.Thm_ElliottHalberstam_totient_mul_EPsi_le
import Theorems.hex_e7.hex_39.Thm_ElliottHalberstam_norm_psiChar_sub_primitive_le
import Theorems.hex_5c.hex_d4.Thm_ElliottHalberstam_sum_vonMangoldt_not_coprime_le
import Theorems.hex_05.hex_fc.Thm_ElliottHalberstam_norm_psiChar_one_sub_le

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical
theorem solution {q : ℕ} [NeZero q] (x : ℝ) :
    EPsi x q ≤ ((q.totient : ℝ))⁻¹ *
        ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)), ‖psiChar x χ.primitiveCharacter‖ +
      q * Real.log (⌊x⌋₊ : ℝ) := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  set T : ℝ := ∑ n ∈ Ioc (0 : ℕ) ⌊x⌋₊ with ¬ Nat.Coprime n q, Λ n with hT
  have hTle : T ≤ q * Real.log (⌊x⌋₊ : ℝ) := sum_vonMangoldt_not_coprime_le (NeZero.ne q) _
  have hcard : (((univ.erase (1 : DirichletCharacter ℂ q)).card : ℕ) : ℝ) + 1 = q.totient := by
    have h := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    rw [Nat.card_eq_fintype_card] at h
    rw [card_erase_of_mem (mem_univ _), card_univ, h]
    have : 1 ≤ q.totient := Nat.totient_pos.2 (NeZero.pos q)
    push_cast [Nat.cast_sub this]
    ring
  have h1 := totient_mul_EPsi_le (q := q) x
  have h2 : ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)), ‖psiChar x χ‖ ≤
      ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)), (‖psiChar x χ.primitiveCharacter‖ + T) := by
    refine sum_le_sum fun χ _ ↦ ?_
    have h := norm_psiChar_sub_primitive_le χ x
    have h' := norm_sub_norm_le (psiChar x χ) (psiChar x χ.primitiveCharacter)
    linarith
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h2
  have h3 := norm_psiChar_one_sub_le q x
  have h4 : (q.totient : ℝ) * EPsi x q ≤
      ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)), ‖psiChar x χ.primitiveCharacter‖ +
        q.totient * T := by
    have e : (q.totient : ℝ) * T =
        ((univ.erase (1 : DirichletCharacter ℂ q)).card : ℝ) * T + T := by rw [← hcard]; ring
    linarith
  have h5 : EPsi x q ≤ ((q.totient : ℝ))⁻¹ *
      (∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)), ‖psiChar x χ.primitiveCharacter‖ +
        q.totient * T) := by
    rw [inv_mul_eq_div, le_div_iff₀ hφ, mul_comm]; exact h4
  rw [mul_add, inv_mul_cancel_left₀ hφ.ne'] at h5
  linarith
