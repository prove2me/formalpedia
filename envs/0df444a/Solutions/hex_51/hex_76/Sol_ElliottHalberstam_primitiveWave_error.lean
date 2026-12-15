-- Prove2me | solution 1 for ElliottHalberstam.primitiveWave_error
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:23:34.48837+00:00
-- url     : https://prove2.me/submissions/3b00db99-fe56-48ef-b80f-800e4d7398fc

import Mathlib
import Definitions.hex_3e.hex_d4.Def_EH_PrimitiveCancellation
import Theorems.hex_e8.hex_77.Thm_ElliottHalberstam_totient_mul_psiMod
import Theorems.hex_e7.hex_39.Thm_ElliottHalberstam_norm_psiChar_sub_primitive_le
import Theorems.hex_2b.hex_1f.Thm_ElliottHalberstam_sum_vonMangoldt_not_coprime_le_card
import Theorems.hex_05.hex_fc.Thm_ElliottHalberstam_norm_psiChar_one_sub_le

open Finset ArithmeticFunction
open scoped Classical
open ElliottHalberstam
theorem solution (x : ℝ) {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) :
    |abs (psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)) -
      ‖primitiveWave x a‖ / (q.totient : ℝ)| ≤
        (q.primeFactors.card : ℝ) * Real.log (⌊x⌋₊ : ℝ) := by
  let T := ∑ n ∈ Ioc (0 : ℕ) ⌊x⌋₊ with ¬ Nat.Coprime n q, Λ n
  let S := univ.erase (1 : DirichletCharacter ℂ q)
  let D := psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)
  have hp : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  have hc : (S.card : ℝ) + 1 = q.totient := by
    have h := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    rw [Nat.card_eq_fintype_card] at h
    dsimp [S]
    rw [card_erase_of_mem (mem_univ _), card_univ, h]
    have : 1 ≤ q.totient := Nat.totient_pos.2 (NeZero.pos q)
    push_cast [Nat.cast_sub this]
    ring
  have he : (((q.totient : ℝ) * D : ℝ) : ℂ) - primitiveWave x a =
      (psiChar x (1 : DirichletCharacter ℂ q) - (Chebyshev.psi x : ℂ)) +
      ∑ χ ∈ S, (starRingEnd ℂ) (χ a) * (psiChar x χ - psiChar x χ.primitiveCharacter) := by
    have h := totient_mul_psiMod x a
    rw [← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ q))] at h
    have h1 : (1 : DirichletCharacter ℂ q) (a : ZMod q) = 1 := MulChar.one_apply_coe a
    rw [h1, map_one, one_mul] at h
    dsimp [D, primitiveWave, S]
    rw [mul_sub, mul_div_cancel₀ _ hp.ne']
    push_cast
    simp only [mul_sub, sum_sub_distrib]
    rw [h]
    ring
  have hb : ‖(((q.totient : ℝ) * D : ℝ) : ℂ) - primitiveWave x a‖ ≤
      (q.totient : ℝ) * T := by
    rw [he]
    refine (norm_add_le _ _).trans ?_
    have ht : (q.totient : ℝ) * T = T + ∑ _χ ∈ S, T := by
      rw [sum_const, nsmul_eq_mul, ← hc]; ring
    rw [ht]
    refine add_le_add (norm_psiChar_one_sub_le q x) ((norm_sum_le _ _).trans ?_)
    refine sum_le_sum fun χ _ ↦ ?_
    rw [norm_mul, RCLike.norm_conj, χ.unit_norm_eq_one a, one_mul]
    exact norm_psiChar_sub_primitive_le χ x
  have h := (abs_norm_sub_norm_le _ _).trans hb
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hp] at h
  refine le_trans ?_ (sum_vonMangoldt_not_coprime_le_card (NeZero.ne q) ⌊x⌋₊)
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, mul_sub, mul_div_cancel₀ _ hp.ne']
  exact h
