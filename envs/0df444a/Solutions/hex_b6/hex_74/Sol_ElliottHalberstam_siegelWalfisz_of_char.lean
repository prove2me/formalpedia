-- Prove2me | solution 1 for ElliottHalberstam.siegelWalfisz_of_char
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:23:57.186429+00:00
-- url     : https://prove2.me/submissions/c03193b6-5c15-4d41-b7a2-4aa1a90280da

import Mathlib
import Definitions.hex_d4.hex_64.Def_EH_SiegelWalfiszReduction
import Theorems.hex_9a.hex_90.Thm_ElliottHalberstam_totient_mul_EPsi_le
import Theorems.hex_5c.hex_d4.Thm_ElliottHalberstam_sum_vonMangoldt_not_coprime_le
import Theorems.hex_05.hex_fc.Thm_ElliottHalberstam_norm_psiChar_one_sub_le
import Theorems.hex_5c.hex_79.Thm_ElliottHalberstam_absorb_rpow
import Theorems.hex_2d.hex_95.Thm_ElliottHalberstam_EPsi_le_trivial

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical
theorem solution (h : SiegelWalfiszCharStatement) : SiegelWalfiszStatement := by
  intro A hA
  set A₁ : ℝ := 2 * A + 2 with hA₁
  obtain ⟨C, hC, hchar⟩ := h A₁ (by rw [hA₁]; linarith)
  obtain ⟨K1, hK1, hk1⟩ := absorb_rpow (κ := A₁ + 1) (A := A) (by rw [hA₁]; linarith) hA
  obtain ⟨K2, hK2, hk2⟩ := absorb_rpow (κ := 1) (A := A) zero_le_one hA
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c2 : ℝ := ((Real.log 2) ^ (A + 2))⁻¹ with hc2
  set c3 : ℝ := ((Real.log 2) ^ (A + 1))⁻¹ with hc3
  have hc20 : 0 < c2 := by rw [hc2]; positivity
  have hc30 : 0 < c3 := by rw [hc3]; positivity
  refine ⟨K1 + C * c2 + c3 + K2 + 3, by positivity, fun x hx q hq ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  set L : ℝ := Real.log x with hLdef
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hx.le
  have hL : 0 < L := lt_of_lt_of_le hl2 hL2
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL A
  set R : ℝ := x / L ^ A with hR
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  rw [mul_div_assoc]
  -- comparison of negative powers of `L`
  have hpow : ∀ κ : ℝ, 0 ≤ κ → x / L ^ (A + κ) ≤ ((Real.log 2) ^ κ)⁻¹ * R := by
    intro κ hκ
    have h1 : (Real.log 2) ^ κ ≤ L ^ κ := Real.rpow_le_rpow hl2.le hL2 hκ
    have h2 : 0 < (Real.log 2) ^ κ := Real.rpow_pos_of_pos hl2 κ
    have h3 : 0 < L ^ κ := Real.rpow_pos_of_pos hL κ
    rw [hR, Real.rpow_add hL, inv_mul_eq_div, div_div, div_le_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hx0.le hLA.le)]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rcases le_or_gt (q : ℝ) (L ^ A₁) with hsmall | hlarge
  · -- small moduli: the hypothesis on character sums
    have : NeZero q := ⟨by omega⟩
    have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq
    have hφ1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.2 hq
    set W : ℝ := C * x / L ^ A₁ with hW
    have hW0 : 0 ≤ W := by rw [hW]; positivity
    set N : ℕ := ⌊x⌋₊ with hN
    have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0.le
    have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hx.le)
    have hlogN : Real.log (N : ℝ) ≤ L :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) hNx
    have h1 := totient_mul_EPsi_le (q := q) x
    have h2 : ‖psiChar x (1 : DirichletCharacter ℂ q) - (Chebyshev.psi x : ℂ)‖ ≤ q * L :=
      (norm_psiChar_one_sub_le q x).trans ((sum_vonMangoldt_not_coprime_le (by omega) N).trans
        (mul_le_mul_of_nonneg_left hlogN hq0.le))
    have h3 : ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)), ‖psiChar x χ‖ ≤
        (q.totient : ℝ) * W := by
      calc ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)), ‖psiChar x χ‖
          ≤ ∑ _χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)), W :=
            sum_le_sum fun χ hχ ↦ hchar x hx q hq hsmall χ (mem_erase.1 hχ).1
        _ = ((univ.erase (1 : DirichletCharacter ℂ q)).card : ℝ) * W := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (q.totient : ℝ) * W := by
            refine mul_le_mul_of_nonneg_right ?_ hW0
            have hcard := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
            rw [Nat.card_eq_fintype_card] at hcard
            have : (univ.erase (1 : DirichletCharacter ℂ q)).card ≤ q.totient := by
              rw [← hcard]; exact card_le_univ _
            exact_mod_cast this
    have h4 : EPsi x q ≤ q * L + W := by
      have h5 : (q.totient : ℝ) * EPsi x q ≤ (q.totient : ℝ) * (q * L + W) := by
        have : (q : ℝ) * L ≤ (q.totient : ℝ) * (q * L) :=
          le_mul_of_one_le_left (by positivity) hφ1
        linarith
      exact le_of_mul_le_mul_left h5 hφ
    have h6 : (q : ℝ) * L ≤ K1 * R := by
      have : (q : ℝ) * L ≤ L ^ (A₁ + 1) := by
        rw [Real.rpow_add hL, Real.rpow_one]
        exact mul_le_mul_of_nonneg_right hsmall hL.le
      exact this.trans (hk1 x hx)
    have h7 : W ≤ C * c2 * R := by
      have := hpow (A + 2) (by linarith)
      rw [hW, mul_div_assoc, show A₁ = A + (A + 2) by rw [hA₁]; ring, mul_assoc]
      exact mul_le_mul_of_nonneg_left this hC.le
    have : 0 ≤ c3 * R + K2 * R + 3 * R := by positivity
    linarith
  · -- large moduli: the trivial bound
    have ht := EPsi_le_trivial hx hq
    have hs : L ^ (A + 1) ≤ √(q : ℝ) := by
      have : L ^ (A + 1) = √(L ^ A₁) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL.le]; congr 1; rw [hA₁]; ring
      rw [this]
      exact Real.sqrt_le_sqrt hlarge.le
    have hLA1 : 0 < L ^ (A + 1) := Real.rpow_pos_of_pos hL _
    have hLA₁ : 0 < L ^ A₁ := Real.rpow_pos_of_pos hL _
    have t1 : x / q * L ≤ c3 * R := by
      have h1 : x / q * L ≤ x / L ^ A₁ * L := by
        refine mul_le_mul_of_nonneg_right ?_ hL.le
        exact div_le_div_of_nonneg_left hx0.le hLA₁ hlarge.le
      have h2 : x / L ^ A₁ * L = x / L ^ (A + (A + 1)) := by
        rw [show A₁ = (A + (A + 1)) + 1 by rw [hA₁]; ring, Real.rpow_add hL, Real.rpow_one]
        field_simp
      rw [h2] at h1
      exact h1.trans (hpow (A + 1) (by linarith))
    have t2 : L ≤ K2 * R := by
      have := hk2 x hx
      rwa [Real.rpow_one] at this
    have t3 : 3 * x * L / √(q : ℝ) ≤ 3 * R := by
      have h1 : 3 * x * L / √(q : ℝ) ≤ 3 * x * L / L ^ (A + 1) :=
        div_le_div_of_nonneg_left (by positivity) hLA1 hs
      have h2 : 3 * x * L / L ^ (A + 1) = 3 * R := by
        rw [hR, Real.rpow_add hL, Real.rpow_one]; field_simp
      rw [h2] at h1; exact h1
    have : 0 ≤ K1 * R + C * c2 * R := by positivity
    linarith
