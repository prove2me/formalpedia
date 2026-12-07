-- Prove2me | solution 1 for ExpanderWalkDecode.Main.claim17_short_block_descent
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:25:48.41169+00:00
-- url     : https://prove2.me/submissions/53ee85fc-dd7f-4830-b299-0d6594fd2632
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_56.hex_ce.Def_ExpanderWalkDecode_Main_WideWalk
import Theorems.hex_ef.hex_92.Thm_ExpanderWalkDecode_Main_claim20_fourth_moment
import Theorems.hex_ba.hex_7e.Thm_ExpanderWalkDecode_Main_claim21_reverse_descent
import Theorems.hex_e4.hex_07.Thm_ExpanderWalkDecode_Main_claim22_initial_reverse

set_option autoImplicit false

open ExpanderWalkDecode.Main in
open scoped Matrix Matrix.Norms.L2Operator in
theorem solution {A : Type} [Fintype A] [Nonempty A] {m s q D : ℕ}
    (G : RotGraph A (Fin m → ZMod 2)) (u : Fin q → Inner m s) (U : A → Matrix (Fin D) (Fin D) ℝ)
    (lam : ℝ) (t : ℕ) (hs : 0 < s) (hq : 0 < q) (hlam : 0 < lam) (hlam4 : lam ≤ 1 / 4)
    (hinv : G.LocallyInvertible) (hA : G.IsExpander (lam ^ 2)) (hB : (cayley u).IsExpander lam)
    (hU : ∀ a, (U a)ᵀ = U a ∧ (U a)ᵀ * U a = 1) (hM0 : opNorm (Mk G u U 0) < 4 * lam) :
    ∀ r k : ℕ, 1 ≤ r → r ≤ s → k + r ≤ t →
      muSq G u U (k + r) ≤ 38 * (19 * lam ^ 2) ^ ((r : ℤ) - 2) * Phi G u U lam k := by
  intro r k hr hrs hkr
  have h20 := claim20_fourth_moment G u U lam t hs hq hlam hlam4 hinv hA hB hU r k hr hrs hkr
  have h21 := claim21_reverse_descent G u U lam t hs hq hlam hlam4 hinv hA hB hU r (k + r)
    hr hrs (by omega) hkr
  have h22 := claim22_initial_reverse G u U lam t hs hq hlam hlam4 hinv hA hB hU (k + r) hkr
  set μ := muSq G u U (k + r) with hμ
  set Φ := Phi G u U lam k with hΦ
  set Ψr := Psi G u U lam r (k + r)
  set Ψ1 := Psi G u U lam 1 (k + r)
  set c := opNorm (Mk G u U 0) ^ 2 + 3 * lam ^ 2 with hc
  set x : ℝ := 19 * lam ^ 2 with hx
  have hl2 : 0 < lam ^ 2 := by positivity
  have hx0 : 0 < x := by positivity
  have hmu : ∀ j, 0 ≤ muSq G u U j := fun j => norm_nonneg _
  have htau : ∀ j, 0 ≤ tauSq G u U j := fun j => norm_nonneg _
  have hsig : ∀ i j, 0 ≤ sigmaSq G u U i j := fun i j => norm_nonneg _
  have hμ0 : 0 ≤ μ := hmu _
  have hΦ0 : 0 ≤ Φ := by
    have e : Φ = muSq G u U k + lam ^ 2 * tauSq G u U k := rfl
    rw [e]; exact add_nonneg (hmu k) (mul_nonneg (sq_nonneg _) (htau k))
  have hM00 : 0 ≤ opNorm (Mk G u U 0) := norm_nonneg _
  have hc0 : 0 ≤ c := by positivity
  have hcx : c ≤ x := by
    rw [hc, hx]
    have : opNorm (Mk G u U 0) ^ 2 ≤ (4 * lam) ^ 2 := pow_le_pow_left₀ hM00 hM0.le 2
    nlinarith
  have hΨ1 : 0 ≤ Ψ1 := by
    have e : Ψ1 = opNorm (Nrk G u U 1 (k + r)) ^ 2 + lam ^ 2 * sigmaSq G u U 1 (k + r) := rfl
    rw [e]; exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hsig _ _))
  have hpow : c ^ (r - 1) ≤ x ^ (r - 1) := pow_le_pow_left₀ hc0 hcx _
  -- combine
  have hK : 0 ≤ (1 + lam) ^ 2 / lam ^ 2 * Φ := by positivity
  have hmain : μ ^ 2 ≤ (1 + lam) ^ 2 / lam ^ 2 * Φ * (x ^ (r - 1) * ((1 + lam ^ 2) * μ)) := by
    calc μ ^ 2 ≤ (1 + lam) ^ 2 / lam ^ 2 * Φ * Ψr := h20
      _ ≤ (1 + lam) ^ 2 / lam ^ 2 * Φ * (c ^ (r - 1) * Ψ1) := mul_le_mul_of_nonneg_left h21 hK
      _ ≤ (1 + lam) ^ 2 / lam ^ 2 * Φ * (x ^ (r - 1) * ((1 + lam ^ 2) * μ)) := by
          apply mul_le_mul_of_nonneg_left _ hK
          exact mul_le_mul hpow h22 hΨ1 (by positivity)
  have hzp : (x : ℝ) ^ ((r : ℤ) - 2) * x = x ^ (r - 1) := by
    rw [← zpow_natCast, ← zpow_add_one₀ hx0.ne']
    congr 1; omega
  have hRHS : 0 ≤ 38 * x ^ ((r : ℤ) - 2) * Φ := by positivity
  rcases hμ0.lt_or_eq with hpos | hzero
  · have h1 : μ ≤ (1 + lam) ^ 2 / lam ^ 2 * Φ * (x ^ (r - 1) * (1 + lam ^ 2)) := by
      have : μ * μ ≤ ((1 + lam) ^ 2 / lam ^ 2 * Φ * (x ^ (r - 1) * (1 + lam ^ 2))) * μ := by
        nlinarith [hmain]
      exact le_of_mul_le_mul_right this hpos
    have hfac : (1 + lam) ^ 2 * (1 + lam ^ 2) ≤ 2 := by
      have a1 : (1 + lam) ^ 2 ≤ 25 / 16 := by nlinarith
      have a2 : 1 + lam ^ 2 ≤ 17 / 16 := by nlinarith
      calc (1 + lam) ^ 2 * (1 + lam ^ 2) ≤ 25 / 16 * (17 / 16) :=
            mul_le_mul a1 a2 (by positivity) (by norm_num)
        _ ≤ 2 := by norm_num
    have hz0 : 0 ≤ x ^ ((r : ℤ) - 2) := by positivity
    calc μ ≤ (1 + lam) ^ 2 / lam ^ 2 * Φ * (x ^ (r - 1) * (1 + lam ^ 2)) := h1
      _ = 19 * ((1 + lam) ^ 2 * (1 + lam ^ 2)) * x ^ ((r : ℤ) - 2) * Φ := by
          rw [← hzp, hx]; field_simp
      _ ≤ 19 * 2 * x ^ ((r : ℤ) - 2) * Φ := by gcongr
      _ = 38 * x ^ ((r : ℤ) - 2) * Φ := by ring
  · rw [← hzero]; exact hRHS
