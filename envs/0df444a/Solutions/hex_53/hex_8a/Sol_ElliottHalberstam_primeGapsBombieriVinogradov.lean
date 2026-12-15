-- Prove2me | solution 1 for ElliottHalberstam.primeGapsBombieriVinogradov
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:26:26.496205+00:00
-- url     : https://prove2.me/submissions/19a6f04e-77fb-469d-9711-44f4a33d44ff

import Mathlib
import Definitions.hex_c6.hex_64.Def_EH_PrimeGapsBridge
import Theorems.hex_cc.hex_fb.Thm_ElliottHalberstam_bombieriVinogradov
import Theorems.hex_32.hex_f4.Thm_ElliottHalberstam_E_le_succ

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

theorem E_nonneg (x q : ℕ) : 0 ≤ E x q :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- The conjecture contains the Bombieri–Vinogradov range. -/
theorem ElliottHalberstamConjecture.bombieriVinogradov (h : ElliottHalberstamConjecture) :
    BombieriVinogradovStatement :=
  fun θ hθ ↦ h θ (by linarith)

theorem ElliottHalberstamConjecturePsi.bombieriVinogradov (h : ElliottHalberstamConjecturePsi) :
    BombieriVinogradovStatementPsi :=
  fun θ hθ ↦ h θ (by linarith)

end ElliottHalberstam
end

section
open Finset Real

namespace PrimeGapsChallenge

-- from PNT+

open Nat in
-- Corresponds to (1.3) in James Maynard's paper *Small gaps between primes*.

/-- For real `x ≥ 0`, the counting function of PrimeGapsLib is ours at `⌊x⌋`. -/
theorem primeCountingZMod_eq {x : ℝ} (hx : 0 ≤ x) (q : ℕ) (a : ZMod q) :
    Real.primeCountingZMod x q a = ElliottHalberstam.primeCountingMod ⌊x⌋₊ q a := by
  rw [Real.primeCountingZMod, ElliottHalberstam.primeCountingMod, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, coe_filter, Nat.mem_primesLE, Nat.le_floor_iff hx]
  tauto

/-- The summand of PrimeGapsLib is our `E(⌊x⌋; q)`. -/
theorem summand_eq {x : ℝ} (hx : 0 ≤ x) (q : ℕ) :
    (⨆ a : (ZMod q)ˣ, |((Real.primeCountingZMod x q a : ℝ) - pi x / (q.totient : ℝ))|) =
      ElliottHalberstam.E ⌊x⌋₊ q := by
  simp only [ElliottHalberstam.E, primeCountingZMod_eq hx, pi]

end PrimeGapsChallenge

namespace ElliottHalberstam

end ElliottHalberstam
end

open Finset Real
open ElliottHalberstam
theorem solution : PrimeGapsChallenge.BombieriVinogradov := by
  intro θ hθ A hA
  have hA0 : (0 : ℝ) < A := by linarith
  set θ₀ : ℝ := max θ (1 / 4) with hθ₀
  have hθ₀1 : θ₀ < 1 / 2 := max_lt hθ (by norm_num)
  have hθ₀0 : (0 : ℝ) ≤ θ₀ := le_trans (by norm_num) (le_max_right _ _)
  set θ' : ℝ := (θ₀ + 1 / 2) / 2 with hθ'
  set δ : ℝ := θ' - θ₀ with hδ
  have hδ0 : 0 < δ := by rw [hδ, hθ']; linarith
  obtain ⟨C, hC, hbv⟩ := bombieriVinogradov θ' (by rw [hθ']; linarith) A hA0
  set N₀ : ℝ := (2 : ℝ) ^ (1 / δ) with hN₀
  have hN₀0 : 0 < N₀ := by positivity
  set X₀ : ℝ := N₀ + 4 with hX₀
  have hX₀3 : 3 ≤ X₀ := by rw [hX₀]; linarith
  have hlogX₀ : 0 < Real.log X₀ := Real.log_pos (by linarith)
  refine ⟨C * 2 ^ A + 2 * X₀ * Real.log X₀ ^ A, by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  set n : ℕ := ⌊x⌋₊ with hn
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx0
  have hxn : x < n + 1 := Nat.lt_floor_add_one x
  have hn3 : 3 ≤ n := Nat.le_floor (by exact_mod_cast hx)
  have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  simp_rw [PrimeGapsChallenge.summand_eq hx0]
  have hsum0 : ∀ s : Finset ℕ, 0 ≤ ∑ q ∈ s, E n q := fun s ↦ sum_nonneg fun q _ ↦ E_nonneg n q
  have hpos : 0 ≤ C * 2 ^ A * x / Real.log x ^ A := by positivity
  have hpos' : 0 ≤ 2 * X₀ * Real.log X₀ ^ A * x / Real.log x ^ A := by positivity
  rw [add_mul, add_div]
  rcases le_or_gt x X₀ with hxX | hxX
  · -- small `x`: the trivial bound
    refine le_trans ?_ (le_add_of_nonneg_left hpos)
    have hcard : ((Icc 1 ⌊x ^ θ⌋₊).card : ℝ) ≤ x := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      refine (Nat.floor_le (by positivity)).trans ?_
      calc x ^ θ ≤ x ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = x := rpow_one x
    have hE : ∀ q ∈ Icc 1 ⌊x ^ θ⌋₊, E n q ≤ 2 * x := fun q _ ↦
      (E_le_succ n q).trans (by linarith)
    calc ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, E n q ≤ (Icc 1 ⌊x ^ θ⌋₊).card • (2 * x) := sum_le_card_nsmul _ _ _ hE
      _ = ((Icc 1 ⌊x ^ θ⌋₊).card : ℝ) * (2 * x) := nsmul_eq_mul _ _
      _ ≤ x * (2 * x) := by gcongr
      _ ≤ 2 * X₀ * Real.log X₀ ^ A * x / Real.log x ^ A := by
        rw [le_div_iff₀ (by positivity)]
        have hlog : Real.log x ^ A ≤ Real.log X₀ ^ A :=
          rpow_le_rpow hlogx.le (Real.log_le_log (by linarith) hxX) hA0.le
        have : x * Real.log x ^ A ≤ X₀ * Real.log X₀ ^ A :=
          mul_le_mul hxX hlog (by positivity) (by linarith)
        nlinarith
  · -- large `x`: Bombieri–Vinogradov at the level `θ'`
    refine le_trans ?_ (le_add_of_nonneg_right hpos')
    have hnN : N₀ ≤ n := by linarith
    have hnδ : 2 ≤ (n : ℝ) ^ δ := by
      calc (2 : ℝ) = N₀ ^ δ := by
            rw [hN₀, ← rpow_mul (by norm_num), one_div_mul_cancel hδ0.ne', rpow_one]
        _ ≤ (n : ℝ) ^ δ := rpow_le_rpow hN₀0.le hnN hδ0.le
    have hrange : ⌊x ^ θ⌋₊ ≤ ⌊(n : ℝ) ^ θ'⌋₊ := by
      refine Nat.floor_le_floor ?_
      have hn0 : (0 : ℝ) < n := by linarith
      calc x ^ θ ≤ x ^ θ₀ := rpow_le_rpow_of_exponent_le hx1 (le_max_left _ _)
        _ ≤ (2 * n : ℝ) ^ θ₀ := rpow_le_rpow hx0 (by linarith) hθ₀0
        _ = 2 ^ θ₀ * (n : ℝ) ^ θ₀ := mul_rpow (by norm_num) hn0.le
        _ ≤ 2 * (n : ℝ) ^ θ₀ := by
            gcongr
            calc (2 : ℝ) ^ θ₀ ≤ 2 ^ (1 : ℝ) :=
                  rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 2 := rpow_one 2
        _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ θ₀ := by gcongr
        _ = (n : ℝ) ^ θ' := by rw [← rpow_add hn0, hδ]; ring_nf
    have hmono : ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, E n q ≤ ∑ q ∈ Icc 1 ⌊(n : ℝ) ^ θ'⌋₊, E n q :=
      sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hrange)
        fun q _ _ ↦ E_nonneg n q
    refine hmono.trans ((hbv n (by omega)).trans ?_)
    -- `log n ≥ (log x) / 2`, since `n ≥ x / 2 ≥ √x` for `x ≥ 4`
    have hlogn : Real.log x / 2 ≤ Real.log n := by
      have hn0 : (0 : ℝ) < n := by linarith
      have hx2 : x ≤ (n : ℝ) ^ 2 := by nlinarith
      have := Real.log_le_log (by linarith) hx2
      rw [Real.log_pow] at this
      push_cast at this
      linarith
    have hlogn0 : 0 < Real.log x / 2 := by positivity
    have hpow : (Real.log x / 2) ^ A ≤ Real.log n ^ A := rpow_le_rpow hlogn0.le hlogn hA0.le
    rw [div_rpow hlogx.le (by norm_num)] at hpow
    have hlA : 0 < Real.log x ^ A := by positivity
    have h2A : 0 < (2 : ℝ) ^ A := by positivity
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hpow) hlA]
    calc C * n * Real.log x ^ A ≤ C * x * Real.log x ^ A := by gcongr
      _ = C * 2 ^ A * x * (Real.log x ^ A / 2 ^ A) := by field_simp
      _ ≤ C * 2 ^ A * x * Real.log n ^ A := by gcongr
