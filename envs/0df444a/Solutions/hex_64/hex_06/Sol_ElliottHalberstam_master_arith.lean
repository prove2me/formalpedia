-- Prove2me | solution 1 for ElliottHalberstam.master_arith
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:12:17.85925+00:00
-- url     : https://prove2.me/submissions/bb414229-cf54-46d5-9d33-34351dca15e2

import Mathlib
import Definitions.hex_d7.hex_b6.Def_EH_LargeModuli
import Definitions.hex_02.hex_0f.Def_EH_Conductor
import Definitions.hex_b5.hex_bc.Def_EH_SiegelWalfisz
import Definitions.hex_d8.hex_18.Def_EH_PartialSummation

open Finset ArithmeticFunction
open ElliottHalberstam
theorem solution {L a b p r s x w c Sφ small JQ JN lN lN1 ψV Q Q₁ U N sU sN : ℝ}
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) (hr : 0 < r) (hs : 0 ≤ s) (hx : 0 ≤ x)
    (hw : 0 ≤ w) (_ : 0 ≤ c)
    (_ : 0 ≤ Sφ) (hSφ : Sφ ≤ 8 * L ^ 2) (hsmall0 : 0 ≤ small)
    (hsmall : small ≤ Q₁ ^ 2 * w)
    (hJQ0 : 0 ≤ JQ) (hJQ : JQ ≤ 3 * L) (hJN0 : 0 ≤ JN) (hJN : JN ≤ 3 * L)
    (hlN0 : 0 ≤ lN) (hlN : lN ≤ L) (hlN10 : 0 ≤ lN1) (hlN1 : lN1 ≤ 5 * L)
    (hψ0 : 0 ≤ ψV) (hψ : ψV ≤ 4 * b * L)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ a) (hQ₁p : p ≤ Q₁) (hQ₁ : Q₁ ≤ c * p)
    (hU0 : 0 ≤ U) (hU : U ≤ 2 * b) (hN0 : 0 ≤ N) (hN : N ≤ x)
    (hsU : r ≤ sU) (hsN0 : 0 ≤ sN) (hsN : sN ≤ s) :
    Sφ * (small + JQ * (4 * Q * ψV + 8 * Q ^ 2 * (U * (lN + ψV)) +
        JN * (lN1 * (lN * (14 * N / Q₁ + 18 * N / sU + 16 * N / sU + 20 * Q * sN))))) +
      Q ^ 2 * lN ≤
    8 * c ^ 2 * (L ^ 2 * p ^ 2 * w) + 384 * (L ^ 4 * (a * b)) + 384 * (L ^ 4 * (a ^ 2 * b)) +
      1536 * (L ^ 4 * (a ^ 2 * b ^ 2)) + 5040 * (L ^ 6 * (x / p)) + 12240 * (L ^ 6 * (x / r)) +
      7200 * (L ^ 6 * (a * s)) + L ^ 1 * a ^ 2 := by
  have hQ₁0 : 0 < Q₁ := lt_of_lt_of_le hp hQ₁p
  have hsU0 : 0 < sU := lt_of_lt_of_le hr hsU
  have e1 : 14 * N / Q₁ ≤ 14 * x / p :=
    div_le_div₀ (by positivity) (by linarith) hp hQ₁p
  have e2 : 18 * N / sU ≤ 18 * x / r := div_le_div₀ (by positivity) (by linarith) hr hsU
  have e3 : 16 * N / sU ≤ 16 * x / r := div_le_div₀ (by positivity) (by linarith) hr hsU
  have e4 : 20 * Q * sN ≤ 20 * a * s := by gcongr
  have hinner : lN1 * (lN * (14 * N / Q₁ + 18 * N / sU + 16 * N / sU + 20 * Q * sN)) ≤
      5 * L * (L * (14 * x / p + 18 * x / r + 16 * x / r + 20 * a * s)) := by
    gcongr
  have hM : 4 * Q * ψV + 8 * Q ^ 2 * (U * (lN + ψV)) +
      JN * (lN1 * (lN * (14 * N / Q₁ + 18 * N / sU + 16 * N / sU + 20 * Q * sN))) ≤
      4 * a * (4 * b * L) + 8 * a ^ 2 * (2 * b * (L + 4 * b * L)) +
        3 * L * (5 * L * (L * (14 * x / p + 18 * x / r + 16 * x / r + 20 * a * s))) := by
    gcongr
  have hQ₁sq : Q₁ ^ 2 ≤ (c * p) ^ 2 := pow_le_pow_left₀ hQ₁0.le hQ₁ 2
  have hsmall' : small ≤ (c * p) ^ 2 * w := hsmall.trans (mul_le_mul_of_nonneg_right hQ₁sq hw)
  have hM0 : 0 ≤ 4 * a * (4 * b * L) + 8 * a ^ 2 * (2 * b * (L + 4 * b * L)) +
        3 * L * (5 * L * (L * (14 * x / p + 18 * x / r + 16 * x / r + 20 * a * s))) := by
    positivity
  have hQsq : Q ^ 2 * lN ≤ a ^ 2 * L := by gcongr
  have hLHS0 : 0 ≤ 4 * Q * ψV + 8 * Q ^ 2 * (U * (lN + ψV)) +
      JN * (lN1 * (lN * (14 * N / Q₁ + 18 * N / sU + 16 * N / sU + 20 * Q * sN))) := by
    have t1 : 0 ≤ 14 * N / Q₁ := div_nonneg (by linarith) hQ₁0.le
    have t2 : 0 ≤ 18 * N / sU := div_nonneg (by linarith) hsU0.le
    have t3 : 0 ≤ 16 * N / sU := div_nonneg (by linarith) hsU0.le
    have t4 : 0 ≤ 20 * Q * sN := mul_nonneg (by linarith) hsN0
    have t5 : 0 ≤ 4 * Q * ψV := mul_nonneg (by linarith) hψ0
    have t6 : 0 ≤ 8 * Q ^ 2 * (U * (lN + ψV)) :=
      mul_nonneg (by positivity) (mul_nonneg hU0 (by linarith))
    have t7 := mul_nonneg hJN0 (mul_nonneg hlN10 (mul_nonneg hlN0 (by linarith :
      0 ≤ 14 * N / Q₁ + 18 * N / sU + 16 * N / sU + 20 * Q * sN)))
    linarith
  have hmain : Sφ * (small + JQ * (4 * Q * ψV + 8 * Q ^ 2 * (U * (lN + ψV)) +
        JN * (lN1 * (lN * (14 * N / Q₁ + 18 * N / sU + 16 * N / sU + 20 * Q * sN))))) ≤
      8 * L ^ 2 * ((c * p) ^ 2 * w + 3 * L * (4 * a * (4 * b * L) +
        8 * a ^ 2 * (2 * b * (L + 4 * b * L)) +
        3 * L * (5 * L * (L * (14 * x / p + 18 * x / r + 16 * x / r + 20 * a * s))))) := by
    have hin : small + JQ * (4 * Q * ψV + 8 * Q ^ 2 * (U * (lN + ψV)) +
        JN * (lN1 * (lN * (14 * N / Q₁ + 18 * N / sU + 16 * N / sU + 20 * Q * sN)))) ≤
        (c * p) ^ 2 * w + 3 * L * (4 * a * (4 * b * L) +
        8 * a ^ 2 * (2 * b * (L + 4 * b * L)) +
        3 * L * (5 * L * (L * (14 * x / p + 18 * x / r + 16 * x / r + 20 * a * s)))) :=
      add_le_add hsmall' (mul_le_mul hJQ hM hLHS0 (by positivity))
    exact mul_le_mul hSφ hin (add_nonneg hsmall0 (mul_nonneg hJQ0 hLHS0)) (by positivity)
  refine (add_le_add hmain hQsq).trans (le_of_eq ?_)
  field_simp
  ring
