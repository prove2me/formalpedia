-- Prove2me | solution 1 for OAI.PowerExtraction.from_finite_sixth_power_rows_with_constant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T05:26:15.870765+00:00
-- url     : https://prove2.me/submissions/2a6b70f0-6516-4560-8d66-c09880f7b521

import Definitions.hex_03.hex_6d.Def_OAI_NumberTheory_DirichletL_GaussSum_QuadraticTrace
import Definitions.hex_c6.hex_a3.Def_OAI_NumberTheory_DirichletL_GaussSum_QuadraticNormalization
import Theorems.hex_3c.hex_1f.Thm_OAI_PowerExtraction_from_mean_square_and_prime_rows_with_constant
import Theorems.hex_41.hex_5c.Thm_OAI_IdealGaussCRT_traceProdChar_mk
import Theorems.hex_2d.hex_eb.Thm_OAI_ShortDraft_complex_row_extraction
attribute [local simp] OAI.IdealGaussCRT.traceProdChar_mk



set_option autoImplicit false
open OAI
noncomputable section
open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open scoped Classical
open OAI.PowerExtraction
namespace OAI.PowerExtraction
theorem _root_.solution
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (rows : Finset α) (primes : Finset β) (row : β → α)
    (A : α → ℂ) (untwisted : α) (D ε C : ℝ)
    (hD : 1 ≤ D) (hε : 0 ≤ ε) (hC : 1 ≤ C)
    (hrows : primes.image row ⊆ rows)
    (hinj : Set.InjOn row (primes : Set β))
    (happrox : ∀ p ∈ primes,
      ‖A untwisted - A (row p)‖ ≤ C * D ^ (49 / 60 : ℝ))
    (hcount : D ^ ((11 / 60 : ℝ) - ε) ≤ (primes.card : ℝ))
    (hmean : (∑ u ∈ rows, ‖A u‖ ^ 2) ≤
      D ^ ((21 / 10 : ℝ) + ε)) :
    ‖A untwisted‖ ≤ 2 * C * D ^ ((23 / 24 : ℝ) + ε) := by
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hextract := ShortDraft.complex_row_extraction rows primes row A untwisted
    (C * D ^ (49 / 60 : ℝ)) (D ^ ((21 / 10 : ℝ) + ε))
    (by positivity) hrows hinj happrox hmean
  have herror : (C * D ^ (49 / 60 : ℝ)) ^ 2 =
      C ^ 2 * D ^ (49 / 30 : ℝ) := by
    rw [mul_pow]
    congr 1
    calc
      (D ^ (49 / 60 : ℝ)) ^ 2 = D ^ ((49 / 60 : ℝ) * 2) :=
        (Real.rpow_mul_natCast hDpos.le _ 2).symm
      _ = D ^ (49 / 30 : ℝ) := by congr 1; norm_num
  rw [herror] at hextract
  exact from_mean_square_and_prime_rows_with_constant D ε
    (primes.card : ℝ) ‖A untwisted‖ C hD hε (norm_nonneg _) hC
    hcount (by simpa only [mul_assoc] using hextract)
end OAI.PowerExtraction
