-- Prove2me | solution 1 for RMT.CenteredMatrixBilinearNet.sqrt_two_log_signedPairs_card_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:56:46.365206+00:00
-- url     : https://prove2.me/submissions/7843ad44-7f39-44e2-824f-c965937c350b

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_8d.hex_61.Thm_RMT_CenteredMatrixBilinearNet_signedPairs_card_ge_two_of_pos
import Theorems.hex_7d.hex_3b.Thm_RMT_CenteredMatrixBilinearNet_signedPairs_card_real_le_two_mul_seventeen_pow

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
namespace CenteredMatrixBilinearNet
theorem _root_.solution {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (N : CenteredMatrixBilinearNet m n (1 / 4))
    (hN_domain :
      (N.domainNet.card : WithTop ℕ) ≤
        coveringNumber (1 / 8) (euclideanBall 1 : Set (EuclideanSpace ℝ (Fin n))))
    (hN_codomain :
      (N.codomainNet.card : WithTop ℕ) ≤
        coveringNumber (1 / 8) (euclideanBall 1 : Set (EuclideanSpace ℝ (Fin m)))) :
    √(2 * log (N.signedPairs.card : ℝ)) ≤ 7 * (√(m : ℝ) + √(n : ℝ)) := by
  have hsigned_ge2 := N.signedPairs_card_ge_two_of_pos hm hn
  have hcard_pos : 0 < (N.signedPairs.card : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hsigned_ge2)
  have hcard_ge1 : 1 ≤ (N.signedPairs.card : ℝ) := by
    exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hsigned_ge2)
  have hlog_nonneg : 0 ≤ log (N.signedPairs.card : ℝ) := log_nonneg hcard_ge1
  have hcard_le :=
    N.signedPairs_card_real_le_two_mul_seventeen_pow hm hn hN_domain hN_codomain
  have hd_ge1 : 1 ≤ ((m + n : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.add_pos_left hm n)
  have hlog_le : log (N.signedPairs.card : ℝ) ≤
      19 * ((m + n : ℕ) : ℝ) := by
    calc
      log (N.signedPairs.card : ℝ)
          ≤ log (2 * (17 : ℝ) ^ (m + n)) := log_le_log hcard_pos hcard_le
      _ = log (2 : ℝ) + log ((17 : ℝ) ^ (m + n)) := by
            rw [log_mul (by norm_num : (2 : ℝ) ≠ 0)
              (pow_ne_zero (m + n) (by norm_num : (17 : ℝ) ≠ 0))]
      _ = log (2 : ℝ) + ((m + n : ℕ) : ℝ) * log (17 : ℝ) := by
            rw [log_pow]
      _ ≤ 2 + ((m + n : ℕ) : ℝ) * 17 := by
            exact add_le_add (log_le_self (by norm_num : 0 ≤ (2 : ℝ)))
              (mul_le_mul_of_nonneg_left
                (log_le_self (by norm_num : 0 ≤ (17 : ℝ))) (Nat.cast_nonneg _))
      _ ≤ 19 * ((m + n : ℕ) : ℝ) := by
            nlinarith
  have hdim_le_sq :
      ((m + n : ℕ) : ℝ) ≤ (√(m : ℝ) + √(n : ℝ)) ^ 2 := by
    have hsqrt_m_sq : √(m : ℝ) ^ 2 = (m : ℝ) :=
      Real.sq_sqrt (Nat.cast_nonneg m)
    have hsqrt_n_sq : √(n : ℝ) ^ 2 = (n : ℝ) :=
      Real.sq_sqrt (Nat.cast_nonneg n)
    have hmn : 0 ≤ 2 * √(m : ℝ) * √(n : ℝ) := by positivity
    calc
      ((m + n : ℕ) : ℝ) = (m : ℝ) + (n : ℝ) := by
        norm_num [Nat.cast_add]
      _ ≤ (√(m : ℝ) + √(n : ℝ)) ^ 2 := by
        nlinarith [hsqrt_m_sq, hsqrt_n_sq, hmn]
  have harg_nonneg : 0 ≤ 2 * log (N.signedPairs.card : ℝ) := by positivity
  have htarget_nonneg : 0 ≤ 7 * (√(m : ℝ) + √(n : ℝ)) := by positivity
  have hsquare :
      (√(2 * log (N.signedPairs.card : ℝ))) ^ 2 ≤
        (7 * (√(m : ℝ) + √(n : ℝ))) ^ 2 := by
    rw [sq_sqrt harg_nonneg]
    calc
      2 * log (N.signedPairs.card : ℝ)
          ≤ 38 * ((m + n : ℕ) : ℝ) := by nlinarith
      _ ≤ 38 * (√(m : ℝ) + √(n : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hdim_le_sq (by norm_num : 0 ≤ (38 : ℝ))
      _ ≤ (7 * (√(m : ℝ) + √(n : ℝ))) ^ 2 := by
            nlinarith [sq_nonneg (√(m : ℝ) + √(n : ℝ))]
  exact (sq_le_sq₀ (sqrt_nonneg _) htarget_nonneg).1 hsquare
end CenteredMatrixBilinearNet
end RMT
