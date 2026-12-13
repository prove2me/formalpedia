-- Prove2me | solution 1 for ElliottHalberstam.typeII_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:32:43.856323+00:00
-- url     : https://prove2.me/submissions/a2ccac86-3b4a-405e-b650-0970b6e9c6cc

import Mathlib
import Definitions.hex_a1.hex_f0.Def_EH_TypeIIEstimate
import Theorems.hex_77.hex_92.Thm_ElliottHalberstam_sum_weighted_comm
import Theorems.hex_41.hex_bd.Thm_ElliottHalberstam_twist_mul
import Theorems.hex_ab.hex_db.Thm_ElliottHalberstam_typeII_block_le

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ElliottHalberstam

variable {q : ℕ}

/-- `∑_{n ≤ N} (f * g)(n) χ(n) = ∑_{d ≤ N} f(d) χ(d) ∑_{m ≤ N/d} g(m) χ(m)`. -/
theorem sum_twist_mul (χ : DirichletCharacter ℂ q) (f g : ArithmeticFunction ℝ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ((f * g) n : ℂ) * χ (n : ZMod q) =
      ∑ d ∈ Ioc 0 N, ((f d : ℂ) * χ (d : ZMod q)) *
        ∑ m ∈ Ioc 0 (N / d), (g m : ℂ) * χ (m : ZMod q) := by
  have h := sum_Ioc_mul_eq_sum_sum (twist χ f) (twist χ g) N
  rw [← twist_mul] at h
  simpa using h

end ElliottHalberstam
end

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ElliottHalberstam

/-- The type II sum of Vaughan's identity as a bilinear form. -/
theorem sum_typeII_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (U V N : ℕ) :
    ∑ n ∈ Ioc 0 N, ((high (μ : ArithmeticFunction ℝ) U * high Λ V *
        (ζ : ArithmeticFunction ℝ)) n : ℂ) * χ (n : ZMod q) =
      ∑ d ∈ Ioc 0 N, ((high (μ : ArithmeticFunction ℝ) U d : ℂ) * χ (d : ZMod q)) *
        ∑ k ∈ Ioc 0 (N / d), ((high Λ V * (ζ : ArithmeticFunction ℝ)) k : ℂ) *
          χ (k : ZMod q) := by
  rw [mul_assoc, sum_twist_mul]

end ElliottHalberstam
end

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ElliottHalberstam

/-- Dyadic blocks `(2^j U, 2^(j+1) U]`, `j < J`, tile `(U, 2^J U]`. -/
theorem sum_dyadic {R : Type*} [AddCommMonoid R] (f : ℕ → R) (U J : ℕ) :
    ∑ j ∈ range J, ∑ d ∈ Ioc (2 ^ j * U) (2 * (2 ^ j * U)), f d =
      ∑ d ∈ Ioc U (2 ^ J * U), f d := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, ih, show 2 ^ (J + 1) * U = 2 * (2 ^ J * U) by ring]
    exact sum_Ioc_consecutive f (Nat.le_mul_of_pos_left U (by positivity)) (by omega)

end ElliottHalberstam
end

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ElliottHalberstam
open scoped Classical
theorem solution {Q : ℕ} (hQ : 1 ≤ Q) {U V : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) (N : ℕ) :
    ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ n ∈ Ioc 0 N, ((high (μ : ArithmeticFunction ℝ) U * high Λ V *
            (ζ : ArithmeticFunction ℝ)) n : ℂ) * χ (n : ZMod q)‖ ≤
      (Nat.log 2 N + 1 : ℕ) * typeIIBlockBound Q U V N := by
  set J : ℕ := Nat.log 2 N + 1 with hJ
  have hNJ : N ≤ 2 ^ J * U :=
    (Nat.lt_pow_succ_log_self (by norm_num) N).le.trans (Nat.le_mul_of_pos_right _ (by omega))
  set g : ∀ q : ℕ, DirichletCharacter ℂ q → ℕ → ℂ := fun q χ d ↦
    (high (μ : ArithmeticFunction ℝ) U d : ℂ) * χ (d : ZMod q) *
      ∑ k ∈ Ioc 0 (N / d), ((high Λ V * (ζ : ArithmeticFunction ℝ)) k : ℂ) * χ (k : ZMod q)
    with hg
  have hg0 : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (d : ℕ), d ≤ U → g q χ d = 0 := by
    intro q χ d hd
    simp [hg, hd]
  have hgN : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (d : ℕ), N < d → g q χ d = 0 := by
    intro q χ d hd
    simp [hg, Nat.div_eq_of_lt hd]
  -- the type II sum is the sum of its dyadic blocks
  have hsplit : ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
      ∑ n ∈ Ioc 0 N, ((high (μ : ArithmeticFunction ℝ) U * high Λ V *
        (ζ : ArithmeticFunction ℝ)) n : ℂ) * χ (n : ZMod q) =
        ∑ j ∈ range J, ∑ d ∈ Ioc (2 ^ j * U) (2 * (2 ^ j * U)), g q χ d := by
    intro q χ
    rw [sum_typeII_eq, sum_dyadic]
    have h1 : ∑ d ∈ Ioc 0 N, g q χ d = ∑ d ∈ Ioc 0 (2 ^ J * U), g q χ d :=
      sum_subset (Ioc_subset_Ioc le_rfl hNJ) fun d hd hnd ↦ hgN q χ d (by
        simp only [mem_Ioc] at hd hnd; omega)
    have h2 : ∑ d ∈ Ioc U (2 ^ J * U), g q χ d = ∑ d ∈ Ioc 0 (2 ^ J * U), g q χ d :=
      sum_subset (Ioc_subset_Ioc (Nat.zero_le U) le_rfl) fun d hd hnd ↦ hg0 q χ d (by
        simp only [mem_Ioc] at hd hnd; omega)
    rw [h2, ← h1]
  simp_rw [hsplit]
  calc ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ j ∈ range J, ∑ d ∈ Ioc (2 ^ j * U) (2 * (2 ^ j * U)), g q χ d‖
      ≤ ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
          ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
            ∑ j ∈ range J, (1 : ℝ) * ‖∑ d ∈ Ioc (2 ^ j * U) (2 * (2 ^ j * U)), g q χ d‖ := by
        refine sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left
          (sum_le_sum fun χ _ ↦ ?_) (by positivity)
        simp only [one_mul]
        exact norm_sum_le _ _
    _ = ∑ j ∈ range J, (1 : ℝ) * ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
          ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
            ‖∑ d ∈ Ioc (2 ^ j * U) (2 * (2 ^ j * U)), g q χ d‖ :=
        sum_weighted_comm (Icc 1 Q) (range J) (fun q ↦ (q : ℝ) / q.totient) (fun _ ↦ 1)
          (fun q ↦ (univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive))
          (fun j q χ ↦ ‖∑ d ∈ Ioc (2 ^ j * U) (2 * (2 ^ j * U)), g q χ d‖)
    _ ≤ ∑ _j ∈ range J, typeIIBlockBound Q U V N := by
        refine sum_le_sum fun j _ ↦ ?_
        rw [one_mul]
        exact typeII_block_le hQ hU hV (Nat.le_mul_of_pos_left U (by positivity)) N
    _ = (J : ℕ) * typeIIBlockBound Q U V N := by
        rw [sum_const, card_range, nsmul_eq_mul]
