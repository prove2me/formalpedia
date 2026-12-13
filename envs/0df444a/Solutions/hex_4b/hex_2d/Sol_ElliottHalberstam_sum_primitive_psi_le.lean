-- Prove2me | solution 1 for ElliottHalberstam.sum_primitive_psi_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:33:45.614072+00:00
-- url     : https://prove2.me/submissions/6d4f7612-75db-4a8b-bcb0-31bb8ac7d9ed

import Mathlib
import Definitions.hex_a1.hex_f0.Def_EH_TypeIIEstimate
import Theorems.hex_82.hex_3a.Thm_ElliottHalberstam_typeII_le
import Theorems.hex_f9.hex_d3.Thm_ElliottHalberstam_norm_psi_twist_le

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ElliottHalberstam

open scoped Classical in
/-- There are at most `φ(q)` primitive characters mod `q`. -/
theorem card_primitive_le (q : ℕ) [NeZero q] :
    ((univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive)).card ≤ q.totient := by
  have h := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  rw [Nat.card_eq_fintype_card] at h
  rw [← h]
  exact card_le_univ _

/-- A primitive character to a modulus `q ≥ 2` is non-principal. -/
theorem ne_one_of_isPrimitive {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  rintro rfl
  rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hχ
  omega

end ElliottHalberstam
end

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ElliottHalberstam
open scoped Classical
theorem solution {Q : ℕ} (hQ : 1 ≤ Q) {U V : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) (N : ℕ) :
    ∑ q ∈ Icc 2 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ n ∈ Ioc 0 N, (Λ n : ℂ) * χ (n : ZMod q)‖ ≤
      (Q : ℝ) ^ 2 * ∑ e ∈ Ioc 0 V, Λ e +
        (Q : ℝ) ^ 3 * (U * (Real.log N + ∑ e ∈ Ioc 0 V, Λ e)) +
        (Nat.log 2 N + 1 : ℕ) * typeIIBlockBound Q U V N := by
  set ψV : ℝ := ∑ e ∈ Ioc 0 V, Λ e with hψV
  have hψ0 : 0 ≤ ψV := sum_nonneg fun _ _ ↦ vonMangoldt_nonneg
  have hL0 : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  set S3 : ∀ q : ℕ, DirichletCharacter ℂ q → ℝ := fun q χ ↦
    ‖∑ n ∈ Ioc 0 N, ((high (μ : ArithmeticFunction ℝ) U * high Λ V *
      (ζ : ArithmeticFunction ℝ)) n : ℂ) * χ (n : ZMod q)‖ with hS3
  set R : ℝ := ψV + U * (Q * Real.log N) + U * (Q * ψV) with hR
  have hR0 : 0 ≤ R := by positivity
  -- one modulus
  have hq : ∀ q ∈ Icc 2 Q, (q : ℝ) / q.totient *
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ‖∑ n ∈ Ioc 0 N, (Λ n : ℂ) * χ (n : ZMod q)‖ ≤
      Q * R + (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, S3 q χ := by
    intro q hq
    have hq2 := mem_Icc.1 hq
    have : NeZero q := ⟨by omega⟩
    have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
    have hqQ : (q : ℝ) ≤ Q := by exact_mod_cast hq2.2
    have h1 : ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ‖∑ n ∈ Ioc 0 N, (Λ n : ℂ) * χ (n : ZMod q)‖ ≤
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, (R + S3 q χ) := by
      refine sum_le_sum fun χ hχ ↦ ?_
      have hne := ne_one_of_isPrimitive hq2.1 (mem_filter.1 hχ).2
      refine (norm_psi_twist_le hne U V N).trans (add_le_add ?_ le_rfl)
      rw [hR]
      have e1 : (U : ℝ) * (q * Real.log N) ≤ U * (Q * Real.log N) := by gcongr
      have e2 : (U : ℝ) * (q * ψV) ≤ U * (Q * ψV) := by gcongr
      linarith
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h1
    have h2 : (q : ℝ) / q.totient *
        (((univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive)).card * R) ≤ Q * R := by
      have hc : ((((univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive)).card : ℕ) : ℝ)
          ≤ q.totient := by exact_mod_cast card_primitive_le q
      calc (q : ℝ) / q.totient *
            (((univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive)).card * R)
          ≤ (q : ℝ) / q.totient * (q.totient * R) := by gcongr
        _ = q * R := by field_simp
        _ ≤ Q * R := by gcongr
    calc (q : ℝ) / q.totient * ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ n ∈ Ioc 0 N, (Λ n : ℂ) * χ (n : ZMod q)‖
        ≤ (q : ℝ) / q.totient *
          (((univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive)).card * R +
            ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, S3 q χ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ _ := by rw [mul_add]; exact add_le_add h2 le_rfl
  have hII := typeII_le hQ hU hV N
  have hsub : ∑ q ∈ Icc 2 Q, (q : ℝ) / q.totient *
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, S3 q χ ≤
      ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, S3 q χ :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by norm_num) le_rfl) fun q _ _ ↦
      mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ norm_nonneg _)
  calc ∑ q ∈ Icc 2 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ n ∈ Ioc 0 N, (Λ n : ℂ) * χ (n : ZMod q)‖
      ≤ ∑ q ∈ Icc 2 Q, (Q * R + (q : ℝ) / q.totient *
          ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, S3 q χ) := sum_le_sum hq
    _ = (Icc 2 Q).card * (Q * R) + ∑ q ∈ Icc 2 Q, (q : ℝ) / q.totient *
          ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, S3 q χ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    _ ≤ Q * (Q * R) + (Nat.log 2 N + 1 : ℕ) * typeIIBlockBound Q U V N := by
        refine add_le_add ?_ (hsub.trans hII)
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [Nat.card_Icc]
        exact_mod_cast (by omega : Q + 1 - 2 ≤ Q)
    _ = _ := by rw [hR]; ring
