-- Prove2me | solution 1 for PeterfalviProblem.exists_frobenius_cyclic_vector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:44:33.794793+00:00
-- url     : https://prove2.me/submissions/96f4484d-b8a6-4445-bcba-a66eab347bb9

import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.AnnihilatingPolynomial
import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
import Theorems.hex_28.hex_ff.Thm_PeterfalviProblem_minpoly_frobEnd

set_option autoImplicit false
open PeterfalviProblem
open Polynomial
variable (p q : ℕ) [Fact p.Prime]
namespace PeterfalviProblem
theorem _root_.solution (hq0 : q ≠ 0) :
    ∃ θ : GaloisField p q,
      (∀ c : (ZMod p)[X],
        aeval (frobEnd p q) c θ = 0 ↔ (X ^ q - 1 : (ZMod p)[X]) ∣ c) ∧
      ∀ y : GaloisField p q, ∃ c : (ZMod p)[X], aeval (frobEnd p q) c θ = y := by
  classical
  obtain ⟨θ', hθ'⟩ :=
    Module.exists_ker_toSpanSingleton_eq_annihilator (R := (ZMod p)[X])
      (M := Module.AEval' (frobEnd p q))
  set θ : GaloisField p q := (Module.AEval'.of (frobEnd p q)).symm θ' with hθdef
  have hsmul : ∀ c : (ZMod p)[X], aeval (frobEnd p q) c θ
      = (Module.AEval'.of (frobEnd p q)).symm (c • θ') := fun c =>
    (Module.AEval.of_symm_smul (a := frobEnd p q) c θ').symm
  have hann : ∀ c : (ZMod p)[X],
      aeval (frobEnd p q) c θ = 0 ↔ (X ^ q - 1 : (ZMod p)[X]) ∣ c := by
    intro c
    rw [hsmul c, LinearEquiv.map_eq_zero_iff]
    have hker : (c • θ' = 0) ↔
        c ∈ LinearMap.ker (LinearMap.toSpanSingleton ((ZMod p)[X]) _ θ') := by
      simp [LinearMap.mem_ker]
    rw [hker, hθ', ← Polynomial.span_minpoly_eq_annihilator, minpoly_frobEnd p q hq0,
      Ideal.mem_span_singleton]
  refine ⟨θ, hann, ?_⟩
  -- the Frobenius orbit of `θ` is linearly independent, hence spans by dimension count
  have hli : LinearIndependent (ZMod p) fun j : Fin q => (frobEnd p q ^ (j : ℕ)) θ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    set c : (ZMod p)[X] := ∑ j : Fin q, C (g j) * X ^ (j : ℕ) with hc
    have hcθ : aeval (frobEnd p q) c θ = 0 := by
      calc aeval (frobEnd p q) c θ
          = ∑ j : Fin q, g j • (frobEnd p q ^ (j : ℕ)) θ := by
            rw [hc, map_sum, LinearMap.sum_apply]
            exact Finset.sum_congr rfl fun j _ => by
              rw [map_mul, aeval_C, aeval_X_pow, Module.End.mul_apply,
                Module.algebraMap_end_apply]
        _ = 0 := hg
    have hdvd := (hann c).mp hcθ
    have hdeg : c.degree < (X ^ q - 1 : (ZMod p)[X]).degree := by
      have hdm : ((X : (ZMod p)[X]) ^ q - 1).degree = (q : WithBot ℕ) := by
        rw [← C_1]
        exact degree_X_pow_sub_C (Nat.pos_of_ne_zero hq0) 1
      rw [hdm, hc]
      refine lt_of_le_of_lt (degree_sum_le _ _) ?_
      rw [Finset.sup_lt_iff (by exact_mod_cast WithBot.bot_lt_coe q)]
      intro j _
      exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by exact_mod_cast j.isLt)
    have hc0 : c = 0 := eq_zero_of_dvd_of_degree_lt hdvd hdeg
    intro i
    have hci := congrArg (fun r => coeff r (i : ℕ)) hc0
    simp only [hc, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hci
    rwa [Finset.sum_eq_single i (fun j _ hji =>
        if_neg fun h => hji (Fin.val_injective h.symm))
      (fun h => absurd (Finset.mem_univ i) h), if_pos rfl] at hci
  have hcard : Fintype.card (Fin q) = Module.finrank (ZMod p) (GaloisField p q) := by
    rw [Fintype.card_fin, GaloisField.finrank p hq0]
  have : Nonempty (Fin q) := ⟨⟨0, Nat.pos_of_ne_zero hq0⟩⟩
  have hspan := hli.span_eq_top_of_card_eq_finrank hcard
  intro y
  have hy : y ∈ Submodule.span (ZMod p)
      (Set.range fun j : Fin q => (frobEnd p q ^ (j : ℕ)) θ) := by
    rw [hspan]
    exact Submodule.mem_top
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy
  obtain ⟨gc, hgy⟩ := hy
  refine ⟨∑ j ∈ gc.support, C (gc j) * X ^ (j : ℕ), ?_⟩
  calc aeval (frobEnd p q) (∑ j ∈ gc.support, C (gc j) * X ^ (j : ℕ)) θ
      = ∑ j ∈ gc.support, gc j • (frobEnd p q ^ (j : ℕ)) θ := by
        rw [map_sum, LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun j _ => by
          rw [map_mul, aeval_C, aeval_X_pow, Module.End.mul_apply,
            Module.algebraMap_end_apply]
    _ = y := by simpa [Finsupp.sum] using hgy
end PeterfalviProblem
