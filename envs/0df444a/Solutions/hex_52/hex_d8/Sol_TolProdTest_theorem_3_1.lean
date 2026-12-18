-- Prove2me | solution 1 for TolProdTest.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:43:33.413643+00:00
-- url     : https://prove2.me/submissions/6df14767-ef46-44e0-96ce-25975276f0fb

import Mathlib
import Definitions.hex_d4.hex_07.Def_TolProdTest_fC
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Theorems.hex_45.hex_c3.Thm_TolProdTest_fact_3_1
import Theorems.hex_89.hex_d1.Thm_TolProdTest_lemma_3_3_i
import Theorems.hex_7c.hex_78.Thm_TolProdTest_lemma_3_3_ii

set_option autoImplicit false

open Matrix

open TolProdTest

namespace TolProdTest.T31

open scoped MatrixOrder ComplexOrder

lemma tp2_psd {X : Type} [Fintype X] [DecidableEq X] {ρ : Matrix X X ℂ} (hρ : ρ.PosSemidef) :
    (ShadowTomography.UpperBound.tensorPow ρ 2).PosSemidef := by
  have h := (hρ.kronecker hρ).submatrix (fun x : Fin 2 → X => (x 0, x 1))
  have e : ShadowTomography.UpperBound.tensorPow ρ 2 =
      (Matrix.kroneckerMap (· * ·) ρ ρ).submatrix (fun x : Fin 2 → X => (x 0, x 1))
        (fun x : Fin 2 → X => (x 0, x 1)) := by
    ext x y
    simp [ShadowTomography.UpperBound.tensorPow, Fin.prod_univ_two]
  rw [e]
  exact h

lemma tp2_trace {X : Type} [Fintype X] [DecidableEq X] (ρ : Matrix X X ℂ) :
    (ShadowTomography.UpperBound.tensorPow ρ 2).trace = ρ.trace ^ 2 := by
  unfold ShadowTomography.UpperBound.tensorPow Matrix.trace
  simp only [Matrix.diag]
  rw [← Fin.prod_const, Finset.prod_univ_sum]
  rfl

lemma trace_mul_psd {X : Type} [Fintype X] [DecidableEq X] {M R : Matrix X X ℂ}
    (hM : M.PosSemidef) (hR : R.PosSemidef) : 0 ≤ (M * R).trace.re := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hR.nonneg
  have h1 : (M * (star B * B)).trace = (B * M * Bᴴ).trace := by
    rw [star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have h2 := (hM.mul_mul_conjTranspose_same B).trace_nonneg
  rw [h1]
  exact (Complex.nonneg_iff.mp h2).1

lemma quad_nonneg {X : Type} [Fintype X] {ρ : Matrix X X ℂ} (hρ : ρ.PosSemidef) (v : X → ℂ) :
    0 ≤ (star v ⬝ᵥ (ρ *ᵥ v)).re := (Complex.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg v)).1

lemma fprod_nonneg {n d : ℕ} {ρ : Matrix (Config n d) (Config n d) ℂ} (hρ : ρ.PosSemidef) :
    0 ≤ fprod ρ := by
  unfold fprod
  apply Real.sSup_nonneg
  rintro r ⟨π, -, rfl⟩
  exact quad_nonneg hρ _

end TolProdTest.T31

open TolProdTest.T31

theorem solution {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (q : ℕ) (hq : 13 ≤ q)
    (ρ : Matrix (Config n d) (Config n d) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) :
    fprod ρ ^ 2 ≤ fq q ρ ^ 2 ∧ fq q ρ ^ 2 ≤ fprod ρ ^ 2 + 3 / (q : ℝ) := by
  have hcard : ∀ C : Fin n → Fin q, (Finset.univ.image C).card ≤ q := fun C =>
    (Finset.card_le_univ _).trans (by simp)
  have hf0 := fprod_nonneg hρ.1
  have hlo := (TolProdTest.fact_3_1 hn hd q (fun _ => (⟨0, by omega⟩ : Fin q))
    (hcard _) ρ hρ).1
  have hfq0 : 0 ≤ fq q ρ := le_trans hf0 hlo
  refine ⟨pow_le_pow_left₀ hf0 hlo 2, ?_⟩
  have hC : ∀ C : Fin n → Fin q, fq q ρ ^ 2 ≤ fprod ρ ^ 2 + 3 * (zkC C ρ 2 - zk ρ 2) := by
    intro C
    have h1 : fq q ρ ≤ fC C ρ := (TolProdTest.fact_3_1 hn hd q C (hcard C) ρ hρ).2
    have h2 := (TolProdTest.lemma_3_3_ii hn hd C ρ hρ).2
    have h3 : fq q ρ ^ 2 ≤ fC C ρ ^ 2 := pow_le_pow_left₀ hfq0 h1 2
    linarith
  -- averaged acceptance gap
  have hM := (TolProdTest.lemma_3_3_i hn hd q hq).2
  have htr := trace_mul_psd hM (tp2_psd hρ.1)
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hR1 : (ShadowTomography.UpperBound.tensorPow ρ 2).trace = 1 := by
    rw [tp2_trace, hρ.2, one_pow]
  have hexp : (((q : ℂ)⁻¹ • (1 : Matrix (Fin 2 → Config n d) (Fin 2 → Config n d) ℂ) -
      ((q : ℂ) ^ n)⁻¹ • ∑ C : Fin n → Fin q, (symProjBlocks d C 2 - qk (Fin n) d 2)) *
        ShadowTomography.UpperBound.tensorPow ρ 2).trace.re =
      (q : ℝ)⁻¹ - ((q : ℝ) ^ n)⁻¹ * ∑ C : Fin n → Fin q, (zkC C ρ 2 - zk ρ 2) := by
    have e0 : (((q : ℂ)⁻¹ • (1 : Matrix (Fin 2 → Config n d) (Fin 2 → Config n d) ℂ) -
        ((q : ℂ) ^ n)⁻¹ • ∑ C : Fin n → Fin q, (symProjBlocks d C 2 - qk (Fin n) d 2)) *
          ShadowTomography.UpperBound.tensorPow ρ 2).trace =
        (q : ℂ)⁻¹ * (ShadowTomography.UpperBound.tensorPow ρ 2).trace -
          ((q : ℂ) ^ n)⁻¹ * ∑ C : Fin n → Fin q,
            ((symProjBlocks d C 2 * ShadowTomography.UpperBound.tensorPow ρ 2).trace -
              (qk (Fin n) d 2 * ShadowTomography.UpperBound.tensorPow ρ 2).trace) := by
      simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
        Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum, smul_eq_mul]
    rw [e0, hR1, mul_one]
    have e1 : ((q : ℂ)⁻¹).re = (q : ℝ)⁻¹ := by
      rw [show ((q : ℂ)⁻¹) = (((q : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    have e2 : ∀ z : ℂ, (((q : ℂ) ^ n)⁻¹ * z).re = ((q : ℝ) ^ n)⁻¹ * z.re := by
      intro z
      rw [show ((q : ℂ) ^ n)⁻¹ = ((((q : ℝ) ^ n)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul]
    rw [Complex.sub_re, e1, e2, Complex.re_sum]
    congr 2
  rw [hexp] at htr
  have hsum : ∑ C : Fin n → Fin q, (zkC C ρ 2 - zk ρ 2) ≤ (q : ℝ) ^ n / q := by
    have hqn : (0 : ℝ) < (q : ℝ) ^ n := pow_pos hqpos n
    have := htr
    rw [sub_nonneg, inv_mul_le_iff₀ hqn] at this
    rw [div_eq_mul_inv]
    linarith
  have hcardC : (Finset.univ : Finset (Fin n → Fin q)).card = q ^ n := by simp
  have hsumC : ∑ _C : Fin n → Fin q, fq q ρ ^ 2 ≤
      ∑ C : Fin n → Fin q, (fprod ρ ^ 2 + 3 * (zkC C ρ 2 - zk ρ 2)) :=
    Finset.sum_le_sum fun C _ => hC C
  rw [Finset.sum_const, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, hcardC]
    at hsumC
  simp only [nsmul_eq_mul] at hsumC
  have hqn : (0 : ℝ) < (q : ℝ) ^ n := pow_pos hqpos n
  push_cast at hsumC
  have key : (q : ℝ) ^ n * fq q ρ ^ 2 ≤ (q : ℝ) ^ n * (fprod ρ ^ 2 + 3 / q) := by
    have h3q : 3 * ((q : ℝ) ^ n / q) = (q : ℝ) ^ n * (3 / q) := by ring
    nlinarith
  exact le_of_mul_le_mul_left key hqn
