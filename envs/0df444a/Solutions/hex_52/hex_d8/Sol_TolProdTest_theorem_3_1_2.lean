-- Prove2me | solution 2 for TolProdTest.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:27:36.80636+00:00
-- url     : https://prove2.me/submissions/885cd210-0817-4594-82b4-d106de6dee6d

import Mathlib
import Definitions.hex_d4.hex_07.Def_TolProdTest_fC
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Theorems.hex_89.hex_d1.Thm_TolProdTest_lemma_3_3_i
import Theorems.hex_7c.hex_78.Thm_TolProdTest_lemma_3_3_ii
import Theorems.hex_45.hex_c3.Thm_TolProdTest_fact_3_1

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

open TolProdTest

namespace T31Aux

def tp {α β : Type} (A : Matrix α β ℂ) (k : ℕ) : Matrix (Fin k → α) (Fin k → β) ℂ :=
  fun x y => ∏ j, A (x j) (y j)

lemma tp_mul {α β γ : Type} [Fintype β] [DecidableEq β] (A : Matrix α β ℂ) (B : Matrix β γ ℂ)
    (k : ℕ) : tp (A * B) k = tp A k * tp B k := by
  ext x z
  simp only [tp, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.prod_mul_distrib]

lemma tp_conjTranspose {α β : Type} (A : Matrix α β ℂ) (k : ℕ) : tp Aᴴ k = (tp A k)ᴴ := by
  ext x y
  simp [tp, Matrix.conjTranspose_apply, star_prod]

/-- `ρ^{⊗k} = Bᴴ B` for a factorization `ρ = Bᴴ B`. -/
lemma tensorPow_factor {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ)
    (hρ : ρ.PosSemidef) (k : ℕ) : ∃ (m : ℕ) (B : Matrix (Fin k → Fin m) (Fin k → ι) ℂ),
      ShadowTomography.UpperBound.tensorPow ρ k = Bᴴ * B := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 hρ
  let B : Matrix (Fin m) ι ℂ := Matrix.of fun i x => star (v i x)
  have hB : ρ = Bᴴ * B := by
    rw [hv]; ext x y
    simp only [Matrix.sum_apply, vecMulVec_apply, Matrix.mul_apply, conjTranspose_apply, B,
      Matrix.of_apply, Pi.star_apply, star_star]
  refine ⟨m, tp B k, ?_⟩
  rw [← tp_conjTranspose, ← tp_mul, ← hB]; rfl

lemma trace_tensorPow {X : Type} [Fintype X] (ρ : Matrix X X ℂ) (k : ℕ) :
    (ShadowTomography.UpperBound.tensorPow ρ k).trace = ρ.trace ^ k := by
  simp only [Matrix.trace, Matrix.diag, ShadowTomography.UpperBound.tensorPow]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (a : X) => ρ a a)]
  simp

lemma trace_psd_mul {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (M : Matrix ι ι ℂ) (hM : M.PosSemidef) (B : Matrix κ ι ℂ) :
    0 ≤ (M * (Bᴴ * B)).trace.re := by
  have h1 : (M * (Bᴴ * B)).trace = (B * M * Bᴴ).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [h1]
  exact (Complex.nonneg_iff.mp (hM.mul_mul_conjTranspose_same B).trace_nonneg).1

lemma quad_nonneg {X : Type} [Fintype X] (ρ : Matrix X X ℂ)
    (hρ : ρ.PosSemidef) (v : X → ℂ) : 0 ≤ (star v ⬝ᵥ (ρ *ᵥ v)).re :=
  hρ.re_dotProduct_nonneg v

lemma fC_nonneg {n d q : ℕ} (C : Fin n → Fin q) (ρ : Matrix (Config n d) (Config n d) ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ) : 0 ≤ fC C ρ := by
  unfold fC
  apply Real.sSup_nonneg
  rintro x ⟨v, -, rfl⟩
  exact quad_nonneg ρ hρ.1 _

lemma fprod_nonneg {n d : ℕ} (ρ : Matrix (Config n d) (Config n d) ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ) : 0 ≤ fprod ρ := by
  unfold fprod
  apply Real.sSup_nonneg
  rintro x ⟨π, -, rfl⟩
  exact quad_nonneg ρ hρ.1 _


/-- the averaged two-copy loss is at most `1/q` -/
lemma avg_loss_le {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (q : ℕ) (hq : 13 ≤ q)
    (ρ : Matrix (Config n d) (Config n d) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) :
    ((q : ℝ) ^ n)⁻¹ * ∑ C : Fin n → Fin q, (zkC C ρ 2 - zk ρ 2) ≤ (q : ℝ)⁻¹ := by
  have hM := (lemma_3_3_i hn hd q hq).2
  obtain ⟨m, B, hB⟩ := tensorPow_factor ρ hρ.1 2
  have h0 := trace_psd_mul _ hM B
  rw [← hB] at h0
  have htr : (ShadowTomography.UpperBound.tensorPow ρ 2).trace = 1 := by
    rw [trace_tensorPow, hρ.2, one_pow]
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.one_mul, htr, Finset.sum_mul, Matrix.trace_sum] at h0
  simp only [Matrix.sub_mul, Matrix.trace_sub] at h0
  have e1 : ((q : ℂ)⁻¹ • (1 : ℂ)) = (((q : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; simp
  have e2 : ((q : ℂ) ^ n)⁻¹ = ((((q : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [e1, e2, Complex.sub_re, Complex.ofReal_re, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.re_sum] at h0
  simp only [Complex.sub_re] at h0
  have : ∀ C : Fin n → Fin q, (symProjBlocks d C 2 * ShadowTomography.UpperBound.tensorPow ρ 2).trace.re
      - (qk (Fin n) d 2 * ShadowTomography.UpperBound.tensorPow ρ 2).trace.re =
      zkC C ρ 2 - zk ρ 2 := fun C => rfl
  simp only [this] at h0
  linarith

end T31Aux

open T31Aux in
theorem solution {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (q : ℕ) (hq : 13 ≤ q)
    (ρ : Matrix (Config n d) (Config n d) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) :
    fprod ρ ^ 2 ≤ fq q ρ ^ 2 ∧ fq q ρ ^ 2 ≤ fprod ρ ^ 2 + 3 / (q : ℝ) := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  let C0 : Fin n → Fin q := fun _ => ⟨0, by omega⟩
  have hC0 : (Finset.univ.image C0).card ≤ q := by
    calc (Finset.univ.image C0).card ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_le_univ _
      _ = q := by simp
  have hf31 := fact_3_1 hn hd q C0 hC0 ρ hρ
  have hfp := fprod_nonneg ρ hρ
  have hfq0 : 0 ≤ fq q ρ := le_trans hfp hf31.1
  refine ⟨pow_le_pow_left₀ hfp hf31.1 2, ?_⟩
  have hle : ∀ C : Fin n → Fin q, fq q ρ ≤ fC C ρ := fun C =>
    ciInf_le ⟨0, by rintro _ ⟨C', rfl⟩; exact fC_nonneg C' ρ hρ⟩ C
  have hpt : ∀ C : Fin n → Fin q, fq q ρ ^ 2 ≤ fprod ρ ^ 2 + 3 * (zkC C ρ 2 - zk ρ 2) := by
    intro C
    have h1 := pow_le_pow_left₀ hfq0 (hle C) 2
    have h2 := (lemma_3_3_ii hn hd C ρ hρ).2
    linarith
  have hsum := Finset.sum_le_sum (fun C (_ : C ∈ (Finset.univ : Finset (Fin n → Fin q))) => hpt C)
  rw [Finset.sum_const, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum] at hsum
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul] at hsum
  push_cast at hsum
  have havg := avg_loss_le hn hd q hq ρ hρ
  have hqn : (0:ℝ) < (q:ℝ) ^ n := by positivity
  have key : fq q ρ ^ 2 ≤ fprod ρ ^ 2 + 3 * (((q:ℝ) ^ n)⁻¹ *
      ∑ C : Fin n → Fin q, (zkC C ρ 2 - zk ρ 2)) := by
    rw [← mul_le_mul_iff_of_pos_left hqn]
    have : (q:ℝ) ^ n * (fprod ρ ^ 2 + 3 * (((q:ℝ) ^ n)⁻¹ *
        ∑ C : Fin n → Fin q, (zkC C ρ 2 - zk ρ 2))) =
        (q:ℝ) ^ n * fprod ρ ^ 2 + 3 * ∑ C : Fin n → Fin q, (zkC C ρ 2 - zk ρ 2) := by
      field_simp
    rw [this]; linarith
  rw [div_eq_mul_inv]
  linarith
