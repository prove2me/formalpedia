-- Prove2me | solution 1 for NeutronDiffQ.theorem_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:40:34.743181+00:00
-- url     : https://prove2.me/submissions/c478f278-a330-4187-a152-5f49d69c8dfb

import Mathlib
import Definitions.hex_e9.hex_93.Def_NeutronDiffQ_Interp
import Theorems.hex_54.hex_f1.Thm_NeutronDiffQ_lemma_10

open scoped Matrix

open NeutronDiffQ

namespace T7Aux

lemma specNorm_add {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A B : Matrix m n ℝ) :
    specNorm (A + B) ≤ specNorm A + specNorm B := by
  unfold specNorm
  rw [map_add, map_add]
  exact norm_add_le _ _

lemma specNorm_smul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (c : ℝ)
    (A : Matrix m n ℝ) : specNorm (c • A) = |c| * specNorm A := by
  unfold specNorm
  rw [map_smul, map_smul, norm_smul, Real.norm_eq_abs]

lemma specNorm_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    specNorm (0 : Matrix m n ℝ) = 0 := by
  unfold specNorm; simp

lemma specNorm_sum {m n ι : Type*} [Fintype m] [Fintype n] [DecidableEq n] (s : Finset ι)
    (f : ι → Matrix m n ℝ) : specNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, specNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [specNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (specNorm_add _ _).trans (by linarith)

lemma geom_half (L : ℕ) : ∑ l ∈ Finset.Icc 1 L, (1 / 2 : ℝ) ^ l ≤ 1 - (1 / 2) ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h : (1 / 2 : ℝ) ^ (L + 1) = (1 / 2) ^ L / 2 := by rw [pow_succ]; ring
    rw [h]; linarith

end T7Aux

open T7Aux in
/-- **Theorem 7** (arXiv:2604.05098v2, p. 22). The spectral norm of the modified BPX
preconditioner satisfies `‖F^d_L‖ = O((1/h)^{d/2})` as `L → ∞`, where `h = 2^{−L}`; the constant
may depend on `d`. -/
theorem solution (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L ≥ L₀,
      specNorm (bpx d L) ≤ C * (1 / (1 / (2 : ℝ) ^ L)) ^ ((d : ℝ) / 2) := by
  refine ⟨1, 0, fun L _ => ?_⟩
  have hR : (1 : ℝ) * (1 / (1 / (2 : ℝ) ^ L)) ^ ((d : ℝ) / 2) = (2 : ℝ) ^ ((d : ℝ) * L / 2) := by
    rw [one_mul, one_div_one_div, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  rw [hR]
  unfold bpx
  calc specNorm (∑ l ∈ Finset.Icc 1 L,
          (2 : ℝ) ^ (-((l : ℝ) * (2 - (d : ℝ)) / 2)) • interpRow d l L)
      ≤ ∑ l ∈ Finset.Icc 1 L,
          specNorm ((2 : ℝ) ^ (-((l : ℝ) * (2 - (d : ℝ)) / 2)) • interpRow d l L) :=
        specNorm_sum _ _
    _ ≤ ∑ l ∈ Finset.Icc 1 L, (2 : ℝ) ^ ((d : ℝ) * L / 2) * (1 / 2 : ℝ) ^ l := by
        apply Finset.sum_le_sum
        intro l hl
        rw [Finset.mem_Icc] at hl
        rw [specNorm_smul, abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
        have h10 := lemma_10 d l L hd hl.1 hl.2
        calc (2 : ℝ) ^ (-((l : ℝ) * (2 - (d : ℝ)) / 2)) * specNorm (interpRow d l L)
            ≤ (2 : ℝ) ^ (-((l : ℝ) * (2 - (d : ℝ)) / 2)) *
                (2 : ℝ) ^ ((d : ℝ) * ((L : ℝ) - l) / 2) :=
              mul_le_mul_of_nonneg_left h10 (Real.rpow_nonneg (by norm_num) _)
          _ = (2 : ℝ) ^ ((d : ℝ) * L / 2) * (1 / 2 : ℝ) ^ l := by
              rw [← Real.rpow_add (by norm_num)]
              have h : (1 / 2 : ℝ) ^ l = (2 : ℝ) ^ (-(l : ℝ)) := by
                rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
              rw [h, ← Real.rpow_add (by norm_num)]
              congr 1; ring
    _ = (2 : ℝ) ^ ((d : ℝ) * L / 2) * ∑ l ∈ Finset.Icc 1 L, (1 / 2 : ℝ) ^ l := by
        rw [Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ ((d : ℝ) * L / 2) * 1 := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
        have h1 := geom_half L
        have h2 : (0 : ℝ) ≤ (1 / 2) ^ L := by positivity
        linarith
    _ = _ := mul_one _
