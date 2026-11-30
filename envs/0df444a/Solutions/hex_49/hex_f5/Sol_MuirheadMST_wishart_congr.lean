-- Prove2me | solution 1 for MuirheadMST.wishart_congr
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-28T16:44:33.051791+00:00
-- url     : https://prove2.me/submissions/0b8ec2fb-4e0b-4f6b-b7ce-f5da01bd0a82

import Mathlib
import Definitions.hex_de.hex_8e.Def_MuirheadMST_Wishart
import Theorems.hex_3f.hex_9c.Thm_MathlibGap_pi_multivariateGaussian_map_toEuclideanLin

open MeasureTheory ProbabilityTheory WithLp

noncomputable section

namespace WishartCongrAux

open MuirheadMST
open scoped Matrix

abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- Applying `C` to every row `zᵢ` of a data matrix congruences its Gram matrix: `(C zᵢ)` has Gram
matrix `C (Z'Z) C'`. -/
lemma gram_linear {m n k : ℕ} (C : Matrix (Fin k) (Fin m) ℝ) (Z : Fin n → E m) :
    gram (fun i => Matrix.toEuclideanLin C (Z i)) =
      Matrix.of.symm (C * Matrix.of (gram Z) * C.transpose) := by
  funext j l
  simp [gram, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => by ring

end WishartCongrAux

open WishartCongrAux MuirheadMST in
theorem solution (m n k : ℕ) (S : Matrix (Fin m) (Fin m) ℝ) (hS : S.PosDef)
    (C : Matrix (Fin k) (Fin m) ℝ) (hC : C.rank = k) :
    (wishart m n S).map (fun A => Matrix.of.symm (C * Matrix.of A * C.transpose)) =
      wishart k n (C * S * C.transpose) := by
  have hgm : Measurable (gram : (Fin n → E m) → Fin m → Fin m → ℝ) := by
    unfold gram; fun_prop
  have hgk : Measurable (gram : (Fin n → E k) → Fin k → Fin k → ℝ) := by
    unfold gram; fun_prop
  have hF : Measurable (fun A : Fin m → Fin m → ℝ => Matrix.of.symm (C * Matrix.of A * C.transpose)) := by
    refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.of_symm_apply]
    fun_prop
  have hR : Measurable (fun (Z : Fin n → E m) (i : Fin n) => Matrix.toEuclideanLin C (Z i)) := by
    fun_prop
  unfold wishart normalDataMatrix
  rw [MathlibGap.pi_multivariateGaussian_map_toEuclideanLin S hS.posSemidef C, Measure.map_map hgk hR,
    Measure.map_map hF hgm]
  congr 1
  funext Z
  exact (gram_linear C Z).symm
