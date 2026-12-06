-- Prove2me | solution 1 for ProdMixedTomo.lemma_4_9
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:37:20.953055+00:00
-- url     : https://prove2.me/submissions/17e664bc-0d3c-4083-b868-f14b13c04c3e

import Mathlib
import Definitions.hex_51.hex_86.Def_ProdMixedTomo_BinaryProduct
import Definitions.hex_5e.hex_e4.Def_ProdMixedTomo_TestNorms
namespace ProdMixedTomo

open scoped Matrix MatrixOrder

/-- Arulandu, Diakonikolas, Kane, Li, *Agnostic Product Mixed State Tomography via Robust Statistics*, arXiv:2510.08472 (manuscript of Nov. 3, 2026, sha256 6c87a7ba…), Lemma 4.9, p.25 (PDF p.27). For every `δ ∈ ℝⁿ`, `‖δδᵀ‖_μ = O(‖δ‖²_μ)` (matrix dual norm over
`𝒯_μ` on the left, vector dual norm over `T_μ` on the right), for `μ ∈ [0,1]ⁿ` (Definition 4.6). -/
theorem _root_.solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (μ δ : Fin n → ℝ), μ ∈ MeanBox n →
      mnorm μ (Matrix.vecMulVec δ δ) ≤ C * vnorm μ δ ^ 2 := by
  classical
  refine ⟨1,zero_lt_one,?_⟩
  intro n μ δ hμ
  rw [one_mul]
  have bdd : BddAbove ((fun y => y ⬝ᵥ δ) '' Tset μ) := by
    refine ⟨∑ i, |δ i|,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    apply Finset.sum_le_sum; intro i _
    exact (le_abs_self _).trans (by rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right (hy.1 i) (abs_nonneg (δ i)))
  apply csSup_le
  · refine ⟨_,0,?_,rfl⟩
    exact ⟨Matrix.PosSemidef.zero,by simp,by simp⟩
  rintro _ ⟨M,hM,rfl⟩
  let d := fun i => Real.sqrt (M i i)
  let y := fun i => if 0 ≤ δ i then d i else -d i
  have dn (i) : 0 ≤ d i := Real.sqrt_nonneg _
  have ds (i) : (d i)^2 = M i i := Real.sq_sqrt hM.1.diag_nonneg
  have hy : y ∈ Tset μ := by
    constructor
    · intro i; have l : d i ≤ 1 := by nlinarith [ds i,hM.2.1 i]
      simp [y,apply_ite abs,abs_of_nonneg (dn i),l]
    · convert hM.2.2 using 1; apply Finset.sum_congr rfl; intro i _
      simp [y,apply_ite (fun z : ℝ => z^2),ds]
  have ydot : y ⬝ᵥ δ = ∑ i, |δ i| * d i := by
    apply Finset.sum_congr rfl; intro i _; by_cases hi : 0 ≤ δ i
    · simp [y,hi,abs_of_nonneg hi,mul_comm]
    · simp [y,hi,abs_of_neg (lt_of_not_ge hi),mul_comm]
  have l := le_csSup bdd (Set.mem_image_of_mem (fun y => y ⬝ᵥ δ) hy)
  rw [ydot] at l
  have diagBd (i j) : |M i j| ≤ d i * d j := by
    obtain ⟨W,hW⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.1.nonneg
    change M = Wᴴ * W at hW
    have entry (a b) : M a b = ∑ k, W k a * W k b := by rw [hW]; simp [Matrix.mul_apply,Matrix.conjTranspose_apply]
    calc |M i j| ≤ ∑ k, |W k i| * |W k j| := by rw [entry]; simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun k => W k i * W k j) Finset.univ
         _ ≤ d i * d j := by simpa [d,entry,pow_two] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun k => |W k i|) (fun k => |W k j|)
  calc |frob (Matrix.vecMulVec δ δ) M| ≤ ∑ i, ∑ j, |δ i * δ j * M i j| := by
         apply (Finset.abs_sum_le_sum_abs _ _).trans
         exact Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ i, ∑ j, (|δ i| * d i) * (|δ j| * d j) := by
         apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
         rw [abs_mul,abs_mul]; convert mul_le_mul_of_nonneg_left (diagBd i j) (mul_nonneg (abs_nonneg (δ i)) (abs_nonneg (δ j))) using 1 <;> ring
       _ = (∑ i, |δ i| * d i)^2 := by simp [pow_two,Finset.sum_mul,Finset.mul_sum]; rw [Finset.sum_comm]
       _ ≤ vnorm μ δ ^ 2 := by exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (dn i)) l 2

end ProdMixedTomo
