-- Prove2me | solution 1 for XYSort.integer_bilinear_formula
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-15T22:20:29.962935+00:00
-- url     : https://prove2.me/submissions/50929404-5b0d-4270-87fc-fed1d6fe28fb

import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Theorems.hex_04.hex_98.Thm_mme_omega_lt_2376
import Definitions.hex_f6.hex_7f.Def_mme_omega
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace XYSort
open MME PiTensorProduct

/-- The textbook cubic expansion is a finite decomposition, so the
natural-number infimum defining tensor rank is attained. -/
theorem mm_rank_attained (n : ℕ) :
    ∃ f : Fin (tensorRank (MMTensor ℚ n n n)) → ∀ i, MMSpace ℚ n n n i,
      MMTensor ℚ n n n = ∑ j, tprod ℚ (f j) := by
  let S := {r : ℕ | ∃ f : Fin r → ∀ i, MMSpace ℚ n n n i,
    MMTensor ℚ n n n = ∑ j, tprod ℚ (f j)}
  have hS : S.Nonempty := by
    let V := Fin n × Fin n × Fin n
    let e := (Fintype.equivFin V).symm
    let g : V → ∀ i, MMSpace ℚ n n n i := fun t i =>
      match i with
      | ⟨0, _⟩ => (Pi.single (t.1,t.2.1) 1 : Fin n × Fin n → ℚ)
      | ⟨1, _⟩ => (Pi.single (t.2.1,t.2.2) 1 : Fin n × Fin n → ℚ)
      | ⟨2, _⟩ => (Pi.single (t.2.2,t.1) 1 : Fin n × Fin n → ℚ)
    refine ⟨Fintype.card V,fun j => g (e j),?_⟩
    refine Eq.trans ?_ (e.sum_comp (fun t => tprod ℚ (g t))).symm
    unfold V
    simp only [Fintype.sum_prod_type]
    rfl
  exact Nat.sInf_mem hS

/-- A strict improvement of the rational matrix multiplication exponent
gives a single finite rational decomposition below the desired threshold. -/
theorem small_tensor (fast : MME.matMulExp ℚ < 12/5) :
    ∃ n r : ℕ, 2 ≤ n ∧ r^5 < n^12 ∧
      ∃ f : Fin r → ∀ i, MME.MMSpace ℚ n n n i,
        MME.MMTensor ℚ n n n = ∑ j, PiTensorProduct.tprod ℚ (f j) := by
  let price (n : ℕ) : ℝ := if 1 < n then
    Real.log (tensorRank (MMTensor ℚ n n n) : ℝ) / Real.log n else 3
  have witness : ∃ n, price n < 12/5 := by
    by_contra h
    exact (not_lt.mpr (le_ciInf fun n => le_of_not_gt fun hn => h ⟨n,hn⟩ :
      (12:ℝ)/5 ≤ ⨅ n, price n)) fast
  obtain ⟨n,hn⟩ := witness
  unfold price at hn
  split at hn
  · rename_i hn'
    let r := tensorRank (MMTensor ℚ n n n)
    refine ⟨n,r,hn',?_,mm_rank_attained n⟩
    have hnR : 1 < (n:ℝ) := by exact_mod_cast hn'
    by_cases hr : r = 0
    · rw [hr,zero_pow (by decide : (5:ℕ) ≠ 0)]
      exact Nat.pow_pos (by omega)
    have hrR : 0 < (r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
    have hlog : Real.log r < (12:ℝ)/5 * Real.log n :=
      (div_lt_iff₀ (Real.log_pos hnR)).mp hn
    have hpow : Real.log ((r:ℝ)^5) < Real.log ((n:ℝ)^12) := by
      rw [Real.log_pow,Real.log_pow]
      norm_num
      linarith only [hlog]
    exact_mod_cast (Real.log_lt_log_iff (by positivity) (by positivity)).mp hpow
  · norm_num at hn

end XYSort


/-! Appendix A.5. Contract the first two tensor modes against the input
matrices. The third mode carries the transposed output coordinates. -/
namespace XYSort
open Finset PiTensorProduct

variable {n : ℕ}

private def entrySum (x : Fin n × Fin n → ℚ) :
    (Fin n × Fin n → ℚ) →ₗ[ℚ] ℚ where
  toFun a := ∑ p, a p * x p
  map_add' := by intro a b; simp [add_mul,sum_add_distrib]
  map_smul' := by intro c a; simp [mul_sum,mul_assoc]

private def factorMap (x y : Fin n × Fin n → ℚ) (i j : Fin n) :
    ∀ k, MME.MMSpace ℚ n n n k →ₗ[ℚ] ℚ
  | ⟨0,_⟩ => entrySum x
  | ⟨1,_⟩ => entrySum y
  | ⟨2,_⟩ => { toFun := fun z => z (j,i),
                map_add' := fun _ _ => rfl,
                map_smul' := fun _ _ => rfl }

private noncomputable def contraction (x y : Fin n × Fin n → ℚ) (i j : Fin n) :
    PiTensorProduct ℚ (MME.MMSpace ℚ n n n) →ₗ[ℚ] ℚ :=
  lift ((MultilinearMap.mkPiAlgebra ℚ (Fin 3) ℚ).compLinearMap (factorMap x y i j))

private theorem contract_pure (x y : Fin n × Fin n → ℚ) (i j : Fin n)
    (f : ∀ k, MME.MMSpace ℚ n n n k) :
    contraction x y i j (tprod ℚ f) =
      (∑ p, f 0 p * x p) * (∑ p, f 1 p * y p) * f 2 (j,i) := by
  rw [contraction,lift.tprod,MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply,Fin.prod_univ_three]
  rfl

private theorem contract_mm (x y : Fin n × Fin n → ℚ) (i j : Fin n) :
    contraction x y i j (MME.MMTensor ℚ n n n) = ∑ k, x (i,k)*y (k,j) := by
  simp only [MME.MMTensor,map_sum,contract_pure]
  simp [Pi.single_apply,ite_mul,Prod.mk.injEq,ite_and]

/-- A decomposition of the matrix multiplication tensor with r terms
gives an exact bilinear algorithm with r products of linear forms. -/
theorem tensor_form {n r : ℕ} (f : Fin r → ∀ i, MME.MMSpace ℚ n n n i)
    (h : MME.MMTensor ℚ n n n = ∑ j, PiTensorProduct.tprod ℚ (f j)) :
    ∃ A B C : Fin r → (Fin n × Fin n) → ℚ,
    ∀ (x y : Fin n × Fin n → ℚ) (i j : Fin n),
      (∑ k, x (i,k)*y (k,j)) =
        ∑ t, (∑ p, A t p * x p) * (∑ p, B t p * y p) * C t (i,j) := by
  refine ⟨fun t => f t 0,fun t => f t 1,fun t p => f t 2 p.swap,?_⟩
  intro x y i j
  rw [← contract_mm x y i j,h,map_sum]
  exact sum_congr rfl (fun t _ => contract_pure x y i j (f t))

end XYSort


namespace XYSort
open Finset

/-- Clear the denominators in a finite family of linear forms, using
    one positive scale for the entire family. -/
private theorem clear_forms {ι κ : Type} [Fintype ι] [Fintype κ] (A : ι → κ → ℚ) :
    ∃ (d : ℕ) (U : ι → κ → ℤ), 0 < d ∧ ∀ i j, (U i j : ℚ) = (d : ℚ) * A i j := by
  classical
  let den (p : ι × κ) := (A p.1 p.2).den
  let U (i : ι) (j : κ) := (∏ p ∈ univ.erase (i,j), den p : ℕ) * (A i j).num
  refine ⟨∏ p, den p,U,prod_pos (fun p _ => (A p.1 p.2).den_pos),?_⟩
  intro i j
  rw [← prod_erase_mul univ den (mem_univ (i,j)),Nat.cast_mul,mul_assoc]
  simp only [U,den,Int.cast_mul,Int.cast_natCast,Rat.den_mul_eq_num]

/-- Appendix A.5. The product of the three positive scales gives an
    integral matrix multiplication identity with the same rank parameter. -/
theorem clear_bilinear {n r : ℕ} (A B C : Fin r → (Fin n × Fin n) → ℚ)
    (form : ∀ (x y : Fin n × Fin n → ℚ) (i j : Fin n),
      (∑ k, x (i,k)*y (k,j)) =
        ∑ t, (∑ p, A t p * x p) * (∑ p, B t p * y p) * C t (i,j)) :
    ∃ (D : ℕ) (U V W : Fin r → (Fin n × Fin n) → ℤ), 0 < D ∧
      ∀ (x y : Fin n × Fin n → ℤ) (i j : Fin n),
        (D:ℤ) * (∑ k, x (i,k)*y (k,j)) =
          ∑ t, (∑ p, U t p * x p) * (∑ p, V t p * y p) * W t (i,j) := by
  obtain ⟨a,U,ha,hU⟩ := clear_forms A
  obtain ⟨b,V,hb,hV⟩ := clear_forms B
  obtain ⟨c,W,hc,hW⟩ := clear_forms C
  refine ⟨a*b*c,U,V,W,Nat.mul_pos (Nat.mul_pos ha hb) hc,?_⟩
  intro x y i j
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_mul,Int.cast_natCast,Nat.cast_mul,Int.cast_sum,hU,hV,hW]
  rw [form (fun p => (x p : ℚ)) (fun p => (y p : ℚ)) i j,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [mul_assoc,← mul_sum]
  ring

end XYSort



namespace XYSort
/-- Fixed integer bilinear formula used by the dyadic algorithm of
Appendix A.5. D and all coefficients are independent of input precision. -/
theorem fixed_integer_formula (fast : MME.matMulExp ℚ < 12/5) :
    ∃ (n r D : ℕ) (U V W : Fin r → (Fin n × Fin n) → ℤ),
      2 ≤ n ∧ r^5 < n^12 ∧ 0 < D ∧
      ∀ (x y : Fin n × Fin n → ℤ) (i j : Fin n),
        (D:ℤ) * (∑ k, x (i,k)*y (k,j)) =
          ∑ t, (∑ p, U t p * x p) * (∑ p, V t p * y p) * W t (i,j) := by
  obtain ⟨n,r,hn,hr,f,hf⟩ := small_tensor fast
  obtain ⟨A,B,C,eq⟩ := tensor_form f hf
  obtain ⟨D,U,V,W,hD,form⟩ := clear_bilinear A B C eq
  exact ⟨n,r,D,U,V,W,hn,hr,hD,form⟩

end XYSort

theorem solution : ∃ (n r D : ℕ) (U V W : Fin r → (Fin n × Fin n) → ℤ),
      2 ≤ n ∧ r^5 < n^12 ∧ 0 < D ∧
      ∀ (x y : Fin n × Fin n → ℤ) (i j : Fin n),
        (D:ℤ) * (∑ k, x (i,k)*y (k,j)) =
          ∑ t, (∑ p, U t p * x p) * (∑ p, V t p * y p) * W t (i,j) := by
  apply XYSort.fixed_integer_formula
  exact lt_trans (mme_omega_lt_2376 (K := ℚ)) (by norm_num)
