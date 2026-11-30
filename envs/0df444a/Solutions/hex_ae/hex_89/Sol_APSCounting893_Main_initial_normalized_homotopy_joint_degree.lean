-- Prove2me | solution 1 for APSCounting893.Main.initial_normalized_homotopy_joint_degree
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T01:08:55.095855+00:00
-- url     : https://prove2.me/submissions/b9f928b5-6d17-40b0-8ebb-66e73d3784b2

import Definitions.hex_0d.hex_4e.Def_APSCounting893_Main_PolynomialSystemNormalizationData
import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Defs
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def polynomialAtParameter {K : Type} [CommRing K] (n : ℕ) :
    Polynomial K →+* MvPolynomial (Fin (n+1)) K :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
noncomputable def flattenPolynomialParameter {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial K)) : MvPolynomial (Fin (n+1)) K :=
  MvPolynomial.eval₂Hom (polynomialAtParameter n) (fun j=>MvPolynomial.X j.succ) p
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 400000
open MvPolynomial
namespace APSCounting893.Main
lemma totalDegree_eval₂_bounded_general {K L σ : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (g : Fin n → MvPolynomial σ L) (D : ℕ)
    (hg : ∀ i, (g i).totalDegree ≤ D) (p : MvPolynomial (Fin n) K) :
    (eval₂Hom (MvPolynomial.C.comp f) g p).totalDegree ≤ D * p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [eval₂Hom_monomial]
  apply (totalDegree_mul _ _).trans
  simp only [RingHom.coe_comp, Function.comp_apply, totalDegree_C, zero_add]
  rw [Finsupp.prod_pow]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans (Finset.sum_le_sum (fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hg i))))
  rw [← Finset.sum_mul]
  simpa [Finsupp.sum_fintype, Nat.mul_comm] using Nat.mul_le_mul_right D (le_totalDegree he)

end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def jointShiftPolynomial {R : Type} [CommRing R] {n : ℕ}
    (r : Fin n → R) (p : MvPolynomial (Fin n) R) : MvPolynomial (Fin (n+1)) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun j=>MvPolynomial.X j.succ+MvPolynomial.C (r j)) p

lemma flatten_shift_map_C {R : Type} [CommRing R] {n : ℕ} (r : Fin n → R)
    (p : MvPolynomial (Fin n) R) :
    flattenPolynomialParameter (shiftPolynomial (fun j=>Polynomial.C (r j))
      (MvPolynomial.map Polynomial.C p))=jointShiftPolynomial r p := by
  induction p using MvPolynomial.induction_on with
  | C a=>simp [flattenPolynomialParameter,shiftPolynomial,polynomialAtParameter,jointShiftPolynomial]
  | add p q hp hq=>
    simpa only [shiftPolynomial,map_add,flattenPolynomialParameter,
      jointShiftPolynomial] using congrArg₂ (·+·) hp hq
  | mul_X p j hp=>
    simpa [flattenPolynomialParameter,shiftPolynomial,polynomialAtParameter,jointShiftPolynomial,map_mul]
      using congrArg (fun a=>a*(MvPolynomial.X j.succ+MvPolynomial.C (r j))) hp

lemma flatten_normalized_homotopy {R : Type} [CommRing R] {n : ℕ}
    (G F : Fin n → MvPolynomial (Fin n) R) (r : Fin n → R)
    (B : Matrix (Fin n) (Fin n) R) (i : Fin n) :
    let H : Fin n → MvPolynomial (Fin n) (Polynomial R):=fun j=>
      (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (G j)+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F j)
    let Q:=shiftScalePolynomialSystem H (fun j=>Polynomial.C (r j))
      (Matrix.of (fun a b=>Polynomial.C (B a b)))
    flattenPolynomialParameter (Q i)=
      ∑ j : Fin n,MvPolynomial.C (B i j)*
        ((1-MvPolynomial.X 0)*jointShiftPolynomial r (G j)+
          MvPolynomial.X 0*jointShiftPolynomial r (F j)) := by
  classical
  dsimp only
  simp only [shiftScalePolynomialSystem,map_sum,flattenPolynomialParameter,map_mul,
    MvPolynomial.eval₂Hom_C,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro j hj
  have hG:=flatten_shift_map_C r (G j)
  have hF:=flatten_shift_map_C r (F j)
  simp only [flattenPolynomialParameter] at hG hF
  simp only [shiftPolynomial,map_add,map_mul,map_sub,map_one,MvPolynomial.eval₂Hom_C]
  dsimp only [shiftPolynomial] at hG hF
  rw [hG,hF]
  simp [polynomialAtParameter]

lemma jointShiftPolynomial_totalDegree {R : Type} [CommRing R] [Nontrivial R] {n : ℕ}
    (r : Fin n → R) (p : MvPolynomial (Fin n) R) :
    (jointShiftPolynomial r p).totalDegree ≤ p.totalDegree := by
  have hPoint (i : Fin n) :
      (MvPolynomial.X i.succ+MvPolynomial.C (r i) : MvPolynomial (Fin (n+1)) R).totalDegree ≤ 1 := by
    apply (MvPolynomial.totalDegree_add _ _).trans
    exact max_le (by simp) (by simp)
  simpa only [jointShiftPolynomial,RingHom.comp_id,one_mul] using
    totalDegree_eval₂_bounded_general (RingHom.id R)
      (fun i : Fin n=>MvPolynomial.X i.succ+MvPolynomial.C (r i)) 1 hPoint p

lemma normalized_homotopy_joint_degree_proof {R : Type} [CommRing R] [Nontrivial R] {n : ℕ}
    (G F : Fin n → MvPolynomial (Fin n) R) (r : Fin n → R)
    (B : Matrix (Fin n) (Fin n) R) (i : Fin n) (d : ℕ)
    (hG : ∀ j,(G j).totalDegree ≤ d) (hF : ∀ j,(F j).totalDegree ≤ d) :
    let H : Fin n → MvPolynomial (Fin n) (Polynomial R):=fun j=>
      (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (G j)+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F j)
    let Q:=shiftScalePolynomialSystem H (fun j=>Polynomial.C (r j))
      (Matrix.of (fun a b=>Polynomial.C (B a b)))
    (flattenPolynomialParameter (Q i)).totalDegree ≤ d+1 := by
  classical
  dsimp only
  rw [flatten_normalized_homotopy]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j hj
  have hShiftG:=(jointShiftPolynomial_totalDegree r (G j)).trans (hG j)
  have hShiftF:=(jointShiftPolynomial_totalDegree r (F j)).trans (hF j)
  have hT : (MvPolynomial.X (0 : Fin (n+1)) : MvPolynomial (Fin (n+1)) R).totalDegree ≤ 1 :=
    by simp
  have hOneT : (1-MvPolynomial.X (0 : Fin (n+1)) : MvPolynomial (Fin (n+1)) R).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) hT)
  apply (MvPolynomial.totalDegree_mul _ _).trans
  simp only [MvPolynomial.totalDegree_C,zero_add]
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
lemma initialAffineLinearForm_totalDegree {n : ℕ} (k : ℚ) :
    (initialAffineLinearForm (n:=n) k).totalDegree ≤ 1 := by
  classical
  unfold initialAffineLinearForm
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le (by rw [MvPolynomial.totalDegree_C];omega)
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C,MvPolynomial.totalDegree_X])
lemma initialAffineSystemEquation_totalDegree {n : ℕ} (A : Finset ℚ) :
    (initialAffineSystemEquation (n:=n) A).totalDegree ≤ A.card := by
  classical
  apply (MvPolynomial.totalDegree_finsetProd A _).trans
  exact (Finset.sum_le_sum (fun k hk=>initialAffineLinearForm_totalDegree k)).trans_eq (by simp)

lemma initial_normalized_homotopy_joint_degree_proof {n : ℕ}
    (A : Fin n → Finset ℚ) (F : Fin n → MvPolynomial (Fin n) ℚ)
    (r : Fin n → ℚ) (B : Matrix (Fin n) (Fin n) ℚ) (i : Fin n) (d : ℕ)
    (hA : ∀ j,(A j).card ≤ d) (hF : ∀ j,(F j).totalDegree ≤ d) :
    let H : Fin n → MvPolynomial (Fin n) (Polynomial ℚ):=fun j=>
      (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (initialAffineSystemEquation (A j))+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F j)
    let Q:=shiftScalePolynomialSystem H (fun j=>Polynomial.C (r j))
      (Matrix.of (fun a b=>Polynomial.C (B a b)))
    let P:=flattenPolynomialParameter (Q i)
    P.totalDegree ≤ d+1 ∧ ∀ e∈P.support,∀ k,e k < d+2 := by
  classical
  dsimp only
  have h:=normalized_homotopy_joint_degree_proof
    (fun j=>initialAffineSystemEquation (A j)) F r B i d
    (fun j=>(initialAffineSystemEquation_totalDegree (A j)).trans (hA j)) hF
  dsimp only at h
  refine ⟨h,?_⟩
  intro e he k
  have hk:=(MvPolynomial.le_degreeOf_of_mem_support k he).trans
    ((MvPolynomial.degreeOf_le_totalDegree _ k).trans h)
  omega
end APSCounting893.Main
end Component_3

open APSCounting893.Main
theorem solution {n : ℕ}
    (A : Fin n → Finset ℚ) (F : Fin n → MvPolynomial (Fin n) ℚ)
    (r : Fin n → ℚ) (B : Matrix (Fin n) (Fin n) ℚ) (i : Fin n) (d : ℕ)
    (hA : ∀ j,(A j).card ≤ d) (hF : ∀ j,(F j).totalDegree ≤ d) :
    let H : Fin n → MvPolynomial (Fin n) (Polynomial ℚ):=fun j=>
      (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (initialAffineSystemEquation (A j))+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F j)
    let Q:=shiftScalePolynomialSystem H (fun j=>Polynomial.C (r j))
      (Matrix.of (fun a b=>Polynomial.C (B a b)))
    let P:=MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (fun k : Fin n=>MvPolynomial.X k.succ) (Q i)
    P.totalDegree ≤ d+1 ∧ ∀ e∈P.support,∀ k,e k < d+2 := by
  exact initial_normalized_homotopy_joint_degree_proof A F r B i d hA hF
