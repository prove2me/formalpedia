-- Prove2me | solution 1 for APSCounting893.Main.inverse_jacobian_normalization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:46:18.136301+00:00
-- url     : https://prove2.me/submissions/48166106-598d-422c-bf06-6cd474ab863a

import Definitions.hex_0d.hex_4e.Def_APSCounting893_Main_PolynomialSystemNormalizationData
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
lemma shiftPolynomial_pderiv {K σ : Type} [CommRing K] (r : σ → K) (p : MvPolynomial σ K) (i : σ) :
    MvPolynomial.pderiv i (shiftPolynomial r p)=shiftPolynomial r (MvPolynomial.pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a=>simp [shiftPolynomial]
  | add p q hp hq=>simpa only [shiftPolynomial,map_add] using congrArg₂ (·+·) hp hq
  | mul_X p j hp=>
    simp only [shiftPolynomial] at *
    change MvPolynomial.pderiv i ((MvPolynomial.bind₁ (fun j=>MvPolynomial.X j+MvPolynomial.C (r j))) p)=
      (MvPolynomial.bind₁ (fun j=>MvPolynomial.X j+MvPolynomial.C (r j))) (MvPolynomial.pderiv i p) at hp
    obtain rfl|h:=eq_or_ne j i
    · simp [hp,Derivation.leibniz,smul_eq_mul]
    · simp [hp,Derivation.leibniz,smul_eq_mul,MvPolynomial.pderiv_X_of_ne h]
lemma eval_zero_shiftPolynomial {K σ : Type} [CommRing K] (r : σ → K) (p : MvPolynomial σ K) :
    MvPolynomial.eval (fun _=>0) (shiftPolynomial r p)=MvPolynomial.eval r p := by
  induction p using MvPolynomial.induction_on with
  | C a=>simp [shiftPolynomial]
  | add p q hp hq=>simpa only [shiftPolynomial,map_add] using congrArg₂ (·+·) hp hq
  | mul_X p j hp=>simpa [shiftPolynomial,map_mul] using congrArg (fun a=>a*r j) hp
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
lemma coefficient_zero_eq_eval_zero {K σ : Type} [CommRing K] (p : MvPolynomial σ K) :
    p.coeff 0=MvPolynomial.eval (fun _=>0) p := by
  simpa only [MvPolynomial.eval_zero'] using (show p.coeff 0=MvPolynomial.constantCoeff p from rfl)
lemma coefficient_single_eq_eval_zero_pderiv {K σ : Type} [CommRing K]
    (p : MvPolynomial σ K) (i : σ) :
    p.coeff (Finsupp.single i 1)=MvPolynomial.eval (fun _=>0) (MvPolynomial.pderiv i p) := by
  classical
  rw [←coefficient_zero_eq_eval_zero,MvPolynomial.coeff_pderiv]
  simp
lemma shiftPolynomial_constant_coefficient {K σ : Type} [CommRing K] (r : σ → K) (p : MvPolynomial σ K) :
    (shiftPolynomial r p).coeff 0=MvPolynomial.eval r p := by
  rw [coefficient_zero_eq_eval_zero,eval_zero_shiftPolynomial]
lemma shiftPolynomial_linear_coefficient {K σ : Type} [CommRing K]
    (r : σ → K) (p : MvPolynomial σ K) (i : σ) :
    (shiftPolynomial r p).coeff (Finsupp.single i 1)=MvPolynomial.eval r (MvPolynomial.pderiv i p) := by
  rw [coefficient_single_eq_eval_zero_pderiv,shiftPolynomial_pderiv,eval_zero_shiftPolynomial]
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
lemma shiftScalePolynomialSystem_constant {K : Type} [CommRing K] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin n) K) (r : Fin n → K) (B : Matrix (Fin n) (Fin n) K)
    (hRoot : ∀ j,MvPolynomial.eval r (H j)=0) :
    ∀ i,(shiftScalePolynomialSystem H r B i).coeff 0=0 := by
  classical
  intro i
  simp only [shiftScalePolynomialSystem,MvPolynomial.coeff_sum,MvPolynomial.coeff_C_mul,
    shiftPolynomial_constant_coefficient,hRoot,mul_zero,Finset.sum_const_zero]
lemma shiftScalePolynomialSystem_linear {K : Type} [CommRing K] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin n) K) (r : Fin n → K) (B : Matrix (Fin n) (Fin n) K)
    (i k : Fin n) :
    (shiftScalePolynomialSystem H r B i).coeff (Finsupp.single k 1)=
      (B*Matrix.of (fun j k=>MvPolynomial.eval r (MvPolynomial.pderiv k (H j)))) i k := by
  classical
  simp only [shiftScalePolynomialSystem,MvPolynomial.coeff_sum,MvPolynomial.coeff_C_mul,
    shiftPolynomial_linear_coefficient,Matrix.mul_apply,Matrix.of_apply]
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
lemma inverse_jacobian_normalization_proof {K : Type} [Field K] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin n) K) (r : Fin n → K)
    (hRoot : ∀ j,MvPolynomial.eval r (H j)=0)
    (hDet : (Matrix.of (fun i j=>MvPolynomial.eval r (MvPolynomial.pderiv j (H i)))).det≠0) :
    let J : Matrix (Fin n) (Fin n) K:=Matrix.of (fun i j=>MvPolynomial.eval r (MvPolynomial.pderiv j (H i)))
    (∀ i,(shiftScalePolynomialSystem H r J⁻¹ i).coeff 0=0) ∧
      ∀ i k,(shiftScalePolynomialSystem H r J⁻¹ i).coeff (Finsupp.single k 1)=if i=k then 1 else 0 := by
  classical
  dsimp only
  refine ⟨shiftScalePolynomialSystem_constant H r _ hRoot,?_⟩
  intro i k
  rw [shiftScalePolynomialSystem_linear,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hDet)]
  exact Matrix.one_apply
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main
lemma eval_shiftPolynomial {K σ : Type} [CommRing K] (r x : σ → K) (p : MvPolynomial σ K) :
    MvPolynomial.eval x (shiftPolynomial r p)=MvPolynomial.eval (fun j=>x j+r j) p := by
  induction p using MvPolynomial.induction_on with
  | C a=>simp [shiftPolynomial]
  | add p q hp hq=>simpa only [shiftPolynomial,map_add] using congrArg₂ (·+·) hp hq
  | mul_X p j hp=>simpa [shiftPolynomial,map_mul] using congrArg (fun a=>a*(x j+r j)) hp
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
namespace APSCounting893.Main
lemma eval_shiftScalePolynomialSystem {K : Type} [CommRing K] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin n) K) (r x : Fin n → K) (B : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    MvPolynomial.eval x (shiftScalePolynomialSystem H r B i)=
      (B.mulVec (fun j=>MvPolynomial.eval (fun k=>x k+r k) (H j))) i := by
  simp only [shiftScalePolynomialSystem,map_sum,map_mul,MvPolynomial.eval_C,eval_shiftPolynomial,
    Matrix.mulVec,dotProduct]
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
namespace APSCounting893.Main
lemma inverseJacobian_preserves_zero_locus {K : Type} [Field K] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin n) K) (r : Fin n → K)
    (hDet : (Matrix.of (fun i j=>MvPolynomial.eval r (MvPolynomial.pderiv j (H i)))).det≠0) :
    let J : Matrix (Fin n) (Fin n) K:=Matrix.of (fun i j=>MvPolynomial.eval r (MvPolynomial.pderiv j (H i)))
    ∀ x : Fin n → K,
      (∀ i,MvPolynomial.eval x (shiftScalePolynomialSystem H r J⁻¹ i)=0) ↔
        ∀ i,MvPolynomial.eval (fun j=>x j+r j) (H i)=0 := by
  classical
  dsimp only
  let J : Matrix (Fin n) (Fin n) K:=Matrix.of (fun i j=>MvPolynomial.eval r (MvPolynomial.pderiv j (H i)))
  have hUnit : IsUnit J.det:=isUnit_iff_ne_zero.mpr hDet
  intro x
  let v : Fin n → K:=fun i=>MvPolynomial.eval (fun j=>x j+r j) (H i)
  constructor
  · intro hx
    have hVec : J⁻¹.mulVec v=0 := by
      funext i
      exact (eval_shiftScalePolynomialSystem H r x J⁻¹ i).symm.trans (hx i)
    have hh:=congrArg (fun w : Fin n → K=>J.mulVec w) hVec
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv J hUnit,Matrix.one_mulVec,Matrix.mulVec_zero] at hh
    exact fun i=>congrFun hh i
  · intro hx
    have hVec : v=0:=funext hx
    intro i
    rw [eval_shiftScalePolynomialSystem]
    change (J⁻¹.mulVec v) i=0
    rw [hVec,Matrix.mulVec_zero]
    rfl
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
namespace APSCounting893.Main
lemma inverse_jacobian_normalization_and_zero_locus_proof {K : Type} [Field K] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin n) K) (r : Fin n → K)
    (hRoot : ∀ j,MvPolynomial.eval r (H j)=0)
    (hDet : (Matrix.of (fun i j=>MvPolynomial.eval r (MvPolynomial.pderiv j (H i)))).det≠0) :
    let J : Matrix (Fin n) (Fin n) K:=Matrix.of (fun i j=>MvPolynomial.eval r (MvPolynomial.pderiv j (H i)))
    (∀ i,(shiftScalePolynomialSystem H r J⁻¹ i).coeff 0=0) ∧
      (∀ i k,(shiftScalePolynomialSystem H r J⁻¹ i).coeff (Finsupp.single k 1)=if i=k then 1 else 0) ∧
      ∀ x : Fin n → K,
        (∀ i,MvPolynomial.eval x (shiftScalePolynomialSystem H r J⁻¹ i)=0) ↔
          ∀ i,MvPolynomial.eval (fun j=>x j+r j) (H i)=0 := by
  obtain ⟨hConst,hLinear⟩:=inverse_jacobian_normalization_proof H r hRoot hDet
  exact ⟨hConst,hLinear,inverseJacobian_preserves_zero_locus H r hDet⟩
end APSCounting893.Main
end Component_7

open APSCounting893.Main
theorem solution {K : Type} [Field K] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin n) K) (r : Fin n → K)
    (hRoot : ∀ j,MvPolynomial.eval r (H j)=0)
    (hDet : (Matrix.of (fun i j=>MvPolynomial.eval r (MvPolynomial.pderiv j (H i)))).det≠0) :
    let J : Matrix (Fin n) (Fin n) K:=Matrix.of (fun i j=>MvPolynomial.eval r (MvPolynomial.pderiv j (H i)))
    (∀ i,(shiftScalePolynomialSystem H r J⁻¹ i).coeff 0=0) ∧
      (∀ i k,(shiftScalePolynomialSystem H r J⁻¹ i).coeff (Finsupp.single k 1)=if i=k then 1 else 0) ∧
      ∀ x : Fin n → K,
        (∀ i,MvPolynomial.eval x (shiftScalePolynomialSystem H r J⁻¹ i)=0) ↔
          ∀ i,MvPolynomial.eval (fun j=>x j+r j) (H i)=0 := by
  exact inverse_jacobian_normalization_and_zero_locus_proof H r hRoot hDet
