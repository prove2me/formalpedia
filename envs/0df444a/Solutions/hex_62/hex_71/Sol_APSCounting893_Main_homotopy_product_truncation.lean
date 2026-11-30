-- Prove2me | solution 1 for APSCounting893.Main.homotopy_product_truncation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T23:23:36.519197+00:00
-- url     : https://prove2.me/submissions/11f3f20e-5d0f-497c-a6ce-9b5556eed7c9

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.PowerSeries.Trunc
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
lemma powerSeries_trunc_mul_congr {R : Type} [CommRing R] (N : ℕ)
    (f f' g g' : PowerSeries R)
    (hf : PowerSeries.trunc N f=PowerSeries.trunc N f')
    (hg : PowerSeries.trunc N g=PowerSeries.trunc N g') :
    PowerSeries.trunc N (f*g)=PowerSeries.trunc N (f'*g') := by
  rw [←PowerSeries.trunc_trunc_mul_trunc f g,
    ←PowerSeries.trunc_trunc_mul_trunc f' g',hf,hg]

lemma powerSeries_trunc_polynomial_evaluation {R σ : Type} [CommRing R]
    (N : ℕ) (rho : σ → PowerSeries R) (p : MvPolynomial σ (Polynomial R)) :
    PowerSeries.trunc N (MvPolynomial.aeval rho p)=
      PowerSeries.trunc N
        (MvPolynomial.eval (fun j=>PowerSeries.trunc N (rho j)) p : PowerSeries R) := by
  induction p using MvPolynomial.induction_on with
  | C a=>
    simp [PowerSeries.algebraMap_apply',Algebra.algebraMap_self,PowerSeries.map_id]
  | add p q hp hq=>
    simpa only [map_add,Polynomial.coe_add] using congrArg₂ (·+·) hp hq
  | mul_X p j hp=>
    simp only [map_mul,MvPolynomial.aeval_X,MvPolynomial.eval_X,Polynomial.coe_mul]
    exact powerSeries_trunc_mul_congr N _ _ _ _ hp (PowerSeries.trunc_trunc (rho j)).symm

lemma powerSeries_trunc_prod_congr {R ι : Type} [CommRing R] (N : ℕ)
    (s : Finset ι) (f g : ι → PowerSeries R)
    (h : ∀ i∈s,PowerSeries.trunc N (f i)=PowerSeries.trunc N (g i)) :
    PowerSeries.trunc N (∏ i∈s,f i)=PowerSeries.trunc N (∏ i∈s,g i) := by
  classical
  induction s using Finset.induction_on with
  | empty=>rfl
  | @insert i s hi ih=>
    simp only [Finset.prod_insert hi]
    exact powerSeries_trunc_mul_congr N _ _ _ _
      (h i (Finset.mem_insert_self i s))
      (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
lemma powerSeries_trunc_pow_congr {R : Type} [CommRing R] (N : ℕ)
    (f g : PowerSeries R) (h : PowerSeries.trunc N f=PowerSeries.trunc N g) (e : ℕ) :
    PowerSeries.trunc N (f^e)=PowerSeries.trunc N (g^e) := by
  induction e with
  | zero=>rfl
  | succ e he=>
    simp only [pow_succ]
    exact powerSeries_trunc_mul_congr N _ _ _ _ he h

lemma homotopy_product_truncation_proof {R ι σ : Type} [CommRing R]
    (N : ℕ) (s : Finset ι) (e : ι → ℕ) (a : Polynomial R)
    (H : ι → MvPolynomial σ (Polynomial R)) (rho : ι → σ → PowerSeries R) :
    PowerSeries.trunc N
      ((a : PowerSeries R)*(∏ i∈s,(MvPolynomial.aeval (rho i) (H i))^(e i)))=
    PowerSeries.trunc N
      (a*(∏ i∈s,(MvPolynomial.eval (fun j=>PowerSeries.trunc N (rho i j)) (H i))^(e i)) :
        Polynomial R) := by
  classical
  have hProd : PowerSeries.trunc N (∏ i∈s,(MvPolynomial.aeval (rho i) (H i))^(e i))=
      PowerSeries.trunc N
        (∏ i∈s,((MvPolynomial.eval (fun j=>PowerSeries.trunc N (rho i j)) (H i) :
          Polynomial R) : PowerSeries R)^(e i)) := by
    apply powerSeries_trunc_prod_congr
    intro i hi
    exact powerSeries_trunc_pow_congr N _ _
      (powerSeries_trunc_polynomial_evaluation N (rho i) (H i)) (e i)
  have hCoerce : ((a*(∏ i∈s,(MvPolynomial.eval
      (fun j=>PowerSeries.trunc N (rho i j)) (H i))^(e i)) : Polynomial R) : PowerSeries R)=
      (a : PowerSeries R)*(∏ i∈s,((MvPolynomial.eval
        (fun j=>PowerSeries.trunc N (rho i j)) (H i) : Polynomial R) : PowerSeries R)^(e i)) := by
    change Polynomial.coeToPowerSeries.ringHom
      (a*(∏ i∈s,(MvPolynomial.eval
        (fun j=>PowerSeries.trunc N (rho i j)) (H i))^(e i)))=_
    rw [map_mul,map_prod]
    simp only [map_pow,Polynomial.coeToPowerSeries.ringHom_apply]
  rw [hCoerce]
  exact powerSeries_trunc_mul_congr N _ _ _ _ rfl hProd
end APSCounting893.Main
end Component_1

open APSCounting893.Main
theorem solution {R ι σ : Type} [CommRing R]
    (N : ℕ) (s : Finset ι) (e : ι → ℕ) (a : Polynomial R)
    (H : ι → MvPolynomial σ (Polynomial R)) (rho : ι → σ → PowerSeries R) :
    PowerSeries.trunc N
      ((a : PowerSeries R)*(∏ i∈s,(MvPolynomial.aeval (rho i) (H i))^(e i)))=
    PowerSeries.trunc N
      (a*(∏ i∈s,(MvPolynomial.eval (fun j=>PowerSeries.trunc N (rho i j)) (H i))^(e i)) :
        Polynomial R) := by
  exact homotopy_product_truncation_proof N s e a H rho
