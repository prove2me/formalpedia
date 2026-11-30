-- Prove2me | solution 1 for APSCounting893.Main.homogeneous_affine_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T04:00:17.977754+00:00
-- url     : https://prove2.me/submissions/a0132f4d-2e0f-4a94-9854-7a06feed8ab4

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.MvPolynomial.Homogeneous
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main

lemma dehomogenize_last_monomial {R : Type} [CommRing R] {n : ℕ}
    (a : Fin (n+1) →₀ ℕ) (c : R) :
    MvPolynomial.aeval (Fin.lastCases 1 (fun i : Fin n=>MvPolynomial.X i))
      (MvPolynomial.monomial a c)=
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm (fun i : Fin n=>a i.castSucc)) c := by
  classical
  rw [MvPolynomial.aeval_monomial,MvPolynomial.monomial_eq]
  simp only [MvPolynomial.algebraMap_eq,Algebra.algebraMap_self]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _=>pow_zero _),
    Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_castSucc]
  simp only [Fin.lastCases_castSucc,Fin.lastCases_last,one_pow,mul_one,
    Finsupp.coe_equivFunOnFinite_symm]

lemma homogeneous_last_exponent_unique {n : ℕ} (a : Fin (n+1) →₀ ℕ)
    (e : Fin n →₀ ℕ) (d : ℕ) (ha : a.degree=d)
    (he : ∀ i : Fin n,a i.castSucc=e i) :
    a= e.mapDomain Fin.castSucc+Finsupp.single (Fin.last n) (d-e.degree) := by
  classical
  have hDegree : e.degree+a (Fin.last n)=d := by
    rw [Finsupp.degree_eq_sum,Fin.sum_univ_castSucc] at ha
    simpa only [he,←Finsupp.degree_eq_sum] using ha
  apply Finsupp.ext
  intro i
  refine Fin.lastCases ?_ (fun k=>?_) i
  · have hZero : (e.mapDomain Fin.castSucc) (Fin.last n)=0:=by
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨k,hk⟩
      exact Fin.castSucc_ne_last k hk
    simp only [Finsupp.add_apply,hZero,zero_add,Finsupp.single_eq_same]
    omega
  · rw [Finsupp.add_apply,Finsupp.mapDomain_apply (Fin.castSucc_injective n),
      Finsupp.single_apply,if_neg (Fin.castSucc_ne_last k).symm,add_zero,he]

lemma homogeneous_affine_coefficient_proof {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin (n+1)) R) (d : ℕ) (hp : p.IsHomogeneous d)
    (e : Fin n →₀ ℕ) :
    (MvPolynomial.aeval (Fin.lastCases 1 (fun i : Fin n=>MvPolynomial.X i)) p).coeff e=
      if e.degree ≤ d then
        p.coeff (e.mapDomain Fin.castSucc+Finsupp.single (Fin.last n) (d-e.degree))
      else 0 := by
  classical
  let lift : Fin (n+1) →₀ ℕ:=e.mapDomain Fin.castSucc+Finsupp.single (Fin.last n) (d-e.degree)
  let drop : (Fin (n+1) →₀ ℕ) → (Fin n →₀ ℕ):=fun a=>
    Finsupp.equivFunOnFinite.symm (fun i : Fin n=>a i.castSucc)
  have hDropLift : drop lift=e := by
    apply Finsupp.ext
    intro i
    change (e.mapDomain Fin.castSucc+Finsupp.single (Fin.last n) (d-e.degree)) i.castSucc=e i
    rw [Finsupp.add_apply,Finsupp.mapDomain_apply (Fin.castSucc_injective n),
      Finsupp.single_apply,if_neg (Fin.castSucc_ne_last i).symm,add_zero]
  have hSupportDegree (a : Fin (n+1) →₀ ℕ) (ha : a ∈ p.support) : a.degree=d := by
    by_contra hn
    exact (MvPolynomial.mem_support_iff.mp ha) (hp.coeff_eq_zero hn)
  have hDropEquality (a : Fin (n+1) →₀ ℕ) (h : drop a=e) :
      ∀ i : Fin n,a i.castSucc=e i := by
    intro i
    exact congrArg (fun f : Fin n →₀ ℕ=>f i) h
  have hDropBound (a : Fin (n+1) →₀ ℕ) (ha : a.degree=d) (h : drop a=e) : e.degree ≤ d := by
    rw [Finsupp.degree_eq_sum,Fin.sum_univ_castSucc] at ha
    have hh : e.degree+a (Fin.last n)=d := by
      simpa only [hDropEquality a h,←Finsupp.degree_eq_sum] using ha
    omega
  have hExpand : (MvPolynomial.aeval (Fin.lastCases 1 (fun i : Fin n=>MvPolynomial.X i)) p).coeff e=
      ∑ a ∈ p.support,if drop a=e then p.coeff a else 0 := by
    conv_lhs => rw [MvPolynomial.as_sum p]
    rw [map_sum,MvPolynomial.coeff_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [dehomogenize_last_monomial,MvPolynomial.coeff_monomial]
  rw [hExpand]
  by_cases he : e.degree ≤ d
  · rw [if_pos he]
    change (∑ a ∈ p.support,if drop a=e then p.coeff a else 0)=p.coeff lift
    calc
      _ = (if drop lift=e then p.coeff lift else 0) := by
        apply Finset.sum_eq_single lift
        · intro a ha hne
          have hn : drop a ≠ e := by
            intro hh
            exact hne (homogeneous_last_exponent_unique a e d (hSupportDegree a ha) (hDropEquality a hh))
          simp only [if_neg hn]
        · intro hn
          rw [if_pos hDropLift]
          by_contra hz
          exact hn (MvPolynomial.mem_support_iff.mpr hz)
      _ = p.coeff lift := if_pos hDropLift
  · rw [if_neg he]
    apply Finset.sum_eq_zero
    intro a ha
    have hn : drop a ≠ e:=fun hh=>he (hDropBound a (hSupportDegree a ha) hh)
    simp only [if_neg hn]

end APSCounting893.Main
end Component_0

open APSCounting893.Main
theorem solution {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin (n+1)) R) (d : ℕ) (hp : p.IsHomogeneous d)
    (e : Fin n →₀ ℕ) :
    (MvPolynomial.aeval (Fin.lastCases 1 (fun i : Fin n=>MvPolynomial.X i)) p).coeff e=
      if e.degree ≤ d then
        p.coeff (e.mapDomain Fin.castSucc+Finsupp.single (Fin.last n) (d-e.degree))
      else 0 := by
  exact homogeneous_affine_coefficient_proof p d hp e
