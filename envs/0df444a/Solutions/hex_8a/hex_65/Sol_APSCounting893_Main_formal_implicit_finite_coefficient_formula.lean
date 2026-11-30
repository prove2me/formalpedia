-- Prove2me | solution 1 for APSCounting893.Main.formal_implicit_finite_coefficient_formula
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:56:41.226121+00:00
-- url     : https://prove2.me/submissions/971a14b7-43bb-4462-9cdb-2fbf5949a575

import Definitions.hex_0c.hex_32.Def_APSCounting893_Main_FormalLaurentResidueData
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic
import Theorems.hex_9f.hex_38.Thm_APSCounting893_Main_nilpotent_implicit_finite_coefficient_formula
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
lemma powerSeries_coefficient_of_quotient_eq {R : Type} [CommRing R]
    (N k : ℕ) (hk : k < N) (p q : PowerSeries R)
    (hpq : Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R)^N}) p=
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R)^N}) q) :
    PowerSeries.coeff k p=PowerSeries.coeff k q := by
  apply sub_eq_zero.mp
  rw [←map_sub]
  apply PowerSeries.X_pow_dvd_iff.mp _ k hk
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub,hpq,sub_self]
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
lemma polynomial_jacobian_base_change {R S : Type} [CommRing R] [CommRing S] {n : ℕ}
    (f : R →+* S) (H : Fin n → MvPolynomial (Fin n) R) :
    MvPolynomial.map f (Matrix.of (fun i j=>MvPolynomial.pderiv j (H i))).det=
      (Matrix.of (fun i j=>MvPolynomial.pderiv j (MvPolynomial.map f (H i)))).det := by
  classical
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  exact MvPolynomial.pderiv_map.symm
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
lemma polynomial_evaluation_base_change {R S : Type} [CommRing R] [CommRing S] {n : ℕ}
    (f : R →+* S) (rho : Fin n → R) (q : MvPolynomial (Fin n) R) :
    f (MvPolynomial.aeval rho q)=MvPolynomial.aeval (fun i=>f (rho i)) (MvPolynomial.map f q) := by
  induction q using MvPolynomial.induction_on with
  | C a=>simp
  | add p q hp hq=>simp only [map_add,hp,hq]
  | mul_X p i hp=>simp only [map_mul,MvPolynomial.map_X,MvPolynomial.aeval_X,hp]
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
lemma laurentEulerLinear_single {R : Type} [CommRing R] {n : ℕ} (i : Fin n) (e : Fin n →₀ ℤ) (a : R) :
    laurentEulerLinear i (AddMonoidAlgebra.single e a)=AddMonoidAlgebra.single e ((e i : R)*a) := by
  change (Finsupp.lsum R (fun e : Fin n →₀ ℤ=>(e i : R) •
    (AddMonoidAlgebra.lsingle e : R →ₗ[R] MultivariateLaurent n R))) (Finsupp.single e a)=_
  rw [Finsupp.lsum_single]
  simp only [LinearMap.smul_apply,AddMonoidAlgebra.lsingle_apply,AddMonoidAlgebra.smul_single,smul_eq_mul]
lemma laurentEulerLinear_leibniz {R : Type} [CommRing R] {n : ℕ} (i : Fin n)
    (p q : MultivariateLaurent n R) :
    laurentEulerLinear i (p*q)=p*laurentEulerLinear i q+q*laurentEulerLinear i p := by
  classical
  induction p using AddMonoidAlgebra.induction_linear with
  | zero=>simp
  | add p q hp hq=>simp only [add_mul,map_add,hp,hq,mul_add];ring
  | single e a=>
    induction q using AddMonoidAlgebra.induction_linear with
    | zero=>simp
    | add p q hp hq=>simp only [mul_add,map_add,hp,hq,add_mul];ring
    | single f b=>
      simp only [AddMonoidAlgebra.single_mul_single,laurentEulerLinear_single,Finsupp.add_apply,
        Int.cast_add]
      rw [add_comm f e,←AddMonoidAlgebra.single_add]
      congr 1
      ring
noncomputable def laurentEuler {R : Type} [CommRing R] {n : ℕ} (i : Fin n) :
    Derivation R (MultivariateLaurent n R) (MultivariateLaurent n R) where
  toLinearMap:=laurentEulerLinear i
  map_one_eq_zero':=by
    change laurentEulerLinear i (AddMonoidAlgebra.single 0 1)=0
    simp [laurentEulerLinear_single]
  leibniz':=by
    intro p q
    simpa only [smul_eq_mul] using laurentEulerLinear_leibniz i p q
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def laurentPartial {R : Type} [CommRing R] {n : ℕ} (i : Fin n) :
    Derivation R (MultivariateLaurent n R) (MultivariateLaurent n R):=
  AddMonoidAlgebra.single (-Finsupp.single i (1 : ℤ)) (1 : R) • laurentEuler i
lemma laurentPartial_single {R : Type} [CommRing R] {n : ℕ} (i : Fin n) (e : Fin n →₀ ℤ) (a : R) :
    laurentPartial i (AddMonoidAlgebra.single e a)=
      AddMonoidAlgebra.single (e-Finsupp.single i (1 : ℤ)) ((e i : R)*a) := by
  rw [laurentPartial,Derivation.smul_apply]
  change AddMonoidAlgebra.single (-Finsupp.single i (1 : ℤ)) (1 : R)*
    laurentEulerLinear i (AddMonoidAlgebra.single e a)=_
  rw [laurentEulerLinear_single,AddMonoidAlgebra.single_mul_single,one_mul]
  congr 1
  abel
lemma laurentResidueExponent_apply {n : ℕ} (i : Fin n) : laurentResidueExponent n i=-1:=rfl
lemma laurentResidue_single {R : Type} [CommRing R] {n : ℕ} (e : Fin n →₀ ℤ) (a : R) :
    laurentResidue (AddMonoidAlgebra.single e a)=if e=laurentResidueExponent n then a else 0 := by
  classical
  change Finsupp.single e a (laurentResidueExponent n)=_
  simp only [Finsupp.single_apply]
lemma laurentResidue_partial_eq_zero {R : Type} [CommRing R] {n : ℕ} (i : Fin n) (p : MultivariateLaurent n R) :
    laurentResidue (laurentPartial i p)=0 := by
  classical
  induction p using AddMonoidAlgebra.induction_linear with
  | zero=>simp
  | add p q hp hq=>simp only [map_add,hp,hq,zero_add]
  | single e a=>
    rw [laurentPartial_single,laurentResidue_single]
    by_cases h : e-Finsupp.single i (1 : ℤ)=laurentResidueExponent n
    · have hi:=congrArg (fun b : Fin n →₀ ℤ=>b i) h
      simp only [Finsupp.sub_apply,Finsupp.single_eq_same,laurentResidueExponent_apply] at hi
      have he : e i=0:=by omega
      simp [h,he]
    · simp [h]
lemma laurentResidue_integration_by_parts {R : Type} [CommRing R] {n : ℕ} (i : Fin n)
    (p q : MultivariateLaurent n R) :
    laurentResidue (laurentPartial i p*q)=-laurentResidue (p*laurentPartial i q) := by
  have hh:=laurentResidue_partial_eq_zero i (p*q)
  rw [Derivation.leibniz,map_add] at hh
  apply eq_neg_iff_add_eq_zero.mpr
  simpa only [smul_eq_mul,mul_comm,add_comm] using hh
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
namespace APSCounting893.Main
def LaurentNonnegativeAt {R : Type} [CommRing R] {n : ℕ} (i : Fin n)
    (p : MultivariateLaurent n R) : Prop:=∀ e : Fin n →₀ ℤ,e i < 0 → p.coeff e=0
lemma LaurentNonnegativeAt.zero {R : Type} [CommRing R] {n : ℕ} (i : Fin n) :
    LaurentNonnegativeAt i (0 : MultivariateLaurent n R) := by intro e he;simp
lemma LaurentNonnegativeAt.single {R : Type} [CommRing R] {n : ℕ} (i : Fin n)
    (e : Fin n →₀ ℤ) (a : R) (he : 0 ≤ e i) :
    LaurentNonnegativeAt i (AddMonoidAlgebra.single e a) := by
  classical
  intro f hf
  have hn : e≠f:=by intro h;subst f;omega
  simp [AddMonoidAlgebra.coeff_single,Finsupp.single_apply,hn]
lemma LaurentNonnegativeAt.one {R : Type} [CommRing R] {n : ℕ} (i : Fin n) :
    LaurentNonnegativeAt i (1 : MultivariateLaurent n R) := by
  change LaurentNonnegativeAt i (AddMonoidAlgebra.single 0 1)
  exact LaurentNonnegativeAt.single i 0 1 (by simp)
lemma LaurentNonnegativeAt.add {R : Type} [CommRing R] {n : ℕ} {i : Fin n}
    {p q : MultivariateLaurent n R} (hp : LaurentNonnegativeAt i p) (hq : LaurentNonnegativeAt i q) :
    LaurentNonnegativeAt i (p+q) := by
  intro e he
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hp e he,hq e he,add_zero]
lemma LaurentNonnegativeAt.mul {R : Type} [CommRing R] {n : ℕ} {i : Fin n}
    {p q : MultivariateLaurent n R} (hp : LaurentNonnegativeAt i p) (hq : LaurentNonnegativeAt i q) :
    LaurentNonnegativeAt i (p*q) := by
  classical
  intro t ht
  rw [AddMonoidAlgebra.coeff_mul,Finsupp.sum]
  apply Finset.sum_eq_zero
  intro e he
  rw [Finsupp.sum]
  apply Finset.sum_eq_zero
  intro f hf
  by_cases h : e+f=t
  · have hc:=congrArg (fun d : Fin n →₀ ℤ=>d i) h
    simp only [Finsupp.add_apply] at hc
    by_cases heNeg : e i < 0
    · simp only [if_pos h,hp e heNeg,zero_mul]
    · have hfNeg : f i < 0:=by omega
      simp only [if_pos h,hq f hfNeg,mul_zero]
  · simp only [if_neg h]
lemma LaurentNonnegativeAt.pow {R : Type} [CommRing R] {n : ℕ} {i : Fin n}
    {p : MultivariateLaurent n R} (hp : LaurentNonnegativeAt i p) (k : ℕ) :
    LaurentNonnegativeAt i (p^k) := by
  induction k with
  | zero=>simpa using LaurentNonnegativeAt.one (R:=R) i
  | succ k ih=>simpa only [pow_succ] using ih.mul hp
lemma LaurentNonnegativeAt.residue_eq_zero {R : Type} [CommRing R] {n : ℕ} {i : Fin n}
    {p : MultivariateLaurent n R} (hp : LaurentNonnegativeAt i p) : laurentResidue p=0 := by
  change p.coeff (laurentResidueExponent n)=0
  exact hp _ (by rw [laurentResidueExponent_apply];decide)
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def laurentCoordinateUnit {R : Type} [CommRing R] {n : ℕ} (i : Fin n) :
    (MultivariateLaurent n R)ˣ where
  val:=AddMonoidAlgebra.single (Finsupp.single i (1 : ℤ)) 1
  inv:=AddMonoidAlgebra.single (-Finsupp.single i (1 : ℤ)) 1
  val_inv:=by rw [AddMonoidAlgebra.single_mul_single];simp [AddMonoidAlgebra.one_def]
  inv_val:=by rw [AddMonoidAlgebra.single_mul_single];simp [AddMonoidAlgebra.one_def]
lemma laurentPartial_coordinate {R : Type} [CommRing R] {n : ℕ} (i j : Fin n) :
    laurentPartial j (laurentCoordinateUnit (R:=R) i : MultivariateLaurent n R)=if i=j then 1 else 0 := by
  classical
  change laurentPartial j (AddMonoidAlgebra.single (Finsupp.single i (1 : ℤ)) (1 : R))=_
  rw [laurentPartial_single]
  by_cases hij : i=j
  · subst j
    simp [AddMonoidAlgebra.one_def]
  · simp [Finsupp.single_apply,hij]
lemma laurentCoordinate_jacobian {R : Type} [CommRing R] (n : ℕ) :
    laurentJacobian (fun i : Fin n=>(laurentCoordinateUnit (R:=R) i : MultivariateLaurent n R))=1 := by
  classical
  change (Matrix.of (fun i j : Fin n=>laurentPartial j (laurentCoordinateUnit (R:=R) i : MultivariateLaurent n R))).det=1
  have hM : Matrix.of (fun i j : Fin n=>laurentPartial j (laurentCoordinateUnit (R:=R) i : MultivariateLaurent n R))=1 := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply,laurentPartial_coordinate,Matrix.one_apply]
  rw [hM,Matrix.det_one]
lemma laurentCoordinate_inverse_product {R : Type} [CommRing R] (n : ℕ) :
    (∏ i : Fin n,(↑(laurentCoordinateUnit (R:=R) i)⁻¹ : MultivariateLaurent n R))=
      AddMonoidAlgebra.single (laurentResidueExponent n) 1 := by
  classical
  change (∏ i : Fin n,AddMonoidAlgebra.single (-Finsupp.single i (1 : ℤ)) (1 : R))=_
  rw [AddMonoidAlgebra.prod_single]
  congr 1
  · ext j
    simp [laurentResidueExponent_apply,Finsupp.single_apply]
  · simp
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
noncomputable def polynomialToLaurent {R : Type} [CommRing R] {n : ℕ} :
    MvPolynomial (Fin n) R →ₐ[R] MultivariateLaurent n R :=
  MvPolynomial.aeval (fun i=>(laurentCoordinateUnit (R:=R) i : MultivariateLaurent n R))
lemma polynomialToLaurent_nonnegative {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (i : Fin n) :
    LaurentNonnegativeAt i (polynomialToLaurent p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a=>
    simp only [polynomialToLaurent,MvPolynomial.aeval_C]
    change LaurentNonnegativeAt i (AddMonoidAlgebra.single 0 a)
    exact LaurentNonnegativeAt.single i 0 a (by simp)
  | add p q hp hq=>simpa only [map_add] using hp.add hq
  | mul_X p j hp=>
    rw [map_mul]
    apply hp.mul
    simp only [polynomialToLaurent,MvPolynomial.aeval_X]
    change LaurentNonnegativeAt i (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : R))
    exact LaurentNonnegativeAt.single i _ _ (by simp [Finsupp.single_apply];split_ifs <;> omega)
lemma polynomialToLaurent_partial {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (j : Fin n) :
    laurentPartial j (polynomialToLaurent p)=polynomialToLaurent (MvPolynomial.pderiv j p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a=>
    simp only [polynomialToLaurent,MvPolynomial.aeval_C,MvPolynomial.pderiv_C,map_zero]
    exact (laurentPartial j).map_algebraMap a
  | add p q hp hq=>simp only [map_add,hp,hq]
  | mul_X p i hp=>
    have hX : laurentPartial j (polynomialToLaurent (MvPolynomial.X i : MvPolynomial (Fin n) R))=
        polynomialToLaurent (MvPolynomial.pderiv j (MvPolynomial.X i : MvPolynomial (Fin n) R)) := by
      simp only [polynomialToLaurent,MvPolynomial.aeval_X,laurentPartial_coordinate,MvPolynomial.pderiv_X]
      by_cases h : i=j <;> simp [Pi.single_apply,h,eq_comm]
    rw [map_mul,Derivation.leibniz,hp,hX,MvPolynomial.pderiv_mul,map_add,map_mul,map_mul]
    simp only [smul_eq_mul]
    ring
end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
noncomputable def naturalLaurentExponent {n : ℕ} : (Fin n →₀ ℕ) →+ (Fin n →₀ ℤ):=
  Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)
lemma naturalLaurentExponent_apply {n : ℕ} (e : Fin n →₀ ℕ) (i : Fin n) :
    naturalLaurentExponent e i=(e i : ℤ) := rfl
lemma polynomialToLaurent_eq_mapDomain {R : Type} [CommRing R] {n : ℕ} :
    (polynomialToLaurent : MvPolynomial (Fin n) R →ₐ[R] MultivariateLaurent n R)=
      AddMonoidAlgebra.mapDomainAlgHom R R naturalLaurentExponent := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [polynomialToLaurent,MvPolynomial.aeval_X,AddMonoidAlgebra.mapDomainAlgHom_apply]
  change (laurentCoordinateUnit (R:=R) i : MultivariateLaurent n R)=
    AddMonoidAlgebra.mapDomain naturalLaurentExponent (AddMonoidAlgebra.single (Finsupp.single i 1) 1)
  rw [AddMonoidAlgebra.mapDomain_single]
  change AddMonoidAlgebra.single (Finsupp.single i (1 : ℤ)) (1 : R)=_
  apply congrArg (fun e=>AddMonoidAlgebra.single e (1 : R))
  ext j
  simp [naturalLaurentExponent_apply,Finsupp.single_apply]
lemma polynomialToLaurent_monomial {R : Type} [CommRing R] {n : ℕ}
    (e : Fin n →₀ ℕ) (a : R) :
    polynomialToLaurent (MvPolynomial.monomial e a)=AddMonoidAlgebra.single (naturalLaurentExponent e) a := by
  rw [polynomialToLaurent_eq_mapDomain]
  exact AddMonoidAlgebra.mapDomain_single
lemma polynomialToLaurent_residue_shift {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (b : Fin n →₀ ℕ) :
    laurentResidue (polynomialToLaurent p*
      AddMonoidAlgebra.single (laurentResidueExponent n-naturalLaurentExponent b) 1)=p.coeff b := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e a=>
    rw [polynomialToLaurent_monomial,AddMonoidAlgebra.single_mul_single,laurentResidue_single]
    have hEq : naturalLaurentExponent e+(laurentResidueExponent n-naturalLaurentExponent b)=laurentResidueExponent n ↔ e=b := by
      constructor
      · intro h
        have he : naturalLaurentExponent e=naturalLaurentExponent b:=by
          apply add_right_cancel (b:=laurentResidueExponent n-naturalLaurentExponent b)
          calc
            _ = laurentResidueExponent n:=h
            _ = _:=by abel
        ext i
        have hi:=congrArg (fun f : Fin n →₀ ℤ=>f i) he
        simpa only [naturalLaurentExponent_apply,Int.natCast_inj] using hi
      · rintro rfl
        abel
    simp only [hEq,mul_one,MvPolynomial.coeff_monomial]
  | add p q hp hq=>simp only [map_add,add_mul,MvPolynomial.coeff_add,hp,hq]
end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
noncomputable def finiteNaturalExponent {n : ℕ} (b : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.onFinset Finset.univ b (by intro i hi;exact Finset.mem_univ i)
lemma finiteNaturalExponent_apply {n : ℕ} (b : Fin n → ℕ) (i : Fin n) :
    finiteNaturalExponent b i=b i := rfl
lemma laurent_coordinate_inverse_powers {R : Type} [CommRing R] {n : ℕ}
    (b : Fin n → ℕ) :
    (∏ j : Fin n,(↑(laurentCoordinateUnit (R:=R) j)⁻¹ : MultivariateLaurent n R)^(b j+1))=
      AddMonoidAlgebra.single (laurentResidueExponent n-naturalLaurentExponent (finiteNaturalExponent b)) 1 := by
  classical
  change (∏ j : Fin n,(AddMonoidAlgebra.single (-Finsupp.single j (1 : ℤ)) (1 : R))^(b j+1))=_
  simp only [AddMonoidAlgebra.single_pow,one_pow]
  rw [AddMonoidAlgebra.prod_single]
  simp only [Finset.prod_const_one]
  apply congrArg (fun e=>AddMonoidAlgebra.single e (1 : R))
  ext i
  simp [Finsupp.single_apply,laurentResidueExponent_apply,naturalLaurentExponent_apply,
    finiteNaturalExponent_apply,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  ring
end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma formal_implicit_coefficient_congruence {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (P : Fin n → MvPolynomial (Fin n) (PowerSeries R)) (rho : Fin n → PowerSeries R)
    (hRho : ∀ i,MvPolynomial.aeval rho (MvPolynomial.X i+MvPolynomial.C PowerSeries.X*P i)=0)
    (q : MvPolynomial (Fin n) (PowerSeries R))
    (N k : ℕ) (hk : k < N) :
    PowerSeries.coeff k (MvPolynomial.aeval rho q)=
      PowerSeries.coeff k
        (∑ b : Fin n → Fin N,(-PowerSeries.X)^(∑ j : Fin n,(b j).val)*
          (q*(Matrix.of (fun i j : Fin n=>
            MvPolynomial.pderiv j (MvPolynomial.X i+MvPolynomial.C PowerSeries.X*P i))).det*
            ∏ j : Fin n,P j^(b j).val).coeff
              (finiteNaturalExponent (fun j=>(b j).val))) := by
  classical
  let I : Ideal (PowerSeries R):=Ideal.span {PowerSeries.X^N}
  let A:=PowerSeries R ⧸ I
  let f : PowerSeries R →+* A:=Ideal.Quotient.mk I
  let H : Fin n → MvPolynomial (Fin n) (PowerSeries R):=
    fun i=>MvPolynomial.X i+MvPolynomial.C PowerSeries.X*P i
  let Pa : Fin n → MvPolynomial (Fin n) A:=fun i=>MvPolynomial.map f (P i)
  let rh : Fin n → A:=fun i=>f (rho i)
  have hN : (f PowerSeries.X)^N=0 := by
    rw [←map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hMapH : ∀ i,MvPolynomial.map f (H i)=MvPolynomial.X i+MvPolynomial.C (f PowerSeries.X)*Pa i := by
    intro i
    simp [H,Pa]
  have hRootA : ∀ i,MvPolynomial.aeval rh (MvPolynomial.X i+MvPolynomial.C (f PowerSeries.X)*Pa i)=0 := by
    intro i
    rw [←hMapH i,←polynomial_evaluation_base_change]
    rw [hRho i,map_zero]
  have hFormula:=nilpotent_implicit_finite_coefficient_formula (f PowerSeries.X) N hN Pa rh hRootA
    (MvPolynomial.map f q)
  have hCoeff : ∀ b : Fin n → Fin N,
      (MvPolynomial.map f q*
        (Matrix.of (fun i j : Fin n=>MvPolynomial.pderiv j
          (MvPolynomial.X i+MvPolynomial.C (f PowerSeries.X)*Pa i))).det*
        ∏ j : Fin n,Pa j^(b j).val).coeff (finiteNaturalExponent (fun j=>(b j).val))=
      f ((q*(Matrix.of (fun i j : Fin n=>MvPolynomial.pderiv j (H i))).det*
        ∏ j : Fin n,P j^(b j).val).coeff (finiteNaturalExponent (fun j=>(b j).val))) := by
    intro b
    rw [←MvPolynomial.coeff_map]
    congr 1
    simp only [map_mul,map_prod,map_pow,polynomial_jacobian_base_change,hMapH,Pa]
  apply powerSeries_coefficient_of_quotient_eq N k hk
  change f (MvPolynomial.aeval rho q)=f _
  rw [polynomial_evaluation_base_change,map_sum]
  change MvPolynomial.aeval rh (MvPolynomial.map f q)=_
  rw [hFormula]
  apply Finset.sum_congr rfl
  intro b hb
  change ((-f PowerSeries.X)^(∑ j : Fin n,(b j).val))*
    (MvPolynomial.map f q*
      (Matrix.of (fun i j : Fin n=>MvPolynomial.pderiv j
        (MvPolynomial.X i+MvPolynomial.C (f PowerSeries.X)*Pa i))).det*
      ∏ j : Fin n,Pa j^(b j).val).coeff (finiteNaturalExponent (fun j=>(b j).val))= _
  rw [hCoeff,map_mul,map_pow,map_neg]
end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
namespace APSCounting893.Main
lemma formal_implicit_finite_coefficient_formula_proof {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (P : Fin n → MvPolynomial (Fin n) (PowerSeries R)) (rho : Fin n → PowerSeries R)
    (hRho : ∀ i,MvPolynomial.aeval rho (MvPolynomial.X i+MvPolynomial.C PowerSeries.X*P i)=0)
    (q : MvPolynomial (Fin n) (PowerSeries R)) (k : ℕ) :
    PowerSeries.coeff k (MvPolynomial.aeval rho q)=
      PowerSeries.coeff k
        (∑ b : Fin n → Fin (k+1),(-PowerSeries.X)^(∑ j : Fin n,(b j).val)*
          (q*(Matrix.of (fun i j : Fin n=>
            MvPolynomial.pderiv j (MvPolynomial.X i+MvPolynomial.C PowerSeries.X*P i))).det*
            ∏ j : Fin n,P j^(b j).val).coeff
              (Finsupp.onFinset Finset.univ (fun j=>(b j).val)
                (by intro j hj;exact Finset.mem_univ j))) := by
  exact formal_implicit_coefficient_congruence P rho hRho q (k+1) k (Nat.lt_succ_self k)
end APSCounting893.Main
end Component_11

open APSCounting893.Main
theorem solution {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (P : Fin n → MvPolynomial (Fin n) (PowerSeries R)) (rho : Fin n → PowerSeries R)
    (hRho : ∀ i,MvPolynomial.aeval rho (MvPolynomial.X i+MvPolynomial.C PowerSeries.X*P i)=0)
    (q : MvPolynomial (Fin n) (PowerSeries R)) (k : ℕ) :
    PowerSeries.coeff k (MvPolynomial.aeval rho q)=
      PowerSeries.coeff k
        (∑ b : Fin n → Fin (k+1),(-PowerSeries.X)^(∑ j : Fin n,(b j).val)*
          (q*(Matrix.of (fun i j : Fin n=>
            MvPolynomial.pderiv j (MvPolynomial.X i+MvPolynomial.C PowerSeries.X*P i))).det*
            ∏ j : Fin n,P j^(b j).val).coeff
              (Finsupp.onFinset Finset.univ (fun j=>(b j).val)
                (by intro j hj;exact Finset.mem_univ j))) := by
  exact formal_implicit_finite_coefficient_formula_proof P rho hRho q k
