-- Prove2me | solution 1 for APSCounting893.Main.formal_root_at_constant_point
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T23:05:44.343084+00:00
-- url     : https://prove2.me/submissions/9cd42db1-a37d-4e19-a0a8-b5f6fd357c79

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def squarePolynomialPresentation {R : Type} [CommRing R] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin n) R) :
    Algebra.PreSubmersivePresentation R
      (MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range H)) (Fin n) (Fin n) where
  toPresentation:=Algebra.Presentation.naive (v:=H)
  map:=id
  map_inj:=Function.injective_id
lemma squarePolynomialPresentation_jacobian {R : Type} [CommRing R] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin n) R) :
    (squarePolynomialPresentation H).jacobian=
      Ideal.Quotient.mk (Ideal.span (Set.range H))
        (Matrix.of (fun i j=>MvPolynomial.pderiv j (H i))).det := by
  classical
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
  have hM : (squarePolynomialPresentation H).jacobiMatrix=
      (Matrix.of (fun i j=>MvPolynomial.pderiv j (H i))).transpose := by
    ext i j
    simp [Algebra.PreSubmersivePresentation.jacobiMatrix_apply,squarePolynomialPresentation,
      Algebra.Presentation.naive]
  rw [hM,Matrix.det_transpose]
  rfl
lemma jacobian_localized_quotient_etale {R : Type} [CommRing R] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin n) R) :
    let Q:=MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range H)
    let D : Q:=Ideal.Quotient.mk (Ideal.span (Set.range H))
      (Matrix.of (fun i j=>MvPolynomial.pderiv j (H i))).det
    Algebra.Etale R (Localization.Away D) := by
  classical
  dsimp only
  let Q:=MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range H)
  let D : Q:=Ideal.Quotient.mk (Ideal.span (Set.range H))
    (Matrix.of (fun i j=>MvPolynomial.pderiv j (H i))).det
  let T:=Localization.Away D
  let P:=squarePolynomialPresentation H
  let B:=Algebra.PreSubmersivePresentation.localizationAway T D
  let C:=B.comp P
  have hUnit : IsUnit C.jacobian := by
    dsimp only [C]
    rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      Algebra.PreSubmersivePresentation.localizationAway_jacobian]
    rw [Algebra.smul_def]
    change IsUnit ((algebraMap Q T P.jacobian)*(algebraMap Q T D))
    rw [squarePolynomialPresentation_jacobian]
    exact (IsLocalization.Away.algebraMap_isUnit D).mul
      (IsLocalization.Away.algebraMap_isUnit D)
  let S : Algebra.SubmersivePresentation R T (Unit ⊕ Fin n) (Unit ⊕ Fin n):=
    {toPreSubmersivePresentation:=C,jacobian_isUnit:=hUnit}
  haveI : Algebra.IsStandardSmoothOfRelativeDimension 0 R T:=
    S.isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])
  infer_instance
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
lemma multivariate_adic_hensel_exists {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    (I : Ideal T) [IsAdicComplete I T] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin n) R) (x0 : Fin n → T ⧸ I)
    (hZero : ∀ i,MvPolynomial.aeval x0 (H i)=0)
    (hJac : IsUnit (MvPolynomial.aeval x0
      (Matrix.of (fun i j=>MvPolynomial.pderiv j (H i))).det)) :
    ∃ x : Fin n → T,(∀ i,MvPolynomial.aeval x (H i)=0) ∧
      ∀ i,Ideal.Quotient.mk I (x i)=x0 i := by
  classical
  let J:=Ideal.span (Set.range H)
  let Q:=MvPolynomial (Fin n) R ⧸ J
  let D : Q:=Ideal.Quotient.mk J (Matrix.of (fun i j=>MvPolynomial.pderiv j (H i))).det
  let E:=Localization.Away D
  have hKer : J ≤ RingHom.ker (MvPolynomial.aeval x0).toRingHom := by
    apply Ideal.span_le.mpr
    rintro p ⟨i,rfl⟩
    exact hZero i
  let qMap : Q →ₐ[R] T ⧸ I:=Ideal.Quotient.liftₐ J (MvPolynomial.aeval x0) (fun p hp=>hKer hp)
  have hD : qMap D=MvPolynomial.aeval x0 (Matrix.of (fun i j=>MvPolynomial.pderiv j (H i))).det:=rfl
  have hUnit : IsUnit (qMap D):=hD.symm ▸ hJac
  let f0 : E →ₐ[R] T ⧸ I:=IsLocalization.Away.liftAlgHom D hUnit
  haveI : Algebra.Etale R E:=jacobian_localized_quotient_etale H
  obtain ⟨g,hg⟩:=Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (I:=I) f0
  let q : MvPolynomial (Fin n) R →ₐ[R] Q:=Ideal.Quotient.mkₐ R J
  let ell : Q →ₐ[R] E:=Algebra.ofId Q E |>.restrictScalars R
  let x : Fin n → T:=fun i=>g (ell (q (MvPolynomial.X i)))
  have hEval : MvPolynomial.aeval x=g.comp (ell.comp q) := by
    ext i
    simp only [MvPolynomial.aeval_X,AlgHom.comp_apply,x]
  refine ⟨x,?_,?_⟩
  · intro i
    rw [hEval]
    change g (ell (q (H i)))=0
    have hi : H i∈J:=Ideal.subset_span ⟨i,rfl⟩
    have hq : q (H i)=0:=Ideal.Quotient.eq_zero_iff_mem.mpr hi
    rw [hq,map_zero,map_zero]
  · intro i
    have hh:=AlgHom.congr_fun hg (ell (q (MvPolynomial.X i)))
    change Ideal.Quotient.mk I (x i)=_
    rw [show Ideal.Quotient.mk I (x i)=f0 (ell (q (MvPolynomial.X i))) from hh]
    change IsLocalization.Away.lift D hUnit (algebraMap Q E (q (MvPolynomial.X i)))=_
    rw [IsLocalization.Away.lift_eq]
    change MvPolynomial.aeval x0 (MvPolynomial.X i)=_
    exact MvPolynomial.aeval_X x0 i
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
lemma adic_root_jacobian_unit {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    (I : Ideal T) [IsAdicComplete I T] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin n) R) (x0 : Fin n → T ⧸ I)
    (hJac : IsUnit (MvPolynomial.aeval x0
      (Matrix.of (fun i j=>MvPolynomial.pderiv j (H i))).det))
    (x : Fin n → T) (hResidue : ∀ i,Ideal.Quotient.mk I (x i)=x0 i) :
    IsUnit (MvPolynomial.aeval x (Matrix.of (fun i j=>MvPolynomial.pderiv j (H i))).det) := by
  letI : IsLocalHom (Ideal.Quotient.mk I):=
    isLocalHom_of_le_jacobson_bot I (IsAdicComplete.le_jacobson_bot I)
  apply isUnit_of_map_unit (Ideal.Quotient.mk I)
  have he : (Ideal.Quotient.mkₐ R I).comp (MvPolynomial.aeval x)=MvPolynomial.aeval x0 := by
    ext i
    simp only [AlgHom.comp_apply,MvPolynomial.aeval_X,Ideal.Quotient.mkₐ_eq_mk,hResidue]
  exact (congrArg IsUnit (AlgHom.congr_fun he _)).mpr hJac
lemma adic_ideal_powers_inf_eq_bot {T : Type} [CommRing T] (I : Ideal T) [IsAdicComplete I T] :
    (⨅ k : ℕ,I^k)=⊥ := by
  have hh:=IsHausdorff.iInf_pow_smul (I:=I) (M:=T) (inferInstance : IsHausdorff I T)
  simpa only [smul_eq_mul,Ideal.mul_top] using hh
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def polynomialRootLocalizationMap {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    {n : ℕ} (H : Fin n → MvPolynomial (Fin n) R) (x : Fin n → T)
    (hRoot : ∀ i,MvPolynomial.aeval x (H i)=0)
    (hJac : IsUnit (MvPolynomial.aeval x (Matrix.of (fun i j=>MvPolynomial.pderiv j (H i))).det)) :
    Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range H))
      (Matrix.of (fun i j=>MvPolynomial.pderiv j (H i))).det) →ₐ[R] T := by
  classical
  let J:=Ideal.span (Set.range H)
  have hKer : J ≤ RingHom.ker (MvPolynomial.aeval x).toRingHom := by
    apply Ideal.span_le.mpr
    rintro p ⟨i,rfl⟩
    exact hRoot i
  let qMap:=Ideal.Quotient.liftₐ J (MvPolynomial.aeval x) (fun p hp=>hKer hp)
  let D:=Ideal.Quotient.mk J (Matrix.of (fun i j=>MvPolynomial.pderiv j (H i))).det
  exact IsLocalization.Away.liftAlgHom D (show IsUnit (qMap D) from hJac)
lemma polynomialRootLocalizationMap_generator {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    {n : ℕ} (H : Fin n → MvPolynomial (Fin n) R) (x : Fin n → T)
    (hRoot : ∀ i,MvPolynomial.aeval x (H i)=0)
    (hJac : IsUnit (MvPolynomial.aeval x (Matrix.of (fun i j=>MvPolynomial.pderiv j (H i))).det))
    (i : Fin n) :
    polynomialRootLocalizationMap H x hRoot hJac
      (algebraMap _ _ (Ideal.Quotient.mk (Ideal.span (Set.range H)) (MvPolynomial.X i)))=x i := by
  simp only [polynomialRootLocalizationMap,IsLocalization.Away.coe_liftAlgHom,
    IsLocalization.Away.lift_eq,Ideal.Quotient.liftₐ_apply,Ideal.Quotient.lift_mk,
    AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.aeval_X]
  change MvPolynomial.aeval x (MvPolynomial.X i)=x i
  exact MvPolynomial.aeval_X x i
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main
lemma multivariate_adic_hensel_unique {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    (I : Ideal T) [IsAdicComplete I T] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin n) R) (x0 : Fin n → T ⧸ I)
    (hJac : IsUnit (MvPolynomial.aeval x0
      (Matrix.of (fun i j=>MvPolynomial.pderiv j (H i))).det))
    (x y : Fin n → T) (hx : ∀ i,MvPolynomial.aeval x (H i)=0)
    (hy : ∀ i,MvPolynomial.aeval y (H i)=0)
    (hx0 : ∀ i,Ideal.Quotient.mk I (x i)=x0 i)
    (hy0 : ∀ i,Ideal.Quotient.mk I (y i)=x0 i) : x=y := by
  classical
  let J:=Ideal.span (Set.range H)
  let Q:=MvPolynomial (Fin n) R ⧸ J
  let D : Q:=Ideal.Quotient.mk J (Matrix.of (fun i j=>MvPolynomial.pderiv j (H i))).det
  let E:=Localization.Away D
  have hX:=adic_root_jacobian_unit I H x0 hJac x hx0
  have hY:=adic_root_jacobian_unit I H x0 hJac y hy0
  let g1 : E →ₐ[R] T:=polynomialRootLocalizationMap H x hx hX
  let g2 : E →ₐ[R] T:=polynomialRootLocalizationMap H y hy hY
  have hReduction : (Ideal.Quotient.mkₐ R I).comp g1=(Ideal.Quotient.mkₐ R I).comp g2 := by
    apply IsLocalization.algHom_ext (Submonoid.powers D)
    apply Ideal.Quotient.algHom_ext
    ext i
    change Ideal.Quotient.mk I (polynomialRootLocalizationMap H x hx hX
      (algebraMap Q E (Ideal.Quotient.mk J (MvPolynomial.X i))))=
      Ideal.Quotient.mk I (polynomialRootLocalizationMap H y hy hY
      (algebraMap Q E (Ideal.Quotient.mk J (MvPolynomial.X i))))
    rw [polynomialRootLocalizationMap_generator,polynomialRootLocalizationMap_generator,hx0,hy0]
  haveI : Algebra.Etale R E:=jacobian_localized_quotient_etale H
  have hMaps : g1=g2:=Algebra.FormallyUnramified.ext_of_iInf I (adic_ideal_powers_inf_eq_bot I)
    (fun a=>AlgHom.congr_fun hReduction a)
  funext i
  have hh:=AlgHom.congr_fun hMaps (algebraMap Q E (Ideal.Quotient.mk J (MvPolynomial.X i)))
  change polynomialRootLocalizationMap H x hx hX _=polynomialRootLocalizationMap H y hy hY _ at hh
  calc
    x i=polynomialRootLocalizationMap H x hx hX
      (algebraMap Q E (Ideal.Quotient.mk J (MvPolynomial.X i))) :=
        (polynomialRootLocalizationMap_generator H x hx hX i).symm
    _ = polynomialRootLocalizationMap H y hy hY
      (algebraMap Q E (Ideal.Quotient.mk J (MvPolynomial.X i))) := hh
    _ = y i:=polynomialRootLocalizationMap_generator H y hy hY i
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
namespace APSCounting893.Main
lemma polynomial_mod_power_series_X {R : Type} [CommRing R] (p : Polynomial R) :
    Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R)})
      (algebraMap (Polynomial R) (PowerSeries R) p)=
    Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R)})
      (PowerSeries.C (p.eval 0)) := by
  apply Ideal.Quotient.eq.mpr
  rw [Ideal.mem_span_singleton,PowerSeries.X_dvd_iff]
  simp [PowerSeries.algebraMap_apply',Polynomial.coeff_zero_eq_eval_zero]
lemma polynomial_system_mod_power_series_X {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial R)) :
    MvPolynomial.aeval (fun _ : Fin n=>0 :
      Fin n → PowerSeries R ⧸ Ideal.span {(PowerSeries.X : PowerSeries R)}) p=
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R)})
        (PowerSeries.C ((p.coeff 0).eval 0)) := by
  rw [MvPolynomial.aeval_zero']
  change Ideal.Quotient.mk _ (algebraMap (Polynomial R) (PowerSeries R) (p.coeff 0))=_
  exact polynomial_mod_power_series_X _
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
namespace APSCounting893.Main
lemma polynomial_system_mod_power_series_X_constant {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial R)) (r : Fin n → R) :
    MvPolynomial.aeval (fun i=>Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R)})
      (PowerSeries.C (r i))) p=
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R)})
        (PowerSeries.C (MvPolynomial.eval₂ (Polynomial.evalRingHom 0) r p)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C,MvPolynomial.eval₂_C]
    change Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R)})
      (algebraMap (Polynomial R) (PowerSeries R) a)=
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R)}) (PowerSeries.C (a.eval 0))
    exact polynomial_mod_power_series_X a
  | add p q hp hq =>
    simp only [map_add,MvPolynomial.eval₂_add,hp,hq]
  | mul_X p j hp =>
    simp only [map_mul,MvPolynomial.eval₂_mul,MvPolynomial.aeval_X,MvPolynomial.eval₂_X,hp]
lemma powerSeries_constantCoeff_quotient {R : Type} [CommRing R]
    (x : PowerSeries R) (r : R) :
    Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R)}) x=
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R)}) (PowerSeries.C r) ↔
      PowerSeries.constantCoeff x=r := by
  rw [Ideal.Quotient.eq,Ideal.mem_span_singleton,PowerSeries.X_dvd_iff]
  simp only [map_sub,PowerSeries.constantCoeff_C,sub_eq_zero]
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
namespace APSCounting893.Main
lemma formal_root_at_constant_point_proof {R : Type} [CommRing R] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin n) (Polynomial R)) (r : Fin n → R)
    (hZero : ∀ i,MvPolynomial.eval₂ (Polynomial.evalRingHom 0) r (H i)=0)
    (hJac : IsUnit (MvPolynomial.eval₂ (Polynomial.evalRingHom 0) r
      (Matrix.of (fun i j : Fin n=>MvPolynomial.pderiv j (H i))).det)) :
    ∃! rho : Fin n → PowerSeries R,
      (∀ i,PowerSeries.constantCoeff (rho i)=r i) ∧
      ∀ i,MvPolynomial.aeval rho (H i)=0 := by
  classical
  let I : Ideal (PowerSeries R):=Ideal.span {PowerSeries.X}
  let x0 : Fin n → PowerSeries R ⧸ I:=fun i=>Ideal.Quotient.mk I (PowerSeries.C (r i))
  have hZero' : ∀ i,MvPolynomial.aeval x0 (H i)=0 := by
    intro i
    change MvPolynomial.aeval (fun i=>Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R)})
      (PowerSeries.C (r i))) (H i)=0
    rw [polynomial_system_mod_power_series_X_constant,hZero]
    simp
  have hJac' : IsUnit (MvPolynomial.aeval x0
      (Matrix.of (fun i j : Fin n=>MvPolynomial.pderiv j (H i))).det) := by
    change IsUnit (MvPolynomial.aeval
      (fun i=>Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries R)}) (PowerSeries.C (r i)))
      (Matrix.of (fun i j : Fin n=>MvPolynomial.pderiv j (H i))).det)
    rw [polynomial_system_mod_power_series_X_constant]
    exact hJac.map ((Ideal.Quotient.mk I).comp PowerSeries.C)
  obtain ⟨rho,hRoot,hResidue⟩:=multivariate_adic_hensel_exists I H x0 hZero' hJac'
  have hConstant : ∀ i,PowerSeries.constantCoeff (rho i)=r i := by
    intro i
    exact (powerSeries_constantCoeff_quotient (rho i) (r i)).mp (hResidue i)
  refine ⟨rho,⟨hConstant,hRoot⟩,?_⟩
  intro y hy
  exact multivariate_adic_hensel_unique I H x0 hJac' y rho hy.2 hRoot
    (fun i=>(powerSeries_constantCoeff_quotient (y i) (r i)).mpr (hy.1 i)) hResidue
end APSCounting893.Main
end Component_7

open APSCounting893.Main
theorem solution {R : Type} [CommRing R] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin n) (Polynomial R)) (r : Fin n → R)
    (hZero : ∀ i,MvPolynomial.eval₂ (Polynomial.evalRingHom 0) r (H i)=0)
    (hJac : IsUnit (MvPolynomial.eval₂ (Polynomial.evalRingHom 0) r
      (Matrix.of (fun i j : Fin n=>MvPolynomial.pderiv j (H i))).det)) :
    ∃! rho : Fin n → PowerSeries R,
      (∀ i,PowerSeries.constantCoeff (rho i)=r i) ∧
      ∀ i,MvPolynomial.aeval rho (H i)=0 := by
  exact APSCounting893.Main.formal_root_at_constant_point_proof H r hZero hJac
