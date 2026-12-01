-- Prove2me | solution 1 for APSCounting893.Main.algebraic_laurent_monomial_perturbation_lift
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:10:26.845403+00:00
-- url     : https://prove2.me/submissions/cd21ed5a-2828-45e7-8c7f-c3783f72b1fb

import Definitions.hex_46.hex_5a.Def_APSCounting893_Main_Geometry
import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
import Definitions.hex_89.hex_4c.Def_APSCounting893_Main_LineGeometry
import Mathlib
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.Regular.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Jacobson.Artinian
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TensorProduct.Quotient
import Theorems.hex_17.hex_b5.Thm_APSCounting893_Main_power_series_laurent_residue_embedding
import Theorems.hex_a3.hex_fb.Thm_DiazModulus_card_le_height_add_of_ringKrullDim_quotient_le
import Theorems.hex_dd.hex_0f.Thm_Ideal_exists_isPrime_le_and_le_and_ringKrullDim_quotient_eq_one
import Theorems.hex_1a.hex_3b.Thm_Module_Finite_of_isAdicComplete_of_isHausdorff_of_quotient
import Theorems.hex_84.hex_7c.Thm_ValuationSubring_exists_ringHom_comp_eq_of_moduleFinite_of_flat
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma curve_parameter_special_fiber_finite
    {K B : Type} [Field K] [CommRing B] [IsDomain B] [Algebra K B]
    [Algebra.FiniteType K B] (hdim : ringKrullDim B = 1)
    (t : B) (ht : t ≠ 0) :
    Module.Finite K (B ⧸ (Ideal.span {t} : Ideal B)) := by
  let I : Ideal B := Ideal.span {t}
  let q : B →+* B ⧸ I := Ideal.Quotient.mk I
  have hdim1 : Ring.KrullDimLE 1 B := Ring.krullDimLE_iff.mpr hdim.le
  have hMax := Ring.krullDimLE_one_iff_of_isPrime_bot.mp hdim1
  apply (Module.finite_iff_krullDimLE_zero K (B ⧸ I)).mpr
  apply Ring.krullDimLE_zero_iff.mpr
  intro P hP
  letI : P.IsPrime := hP
  let Q : Ideal B := P.comap q
  have hQ : Q.IsPrime := Ideal.comap_isPrime q P
  have htQ : t ∈ Q := by
    change q t ∈ P
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self t)]
    exact P.zero_mem
  have hQne : Q ≠ ⊥ := by
    intro h
    exact ht (by simpa only [h, Ideal.mem_bot] using htQ)
  have hQM : Q.IsMaximal := hMax Q hQne hQ
  letI : Q.IsMaximal := hQM
  have hPMap : Q.map q = P := Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective P
  rcases Ideal.map_eq_top_or_isMaximal_of_surjective q Ideal.Quotient.mk_surjective hQM with htop | hm
  · exact False.elim (hP.ne_top (hPMap.symm.trans htop))
  · simpa only [hPMap] using hm
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open scoped TensorProduct
lemma tensor_parameter_special_fiber_finite
    {A R B : Type} [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra A B] (t : A)
    [Module.Finite A (B ⧸ (Ideal.span {algebraMap A B t} : Ideal B))] :
    Module.Finite R ((R ⊗[A] B) ⧸
      (Ideal.span {algebraMap R (R ⊗[A] B) (algebraMap A R t)} : Ideal (R ⊗[A] B))) := by
  let I : Ideal B := Ideal.span {algebraMap A B t}
  let e := Algebra.TensorProduct.tensorQuotientEquiv (R := A) R B R I
  have hIdeal : I.map (Algebra.TensorProduct.includeRight : B →ₐ[A] R ⊗[A] B) =
      Ideal.span {algebraMap R (R ⊗[A] B) (algebraMap A R t)} := by
    rw [Ideal.map_span, Set.image_singleton]
    congr 2
    rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply A R (R ⊗[A] B)]
  rw [← hIdeal]
  exact Module.Finite.equiv e.toLinearEquiv
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma adic_separated_quotient_isHausdorff {S:Type} [CommRing S] (I:Ideal S) :
    IsHausdorff (I.map (Ideal.Quotient.mk (⨅n:ℕ,I^n))) (S ⧸ (⨅n:ℕ,I^n)) := by
  let J:Ideal S:=⨅n:ℕ,I^n
  let q:S →+* S ⧸ J:=Ideal.Quotient.mk J
  constructor
  intro x hx
  obtain ⟨s,rfl⟩:=Ideal.Quotient.mk_surjective x
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change s∈⨅n:ℕ,I^n
  rw [Ideal.mem_iInf]
  intro n
  have hm:=hx n
  rw [SModEq.sub_mem,sub_zero] at hm
  have hMem:q s∈(I.map q)^n := by
    simpa only [Ideal.smul_top_eq_map,Algebra.algebraMap_self,Ideal.map_id,Submodule.restrictScalars_mem] using hm
  rw [←Ideal.map_pow] at hMem
  have hPre:s∈((I^n).map q).comap q:=hMem
  rw [Ideal.comap_map_of_surjective q (Ideal.Quotient.mk_surjective) (I^n),
    ←RingHom.ker_eq_comap_bot] at hPre
  have hKer:RingHom.ker q=J:=Ideal.mk_ker
  rw [hKer] at hPre
  have hJ:J≤I^n:=iInf_le (fun n:ℕ=>I^n) n
  simpa only [sup_of_le_left hJ] using hPre
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma principal_adic_intersection_saturated {S : Type} [CommRing S]
    (u : S) (hu : IsRegular u) (x : S)
    (hx : u * x ∈ ⨅ n : ℕ, (Ideal.span {u} : Ideal S) ^ n) :
    x ∈ ⨅ n : ℕ, (Ideal.span {u} : Ideal S) ^ n := by
  rw [Ideal.mem_iInf] at hx ⊢
  intro n
  have hn := hx (n + 1)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hn ⊢
  obtain ⟨y, hy⟩ := hn
  refine ⟨y, ?_⟩
  apply hu.left
  calc
    u * x = u ^ (n + 1) * y := hy
    _ = u * (u ^ n * y) := by rw [pow_succ']; ring

lemma principal_adic_separated_quotient_regular {S : Type} [CommRing S]
    (u : S) (hu : IsRegular u) :
    IsRegular (Ideal.Quotient.mk (⨅ n : ℕ, (Ideal.span {u} : Ideal S) ^ n) u) := by
  let J : Ideal S := ⨅ n : ℕ, (Ideal.span {u} : Ideal S) ^ n
  let q : S →+* S ⧸ J := Ideal.Quotient.mk J
  have hinj : Function.Injective (fun x : S ⧸ J => q u * x) := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply principal_adic_intersection_saturated u hu (a - b)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (u * (a - b)) = 0
    simpa only [map_mul, map_sub, mul_sub, sub_eq_zero] using hxy
  refine ⟨hinj, ?_⟩
  intro a b hab
  apply hinj
  change a * q u = b * q u at hab
  simpa only [mul_comm] using hab
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma adic_separated_dvr_torsionFree
    {R S : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [Algebra R S] [Module.IsTorsionFree R S]
    (π : R) (hπ : Irreducible π) :
    Module.IsTorsionFree R
      (S ⧸ (⨅ n : ℕ, (Ideal.span {algebraMap R S π} : Ideal S) ^ n)) := by
  let J : Ideal S := ⨅ n : ℕ, (Ideal.span {algebraMap R S π} : Ideal S) ^ n
  let C := S ⧸ J
  have hRegular : IsRegular (algebraMap R S π) := by
    have hi := smul_right_injective S hπ.ne_zero
    constructor
    · intro a b hab
      apply hi
      simpa only [Algebra.smul_def] using hab
    · intro a b hab
      apply hi
      simpa only [Algebra.smul_def, mul_comm] using hab
  have hq : IsRegular (algebraMap R C π) :=
    principal_adic_separated_quotient_regular _ hRegular
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r x h
  by_cases hr : r = 0
  · exact Or.inl hr
  right
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr hπ
  have hu : IsUnit (algebraMap R C (u : R)) := (Units.isUnit u).map _
  have hPow := IsRegular.pow n hq
  have hMul : IsRegular (algebraMap R C ((u : R) * π ^ n)) := by
    rw [map_mul, map_pow]
    exact hu.isRegular.mul hPow
  apply hMul.left
  simpa only [Algebra.smul_def, mul_zero] using h
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma adic_separated_quotient_finite
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (I : Ideal R) [IsAdicComplete I R]
    [Module.Finite R (S ⧸ I.map (algebraMap R S))] :
    Module.Finite R (S ⧸ (⨅ n : ℕ, (I.map (algebraMap R S)) ^ n)) := by
  let H : Ideal S := I.map (algebraMap R S)
  let J : Ideal S := ⨅ n : ℕ, H ^ n
  let C := S ⧸ J
  let q : S →ₐ[R] C := Ideal.Quotient.mkₐ R J
  let H' : Ideal C := I.map (algebraMap R C)
  have hMap : H.map q.toRingHom = H' := by
    rw [Ideal.map_map]
    congr 1
  letI : IsHausdorff H' C := by
    have hh := adic_separated_quotient_isHausdorff H
    change IsHausdorff (H.map q.toRingHom) C at hh
    rwa [hMap] at hh
  letI : IsHausdorff I C := (IsHausdorff.map_algebraMap_iff (S := C)).mp (inferInstance : IsHausdorff H' C)
  have hLe : H ≤ H'.comap q.toRingHom := by
    rw [← Ideal.map_le_iff_le_comap, hMap]
  let f : S ⧸ H →ₐ[R] C ⧸ H' := Ideal.quotientMapₐ H' q hLe
  have hSurj : Function.Surjective f := Ideal.quotientMap_surjective (H := hLe) Ideal.Quotient.mk_surjective
  letI : Module.Finite R (C ⧸ H') := Module.Finite.of_surjective f.toLinearMap hSurj
  apply Module.Finite.of_isAdicComplete_of_isHausdorff_of_quotient I
  change Module.Finite R (C ⧸ (I • ⊤ : Submodule R C))
  let e := (Submodule.quotEquivOfEq _ _ (Ideal.smul_top_eq_map I)).trans
    (Submodule.Quotient.restrictScalarsEquiv R H')
  exact Module.Finite.equiv e.symm
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma complete_dvr_separated_algebra_finite_flat
    {R S : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [Algebra R S] [Module.IsTorsionFree R S]
    (π : R) (hπ : Irreducible π)
    [IsAdicComplete (Ideal.span {π} : Ideal R) R]
    [Module.Finite R (S ⧸ (Ideal.span {algebraMap R S π} : Ideal S))] :
    Module.Finite R (S ⧸ (⨅ n : ℕ, (Ideal.span {algebraMap R S π} : Ideal S) ^ n)) ∧
    Module.Flat R (S ⧸ (⨅ n : ℕ, (Ideal.span {algebraMap R S π} : Ideal S) ^ n)) := by
  letI := adic_separated_dvr_torsionFree (S := S) π hπ
  have hSpan : (Ideal.span {π} : Ideal R).map (algebraMap R S) =
      Ideal.span {algebraMap R S π} := by rw [Ideal.map_span, Set.image_singleton]
  constructor
  · have hf : Module.Finite R (S ⧸ (Ideal.span {π} : Ideal R).map (algebraMap R S)) := by
      rw [hSpan]
      infer_instance
    letI := hf
    have hh := adic_separated_quotient_finite (S := S) (Ideal.span {π} : Ideal R)
    rw [hSpan] at hh
    exact hh
  · infer_instance
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open scoped TensorProduct
lemma power_series_curve_base_change_finite_flat
    {K B : Type} [Field K] [CommRing B] [IsDomain B] [Algebra K B]
    [Algebra (Polynomial K) B] [IsScalarTower K (Polynomial K) B]
    [Algebra.FiniteType K B] [Module.IsTorsionFree (Polynomial K) B]
    (hdim : ringKrullDim B = 1) :
    let S := (PowerSeries K) ⊗[Polynomial K] B
    let I : Ideal S := Ideal.span {algebraMap (PowerSeries K) S PowerSeries.X}
    Module.Finite (PowerSeries K) (S ⧸ (⨅ n : ℕ, I ^ n)) ∧
      Module.Flat (PowerSeries K) (S ⧸ (⨅ n : ℕ, I ^ n)) := by
  let R := PowerSeries K
  let A := Polynomial K
  let S := R ⊗[A] B
  have ht : algebraMap A B Polynomial.X ≠ 0 := by
    simpa only [map_zero] using
      (FaithfulSMul.algebraMap_injective A B).ne Polynomial.X_ne_zero
  letI : Module.Finite K (B ⧸ (Ideal.span {algebraMap A B Polynomial.X} : Ideal B)) :=
    curve_parameter_special_fiber_finite hdim _ ht
  letI : Module.Finite A (B ⧸ (Ideal.span {algebraMap A B Polynomial.X} : Ideal B)) :=
    Module.Finite.of_restrictScalars_finite K A _
  have hPS : algebraMap A R Polynomial.X = PowerSeries.X := by
    change PowerSeries.map (algebraMap K K) (Polynomial.X : Polynomial K) = PowerSeries.X
    rw [Algebra.algebraMap_self, PowerSeries.map_id]
    exact Polynomial.coe_X
  have hFin := tensor_parameter_special_fiber_finite (A := A) (R := R) (B := B) (Polynomial.X : A)
  rw [hPS] at hFin
  letI := hFin
  letI : Module.Flat A B := inferInstance
  letI : Module.Flat R S := inferInstance
  letI : Module.IsTorsionFree R S := inferInstance
  exact complete_dvr_separated_algebra_finite_flat (S := S) PowerSeries.X PowerSeries.X_irreducible
end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open scoped TensorProduct
lemma power_series_curve_point
    {K B : Type} [Field K] [CommRing B] [Algebra K B]
    [Algebra (Polynomial K) B] [IsScalarTower K (Polynomial K) B]
    (point : B →ₐ[K] K)
    (hPoint : point (algebraMap (Polynomial K) B Polynomial.X) = 0) :
    ∃ φ : (PowerSeries K ⊗[Polynomial K] B) →+* K,
      (∀ r : PowerSeries K, φ (algebraMap (PowerSeries K) _ r) = r.constantCoeff) ∧
      (∀ b : B, φ (1 ⊗ₜ[Polynomial K] b) = point b) := by
  let A := Polynomial K
  let R := PowerSeries K
  letI : Algebra A K := (Polynomial.evalRingHom (0 : K)).toAlgebra
  letI : Algebra A A := Algebra.id A
  letI : Module A R := Algebra.toModule
  letI : Module A B := Algebra.toModule
  let f : R →ₐ[A] K :=
    { PowerSeries.constantCoeff with
      commutes' := by
        intro p
        change PowerSeries.constantCoeff (algebraMap A R p) = p.eval 0
        rw [PowerSeries.algebraMap_apply']
        change PowerSeries.constantCoeff (PowerSeries.map (RingHom.id K) p) = p.eval 0
        rw [PowerSeries.map_id]
        exact (Polynomial.constantCoeff_coe p).trans (Polynomial.coeff_zero_eq_eval_zero p) }
  let g : B →ₐ[A] K :=
    { point.toRingHom with
      commutes' := by
        intro p
        change point (algebraMap A B p) = p.eval 0
        have hComp : point.toRingHom.comp (algebraMap A B) = Polynomial.evalRingHom (0 : K) := by
          apply Polynomial.ringHom_ext
          · intro c
            simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_C]
            rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K A B]
            exact point.commutes c
          · simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_X]
            exact hPoint
        exact RingHom.congr_fun hComp p }
  letI : IsScalarTower A A R := by
    constructor
    intro a b r
    change algebraMap A R (a * b) * r = algebraMap A R a * (algebraMap A R b * r)
    rw [map_mul, mul_assoc]
  let φ : (R ⊗[A] B) →ₐ[A] K := Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
  refine ⟨φ.toRingHom, ?_, ?_⟩
  · intro r
    change f r * g 1 = _
    rw [map_one, mul_one]
    rfl
  · intro b
    change f 1 * g b = _
    rw [map_one, one_mul]
    rfl
end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma curve_residue_lift_injective
    {B O K : Type} [CommRing B] [IsDomain B] [CommRing O] [IsDomain O]
    [Field K] (hdim : ringKrullDim B = 1)
    (f : B →+* O) (res : O →+* K) (t : B)
    (ht : res (f t) = 0) (hnt : f t ≠ 0) : Function.Injective f := by
  apply (RingHom.injective_iff_ker_eq_bot f).mpr
  by_contra hn
  have hdim1 : Ring.KrullDimLE 1 B := Ring.krullDimLE_iff.mpr hdim.le
  have hkPrime : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  have hkMax : (RingHom.ker f).IsMaximal :=
    Ring.krullDimLE_one_iff_of_isPrime_bot.mp hdim1 _ hn hkPrime
  have hle : RingHom.ker f ≤ RingHom.ker (res.comp f) := by
    intro b hb
    rw [RingHom.mem_ker] at hb ⊢
    simp only [RingHom.comp_apply, hb, map_zero]
  have hProper : RingHom.ker (res.comp f) ≠ ⊤ := RingHom.ker_ne_top _
  have hEq : RingHom.ker f = RingHom.ker (res.comp f) :=
    hkMax.eq_of_le hProper hle
  apply hnt
  rw [← RingHom.mem_ker, hEq, RingHom.mem_ker]
  exact ht
end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open scoped LaurentSeries RatFunc
namespace APSCounting893.Main.LaurentValuationData
lemma parameter_order {K : Type} [Field K] (D : LaurentValuationData K) :
    D.valuation D.parameter.val=1 := by
  change D.valuation (algebraMap (LaurentSeries K) (AlgebraicLaurentField K)
    (HahnSeries.single (1 : ℤ) (1 : K)))=1
  rw [D.base_order,HahnSeries.orderTop_single one_ne_zero,WithTop.map_coe]
  norm_num
@[simp] lemma residue_parameter {K : Type} [Field K] (D : LaurentValuationData K) :
    D.residue D.parameter=0 := by
  apply (D.residue_positive D.parameter).mpr
  rw [parameter_order]
  norm_num
lemma polynomial_map_residue {K : Type} [Field K] (D : LaurentValuationData K) (p : Polynomial K) :
    D.residue (D.polynomialMap p)=p.eval 0 := by
  have he : D.residue.comp D.polynomialMap=Polynomial.evalRingHom (0 : K) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [polynomialMap]
    · simp [polynomialMap]
  exact RingHom.congr_fun he p
lemma polynomial_to_laurent_constant {K : Type} [Field K] (c : K) :
    algebraMap (Polynomial K) (LaurentSeries K) (Polynomial.C c)=HahnSeries.C c := by
  change algebraMap (Polynomial K) (LaurentSeries K) (algebraMap K (Polynomial K) c)=_
  rw [HahnSeries.algebraMap_apply',
    ←IsScalarTower.algebraMap_apply K (Polynomial K) (PowerSeries K)]
  simp only [HahnSeries.algebraMap_apply',PowerSeries.algebraMap_apply,
    Algebra.algebraMap_self,RingHom.id_apply,HahnSeries.ofPowerSeries_C]
lemma polynomial_to_laurent_X {K : Type} [Field K] :
    algebraMap (Polynomial K) (LaurentSeries K) Polynomial.X=HahnSeries.single (1 : ℤ) (1 : K) := by
  rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K)]
  exact RatFunc.coe_X
lemma polynomial_map_underlying {K : Type} [Field K] (D : LaurentValuationData K) :
    D.ring.subtype.comp D.polynomialMap=
      (algebraMap (LaurentSeries K) (AlgebraicLaurentField K)).comp
        (algebraMap (Polynomial K) (LaurentSeries K)) := by
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply,polynomialMap,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
      coefficient_val,polynomial_to_laurent_constant]
    rfl
  · simp only [RingHom.comp_apply,polynomialMap,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,
      polynomial_to_laurent_X]
    rfl
lemma polynomial_map_injective {K : Type} [Field K] (D : LaurentValuationData K) :
    Function.Injective D.polynomialMap := by
  have hBase : Function.Injective (algebraMap (Polynomial K) (LaurentSeries K)) := by
    have he : algebraMap (Polynomial K) (LaurentSeries K)=
        (algebraMap (RatFunc K) (LaurentSeries K)).comp (algebraMap (Polynomial K) (RatFunc K)) := by
      apply RingHom.ext
      intro p
      exact IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K) p
    rw [he]
    exact (algebraMap (RatFunc K) (LaurentSeries K)).injective.comp
      (IsFractionRing.injective (Polynomial K) (RatFunc K))
  have h := (algebraMap (LaurentSeries K) (AlgebraicLaurentField K)).injective.comp hBase
  have hComp : Function.Injective (D.ring.subtype.comp D.polynomialMap) := by
    rw [polynomial_map_underlying]
    exact h
  exact fun x y hxy => hComp (congrArg D.ring.subtype hxy)
end APSCounting893.Main.LaurentValuationData
end Component_10

section Component_11
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open scoped TensorProduct
lemma power_series_curve_valuation_lift
    {K B : Type} [Field K] [IsAlgClosed K] (D : LaurentValuationData K)
    [CommRing B] [IsDomain B] [Algebra K B]
    [Algebra (Polynomial K) B] [IsScalarTower K (Polynomial K) B]
    [Algebra.FiniteType K B] [Module.IsTorsionFree (Polynomial K) B]
    (hdim : ringKrullDim B = 1) (point : B →ₐ[K] K)
    (hPoint : point (algebraMap (Polynomial K) B Polynomial.X) = 0) :
    ∃ f : B →+* D.ring, Function.Injective f ∧
      f.comp (algebraMap (Polynomial K) B) = D.polynomialMap ∧
      D.residue.comp f = point.toRingHom := by
  let A := Polynomial K
  let R := PowerSeries K
  let S := R ⊗[A] B
  let I : Ideal S := Ideal.span {algebraMap R S PowerSeries.X}
  let J : Ideal S := ⨅ n : ℕ, I ^ n
  let C := S ⧸ J
  let q : S →+* C := Ideal.Quotient.mk J
  obtain ⟨hFinite, hFlat⟩ := power_series_curve_base_change_finite_flat (K := K) (B := B) hdim
  letI : Module.Finite R C := hFinite
  letI : Module.Flat R C := hFlat
  obtain ⟨φS, hφR, hφB⟩ := power_series_curve_point (K := K) (B := B) point hPoint
  have hIKer : I ≤ RingHom.ker φS := by
    apply Ideal.span_le.mpr
    rw [Set.singleton_subset_iff]
    change φS (algebraMap R S PowerSeries.X) = 0
    rw [hφR]
    exact PowerSeries.constantCoeff_X
  have hJKer : J ≤ RingHom.ker φS := by
    have hJI : J ≤ I := by
      have h := iInf_le (fun n : ℕ => I ^ n) 1
      rw [Submodule.pow_one] at h
      exact h
    exact hJI.trans hIKer
  let φC : C →+* K := Ideal.Quotient.lift J φS hJKer
  obtain ⟨ι, hιInj, hιUnderlying, hιRes, hιC, hιX⟩ := power_series_laurent_residue_embedding K D
  letI : Algebra R D.ring := ι.toAlgebra
  have hComp : φC.comp (algebraMap R C) = D.residue.comp (algebraMap R D.ring) := by
    apply RingHom.ext
    intro r
    change φS (algebraMap R S r) = D.residue (ι r)
    rw [hφR, hιRes]
  obtain ⟨χ, hχ, hResχ⟩ :=
    ValuationSubring.exists_ringHom_comp_eq_of_moduleFinite_of_flat (R := R) (B := C) D.ring D.residue
      D.residue_surjective φC hComp
  let incl : B →ₐ[A] S := Algebra.TensorProduct.includeRight
  let f : B →+* D.ring := χ.comp (q.comp incl.toRingHom)
  have hPS (p : A) : algebraMap A R p = (p : PowerSeries K) := by
    change PowerSeries.map (algebraMap K K) p = (p : PowerSeries K)
    rw [Algebra.algebraMap_self, PowerSeries.map_id]
    rfl
  have hBase (p : A) : f (algebraMap A B p) = ι (p : PowerSeries K) := by
    change χ (q (incl (algebraMap A B p))) = _
    rw [incl.commutes, IsScalarTower.algebraMap_apply A R S, hPS]
    exact RingHom.congr_fun hχ (p : PowerSeries K)
  have hParam : f (algebraMap A B Polynomial.X) = D.parameter := by
    rw [hBase, Polynomial.coe_X, hιX]
  have hRes : D.residue.comp f = point.toRingHom := by
    apply RingHom.ext
    intro b
    change D.residue (χ (q (incl b))) = point b
    rw [← RingHom.comp_apply D.residue χ, hResχ]
    exact hφB b
  refine ⟨f, ?_, ?_, hRes⟩
  · apply curve_residue_lift_injective hdim f D.residue (algebraMap A B Polynomial.X)
    · rw [← RingHom.comp_apply, hRes]
      exact hPoint
    · rw [hParam]
      intro h
      have hh := congrArg D.valuation (congrArg Subtype.val h)
      change D.valuation D.parameter.val = D.valuation 0 at hh
      rw [D.parameter_order, D.valuation.map_zero] at hh
      norm_num at hh
  · apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, LaurentValuationData.polynomialMap,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      change f (algebraMap A B (Polynomial.C c)) = D.coefficient c
      rw [hBase, Polynomial.coe_C]
      exact RingHom.congr_fun hιC c
    · simp only [RingHom.comp_apply, LaurentValuationData.polynomialMap,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      change f (algebraMap A B Polynomial.X) = D.parameter
      exact hParam
end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma curve_two_points_parameter_transcendental
    {K B : Type} [Field K] [IsAlgClosed K] [CommRing B] [IsDomain B] [Algebra K B]
    (ψ ψ' : B →ₐ[K] K) (t : B) (hzero : ψ t = 0) (hne : ψ' t ≠ 0) :
    Transcendental K t := by
  intro h
  have hi : IsIntegral K t := h.isIntegral
  let p := minpoly K t
  have hmonic : p.leadingCoeff = 1 := minpoly.monic hi
  have hdeg : p.degree = 1 := IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hi)
  have hroot : Polynomial.aeval t p = 0 := minpoly.aeval K t
  rw [Polynomial.eq_X_add_C_of_degree_eq_one hdeg, hmonic, Polynomial.C_1, one_mul,
    Polynomial.aeval_add, Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at hroot
  let c : K := -p.coeff 0
  have hc : algebraMap K B c = t := by
    rw [map_neg]
    exact hroot.symm
  have hc0 : c = 0 := by
    have hh := congrArg ψ hc
    rw [ψ.commutes, hzero] at hh
    exact hh
  apply hne
  rw [← hc, ψ'.commutes, hc0, map_zero]
end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma curve_prescribed_laurent_arc
    {K B : Type} [Field K] [IsAlgClosed K] (D : LaurentValuationData K)
    [CommRing B] [IsDomain B] [Algebra K B] [Algebra.FiniteType K B]
    (hdim : ringKrullDim B = 1) (ψ ψ' : B →ₐ[K] K)
    (t : B) (hzero : ψ t = 0) (hne : ψ' t ≠ 0) :
    ∃ f : B →+* D.ring, Function.Injective f ∧
      (∀ c : K, f (algebraMap K B c) = D.coefficient c) ∧
      f t = D.parameter ∧ D.residue.comp f = ψ.toRingHom := by
  have ht : Transcendental K t := curve_two_points_parameter_transcendental ψ ψ' t hzero hne
  let g : Polynomial K →ₐ[K] B := Polynomial.aeval t
  have hg : Function.Injective g := transcendental_iff_injective.mp ht
  letI : Algebra (Polynomial K) B := g.toRingHom.toAlgebra
  letI : Module.IsTorsionFree (Polynomial K) B :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hg
  letI : IsScalarTower K (Polynomial K) B :=
    IsScalarTower.of_algebraMap_eq (fun c => (g.commutes c).symm)
  obtain ⟨f, hf, hComp, hRes⟩ := power_series_curve_valuation_lift D hdim ψ (by
    change ψ (Polynomial.aeval t Polynomial.X) = 0
    rw [Polynomial.aeval_X]
    exact hzero)
  refine ⟨f, hf, ?_, ?_, hRes⟩
  · intro c
    have h := RingHom.congr_fun hComp (Polynomial.C c)
    simp only [RingHom.comp_apply, LaurentValuationData.polynomialMap,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C] at h
    rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K (Polynomial K) B] at h
    exact h
  · have h := RingHom.congr_fun hComp Polynomial.X
    simp only [RingHom.comp_apply, LaurentValuationData.polynomialMap,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] at h
    change f (Polynomial.aeval t Polynomial.X) = D.parameter at h
    simpa only [Polynomial.aeval_X] using h
end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma two_point_algebraic_laurent_arc_proof
    (K A : Type) [Field K] [IsAlgClosed K] (D : LaurentValuationData K)
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    (ψ ψ' : A →ₐ[K] K) (t : A) (hzero : ψ t = 0) (hne : ψ' t ≠ 0) :
    ∃ f : A →+* D.ring,
      (∀ c : K, f (algebraMap K A c) = D.coefficient c) ∧
      f t = D.parameter ∧ D.residue.comp f = ψ.toRingHom := by
  let m := RingHom.ker ψ.toRingHom
  let m' := RingHom.ker ψ'.toRingHom
  have hSurj (χ : A →ₐ[K] K) : Function.Surjective χ := by
    intro c
    exact ⟨algebraMap K A c, χ.commutes c⟩
  letI : m.IsMaximal := RingHom.ker_isMaximal_of_surjective _ (hSurj ψ)
  letI : m'.IsMaximal := RingHom.ker_isMaximal_of_surjective _ (hSurj ψ')
  have ht : t ≠ 0 := fun hz => hne (by rw [hz, map_zero])
  have htm : Ideal.span ({t} : Set A) ≤ m := Ideal.span_le.mpr (by
    intro a ha
    rcases Set.mem_singleton_iff.mp ha with rfl
    exact hzero)
  have hheight : (1 : ℕ∞) ≤ m.height :=
    (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_iff_ne_zero.mpr ht)).trans (Ideal.height_mono htm)
  have hdim : 1 ≤ ringKrullDim A :=
    (show (1 : WithBot ℕ∞) ≤ (m.height : WithBot ℕ∞) by exact_mod_cast hheight).trans
      Ideal.height_le_ringKrullDim_of_isPrime
  obtain ⟨P, hP, hPm, hPm', hdimP⟩ :=
    Ideal.exists_isPrime_le_and_le_and_ringKrullDim_quotient_eq_one K hdim m m'
  letI : P.IsPrime := hP
  let q := Ideal.Quotient.mkₐ K P
  let φ : A ⧸ P →ₐ[K] K := Ideal.Quotient.liftₐ P ψ hPm
  let φ' : A ⧸ P →ₐ[K] K := Ideal.Quotient.liftₐ P ψ' hPm'
  obtain ⟨σ, hσInj, hσC, hσT, hσRes⟩ := curve_prescribed_laurent_arc D hdimP φ φ' (q t) hzero hne
  refine ⟨σ.comp q.toRingHom, ?_, hσT, ?_⟩
  · intro c
    change σ (q (algebraMap K A c)) = D.coefficient c
    rw [q.commutes]
    exact hσC c
  · apply RingHom.ext
    intro a
    exact RingHom.congr_fun hσRes (q a)
end APSCounting893.Main
end Component_14

section Component_15

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma evaluation_substitution {K : Type} [Field K] {n m : ℕ}
    (F : PolynomialMap K n m) (p : Polynomials K m) (x : Affine K n) :
    eval x (eval₂Hom MvPolynomial.C F p) = eval (evaluate F x) p := by
  have heq : (eval x).comp (eval₂Hom MvPolynomial.C F) = eval (evaluate F x) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; simp [evaluate]
  exact RingHom.congr_fun heq p

lemma image_vanishingIdeal_eq_kernel {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) :
    vanishingIdeal K (Set.range (evaluate F)) = RingHom.ker (eval₂Hom MvPolynomial.C F) := by
  ext p
  constructor
  · intro hp
    rw [RingHom.mem_ker]
    apply MvPolynomial.funext
    intro x
    rw [evaluation_substitution]
    simpa only [map_zero, aeval_def, Algebra.algebraMap_self, eval₂_id] using
      hp (evaluate F x) (Set.mem_range_self x)
  · intro hp y hy
    obtain ⟨x, rfl⟩ := hy
    rw [RingHom.mem_ker] at hp
    rw [aeval_def, Algebra.algebraMap_self, eval₂_id, ← evaluation_substitution, hp, map_zero]

lemma hasAPS_iff_annihilator {n m : ℕ} (F : PolynomialMap ℂ n m) :
    hasAPS F ↔ ∀ p ∈ annihilator F, eval (0 : Affine ℂ m) p = 0 := by
  unfold hasAPS imageClosure RSCapacity.zClosure
  rw [image_vanishingIdeal_eq_kernel]
  rfl

lemma isAlgSet_zeroLocus {K : Type} [Field K] {n : ℕ}
    (I : Ideal (Polynomials K n)) : RSCapacity.IsAlgSet (zeroLocus K I) := by
  refine ⟨I, ?_⟩
  ext x
  simp only [mem_zeroLocus_iff, RSCapacity.zeroSet, Set.mem_setOf_eq,
    aeval_def, Algebra.algebraMap_self, eval₂_id, SetLike.mem_coe]

lemma isAlgSet_eq_zeroLocus {K : Type} [Field K] {n : ℕ}
    {X : Set (Affine K n)} (hX : RSCapacity.IsAlgSet X) :
    X = zeroLocus K (vanishingIdeal K X) := by
  apply Set.Subset.antisymm (zeroLocus_vanishingIdeal_le X)
  obtain ⟨S, rfl⟩ := hX
  intro x hx p hp
  have hv : p ∈ vanishingIdeal K (RSCapacity.zeroSet S) := by
    intro y hy
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hy p hp
  simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hx p hv

lemma irreducibleAffine_ideal_prime {K : Type} [Field K] {n : ℕ}
    {X : Set (Affine K n)} (hX : IrreducibleAffine X) :
    (vanishingIdeal K X).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    obtain ⟨x, hx⟩ := hX.1
    have hone : (1 : Polynomials K n) ∈ vanishingIdeal K X := by rw [htop]; trivial
    have := hone x hx
    simpa using this
  · intro p q hpq
    let A := RSCapacity.zeroSet ({p} : Set (Polynomials K n))
    let B := RSCapacity.zeroSet ({q} : Set (Polynomials K n))
    have hAB : X ⊆ A ∪ B := by
      intro x hx
      have hprod : eval x p * eval x q = 0 := by
        simpa only [map_mul, aeval_def, Algebra.algebraMap_self, eval₂_id] using hpq x hx
      rcases mul_eq_zero.mp hprod with hp | hq
      · left; simpa [A, RSCapacity.zeroSet] using hp
      · right; simpa [B, RSCapacity.zeroSet] using hq
    rcases hX.2.2 A B ⟨{p}, rfl⟩ ⟨{q}, rfl⟩ hAB with hA | hB
    · left
      intro x hx
      simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using (hA hx) p (Set.mem_singleton p)
    · right
      intro x hx
      simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using (hB hx) q (Set.mem_singleton q)

lemma prime_ideal_irreducibleAffine {K : Type} [Field K] {n : ℕ}
    {X : Set (Affine K n)} (hne : X.Nonempty) (hclosed : RSCapacity.IsAlgSet X)
    (hprime : (vanishingIdeal K X).IsPrime) : IrreducibleAffine X := by
  classical
  refine ⟨hne, hclosed, ?_⟩
  intro A B hA hB hAB
  by_cases hXA : X ⊆ A
  · exact Or.inl hXA
  by_cases hXB : X ⊆ B
  · exact Or.inr hXB
  obtain ⟨x, hx, hxA⟩ := Set.not_subset.mp hXA
  obtain ⟨y, hy, hyB⟩ := Set.not_subset.mp hXB
  rw [isAlgSet_eq_zeroLocus hA] at hxA
  rw [isAlgSet_eq_zeroLocus hB] at hyB
  simp only [mem_zeroLocus_iff, not_forall, exists_prop] at hxA hyB
  obtain ⟨p, hpA, hpx⟩ := hxA
  obtain ⟨q, hqB, hqy⟩ := hyB
  have hpq : p * q ∈ vanishingIdeal K X := by
    intro z hz
    rcases hAB hz with hzA | hzB
    · simp only [map_mul, hpA z hzA, zero_mul]
    · simp only [map_mul, hqB z hzB, mul_zero]
  rcases hprime.mem_or_mem hpq with hpX | hqX
  · exact (hpx (hpX x hx)).elim
  · exact (hqy (hqX y hy)).elim

lemma vanishingIdeal_zClosure {K : Type} [Field K] {n : ℕ} (X : Set (Affine K n)) :
    vanishingIdeal K (RSCapacity.zClosure X) = vanishingIdeal K X := by
  apply le_antisymm
  · exact vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le X)
  · intro p hp x hx
    exact hx p hp

lemma irreducibleAffine_imageClosure {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) : IrreducibleAffine (imageClosure F) := by
  apply prime_ideal_irreducibleAffine
  · exact ⟨evaluate F 0, zeroLocus_vanishingIdeal_le _ (Set.mem_range_self 0)⟩
  · exact isAlgSet_zeroLocus _
  · unfold imageClosure
    rw [vanishingIdeal_zClosure, image_vanishingIdeal_eq_kernel]
    exact RingHom.ker_isPrime _

noncomputable def coordinatePullback {K : Type} [Field K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m) :
    Polynomials K m →+* CoordinateRing X :=
  (Ideal.Quotient.mk (vanishingIdeal K X)).comp (eval₂Hom MvPolynomial.C F)

noncomputable def coordinatePullbackAlgebra {K : Type} [Field K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m) :
    Algebra (Polynomials K m) (CoordinateRing X) := (coordinatePullback X F).toAlgebra

lemma finiteMorphism_module_finite {K : Type} [Field K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m) (hfinite : FiniteMorphism X F) :
    letI : Algebra (Polynomials K m) (CoordinateRing X) := coordinatePullbackAlgebra X F
    Module.Finite (Polynomials K m) (CoordinateRing X) := by
  classical
  letI : Algebra (Polynomials K m) (CoordinateRing X) := coordinatePullbackAlgebra X F
  have halg : algebraMap (Polynomials K m) (CoordinateRing X) = coordinatePullback X F := rfl
  obtain ⟨s, generators, hgen⟩ := hfinite
  let g : Fin s → CoordinateRing X := fun i => Ideal.Quotient.mk _ (generators i)
  rw [Module.finite_def, Submodule.fg_def]
  refine ⟨Set.range g, Set.finite_range g, ?_⟩
  rw [Submodule.eq_top_iff']
  intro b
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨coefficients, hcoeff⟩ := hgen p
  have hz : p - ∑ i : Fin s, (eval₂Hom MvPolynomial.C F (coefficients i)) * generators i ∈
      vanishingIdeal K X := by
    intro x hx
    simp only [aeval_def, Algebra.algebraMap_self, eval₂_id, map_sub, map_sum, map_mul,
      evaluation_substitution, sub_eq_zero]
    exact hcoeff x hx
  have heq : Ideal.Quotient.mk (vanishingIdeal K X) p =
      ∑ i : Fin s, coefficients i • g i := by
    apply sub_eq_zero.mp
    have h := (Ideal.Quotient.eq_zero_iff_mem).mpr hz
    simpa only [map_sub, map_sum, map_mul, Algebra.smul_def,
      halg, coordinatePullback, RingHom.comp_apply, g] using h
  rw [heq]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

lemma coordinatePullback_injective_of_dominant {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m)
    (hdom : RSCapacity.zClosure (evaluate F '' X) = Set.univ) :
    Function.Injective (coordinatePullback X F) := by
  rw [RingHom.injective_iff_ker_eq_bot]
  apply le_antisymm ?_ bot_le
  intro p hp
  have hz : eval₂Hom MvPolynomial.C F p ∈ vanishingIdeal K X :=
    Ideal.Quotient.eq_zero_iff_mem.mp hp
  have hpI : p ∈ vanishingIdeal K (evaluate F '' X) := by
    rintro y ⟨x, hx, rfl⟩
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id, evaluation_substitution] using hz x hx
  rw [Ideal.mem_bot]
  apply MvPolynomial.funext
  intro y
  have hy : y ∈ RSCapacity.zClosure (evaluate F '' X) := by rw [hdom]; trivial
  simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id, map_zero] using hy p hpI

noncomputable def hahnValuationRing : ValuationSubring PuiseuxAmbient :=
  (AddValuation.toValuation (HahnSeries.addVal ℚ ℂ)).valuationSubring

lemma constant_in_hahnValuationRing (c : ℂ) : HahnSeries.C c ∈ hahnValuationRing := by
  change 0 ≤ (HahnSeries.single (0 : ℚ) c).orderTop
  exact HahnSeries.orderTop_single_le

lemma positive_series_relation {m : ℕ} (p : Polynomials ℂ m)
    (y : Affine PuiseuxAmbient m) (hy : ∀ i, 0 < (y i).orderTop)
    (hrel : MvPolynomial.eval₂ HahnSeries.C y p = 0) :
    eval (0 : Affine ℂ m) p = 0 := by
  classical
  let V := hahnValuationRing
  let c0 : ℂ →+* V :=
    { toFun := fun c => ⟨HahnSeries.C c, constant_in_hahnValuationRing c⟩
      map_zero' := Subtype.ext (HahnSeries.C.map_zero)
      map_one' := Subtype.ext (HahnSeries.C.map_one)
      map_add' := fun a b => Subtype.ext (HahnSeries.C.map_add a b)
      map_mul' := fun a b => Subtype.ext (HahnSeries.C.map_mul a b) }
  let z : Fin m → V := fun i => ⟨y i, le_of_lt (hy i)⟩
  have hz : MvPolynomial.eval₂ c0 z p = 0 := by
    apply Subtype.val_injective
    change V.subtype (MvPolynomial.eval₂ c0 z p) = 0
    rw [MvPolynomial.hom_eval₂]
    exact hrel
  let res := IsLocalRing.residue V
  have hzi (i : Fin m) : res (z i) = 0 := by
    apply (IsLocalRing.residue_eq_zero_iff _).mpr
    apply (Valuation.mem_maximalIdeal_iff (v := AddValuation.toValuation (HahnSeries.addVal ℚ ℂ))).mpr
    exact hy i
  let phi : ℂ →+* IsLocalRing.ResidueField V := res.comp c0
  have heq : MvPolynomial.eval₂ phi (fun _ : Fin m => 0) p = 0 := by
    have h := congrArg res hz
    rw [MvPolynomial.hom_eval₂] at h
    simpa only [hzi, map_zero] using h
  apply phi.injective
  rw [map_zero]
  have hmap : phi (eval (0 : Affine ℂ m) p) = MvPolynomial.eval₂ phi (fun _ : Fin m => 0) p := by
    simpa only [RingHom.comp_id, Pi.zero_apply, map_zero, eval₂_id] using
      (MvPolynomial.hom_eval₂ p (RingHom.id ℂ) phi (0 : Affine ℂ m))
  exact hmap.trans heq

lemma approximateVanishing_implies_hasAPS {n m : ℕ} (F : PolynomialMap ℂ n m)
    (hF : (approximateVanishing F).Nonempty) : hasAPS F := by
  rw [hasAPS_iff_annihilator]
  obtain ⟨x, hx⟩ := hF
  intro p hp
  apply positive_series_relation p (fun j => MvPolynomial.eval₂ HahnSeries.C x (F j)) hx.2
  have heq : (MvPolynomial.eval₂Hom HahnSeries.C x).comp (MvPolynomial.eval₂Hom MvPolynomial.C F) =
      MvPolynomial.eval₂Hom HahnSeries.C (fun j => MvPolynomial.eval₂ HahnSeries.C x (F j)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro j; simp
  have hp0 : MvPolynomial.eval₂Hom MvPolynomial.C F p = 0 := hp
  have h := RingHom.congr_fun heq p
  rw [RingHom.comp_apply, hp0, map_zero] at h
  exact h.symm

end APSCounting893.Main
end Component_15

section Component_16

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open MvPolynomial
namespace APSCounting893.Main

lemma zeroLocus_prime_nonempty {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    (I : Ideal (Polynomials K n)) (hI : I.IsPrime) : (zeroLocus K I).Nonempty := by
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI.ne_top
  obtain ⟨x, hMx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal K hM
  refine ⟨x, ?_⟩
  intro p hp
  have hpM := hIM hp
  rw [hMx] at hpM
  exact hpM x (Set.mem_singleton x)

lemma irreducibleAffine_zeroLocus_prime {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    (I : Ideal (Polynomials K n)) (hI : I.IsPrime) : IrreducibleAffine (zeroLocus K I) := by
  letI : I.IsPrime := hI
  apply prime_ideal_irreducibleAffine (zeroLocus_prime_nonempty I hI) (isAlgSet_zeroLocus I)
  rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
  exact hI

lemma affineComponent_ideal_minimal {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    {C W : Set (Affine K n)} (hC : RSCapacity.IsAlgSet C) (hW : AffineComponent C W) :
    (vanishingIdeal K C).IsMinimalPrime (vanishingIdeal K W) := by
  refine ⟨⟨irreducibleAffine_ideal_prime hW.1, vanishingIdeal_anti_mono hW.2.1⟩, ?_⟩
  intro Q hQ hQW
  letI : Q.IsPrime := hQ.1
  have hWQ : W ⊆ zeroLocus K Q := by
    rw [isAlgSet_eq_zeroLocus hW.1.2.1]
    exact zeroLocus_anti_mono hQW
  have hQC : zeroLocus K Q ⊆ C := by
    rw [isAlgSet_eq_zeroLocus hC]
    exact zeroLocus_anti_mono hQ.2
  have heq := hW.2.2 (zeroLocus K Q) (irreducibleAffine_zeroLocus_prime Q hQ.1) hWQ hQC
  rw [← heq, MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]

lemma affineComponent_of_minimal {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    {C : Set (Affine K n)} (hC : RSCapacity.IsAlgSet C)
    (Q : Ideal (Polynomials K n)) (hQ : (vanishingIdeal K C).IsMinimalPrime Q) :
    AffineComponent C (zeroLocus K Q) := by
  letI : Q.IsPrime := hQ.isPrime
  refine ⟨irreducibleAffine_zeroLocus_prime Q hQ.isPrime, ?_, ?_⟩
  · rw [isAlgSet_eq_zeroLocus hC]
    exact zeroLocus_anti_mono hQ.le
  · intro W hW hQW hWC
    have hIWQ : vanishingIdeal K W ≤ Q := by
      rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) Q]
      exact vanishingIdeal_anti_mono hQW
    have hQI : Q ≤ vanishingIdeal K W := hQ.2
      ⟨irreducibleAffine_ideal_prime hW, vanishingIdeal_anti_mono hWC⟩ hIWQ
    rw [isAlgSet_eq_zeroLocus hW.2.1, hIWQ.antisymm hQI]

lemma exists_affineComponent_mem {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    {C : Set (Affine K n)} (hC : RSCapacity.IsAlgSet C) {x : Affine K n} (hx : x ∈ C) :
    ∃ W, AffineComponent C W ∧ x ∈ W := by
  have hI : vanishingIdeal K C ≤ vanishingIdeal K ({x} : Set (Affine K n)) :=
    vanishingIdeal_anti_mono (Set.singleton_subset_iff.mpr hx)
  obtain ⟨Q, hQ, hQx⟩ := Ideal.exists_minimalPrimes_le hI
  exact ⟨zeroLocus K Q, affineComponent_of_minimal hC Q hQ,
    fun p hp => hQx hp x (Set.mem_singleton x)⟩

lemma isAlgSet_inter {K : Type} [Field K] {n : ℕ} {A B : Set (Affine K n)}
    (hA : RSCapacity.IsAlgSet A) (hB : RSCapacity.IsAlgSet B) : RSCapacity.IsAlgSet (A ∩ B) := by
  obtain ⟨S, rfl⟩ := hA
  obtain ⟨T, rfl⟩ := hB
  refine ⟨S ∪ T, ?_⟩
  ext x
  simp only [RSCapacity.zeroSet, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_union]
  aesop

lemma isAlgSet_preimage_evaluate {K : Type} [Field K] {n m : ℕ}
    (F : PolynomialMap K n m) {A : Set (Affine K m)} (hA : RSCapacity.IsAlgSet A) :
    RSCapacity.IsAlgSet (evaluate F ⁻¹' A) := by
  obtain ⟨S, rfl⟩ := hA
  refine ⟨(eval₂Hom MvPolynomial.C F) '' S, ?_⟩
  ext x
  simp only [Set.mem_preimage, RSCapacity.zeroSet, Set.mem_setOf_eq, Set.forall_mem_image, evaluation_substitution]

lemma isAlgSet_affineLine {K : Type} [Field K] {d : ℕ}
    (base direction : Affine K d) (hdir : direction ≠ 0) : RSCapacity.IsAlgSet (affineLine base direction) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, direction i ≠ 0 := by
    by_contra h
    push Not at h
    exact hdir (funext h)
  let p : Fin d → Polynomials K d := fun j =>
    MvPolynomial.C (direction i) * (MvPolynomial.X j - MvPolynomial.C (base j)) -
      MvPolynomial.C (direction j) * (MvPolynomial.X i - MvPolynomial.C (base i))
  refine ⟨Set.range p, ?_⟩
  apply Set.Subset.antisymm
  · rintro x ⟨t, rfl⟩ q ⟨j, rfl⟩
    simp only [p, map_sub, map_mul, eval_C, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · intro x hx
    have hj (j : Fin d) : direction i * (x j - base j) - direction j * (x i - base i) = 0 := by
      simpa [p] using hx (p j) (Set.mem_range_self j)
    refine ⟨(x i - base i) / direction i, ?_⟩
    funext j
    have he : x j - base j = direction j * (x i - base i) / direction i :=
      (eq_div_iff hi).mpr (by simpa only [mul_comm] using sub_eq_zero.mp (hj j))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -he

lemma irreducibleAffine_affineLine {K : Type} [Field K] [Infinite K] {d : ℕ}
    (base direction : Affine K d) (hdir : direction ≠ 0) : IrreducibleAffine (affineLine base direction) := by
  let F : PolynomialMap K 1 d := fun j => MvPolynomial.C (base j) +
    MvPolynomial.C (direction j) * MvPolynomial.X 0
  have hrange : Set.range (evaluate F) = affineLine base direction := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨x 0, ?_⟩
      funext j
      simp [evaluate, F, mul_comm]
    · rintro ⟨t, rfl⟩
      refine ⟨fun _ => t, ?_⟩
      funext j
      simp [evaluate, F, mul_comm]
  have hcl : imageClosure F = affineLine base direction := by
    unfold imageClosure RSCapacity.zClosure
    rw [hrange, ← isAlgSet_eq_zeroLocus (isAlgSet_affineLine base direction hdir)]
  exact hcl ▸ irreducibleAffine_imageClosure F

lemma finiteMorphism_restrict {K : Type} [Field K] {n m : ℕ}
    {X W : Set (Affine K n)} (F : PolynomialMap K n m) (hfinite : FiniteMorphism X F)
    (hWX : W ⊆ X) : FiniteMorphism W F := by
  obtain ⟨s, g, hg⟩ := hfinite
  refine ⟨s, g, ?_⟩
  intro p
  obtain ⟨c, hc⟩ := hg p
  exact ⟨c, fun x hx => hc x (hWX hx)⟩

lemma finiteMorphism_image {K : Type} [Field K] [IsAlgClosed K] {n m : ℕ}
    (W : Set (Affine K n)) (hclosed : RSCapacity.IsAlgSet W)
    (F : PolynomialMap K n m) (hfinite : FiniteMorphism W F) :
    evaluate F '' W = zeroLocus K (RingHom.ker (coordinatePullback W F)) := by
  classical
  letI : Algebra (Polynomials K m) (CoordinateRing W) := coordinatePullbackAlgebra W F
  letI : Module.Finite (Polynomials K m) (CoordinateRing W) := finiteMorphism_module_finite W F hfinite
  have halg : algebraMap (Polynomials K m) (CoordinateRing W) = coordinatePullback W F := rfl
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩ p hp
    have hpI : eval₂Hom MvPolynomial.C F p ∈ vanishingIdeal K W :=
      Ideal.Quotient.eq_zero_iff_mem.mp hp
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id, evaluation_substitution] using hpI x hx
  · intro y hy
    let P := vanishingIdeal K ({y} : Set (Affine K m))
    have hker : RingHom.ker (algebraMap (Polynomials K m) (CoordinateRing W)) ≤ P := by
      intro p hp
      rw [halg] at hp
      exact (MvPolynomial.mem_vanishingIdeal_singleton_iff y p).mpr (hy p hp)
    obtain ⟨Q, hQmax, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
      (S := CoordinateRing W) P hker
    letI : Q.IsMaximal := hQmax
    let N : Ideal (Polynomials K n) := Q.comap (Ideal.Quotient.mk (vanishingIdeal K W))
    have hNmax : N.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    obtain ⟨x, hNx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal K hNmax
    have hxW : x ∈ W := by
      rw [isAlgSet_eq_zeroLocus hclosed]
      intro p hp
      have hpN : p ∈ N := by
        change Ideal.Quotient.mk (vanishingIdeal K W) p ∈ Q
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]
        exact Q.zero_mem
      rw [hNx] at hpN
      exact hpN x (Set.mem_singleton x)
    refine ⟨x, hxW, ?_⟩
    funext j
    have hpP : MvPolynomial.X j - MvPolynomial.C (y j) ∈ P := by
      rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
      simp
    rw [← hQ] at hpP
    have hpN : eval₂Hom MvPolynomial.C F (MvPolynomial.X j - MvPolynomial.C (y j)) ∈ N := hpP
    rw [hNx] at hpN
    have hpval := hpN x (Set.mem_singleton x)
    simp only [aeval_def, Algebra.algebraMap_self, eval₂_id, evaluation_substitution,
      map_sub, eval_X, eval_C, sub_eq_zero] at hpval
    exact hpval

lemma finite_dominant_component_surjective {K : Type} [Field K] [IsAlgClosed K] {n m : ℕ}
    (X : Set (Affine K n)) (hX : IrreducibleAffine X)
    (F : PolynomialMap K n m) (hfinite : FiniteMorphism X F)
    (hdom : RSCapacity.zClosure (evaluate F '' X) = Set.univ)
    (L : Set (Affine K m)) (hL : IrreducibleAffine L)
    (W : Set (Affine K n)) (hW : AffineComponent {x | x ∈ X ∧ evaluate F x ∈ L} W) :
    evaluate F '' W = L := by
  classical
  letI : (vanishingIdeal K X).IsPrime := irreducibleAffine_ideal_prime hX
  letI : (vanishingIdeal K W).IsPrime := irreducibleAffine_ideal_prime hW.1
  letI : Algebra (Polynomials K m) (CoordinateRing X) := coordinatePullbackAlgebra X F
  letI : Module.Finite (Polynomials K m) (CoordinateRing X) := finiteMorphism_module_finite X F hfinite
  have halg : algebraMap (Polynomials K m) (CoordinateRing X) = coordinatePullback X F := rfl
  letI : FaithfulSMul (Polynomials K m) (CoordinateRing X) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (coordinatePullback_injective_of_dominant X F hdom)
  have hWX : W ⊆ X := fun x hx => (hW.2.1 hx).1
  let psi : CoordinateRing X →+* CoordinateRing W :=
    Ideal.Quotient.factor (vanishingIdeal_anti_mono hWX)
  let Q : Ideal (CoordinateRing X) := RingHom.ker psi
  letI : Q.IsPrime := RingHom.ker_isPrime psi
  have hraw : Q.comap (Ideal.Quotient.mk (vanishingIdeal K X)) = vanishingIdeal K W := by
    ext p
    simp [Q, psi, Ideal.mem_comap, RingHom.mem_ker, Ideal.Quotient.factor_mk,
      Ideal.Quotient.eq_zero_iff_mem]
  let P : Ideal (Polynomials K m) := vanishingIdeal K L
  letI : P.IsPrime := irreducibleAffine_ideal_prime hL
  have hP : P ≤ Q.under (Polynomials K m) := by
    intro p hp
    change (coordinatePullback X F) p ∈ Q
    have hs : eval₂Hom MvPolynomial.C F p ∈ vanishingIdeal K W := by
      intro x hx
      simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id, evaluation_substitution] using
        hp (evaluate F x) (hW.2.1 hx).2
    rw [← hraw] at hs
    exact hs
  let q : Ideal (Polynomials K m) := Q.under (Polynomials K m)
  letI : Q.LiesOver q := ⟨rfl⟩
  obtain ⟨Q0, hQ0Q, hQ0prime, hQ0over⟩ :=
    Ideal.exists_ideal_le_liesOver_of_le (p := P) (q := q) Q hP
  letI : Q0.IsPrime := hQ0prime
  letI : Q0.LiesOver P := hQ0over
  have hQ0base : Q0.comap (coordinatePullback X F) = P := (Q0.over_def P).symm
  let J : Ideal (Polynomials K n) := Q0.comap (Ideal.Quotient.mk (vanishingIdeal K X))
  letI : J.IsPrime := Ideal.comap_isPrime _ Q0
  have hJW : J ≤ vanishingIdeal K W := (Ideal.comap_mono hQ0Q).trans_eq hraw
  have hWJ : W ⊆ zeroLocus K J := by
    rw [isAlgSet_eq_zeroLocus hW.1.2.1]
    exact zeroLocus_anti_mono hJW
  have hJC : zeroLocus K J ⊆ {x | x ∈ X ∧ evaluate F x ∈ L} := by
    intro x hx
    constructor
    · rw [isAlgSet_eq_zeroLocus hX.2.1]
      intro p hp
      have hpJ : p ∈ J := by
        change Ideal.Quotient.mk (vanishingIdeal K X) p ∈ Q0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]
        exact Q0.zero_mem
      exact hx p hpJ
    · rw [isAlgSet_eq_zeroLocus hL.2.1]
      intro p hp
      have hp0 : (coordinatePullback X F) p ∈ Q0 := by
        change p ∈ Q0.comap (coordinatePullback X F)
        rw [hQ0base]
        exact hp
      have hpJ : eval₂Hom MvPolynomial.C F p ∈ J := hp0
      simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id, evaluation_substitution] using hx _ hpJ
  have hWeq := hW.2.2 (zeroLocus K J) (irreducibleAffine_zeroLocus_prime J inferInstance) hWJ hJC
  have hIW : vanishingIdeal K W = J := by
    rw [← hWeq, MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
  have hker : RingHom.ker (coordinatePullback W F) = P := by
    ext p
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk (vanishingIdeal K W) (eval₂Hom MvPolynomial.C F p) = 0 ↔ p ∈ P
    rw [Ideal.Quotient.eq_zero_iff_mem, hIW]
    change p ∈ Q0.comap (coordinatePullback X F) ↔ p ∈ P
    rw [hQ0base]
  rw [finiteMorphism_image W hW.1.2.1 F (finiteMorphism_restrict F hfinite hWX), hker]
  exact (isAlgSet_eq_zeroLocus hL.2.1).symm

end APSCounting893.Main

end Component_16

section Component_17

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma evaluate_beta (F : ReducedMap) (c : Affine ℂ F.n) (x : Affine ℂ F.n) :
    evaluate (betaPolynomials F c) x = normalization c (evaluate F.F x) := by
  funext j
  exact evaluation_substitution F.F (normalizationPolynomials c j) x

lemma normalizationOpen_closed_complement (F : ReducedMap) (D : LineData F) :
    RSCapacity.IsAlgSet (normalization D.c '' (imageClosure F.F \ D.U)) := by
  change RSCapacity.IsAlgSet (evaluate (normalizationPolynomials D.c) '' _)
  rw [finiteMorphism_image _ D.goodOpen.1.2 _
    (finiteMorphism_restrict _ D.normalization.1 Set.diff_subset)]
  exact isAlgSet_zeroLocus _

lemma exists_normalizationOpen_polynomial (F : ReducedMap) (D : LineData F) :
    ∃ g : Polynomials ℂ F.n,
      (∀ u ∈ normalization D.c '' (imageClosure F.F \ D.U), eval u g = 0) ∧
      ∃ u ∈ affineLine 0 D.alpha, eval u g ≠ 0 := by
  classical
  obtain ⟨u, hu, hV⟩ := D.meetsOpen
  have hclosed := normalizationOpen_closed_complement F D
  change u ∉ normalization D.c '' (imageClosure F.F \ D.U) at hV
  rw [isAlgSet_eq_zeroLocus hclosed] at hV
  change ¬ u ∈ zeroLocus ℂ (vanishingIdeal ℂ (normalization D.c '' (imageClosure F.F \ D.U))) at hV
  simp only [mem_zeroLocus_iff, not_forall] at hV
  obtain ⟨g, hg, hgu⟩ := hV
  refine ⟨g, ?_, u, hu, ?_⟩
  · intro v hv
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hg v hv
  · simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hgu

lemma vanishes_of_vanishes_principal_open {n : ℕ} (W : Set (Affine ℂ n))
    (hW : IrreducibleAffine W) (p g : Polynomials ℂ n)
    (hg : ∃ x ∈ W, eval x g ≠ 0)
    (hp : ∀ x ∈ W, eval x g ≠ 0 → eval x p = 0) :
    p ∈ vanishingIdeal ℂ W := by
  have hprod : p * g ∈ vanishingIdeal ℂ W := by
    intro x hx
    simp only [aeval_def, Algebra.algebraMap_self, eval₂_id, map_mul]
    by_cases h : eval x g = 0
    · simp [h]
    · rw [hp x hx h, zero_mul]
  have hprime := irreducibleAffine_ideal_prime hW
  rcases hprime.mem_or_mem hprod with hp | hgzero
  · exact hp
  · obtain ⟨x, hx, hgx⟩ := hg
    exact (hgx (by simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hgzero x hx)).elim

lemma closedGraph_image_dense_lineFiber (F : ReducedMap) (D : LineData F) :
    {y | y ∈ imageClosure F.F ∧ normalization D.c y ∈ affineLine 0 D.alpha} ⊆
      RSCapacity.zClosure (evaluate F.F '' closedGraphCurve F D.c D.alpha D.U) := by
  classical
  obtain ⟨g, hg, u, hu, hgu⟩ := exists_normalizationOpen_polynomial F D
  let C : Set (Affine ℂ (F.n + 1)) :=
    {y | y ∈ imageClosure F.F ∧ normalization D.c y ∈ affineLine 0 D.alpha}
  have hC : RSCapacity.IsAlgSet C := isAlgSet_inter
    (isAlgSet_zeroLocus _) (isAlgSet_preimage_evaluate _ (isAlgSet_affineLine _ _ D.nonzero))
  intro y hy p hp
  obtain ⟨W, hW, hyW⟩ := exists_affineComponent_mem hC hy
  have hdom : RSCapacity.zClosure
      (evaluate (normalizationPolynomials D.c) '' imageClosure F.F) = Set.univ := by
    change RSCapacity.zClosure (normalization D.c '' imageClosure F.F) = _
    rw [D.normalization.2.1]
    exact (isAlgSet_eq_zeroLocus (show RSCapacity.IsAlgSet (Set.univ : Set (Affine ℂ F.n)) from
      ⟨∅, by ext; simp [RSCapacity.zeroSet]⟩)).symm
  have hsurj := finite_dominant_component_surjective (imageClosure F.F)
    (irreducibleAffine_imageClosure F.F) (normalizationPolynomials D.c)
    D.normalization.1 hdom (affineLine 0 D.alpha) (irreducibleAffine_affineLine _ _ D.nonzero) W hW
  obtain ⟨w, hw, hwu⟩ := (show u ∈ normalization D.c '' W by change u ∈ evaluate (normalizationPolynomials D.c) '' W; rw [hsurj]; exact hu)
  have hpW : p ∈ vanishingIdeal ℂ W := by
    apply vanishes_of_vanishes_principal_open W hW.1 p
      (eval₂Hom MvPolynomial.C (normalizationPolynomials D.c) g)
    · refine ⟨w, hw, ?_⟩
      rw [evaluation_substitution]
      change eval (normalization D.c w) g ≠ 0
      rw [hwu]
      exact hgu
    · intro v hv hgv
      rw [evaluation_substitution] at hgv
      have hvC := hW.2.1 hv
      have hvU : v ∈ D.U := by
        by_contra hnot
        exact hgv (hg (normalization D.c v) ⟨v, ⟨hvC.1, hnot⟩, rfl⟩)
      obtain ⟨x, hfx⟩ := D.goodOpen.2.2.1 hvU
      have hxD : x ∈ closedGraphCurve F D.c D.alpha D.U := by
        apply zeroLocus_vanishingIdeal_le
        constructor
        · rw [evaluate_beta, hfx]
          exact hvC.2
        · rw [evaluate_beta, hfx]
          intro hbad
          exact hgv (hg _ hbad)
      have := hp v ⟨x, hxD, hfx⟩
      simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using this
  exact hpW y hyW

lemma exists_component_imageClosure_mem {K : Type} [Field K] [IsAlgClosed K] {n m : ℕ}
    (C : Set (Affine K n)) (hC : RSCapacity.IsAlgSet C)
    (F : PolynomialMap K n m) (y : Affine K m)
    (hy : y ∈ RSCapacity.zClosure (evaluate F '' C)) :
    ∃ W, AffineComponent C W ∧ y ∈ RSCapacity.zClosure (evaluate F '' W) := by
  classical
  by_contra h
  let I := vanishingIdeal K C
  let Q := I.minimalPrimes
  have hQfinite : Q.Finite := I.finite_minimalPrimes_of_isNoetherianRing
  letI : Fintype Q := hQfinite.fintype
  have hfail (q : Q) : ∃ p : Polynomials K m,
      p ∈ vanishingIdeal K (evaluate F '' zeroLocus K q.val) ∧ eval y p ≠ 0 := by
    have hn : y ∉ RSCapacity.zClosure (evaluate F '' zeroLocus K q.val) := by
      intro hyq
      exact h ⟨zeroLocus K q.val, affineComponent_of_minimal hC q.val q.property, hyq⟩
    simp only [RSCapacity.zClosure, mem_zeroLocus_iff, not_forall] at hn
    obtain ⟨p, hp, hpy⟩ := hn
    exact ⟨p, hp, by simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hpy⟩
  choose p hp hpy using hfail
  let P : Polynomials K m := ∏ q : Q, p q
  have hP : P ∈ vanishingIdeal K (evaluate F '' C) := by
    rintro v ⟨x, hx, rfl⟩
    have hI : I ≤ vanishingIdeal K ({x} : Set (Affine K n)) :=
      vanishingIdeal_anti_mono (Set.singleton_subset_iff.mpr hx)
    obtain ⟨q, hq, hqx⟩ := Ideal.exists_minimalPrimes_le hI
    have hxq : x ∈ zeroLocus K q := fun a ha => hqx ha x (Set.mem_singleton x)
    have hz := hp ⟨q, hq⟩ (evaluate F x) ⟨x, hxq, rfl⟩
    simp only [aeval_def, Algebra.algebraMap_self, eval₂_id] at hz ⊢
    change eval (evaluate F x) P = 0
    simp only [P, map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (⟨q, hq⟩ : Q))
    exact hz
  have hz := hy P hP
  simp only [aeval_def, Algebra.algebraMap_self, eval₂_id, P, map_prod] at hz
  exact (Finset.prod_ne_zero_iff.mpr (fun q _ => hpy q)) hz

end APSCounting893.Main
end Component_17

section Component_18

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma zClosure_minimal {K : Type} [Field K] {n : ℕ}
    {S C : Set (Affine K n)} (hC : RSCapacity.IsAlgSet C) (hSC : S ⊆ C) :
    RSCapacity.zClosure S ⊆ C := by
  rw [isAlgSet_eq_zeroLocus hC]
  exact zeroLocus_anti_mono (vanishingIdeal_anti_mono hSC)

lemma isAlgSet_empty {K : Type} [Field K] {n : ℕ} :
    RSCapacity.IsAlgSet (∅ : Set (Affine K n)) := by
  refine ⟨{1}, ?_⟩
  ext x
  simp [RSCapacity.zeroSet]

lemma isAlgSet_union {K : Type} [Field K] {n : ℕ} {A B : Set (Affine K n)}
    (hA : RSCapacity.IsAlgSet A) (hB : RSCapacity.IsAlgSet B) :
    RSCapacity.IsAlgSet (A ∪ B) := by
  classical
  let S : Set (Polynomials K n) := {p | ∃ a ∈ vanishingIdeal K A,
    ∃ b ∈ vanishingIdeal K B, p = a * b}
  refine ⟨S, ?_⟩
  ext x
  constructor
  · intro hx p hp
    obtain ⟨a, ha, b, hb, rfl⟩ := hp
    rw [map_mul]
    rcases hx with hx | hx
    · have hz := ha x hx
      simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id, zero_mul] using congrArg (fun c => c * eval x b) hz
    · have hz := hb x hx
      simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id, mul_zero] using congrArg (fun c => eval x a * c) hz
  · intro hx
    by_contra hn
    have hxA : x ∉ zeroLocus K (vanishingIdeal K A) := by
      rw [← isAlgSet_eq_zeroLocus hA]
      exact fun h => hn (Or.inl h)
    have hxB : x ∉ zeroLocus K (vanishingIdeal K B) := by
      rw [← isAlgSet_eq_zeroLocus hB]
      exact fun h => hn (Or.inr h)
    simp only [mem_zeroLocus_iff, not_forall] at hxA hxB
    obtain ⟨a, ha, hax⟩ := hxA
    obtain ⟨b, hb, hbx⟩ := hxB
    have hz := hx (a * b) ⟨a, ha, b, hb, rfl⟩
    simp only [map_mul] at hz
    exact (mul_ne_zero (by simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hax)
      (by simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hbx)) hz

lemma isAlgSet_finset_union {K ι : Type} [Field K] {n : ℕ}
    (s : Finset ι) (Z : ι → Set (Affine K n)) (hZ : ∀ q ∈ s, RSCapacity.IsAlgSet (Z q)) :
    RSCapacity.IsAlgSet (⋃ q ∈ s, Z q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isAlgSet_empty (K := K) (n := n))
  | @insert q s hq ih =>
      rw [Finset.set_biUnion_insert]
      exact isAlgSet_union (hZ q (Finset.mem_insert_self _ _))
        (ih (fun r hr => hZ r (Finset.mem_insert_of_mem hr)))

lemma irreducibleAffine_finset_cover {K ι : Type} [Field K] {n : ℕ}
    (W : Set (Affine K n)) (hW : IrreducibleAffine W)
    (s : Finset ι) (Z : ι → Set (Affine K n)) (hZ : ∀ q ∈ s, RSCapacity.IsAlgSet (Z q))
    (hcover : W ⊆ ⋃ q ∈ s, Z q) : ∃ q ∈ s, W ⊆ Z q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      obtain ⟨x, hx⟩ := hW.1
      simpa using hcover hx
  | @insert q s hq ih =>
      rw [Finset.set_biUnion_insert] at hcover
      have hZs : ∀ r ∈ s, RSCapacity.IsAlgSet (Z r) :=
        fun r hr => hZ r (Finset.mem_insert_of_mem hr)
      rcases hW.2.2 (Z q) (⋃ r ∈ s, Z r) (hZ q (Finset.mem_insert_self _ _))
          (isAlgSet_finset_union s Z hZs) hcover with hqW | hsW
      · exact ⟨q, Finset.mem_insert_self _ _, hqW⟩
      · obtain ⟨r, hr, hWr⟩ := ih hZs hsW
        exact ⟨r, Finset.mem_insert_of_mem hr, hWr⟩

lemma affineComponent_closure_relativeOpen {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    (A S W : Set (Affine K n)) (hA : RSCapacity.IsAlgSet A) (hS : RelativeOpen A S)
    (hW : AffineComponent (RSCapacity.zClosure S) W) :
    AffineComponent A W ∧ (W ∩ S).Nonempty := by
  classical
  let I := vanishingIdeal K A
  let s := I.finite_minimalPrimes_of_isNoetherianRing.toFinset
  let Z : Ideal (Polynomials K n) → Set (Affine K n) := fun q => zeroLocus K q
  let t := s.filter (fun q => ¬ Z q ⊆ A \ S)
  let B : Set (Affine K n) := ⋃ q ∈ t, Z q
  have hcomp (q : Ideal (Polynomials K n)) (hq : q ∈ s) : AffineComponent A (Z q) :=
    affineComponent_of_minimal hA q (by simpa only [s, I, Set.Finite.mem_toFinset, Ideal.minimalPrimes, Set.mem_setOf_eq] using hq)
  have hB : RSCapacity.IsAlgSet B := isAlgSet_finset_union t Z (fun q _ => isAlgSet_zeroLocus q)
  have hSB : S ⊆ B := by
    intro x hx
    have hI : I ≤ vanishingIdeal K ({x} : Set (Affine K n)) :=
      vanishingIdeal_anti_mono (Set.singleton_subset_iff.mpr (hS.1 hx))
    obtain ⟨q, hq, hqx⟩ := Ideal.exists_minimalPrimes_le hI
    have hxq : x ∈ Z q := fun p hp => hqx hp x (Set.mem_singleton x)
    have hqt : q ∈ t := Finset.mem_filter.mpr ⟨by simpa [s] using hq, fun he => (he hxq).2 hx⟩
    exact Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hqt, hxq⟩⟩
  have hDB : RSCapacity.zClosure S ⊆ B := zClosure_minimal hB hSB
  obtain ⟨q, hqt, hWq⟩ := irreducibleAffine_finset_cover W hW.1 t Z
    (fun q _ => isAlgSet_zeroLocus q) (hW.2.1.trans hDB)
  have hqcomp := hcomp q (Finset.mem_filter.mp hqt).1
  have hqnot := (Finset.mem_filter.mp hqt).2
  have hAcover : A ⊆ RSCapacity.zClosure S ∪ (A \ S) := by
    intro x hx
    by_cases h : x ∈ S
    · exact Or.inl (zeroLocus_vanishingIdeal_le S h)
    · exact Or.inr ⟨hx, h⟩
  have hqD : Z q ⊆ RSCapacity.zClosure S := by
    exact (hqcomp.1.2.2 _ _ (isAlgSet_zeroLocus _) hS.2 (hqcomp.2.1.trans hAcover)).resolve_right hqnot
  have hWeq : Z q = W := hW.2.2 (Z q) hqcomp.1 hWq hqD
  constructor
  · simpa only [hWeq] using hqcomp
  · have hn : ∃ x ∈ Z q, x ∉ A \ S := Set.not_subset.mp hqnot
    obtain ⟨x, hx, hxnot⟩ := hn
    refine ⟨x, ?_, ?_⟩
    · rwa [← hWeq]
    · by_contra hxs
      exact hxnot ⟨hqcomp.2.1 hx, hxs⟩

end APSCounting893.Main
end Component_18

section Component_19

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

-- Integral-dimension helpers adapted from Prove2Me submission fb0d0add-1707-549d-bae9-43fc73bcf273 (Apache 2.0).
private lemma exists_ltSeries_comap_eq_last {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S))
    (l : LTSeries (PrimeSpectrum R)) :
    ∃ L : LTSeries (PrimeSpectrum S), L.length = l.length ∧
      PrimeSpectrum.comap (algebraMap R S) L.last = l.last := by
  haveI : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hinj
  induction l using RelSeries.inductionOn' with
  | singleton x =>
    obtain ⟨q, hq⟩ := Algebra.IsIntegral.comap_surjective R S x
    exact ⟨RelSeries.singleton _ q, rfl, hq⟩
  | snoc l x hx ih =>
    obtain ⟨L, hlen, hlast⟩ := ih
    have hle : L.last.asIdeal.comap (algebraMap R S) ≤ x.asIdeal := by
      have h1 : PrimeSpectrum.comap (algebraMap R S) L.last ≤ x := hlast ▸ le_of_lt hx
      exact (PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr h1
    obtain ⟨Q, hQge, hQprime, hQcomap⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral x.asIdeal L.last.asIdeal hle
    have hlx : l.last < x := hx
    have hQlt : L.last < (⟨Q, hQprime⟩ : PrimeSpectrum S) := by
      refine lt_of_le_of_ne ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mp hQge) ?_
      intro h
      refine absurd ?_ (ne_of_lt hlx)
      calc l.last = PrimeSpectrum.comap (algebraMap R S) L.last := hlast.symm
        _ = PrimeSpectrum.comap (algebraMap R S) ⟨Q, hQprime⟩ := by rw [h]
        _ = x := PrimeSpectrum.ext hQcomap
    refine ⟨L.snoc ⟨Q, hQprime⟩ hQlt, by simp [hlen], ?_⟩
    simp only [RelSeries.last_snoc]
    exact PrimeSpectrum.ext hQcomap

theorem integral_dimension_eq {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim R = ringKrullDim S := by
  refine le_antisymm ?_ ?_
  · change Order.krullDim (PrimeSpectrum R) ≤ Order.krullDim (PrimeSpectrum S)
    refine iSup_le fun l => ?_
    obtain ⟨L, hlen, -⟩ := exists_ltSeries_comap_eq_last hinj l
    rw [← hlen]
    exact Order.LTSeries.length_le_krullDim L
  · change Order.krullDim (PrimeSpectrum S) ≤ Order.krullDim (PrimeSpectrum R)
    refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S)) ?_
    intro q1 q2 hlt
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
    obtain ⟨y, hy2, hy1⟩ := SetLike.exists_of_lt ((PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hlt)
    exact Ideal.comap_lt_comap_of_integral_mem_sdiff
      ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr hlt.le) ⟨hy2, hy1⟩
      (Algebra.IsIntegral.isIntegral y)


lemma curve_normalization_parameter (B : Type) [CommRing B] [IsDomain B] [Algebra ℂ B]
    [Algebra.FiniteType ℂ B] (hdim : ringKrullDim B = 1) (ψ : B →ₐ[ℂ] ℂ) :
    ∃ g : Polynomial ℂ →ₐ[ℂ] B, Function.Injective g ∧ g.Finite ∧ ψ (g Polynomial.X) = 0 := by
  classical
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg ℂ B
  have hs : s = 1 := by
    letI : Algebra (MvPolynomial (Fin s) ℂ) B := g.toRingHom.toAlgebra
    letI : Module.Finite (MvPolynomial (Fin s) ℂ) B := hfin
    have hd := integral_dimension_eq (R := MvPolynomial (Fin s) ℂ) (S := B) hinj
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card, Fintype.card_fin, hdim] at hd
    exact_mod_cast hd
  subst s
  let e := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
  let g₀ : Polynomial ℂ →ₐ[ℂ] B := g.comp e.symm.toAlgHom
  let c : ℂ := ψ (g₀ Polynomial.X)
  let shift := Polynomial.algEquivAevalXAddC (-c)
  let g₁ : Polynomial ℂ →ₐ[ℂ] B := g₀.comp shift.toAlgHom
  have hg₀ : g₀.Finite := hfin.comp (RingHom.Finite.of_surjective _ e.symm.surjective)
  have hg₁ : g₁.Finite := hg₀.comp (RingHom.Finite.of_surjective _ shift.surjective)
  refine ⟨g₁, (hinj.comp e.symm.injective).comp shift.injective, hg₁, ?_⟩
  change ψ (g₀ (shift Polynomial.X)) = 0
  have hconst (z : ℂ) : ψ (g₀ (Polynomial.C z)) = z := by
    change ψ (g₀ (algebraMap ℂ (Polynomial ℂ) z)) = z
    rw [g₀.commutes, ψ.commutes]
    rfl
  simp [shift, Polynomial.algEquivAevalXAddC, hconst, c]

end APSCounting893.Main
end Component_19

section Component_20

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

noncomputable def coordinateEvaluation {K : Type} [Field K] {n : ℕ}
    (W : Set (Affine K n)) : CoordinateRing W →ₐ[K] (W → K) :=
  AlgHom.pi (fun x : W => Ideal.Quotient.liftₐ _ (MvPolynomial.aeval x.val)
    (fun p hp => hp x.val x.property))

lemma coordinateEvaluation_injective {K : Type} [Field K] {n : ℕ}
    (W : Set (Affine K n)) : Function.Injective (coordinateEvaluation W) := by
  apply (RingHom.injective_iff_ker_eq_bot (coordinateEvaluation W).toRingHom).mpr
  apply le_antisymm _ bot_le
  intro a ha
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
  intro x hx
  exact congrFun (show coordinateEvaluation W (Ideal.Quotient.mk _ p) = 0 from ha) ⟨x, hx⟩

lemma finiteAffineSet_module_finite {K : Type} [Field K] {n : ℕ}
    (W : Set (Affine K n)) (hW : W.Finite) : Module.Finite K (CoordinateRing W) := by
  letI : Fintype W := hW.fintype
  exact Module.Finite.of_injective (coordinateEvaluation W).toLinearMap
    (coordinateEvaluation_injective W)

lemma finite_irreducibleAffine_dimension_zero {K : Type} [Field K] {n : ℕ}
    (W : Set (Affine K n)) (hirr : IrreducibleAffine W) (hW : W.Finite) :
    ringKrullDim (CoordinateRing W) = 0 := by
  letI : (vanishingIdeal K W).IsPrime := irreducibleAffine_ideal_prime hirr
  letI : Module.Finite K (CoordinateRing W) := finiteAffineSet_module_finite W hW
  have hh := integral_dimension_eq (R := K) (S := CoordinateRing W)
    (algebraMap K (CoordinateRing W)).injective
  rw [ringKrullDim_eq_zero_of_field] at hh
  exact hh.symm

end APSCounting893.Main
end Component_20

section Component_21
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main
lemma square_system_component_dimension_positive
    {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    (p : Fin n → Polynomials K (n+1))
    (W : Set (Affine K (n+1)))
    (hW : AffineComponent (zeroLocus K (Ideal.span (Set.range p))) W) :
    ¬ ringKrullDim (CoordinateRing W) ≤ 0 := by
  classical
  let s := Finset.univ.image p
  have hmin := affineComponent_ideal_minimal (isAlgSet_zeroLocus (Ideal.span (Set.range p))) hW
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hmin
  have hm : vanishingIdeal K W ∈ (Ideal.span (Set.range p)).minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes]
    exact hmin
  have hspan : Ideal.span (Set.range p) = Ideal.span (s : Set (Polynomials K (n+1))) := by
    congr 1
    ext a
    simp [s]
  rw [hspan] at hm
  have hheight := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hm
  have hcard : s.card ≤ n := by
    exact (Finset.card_image_le).trans (by simp)
  have hh : (vanishingIdeal K W).height ≤ (n : ℕ∞) := hheight.trans (by exact_mod_cast hcard)
  intro hdim
  have hd := DiazModulus.card_le_height_add_of_ringKrullDim_quotient_le
    (vanishingIdeal K W) (irreducibleAffine_ideal_prime hW.1) 0 hdim
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_zero, add_zero] at hd
  have hbad : (n+1 : ℕ) ≤ n := by exact_mod_cast hd.trans hh
  omega


end APSCounting893.Main
end Component_21

section Component_22
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main
lemma isolated_fiber_algebraic_laurent_lift_proof
    (K : Type) [Field K] [IsAlgClosed K] (D : LaurentValuationData K) (n : ℕ)
    (p : Fin n → MvPolynomial (Fin (n+1)) K)
    (hfinite : {x : Fin (n+1) → K | (∀ i, MvPolynomial.eval x (p i) = 0) ∧ x 0 = 0}.Finite)
    (z : Fin (n+1) → K) (hz : ∀ i, MvPolynomial.eval z (p i) = 0) (hz0 : z 0 = 0) :
    ∃ q : Fin (n+1) → AlgebraicLaurentField K,
      q 0 = D.parameter.val ∧
      (∀ j, ∃ w : D.ring, w.val = q j ∧ D.residue w = z j) ∧
      (∀ i, MvPolynomial.eval₂ (LaurentValuationData.constantEmbedding K) q (p i) = 0) := by
  classical
  let I := Ideal.span (Set.range p)
  have hzI : z ∈ zeroLocus K I := by
    rw [MvPolynomial.zeroLocus_span]
    rintro f ⟨i, rfl⟩
    exact hz i
  obtain ⟨W, hW, hzW⟩ := exists_affineComponent_mem (isAlgSet_zeroLocus I) hzI
  have hpos := square_system_component_dimension_positive p W hW
  have hnonvertical : ∃ x ∈ W, x 0 ≠ 0 := by
    by_contra h
    push_neg at h
    have hwfinite : W.Finite := hfinite.subset (by
      intro x hx
      refine ⟨?_, h x hx⟩
      intro i
      exact (hW.2.1 hx) (p i) (Ideal.subset_span ⟨i, rfl⟩))
    exact hpos (finite_irreducibleAffine_dimension_zero W hW.1 hwfinite |>.le)
  obtain ⟨z', hz'W, hz'0⟩ := hnonvertical
  letI : (vanishingIdeal K W).IsPrime := irreducibleAffine_ideal_prime hW.1
  let psi : CoordinateRing W →ₐ[K] K := Ideal.Quotient.liftₐ _ (MvPolynomial.aeval z)
    (fun f hf => hf z hzW)
  let psi' : CoordinateRing W →ₐ[K] K := Ideal.Quotient.liftₐ _ (MvPolynomial.aeval z')
    (fun f hf => hf z' hz'W)
  have hp0 : psi (coordinate W 0) = 0 := by simpa [psi, coordinate] using hz0
  have hp1 : psi' (coordinate W 0) ≠ 0 := by simpa [psi', coordinate] using hz'0
  obtain ⟨rho, hC, ht, hres⟩ := two_point_algebraic_laurent_arc_proof K (CoordinateRing W) D
    psi psi' (coordinate W 0) hp0 hp1
  let q : Fin (n+1) → AlgebraicLaurentField K := fun j => (rho (coordinate W j)).val
  let rhoE : CoordinateRing W →+* AlgebraicLaurentField K := D.ring.subtype.comp rho
  refine ⟨q, congrArg Subtype.val ht, ?_, ?_⟩
  · intro j
    refine ⟨rho (coordinate W j), rfl, ?_⟩
    have hh := RingHom.congr_fun hres (coordinate W j)
    change D.residue (rho (coordinate W j)) = psi (coordinate W j) at hh
    have hzEval : psi (coordinate W j) = z j := by simp [psi, coordinate]
    exact hh.trans hzEval
  · intro i
    have hmem : p i ∈ vanishingIdeal K W := by
      intro x hx
      exact (hW.2.1 hx) (p i) (Ideal.subset_span ⟨i, rfl⟩)
    have hh : Ideal.Quotient.mk (vanishingIdeal K W) (p i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    have heval : MvPolynomial.eval₂Hom (LaurentValuationData.constantEmbedding K) q =
        rhoE.comp (Ideal.Quotient.mk (vanishingIdeal K W)) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
        change LaurentValuationData.constantEmbedding K c =
          (rho (algebraMap K (CoordinateRing W) c)).val
        rw [hC]
        exact (D.coefficient_val c).symm
      · intro j
        change MvPolynomial.eval₂ (LaurentValuationData.constantEmbedding K) q (MvPolynomial.X j) =
          (rho (Ideal.Quotient.mk (vanishingIdeal K W) (MvPolynomial.X j))).val
        rw [MvPolynomial.eval₂_X]
        rfl
    change MvPolynomial.eval₂Hom (LaurentValuationData.constantEmbedding K) q (p i) = 0
    rw [heval, RingHom.comp_apply, hh, map_zero]

end APSCounting893.Main
end Component_22

section Component_23
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main
lemma algebraic_laurent_monomial_perturbation_lift_proof
    (K : Type) [Field K] [IsAlgClosed K] (D : LaurentValuationData K) (n : ℕ)
    (f : Fin n → MvPolynomial (Fin n) K) (degrees : Fin n → ℕ)
    (hfinite : {x : Fin n → K | ∀ i, MvPolynomial.eval x (f i) = 0}.Finite)
    (z : Fin n → K) (hz : ∀ i, MvPolynomial.eval z (f i) = 0) :
    ∃ q : Fin n → AlgebraicLaurentField K,
      (∀ j, ∃ w : D.ring, w.val = q j ∧ D.residue w = z j) ∧
      (∀ i, MvPolynomial.eval₂ (LaurentValuationData.constantEmbedding K) q (f i) +
        D.parameter.val * q i ^ degrees i = 0) := by
  classical
  let p : Fin n → Polynomials K (n+1) := fun i =>
    MvPolynomial.rename Fin.succ (f i) + MvPolynomial.X 0 * MvPolynomial.X i.succ ^ degrees i
  have hfiber : {x : Affine K (n+1) | (∀ i, eval x (p i) = 0) ∧ x 0 = 0}.Finite := by
    apply (hfinite.image (Fin.cons 0)).subset
    intro x hx
    have hxt : (fun j => x j.succ) ∈ {u : Affine K n | ∀ i, eval u (f i) = 0} := by
      intro i
      simpa [p, MvPolynomial.eval_rename, Function.comp_def, hx.2] using hx.1 i
    refine ⟨(fun j => x j.succ), hxt, ?_⟩
    funext j
    exact Fin.cases hx.2.symm (fun i => by simp) j
  have hz' : ∀ i, eval (Fin.cons 0 z) (p i) = 0 := by
    intro i
    simpa [p, MvPolynomial.eval_rename] using hz i
  obtain ⟨q, hq0, hq, hroot⟩ := isolated_fiber_algebraic_laurent_lift_proof K D n p hfiber (Fin.cons 0 z) hz' (by simp)
  refine ⟨(fun j => q j.succ), ?_, ?_⟩
  · intro j
    simpa using hq j.succ
  · intro i
    simpa [p, MvPolynomial.eval₂_rename, Function.comp_def, hq0] using hroot i


end APSCounting893.Main
end Component_23

open APSCounting893.Main
set_option maxHeartbeats 100000
theorem solution
    (K : Type) [Field K] [IsAlgClosed K] (D : LaurentValuationData K) (n : ℕ)
    (f : Fin n → MvPolynomial (Fin n) K) (degrees : Fin n → ℕ)
    (hfinite : {x : Fin n → K | ∀ i, MvPolynomial.eval x (f i) = 0}.Finite)
    (z : Fin n → K) (hz : ∀ i, MvPolynomial.eval z (f i) = 0) :
    ∃ q : Fin n → AlgebraicLaurentField K,
      (∀ j, ∃ w : D.ring, w.val = q j ∧ D.residue w = z j) ∧
      (∀ i, MvPolynomial.eval₂ (LaurentValuationData.constantEmbedding K) q (f i) +
        D.parameter.val * q i ^ degrees i = 0) := by
  exact algebraic_laurent_monomial_perturbation_lift_proof K D n f degrees hfinite z hz

