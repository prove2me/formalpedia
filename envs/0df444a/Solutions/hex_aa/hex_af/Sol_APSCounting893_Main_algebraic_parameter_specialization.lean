-- Prove2me | solution 1 for APSCounting893.Main.algebraic_parameter_specialization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T15:45:34.738364+00:00
-- url     : https://prove2.me/submissions/cd1c8e73-4f29-4f64-ab28-28133307a300

import Definitions.hex_46.hex_5a.Def_APSCounting893_Main_Geometry
import Definitions.hex_89.hex_4c.Def_APSCounting893_Main_LineGeometry
import Mathlib
import Theorems.hex_02.hex_c7.Thm_APSCounting893_Main_approximate_monic_root_residue
import Theorems.hex_ab.hex_e0.Thm_HahnSeries_hasRamBound_natDegree_factorial_of_isRoot
import Theorems.hex_bb.hex_dc.Thm_HahnSeries_isAlgClosed_rat
import Theorems.hex_81.hex_fd.Thm_HahnSeries_mem_puiseuxRamSubfield_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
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
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma polynomial_variable_specialization_factor {K : Type} [Field K] {n : ℕ}
    (p : MvPolynomial (Fin n) K) (j : Fin n) (c : K) :
    ∃ H : MvPolynomial (Fin n) K,
      p-MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => if i=j then MvPolynomial.C c else MvPolynomial.X i) p=
          (MvPolynomial.X j-MvPolynomial.C c)*H ∧ H.totalDegree ≤ p.totalDegree := by
  classical
  let phi : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) K :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i => if i=j then MvPolynomial.C c else MvPolynomial.X i)
  have hPhiDegree : (phi p).totalDegree ≤ p.totalDegree := by
    have h := totalDegree_eval₂_bounded_general (RingHom.id K)
      (fun i : Fin n => if i=j then MvPolynomial.C c else MvPolynomial.X i) 1
      (fun i => by split_ifs <;> simp) p
    simpa only [phi,RingHom.comp_id,one_mul] using h
  have hDifferenceDegree : (p-phi p).totalDegree ≤ p.totalDegree :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le le_rfl hPhiDegree)
  by_cases hZero : p-phi p=0
  · exact ⟨0,by simpa only [mul_zero] using hZero,by simp⟩
  let I : Ideal (MvPolynomial (Fin n) K) :=
    Ideal.span {MvPolynomial.X j-MvPolynomial.C c}
  let quotient := Ideal.Quotient.mk I
  have hRelation : quotient (MvPolynomial.X j)=quotient (MvPolynomial.C c) := by
    apply sub_eq_zero.mp
    rw [←map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [I]))
  have hComposition : quotient.comp phi=quotient := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change quotient (phi (MvPolynomial.C a))=quotient (MvPolynomial.C a)
      simp only [phi,MvPolynomial.eval₂Hom_C]
    · intro i
      change quotient (phi (MvPolynomial.X i))=quotient (MvPolynomial.X i)
      by_cases hi : i=j
      · subst i
        simpa only [phi,MvPolynomial.eval₂Hom_X',if_pos rfl,ite_true] using hRelation.symm
      · simp only [phi,MvPolynomial.eval₂Hom_X',if_neg hi]
  have hMemory : p-phi p∈I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change quotient (p-phi p)=0
    rw [map_sub]
    have h := RingHom.congr_fun hComposition p
    simp only [RingHom.comp_apply] at h
    rw [h,sub_self]
  have hDivides : MvPolynomial.X j-MvPolynomial.C c ∣ p-phi p :=
    Ideal.mem_span_singleton.mp hMemory
  obtain ⟨H,hFactor⟩ := hDivides
  refine ⟨H,hFactor,?_⟩
  have hHDivides : H ∣ p-phi p :=
    ⟨MvPolynomial.X j-MvPolynomial.C c,by simpa only [mul_comm] using hFactor⟩
  exact (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hHDivides hZero).trans hDifferenceDegree
end APSCounting893.Main
end Component_1

section Component_2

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
end Component_2

section Component_3

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
open Polynomial HahnSeries
open scoped LaurentSeries RatFunc
namespace APSCounting893.Main

noncomputable def seriesValuationRing : ValuationSubring PuiseuxAmbient :=
  (AddValuation.toValuation (HahnSeries.addVal ℚ ℂ)).valuationSubring

lemma mem_seriesValuationRing (z : PuiseuxAmbient) :
    z ∈ seriesValuationRing ↔ 0 ≤ z.orderTop := Iff.rfl

lemma orderTop_nonnegative_of_monic_root (z : PuiseuxAmbient)
    (p : Polynomial PuiseuxAmbient) (hp : p.Monic)
    (hcoeff : ∀ i, 0 ≤ (p.coeff i).orderTop) (hz : p.eval z = 0) :
    0 ≤ z.orderTop := by
  classical
  let T := seriesValuationRing.toSubring
  have hT : (↑p.coeffs : Set PuiseuxAmbient) ⊆ T := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Polynomial.mem_coeffs_iff.mp ha
    exact hcoeff i
  letI : IsFractionRing T PuiseuxAmbient :=
    inferInstanceAs (IsFractionRing seriesValuationRing PuiseuxAmbient)
  letI : IsIntegrallyClosed T := inferInstanceAs (IsIntegrallyClosed seriesValuationRing)
  have hint : IsIntegral T z := by
    refine ⟨p.toSubring T hT, (Polynomial.monic_toSubring _ _ _).mpr hp, ?_⟩
    change Polynomial.eval₂ T.subtype z (p.toSubring T hT) = 0
    rw [← Polynomial.eval_map, Polynomial.map_toSubring]
    exact hz
  obtain ⟨u, hu⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hu]
  exact u.property

noncomputable def ramOneAlgHom : LaurentSeries ℂ →ₐ[ℂ] PuiseuxAmbient where
  toRingHom := HahnSeries.puiseuxRamEmb (by decide : 0 < 1)
  commutes' c := by
    simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, HahnSeries.ofPowerSeries_C]
    exact HahnSeries.embDomainRingHom_C (R := ℂ)

noncomputable def rationalSeriesHom : RatFunc ℂ →ₐ[ℂ] PuiseuxAmbient where
  toRingHom := ramOneAlgHom.toRingHom.comp (algebraMap (RatFunc ℂ) (LaurentSeries ℂ))
  commutes' c := by
    change ramOneAlgHom (algebraMap (RatFunc ℂ) (LaurentSeries ℂ) (algebraMap ℂ (RatFunc ℂ) c)) = _
    rw [IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (RatFunc ℂ),
      ← IsScalarTower.algebraMap_apply (Polynomial ℂ) (RatFunc ℂ) (LaurentSeries ℂ)]
    have hL : algebraMap (Polynomial ℂ) (LaurentSeries ℂ) (algebraMap ℂ (Polynomial ℂ) c) =
        algebraMap ℂ (LaurentSeries ℂ) c := by
      rw [HahnSeries.algebraMap_apply',
        ← IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (PowerSeries ℂ)]
      simp [HahnSeries.algebraMap_apply', HahnSeries.ofPowerSeries_C]
    rw [hL]
    exact ramOneAlgHom.commutes c

lemma rationalSeriesHom_X :
    rationalSeriesHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X) =
      HahnSeries.single (1 : ℚ) (1 : ℂ) := by
  change ramOneAlgHom (algebraMap (RatFunc ℂ) (LaurentSeries ℂ) RatFunc.X) = _
  rw [RatFunc.coe_X]
  change HahnSeries.embDomain _ (HahnSeries.single (1 : ℤ) (1 : ℂ)) = _
  rw [HahnSeries.embDomain_single]
  simp [HahnSeries.ramScale]

lemma rationalSeriesHom_puiseux (r : RatFunc ℂ) :
    HahnSeries.HasRamBound 1 (rationalSeriesHom r) := by
  apply (HahnSeries.mem_puiseuxRamSubfield_iff (by decide : 0 < 1)).mp
  exact ⟨algebraMap (RatFunc ℂ) (LaurentSeries ℂ) r, rfl⟩

lemma rationalSeriesHom_unique {M : Type} [Field M] [Algebra ℂ M] [Algebra (RatFunc ℂ) M]
    [IsScalarTower ℂ (RatFunc ℂ) M] (rho : M →ₐ[ℂ] PuiseuxAmbient)
    (ht : rho (algebraMap (RatFunc ℂ) M (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X)) =
      HahnSeries.single (1 : ℚ) (1 : ℂ)) :
    rho.toRingHom.comp (algebraMap (RatFunc ℂ) M) = rationalSeriesHom.toRingHom := by
  apply IsFractionRing.ringHom_ext (A := Polynomial ℂ)
  have hpoly : (rho.toRingHom.comp (algebraMap (RatFunc ℂ) M)).comp
        (algebraMap (Polynomial ℂ) (RatFunc ℂ)) =
      rationalSeriesHom.toRingHom.comp (algebraMap (Polynomial ℂ) (RatFunc ℂ)) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply]
      change rho (algebraMap (RatFunc ℂ) M (algebraMap (Polynomial ℂ) (RatFunc ℂ)
        (algebraMap ℂ (Polynomial ℂ) c))) =
        rationalSeriesHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) (algebraMap ℂ (Polynomial ℂ) c))
      rw [← IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (RatFunc ℂ),
        ← IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) M]
      exact (rho.commutes c).trans (rationalSeriesHom.commutes c).symm
    · change rho (algebraMap (RatFunc ℂ) M (algebraMap (Polynomial ℂ) (RatFunc ℂ) X)) =
        rationalSeriesHom (algebraMap (Polynomial ℂ) (RatFunc ℂ) X)
      rw [rationalSeriesHom_X]
      exact ht
  exact fun p => RingHom.congr_fun hpoly p

lemma algebraic_image_puiseux {M : Type} [Field M] [Algebra ℂ M] [Algebra (RatFunc ℂ) M]
    [IsScalarTower ℂ (RatFunc ℂ) M] [Algebra.IsAlgebraic (RatFunc ℂ) M]
    (rho : M →ₐ[ℂ] PuiseuxAmbient)
    (ht : rho (algebraMap (RatFunc ℂ) M (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X)) =
      HahnSeries.single (1 : ℚ) (1 : ℂ)) (z : M) : IsPuiseux (rho z) := by
  classical
  have hz : IsIntegral (RatFunc ℂ) z := (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  let q := (minpoly (RatFunc ℂ) z).map rationalSeriesHom.toRingHom
  have hq : q ≠ 0 := (minpoly.monic hz).map rationalSeriesHom.toRingHom |>.ne_zero
  have hcoeff : ∀ i, HahnSeries.HasRamBound 1 (q.coeff i) := by
    intro i
    simpa [q] using rationalSeriesHom_puiseux ((minpoly (RatFunc ℂ) z).coeff i)
  have hroot : q.IsRoot (rho z) := by
    have heq := rationalSeriesHom_unique rho ht
    change q.eval (rho z) = 0
    dsimp only [q]
    rw [Polynomial.eval_map]
    rw [← heq]
    rw [← Polynomial.eval₂_map]
    change Polynomial.eval₂ rho.toRingHom (rho.toRingHom z)
      ((minpoly (RatFunc ℂ) z).map (algebraMap (RatFunc ℂ) M)) = 0
    rw [Polynomial.eval₂_at_apply]
    simpa using congrArg rho (minpoly.aeval (RatFunc ℂ) z)
  exact ⟨q.natDegree.factorial, Nat.factorial_pos _,
    (HahnSeries.mem_puiseuxRamSubfield_iff (Nat.factorial_pos _)).mpr
      (HahnSeries.hasRamBound_natDegree_factorial_of_isRoot hq hcoeff hroot)⟩

lemma polynomial_image_nonnegative {M : Type} [Field M] [Algebra ℂ M] [Algebra (RatFunc ℂ) M]
    [IsScalarTower ℂ (RatFunc ℂ) M] (rho : M →ₐ[ℂ] PuiseuxAmbient)
    (ht : rho (algebraMap (RatFunc ℂ) M (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X)) =
      HahnSeries.single (1 : ℚ) (1 : ℂ)) (p : Polynomial ℂ) :
    0 ≤ (rho (algebraMap (RatFunc ℂ) M (algebraMap (Polynomial ℂ) (RatFunc ℂ) p))).orderTop := by
  let f : Polynomial ℂ →+* PuiseuxAmbient :=
    rho.toRingHom.comp ((algebraMap (RatFunc ℂ) M).comp (algebraMap (Polynomial ℂ) (RatFunc ℂ)))
  have hc (c : ℂ) : f (Polynomial.C c) ∈ seriesValuationRing := by
    change rho (algebraMap (RatFunc ℂ) M (algebraMap (Polynomial ℂ) (RatFunc ℂ)
      (algebraMap ℂ (Polynomial ℂ) c))) ∈ seriesValuationRing
    rw [← IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (RatFunc ℂ),
      ← IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) M, rho.commutes]
    rw [mem_seriesValuationRing]
    simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
    by_cases hc : c = 0
    · simp [hc]
    · rw [HahnSeries.orderTop_single hc]
      exact le_rfl
  have hX : f Polynomial.X ∈ seriesValuationRing := by
    change (HahnSeries.addVal ℚ ℂ) (f Polynomial.X) ≥ 0
    change 0 ≤ (f Polynomial.X).orderTop
    change 0 ≤ (rho (algebraMap (RatFunc ℂ) M
      (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X))).orderTop
    rw [ht]
    simp
  have hf : f p ∈ seriesValuationRing := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [map_add] using seriesValuationRing.add_mem _ _ hp hq
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      exact seriesValuationRing.mul_mem _ _ (hc c) (seriesValuationRing.pow_mem hX n)
  exact hf

end APSCounting893.Main



end Component_3

section Component_4

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial HahnSeries
namespace APSCounting893.Main

lemma coeff_zero_mul_nonnegative (x y : PuiseuxAmbient)
    (hx : 0 ≤ x.orderTop) (hy : 0 ≤ y.orderTop) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  by_cases hy0 : y = 0
  · simp [hy0]
  have hxo : 0 ≤ x.order := HahnSeries.zero_le_orderTop_iff.mp hx
  have hyo : 0 ≤ y.order := HahnSeries.zero_le_orderTop_iff.mp hy
  by_cases hxord : x.order = 0
  · by_cases hyord : y.order = 0
    · simpa only [HahnSeries.leadingCoeff_eq, hxord, hyord, add_zero] using HahnSeries.coeff_mul_order_add_order x y
    · have hpos : 0 < y.order := lt_of_le_of_ne hyo (Ne.symm hyord)
      rw [HahnSeries.coeff_eq_zero_of_lt_order hpos, mul_zero]
      apply HahnSeries.coeff_eq_zero_of_lt_order
      rw [HahnSeries.order_mul hx0 hy0, hxord, zero_add]
      exact hpos
  · have hpos : 0 < x.order := lt_of_le_of_ne hxo (Ne.symm hxord)
    rw [HahnSeries.coeff_eq_zero_of_lt_order hpos, zero_mul]
    apply HahnSeries.coeff_eq_zero_of_lt_order
    rw [HahnSeries.order_mul hx0 hy0]
    exact lt_of_lt_of_le hpos (le_add_of_nonneg_right hyo)

noncomputable def seriesResidueHom : seriesValuationRing →+* ℂ where
  toFun s := s.val.coeff 0
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp
  map_mul' x y := coeff_zero_mul_nonnegative x.val y.val x.property y.property

noncomputable def constantSeriesHom : ℂ →+* seriesValuationRing where
  toFun c := ⟨HahnSeries.C c, constant_in_hahnValuationRing c⟩
  map_zero' := Subtype.ext (HahnSeries.C.map_zero)
  map_one' := Subtype.ext (HahnSeries.C.map_one)
  map_add' a b := Subtype.ext (HahnSeries.C.map_add a b)
  map_mul' a b := Subtype.ext (HahnSeries.C.map_mul a b)

lemma seriesResidue_constant (c : ℂ) : seriesResidueHom (constantSeriesHom c) = c := by
  simp [seriesResidueHom, constantSeriesHom]

lemma residue_polynomial_relation {m : ℕ} (p : Polynomials ℂ m)
    (y : Affine PuiseuxAmbient m) (hy : ∀ i, 0 ≤ (y i).orderTop)
    (hrel : MvPolynomial.eval₂ HahnSeries.C y p = 0) :
    MvPolynomial.eval (fun i => (y i).coeff 0) p = 0 := by
  let z : Fin m → seriesValuationRing := fun i => ⟨y i, hy i⟩
  have hz : MvPolynomial.eval₂ constantSeriesHom z p = 0 := by
    apply Subtype.val_injective
    change seriesValuationRing.subtype (MvPolynomial.eval₂ constantSeriesHom z p) = 0
    rw [MvPolynomial.hom_eval₂]
    exact hrel
  have h := congrArg seriesResidueHom hz
  rw [MvPolynomial.hom_eval₂, map_zero] at h
  have hc : seriesResidueHom.comp constantSeriesHom = RingHom.id ℂ := by
    ext c
    exact seriesResidue_constant c
  rw [hc] at h
  exact h

lemma series_eval_substitution {n m : ℕ} (F : PolynomialMap ℂ n m)
    (p : Polynomials ℂ m) (x : Affine PuiseuxAmbient n) :
    MvPolynomial.eval₂ HahnSeries.C x (eval₂Hom MvPolynomial.C F p) =
      MvPolynomial.eval₂ HahnSeries.C (fun j => MvPolynomial.eval₂ HahnSeries.C x (F j)) p := by
  have heq : (MvPolynomial.eval₂Hom HahnSeries.C x).comp (eval₂Hom MvPolynomial.C F) =
      MvPolynomial.eval₂Hom HahnSeries.C (fun j => MvPolynomial.eval₂ HahnSeries.C x (F j)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro j; simp
  exact RingHom.congr_fun heq p

lemma residue_output_mem_imageClosure {n m : ℕ} (F : PolynomialMap ℂ n m)
    (x : Affine PuiseuxAmbient n) (y : Affine PuiseuxAmbient m)
    (hy : ∀ j, y j = MvPolynomial.eval₂ HahnSeries.C x (F j))
    (horder : ∀ j, 0 ≤ (y j).orderTop) :
    (fun j => (y j).coeff 0) ∈ imageClosure F := by
  intro p hp
  have hpker : eval₂Hom MvPolynomial.C F p = 0 := by
    rw [image_vanishingIdeal_eq_kernel] at hp
    exact hp
  have hrel : MvPolynomial.eval₂ HahnSeries.C y p = 0 := by
    have h := congrArg (MvPolynomial.eval₂Hom HahnSeries.C x) hpker
    rw [map_zero] at h
    change MvPolynomial.eval₂ HahnSeries.C x (eval₂Hom MvPolynomial.C F p) = 0 at h
    rw [series_eval_substitution, ← funext hy] at h
    exact h
  simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using
    residue_polynomial_relation p y horder hrel

lemma series_polynomial_nonnegative {m : ℕ} (p : Polynomials ℂ m)
    (y : Affine PuiseuxAmbient m) (hy : ∀ i, 0 ≤ (y i).orderTop) :
    0 ≤ (MvPolynomial.eval₂ HahnSeries.C y p).orderTop := by
  let z : Fin m → seriesValuationRing := fun i => ⟨y i, hy i⟩
  let r := MvPolynomial.eval₂ constantSeriesHom z p
  have heq : r.val = MvPolynomial.eval₂ HahnSeries.C y p := by
    change seriesValuationRing.subtype (MvPolynomial.eval₂ constantSeriesHom z p) = _
    rw [MvPolynomial.hom_eval₂]
    rfl
  rw [← heq]
  exact r.property

lemma monic_from_relation {A : Type} [CommRing A] [Nontrivial A] {d : ℕ} (a : Fin d → A) :
    (Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (a i) * Polynomial.X ^ i.val).Monic := by
  classical
  apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one d
  · apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le (by simp)
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    exact Polynomial.natDegree_mul_le.trans (by simpa using i.isLt.le)
  · have hcoeff (i : Fin d) : (Polynomial.C (a i) * Polynomial.X ^ i.val).coeff d = 0 := by
      simp [ne_of_gt i.isLt, Ne.symm (ne_of_gt i.isLt)]
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow_self, Polynomial.finsetSum_coeff,
      hcoeff, Finset.sum_const_zero, add_zero]

lemma lineSolution_output_integral (F : ReducedMap) (D : LineData F)
    (z : Affine PuiseuxAmbient (F.n + (F.n + 1))) (hz : z ∈ lineSolutions F D) :
    ∀ j : Fin (F.n + 1), PuiseuxIntegral (z (j.natAdd F.n)) := by
  classical
  let x : Affine PuiseuxAmbient F.n := fun i => z (i.castAdd (F.n + 1))
  let y : Affine PuiseuxAmbient (F.n + 1) := fun j => z (j.natAdd F.n)
  have hy : ∀ j, y j = MvPolynomial.eval₂ HahnSeries.C x (F.F j) := hz.2.1
  let v : Affine PuiseuxAmbient F.n := fun j => HahnSeries.C (D.alpha j) * HahnSeries.single (1 : ℚ) (1 : ℂ)
  have hv (j : Fin F.n) : 0 ≤ (v j).orderTop := by
    dsimp only [v]
    rw [HahnSeries.C_apply, HahnSeries.single_mul_single]
    simp only [zero_add, mul_one]
    exact (show (0 : WithTop ℚ) ≤ 1 by norm_num).trans HahnSeries.orderTop_single_le
  have hnorm (j : Fin F.n) : MvPolynomial.eval₂ HahnSeries.C y (normalizationPolynomials D.c j) = v j := by
    change (MvPolynomial.eval₂Hom HahnSeries.C y)
      (MvPolynomial.X j.castSucc - MvPolynomial.C (D.c j) * MvPolynomial.X (Fin.last F.n)) = v j
    simp only [map_sub, map_mul, eval₂Hom_X', eval₂Hom_C]
    exact hz.2.2 j
  intro j
  refine ⟨hz.1 _, ?_⟩
  obtain ⟨d, hd, A, hA⟩ := D.normalization.2.2.2 j
  let Q : Polynomials ℂ (F.n + 1) := MvPolynomial.X j ^ d + ∑ i : Fin d,
    eval₂Hom MvPolynomial.C (normalizationPolynomials D.c) (A i) * MvPolynomial.X j ^ i.val
  have hQI : Q ∈ vanishingIdeal ℂ (imageClosure F.F) := by
    intro w hw
    simpa only [Q, aeval_def, Algebra.algebraMap_self, eval₂_id, map_add, map_sum, map_mul,
      map_pow, eval_X, evaluation_substitution] using hA w hw
  have hQker : eval₂Hom MvPolynomial.C F.F Q = 0 := by
    have hI : Q ∈ vanishingIdeal ℂ (Set.range (evaluate F.F)) := by
      simpa only [imageClosure, vanishingIdeal_zClosure] using hQI
    rw [image_vanishingIdeal_eq_kernel] at hI
    exact hI
  have hseries := congrArg (MvPolynomial.eval₂Hom HahnSeries.C x) hQker
  rw [map_zero] at hseries
  change MvPolynomial.eval₂ HahnSeries.C x (eval₂Hom MvPolynomial.C F.F Q) = 0 at hseries
  rw [series_eval_substitution, ← funext hy] at hseries
  let a : Fin d → PuiseuxAmbient := fun i => MvPolynomial.eval₂ HahnSeries.C v (A i)
  have hcoeff (i : Fin d) : (MvPolynomial.eval₂Hom HahnSeries.C y)
      (eval₂Hom MvPolynomial.C (normalizationPolynomials D.c) (A i)) = a i := by
    change MvPolynomial.eval₂ HahnSeries.C y (eval₂Hom MvPolynomial.C (normalizationPolynomials D.c) (A i)) = a i
    rw [series_eval_substitution, funext hnorm]
  have heq : y j ^ d + ∑ i : Fin d, a i * y j ^ i.val = 0 := by
    change (MvPolynomial.eval₂Hom HahnSeries.C y) Q = 0 at hseries
    simpa only [Q, map_add, map_sum, map_mul, map_pow, eval₂Hom_X', hcoeff] using hseries
  let av : Fin d → seriesValuationRing := fun i => ⟨a i, series_polynomial_nonnegative (A i) v hv⟩
  let qv : Polynomial seriesValuationRing := Polynomial.X ^ d + ∑ i : Fin d,
    Polynomial.C (av i) * Polynomial.X ^ i.val
  let q := qv.map seriesValuationRing.subtype
  apply orderTop_nonnegative_of_monic_root (y j) q
  · exact (monic_from_relation av).map _
  · intro i
    change 0 ≤ (q.coeff i).orderTop
    dsimp only [q]
    rw [Polynomial.coeff_map]
    exact (qv.coeff i).property
  · simpa [q, qv, Polynomial.map_sum, Polynomial.eval_finsetSum, av] using heq

lemma lineSolution_residue_zeroFiber (F : ReducedMap) (D : LineData F)
    (z : Affine PuiseuxAmbient (F.n + (F.n + 1))) (hz : z ∈ lineSolutions F D) :
    outputResidue F z ∈ zeroFiber F D.c := by
  have hint := lineSolution_output_integral F D z hz
  constructor
  · exact residue_output_mem_imageClosure F.F
      (fun i => z (i.castAdd (F.n + 1))) (fun j => z (j.natAdd F.n)) hz.2.1
      (fun j => (hint j).2)
  · funext j
    have h := congrArg (fun s : PuiseuxAmbient => s.coeff 0) (hz.2.2 j)
    simpa [normalization, evaluate, normalizationPolynomials, outputResidue, residue,
      HahnSeries.C_apply, HahnSeries.single_zero_mul_eq_smul] using h

lemma zero_fiber_residues_forward (F : ReducedMap) (D : LineData F) :
    ∀ z ∈ lineSolutions F D,
      (∀ j : Fin (F.n + 1), PuiseuxIntegral (z (j.natAdd F.n))) ∧
        outputResidue F z ∈ zeroFiber F D.c := by
  intro z hz
  exact ⟨lineSolution_output_integral F D z hz, lineSolution_residue_zeroFiber F D z hz⟩

end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma series_power_product_order_bound {n : ℕ} (x : Fin n → PuiseuxAmbient) (e : Fin n → ℕ)
    (q : ℚ) (hX : ∀ i,(q : WithTop ℚ) ≤ (x i).orderTop) (s : Finset (Fin n)) :
    (∑ i∈s,e i) • (q : WithTop ℚ) ≤ (∏ i∈s,x i^e i).orderTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,add_nsmul,HahnSeries.orderTop_mul]
    apply add_le_add _ ih
    exact (nsmul_le_nsmul_right (hX i) (e i)).trans HahnSeries.orderTop_nsmul_le_orderTop_pow
lemma series_polynomial_order_lower_bound {n : ℕ} (p : MvPolynomial (Fin n) ℂ)
    (x : Fin n → PuiseuxAmbient) (q : ℚ) (D : ℕ) (hq : q ≤ 0)
    (hX : ∀ i,(q : WithTop ℚ) ≤ (x i).orderTop)
    (hDegree : p.totalDegree ≤ D) :
    D • (q : WithTop ℚ) ≤ (MvPolynomial.eval₂ HahnSeries.C x p).orderTop := by
  classical
  rw [MvPolynomial.eval₂_eq']
  apply (HahnSeries.addVal ℚ ℂ).map_le_sum
  intro e he
  have hMonomial : (∑ i : Fin n,e i) ≤ D := by
    have h := (MvPolynomial.le_totalDegree he).trans hDegree
    simpa [Finsupp.sum_fintype] using h
  have hq' : (q : WithTop ℚ) ≤ 0 := by exact_mod_cast hq
  have hSmall := nsmul_le_nsmul_left_of_nonpos hq' hMonomial
  have hProduct := series_power_product_order_bound x (fun i => e i) q hX Finset.univ
  have hProd : D • (q : WithTop ℚ) ≤ (∏ i : Fin n,x i^e i).orderTop :=
    hSmall.trans hProduct
  have hCoefficient : 0 ≤ (HahnSeries.C (p.coeff e) : PuiseuxAmbient).orderTop :=
    HahnSeries.orderTop_single_le
  change D • (q : WithTop ℚ) ≤
    (HahnSeries.C (p.coeff e)*(∏ i : Fin n,x i^e i)).orderTop
  rw [HahnSeries.orderTop_mul]
  exact hProd.trans (le_add_of_nonneg_left hCoefficient)
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma coordinate_order_minimum {n : ℕ} (x : Fin n → PuiseuxAmbient) :
    ∃ q : ℚ,q ≤ 0 ∧ (∀ i,q ≤ (x i).order) ∧
      (q=0 ∨ ∃ i,x i ≠ 0 ∧ q=(x i).order) := by
  classical
  let S : Finset ℚ := insert 0 (Finset.univ.image (fun i => (x i).order))
  have hS : S.Nonempty := ⟨0,Finset.mem_insert_self _ _⟩
  let q := S.min' hS
  have hZero : q ≤ 0 := Finset.min'_le S 0 (Finset.mem_insert_self _ _)
  have hCoordinate : ∀ i,q ≤ (x i).order := by
    intro i
    apply Finset.min'_le
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  refine ⟨q,hZero,hCoordinate,?_⟩
  by_cases hq : q=0
  · exact Or.inl hq
  · right
    have hqMem : q∈S := Finset.min'_mem S hS
    have hImage : q∈Finset.univ.image (fun i => (x i).order) :=
      (Finset.mem_insert.mp hqMem).resolve_left hq
    obtain ⟨i,hi,hOrder⟩ := Finset.mem_image.mp hImage
    refine ⟨i,?_,hOrder.symm⟩
    intro hx
    apply hq
    simpa only [hx,HahnSeries.order_zero] using hOrder.symm
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma weighted_order_pos (alpha delta v : ℚ) (d D : ℕ) (hd : 0 < d)
    (hBound : alpha ≤ d • delta) (hPositive : 0 < alpha+(d*D) • v) :
    0 < delta+D • v := by
  have hLarger : 0 < d • delta+(d*D) • v :=
    lt_of_lt_of_le hPositive (add_le_add hBound (le_refl ((d*D) • v)))
  apply (nsmul_pos_iff hd.ne').mp
  simpa only [smul_add,mul_smul] using hLarger
lemma series_weighted_polynomial_suppression {n : ℕ} (p : MvPolynomial (Fin n) ℂ)
    (x : Fin n → PuiseuxAmbient) (a b : PuiseuxAmbient) (d D : ℕ)
    (hd : 0 < d) (hDegree : p.totalDegree ≤ D) (hA : 0 < a.orderTop)
    (hBound : b.orderTop ≤ d • a.orderTop)
    (hX : ∀ i,0 < (b*x i^(d*D)).orderTop) :
    0 < (a*MvPolynomial.eval₂ HahnSeries.C x p).orderTop := by
  classical
  by_cases ha0 : a=0
  · simp [ha0]
  have hb0 : b ≠ 0 := by
    intro hb
    have hFinite : d • a.orderTop ≠ ⊤ := by
      rw [←HahnSeries.order_eq_orderTop_of_ne_zero ha0,←WithTop.coe_nsmul]
      exact WithTop.coe_ne_top
    apply hFinite
    apply top_le_iff.mp
    simpa only [hb,HahnSeries.orderTop_zero] using hBound
  have haOrder : 0 < a.order := by
    have h := hA
    rw [←HahnSeries.order_eq_orderTop_of_ne_zero ha0] at h
    exact_mod_cast h
  have hBoundOrder : b.order ≤ d • a.order := by
    have h := hBound
    rw [←HahnSeries.order_eq_orderTop_of_ne_zero hb0,←HahnSeries.order_eq_orderTop_of_ne_zero ha0,
      ←WithTop.coe_nsmul] at h
    exact_mod_cast h
  have hCoordinate (i : Fin n) (hi : x i ≠ 0) : 0 < a.order+D • (x i).order := by
    have h := hX i
    have hPower : (x i^(d*D)).orderTop=(d*D) • (x i).orderTop :=
      (HahnSeries.addVal ℚ ℂ).map_pow _ _
    rw [HahnSeries.orderTop_mul,hPower,←HahnSeries.order_eq_orderTop_of_ne_zero hb0,
      ←HahnSeries.order_eq_orderTop_of_ne_zero hi,←WithTop.coe_nsmul,←WithTop.coe_add] at h
    have hQ : 0 < b.order+(d*D) • (x i).order := by exact_mod_cast h
    exact weighted_order_pos b.order a.order (x i).order d D hd hBoundOrder hQ
  obtain ⟨q,hq,hqCoordinate,hqAttained⟩ := coordinate_order_minimum x
  have hXTop : ∀ i,(q : WithTop ℚ) ≤ (x i).orderTop := by
    intro i
    by_cases hi : x i=0
    · simp only [hi,HahnSeries.orderTop_zero,le_top]
    · rw [←HahnSeries.order_eq_orderTop_of_ne_zero hi]
      exact_mod_cast hqCoordinate i
  have hCombined : 0 < a.order+D • q := by
    rcases hqAttained with hqZero|⟨i,hi,hqi⟩
    · simpa only [hqZero,smul_zero,add_zero] using haOrder
    · rw [hqi]
      exact hCoordinate i hi
  have hPolynomial := series_polynomial_order_lower_bound p x q D hq hXTop hDegree
  rw [HahnSeries.orderTop_mul,←HahnSeries.order_eq_orderTop_of_ne_zero ha0]
  have hPositive : (0 : WithTop ℚ) < (a.order : WithTop ℚ)+D • (q : WithTop ℚ) := by
    exact_mod_cast hCombined
  exact hPositive.trans_le (add_le_add (le_refl (a.order : WithTop ℚ)) hPolynomial)
end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma series_variable_specialization {n : ℕ} (p : MvPolynomial (Fin n) ℂ)
    (y : Fin n → PuiseuxAmbient) (j : Fin n) (c : ℂ) :
    MvPolynomial.eval₂ HahnSeries.C y
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => if i=j then MvPolynomial.C c else MvPolynomial.X i) p)=
    MvPolynomial.eval₂ HahnSeries.C (Function.update y j (HahnSeries.C c)) p := by
  classical
  have h := series_eval_substitution
    (fun i : Fin n => if i=j then MvPolynomial.C c else MvPolynomial.X i) p y
  have hFunction : (fun i : Fin n =>
      MvPolynomial.eval₂ HahnSeries.C y (if i=j then MvPolynomial.C c else MvPolynomial.X i))=
      Function.update y j (HahnSeries.C c) := by
    funext i
    by_cases hi : i=j
    · subst i
      simp
    · simp [hi,Ne.symm hi]
  simpa only [hFunction] using h
lemma suppressed_variable_specialization {n : ℕ} (p : MvPolynomial (Fin n) ℂ)
    (y : Fin n → PuiseuxAmbient) (j : Fin n) (c : ℂ) (b : PuiseuxAmbient) (d D : ℕ)
    (hd : 0 < d) (hDegree : p.totalDegree ≤ D)
    (hDistance : 0 < (y j-HahnSeries.C c).orderTop)
    (hBound : b.orderTop ≤ d • (y j-HahnSeries.C c).orderTop)
    (hWeighted : ∀ i,0 < (b*y i^(d*D)).orderTop)
    (hValue : 0 < (MvPolynomial.eval₂ HahnSeries.C y p).orderTop) :
    0 < (MvPolynomial.eval₂ HahnSeries.C (Function.update y j (HahnSeries.C c)) p).orderTop := by
  classical
  obtain ⟨H,hFactor,hHDegree⟩ := polynomial_variable_specialization_factor p j c
  have hEvalFactor :
      MvPolynomial.eval₂ HahnSeries.C y p-
        MvPolynomial.eval₂ HahnSeries.C (Function.update y j (HahnSeries.C c)) p=
      (y j-HahnSeries.C c)*MvPolynomial.eval₂ HahnSeries.C y H := by
    have h := congrArg (MvPolynomial.eval₂Hom HahnSeries.C y) hFactor
    change MvPolynomial.eval₂ HahnSeries.C y
      (p-MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => if i=j then MvPolynomial.C c else MvPolynomial.X i) p)=
      MvPolynomial.eval₂ HahnSeries.C y ((MvPolynomial.X j-MvPolynomial.C c)*H) at h
    simpa only [MvPolynomial.eval₂_sub,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X,
      MvPolynomial.eval₂_C,series_variable_specialization] using h
  have hSuppression := series_weighted_polynomial_suppression H y
    (y j-HahnSeries.C c) b d D hd (hHDegree.trans hDegree) hDistance hBound hWeighted
  have hDifference : 0 < (MvPolynomial.eval₂ HahnSeries.C y p-
      MvPolynomial.eval₂ HahnSeries.C (Function.update y j (HahnSeries.C c)) p).orderTop := by
    rw [hEvalFactor]
    exact hSuppression
  have hPositive := (lt_min hValue hDifference).trans_le
    (HahnSeries.min_orderTop_le_orderTop_sub (x:=MvPolynomial.eval₂ HahnSeries.C y p)
      (y:=MvPolynomial.eval₂ HahnSeries.C y p-
        MvPolynomial.eval₂ HahnSeries.C (Function.update y j (HahnSeries.C c)) p))
  simpa only [sub_sub_cancel] using hPositive
end APSCounting893.Main
end Component_8

section Component_9

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open HahnSeries
namespace APSCounting893.Main

lemma ramBound_mul_right {e f : ℕ} (he : 0 < e) (hf : 0 < f)
    {s : PuiseuxAmbient} (hs : HahnSeries.HasRamBound e s) :
    HahnSeries.HasRamBound (e * f) s := by
  intro q hq
  obtain ⟨k, hk⟩ := hs hq
  refine ⟨k * (f : ℤ), ?_⟩
  rw [← hk]
  have he0 : (e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  have hf0 : (f : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hf.ne'
  push_cast
  field_simp

lemma isPuiseux_zero : IsPuiseux (0 : PuiseuxAmbient) := by
  exact ⟨1, by decide, (HahnSeries.puiseuxRamSubfield ℂ (by decide : 0 < 1)).zero_mem⟩

lemma isPuiseux_one : IsPuiseux (1 : PuiseuxAmbient) := by
  exact ⟨1, by decide, (HahnSeries.puiseuxRamSubfield ℂ (by decide : 0 < 1)).one_mem⟩

lemma isPuiseux_single (q : ℚ) (c : ℂ) : IsPuiseux (HahnSeries.single q c) := by
  refine ⟨q.den, q.den_pos, (HahnSeries.mem_puiseuxRamSubfield_iff q.den_pos).mpr ?_⟩
  intro r hr
  have hrq : r = q := by
    by_contra h
    exact hr (HahnSeries.coeff_single_of_ne h)
  subst r
  exact ⟨q.num, Rat.num_div_den q⟩

lemma isPuiseux_inv {s : PuiseuxAmbient} (hs : IsPuiseux s) : IsPuiseux s⁻¹ := by
  obtain ⟨e, he, hs⟩ := hs
  exact ⟨e, he, (HahnSeries.puiseuxRamSubfield ℂ he).inv_mem hs⟩

lemma isPuiseux_mul {s t : PuiseuxAmbient} (hs : IsPuiseux s) (ht : IsPuiseux t) :
    IsPuiseux (s * t) := by
  obtain ⟨e, he, hs⟩ := hs
  obtain ⟨f, hf, ht⟩ := ht
  refine ⟨e * f, Nat.mul_pos he hf, ?_⟩
  have hs' := ramBound_mul_right he hf ((HahnSeries.mem_puiseuxRamSubfield_iff he).mp hs)
  have ht' := ramBound_mul_right hf he ((HahnSeries.mem_puiseuxRamSubfield_iff hf).mp ht)
  rw [Nat.mul_comm f e] at ht'
  exact (HahnSeries.puiseuxRamSubfield ℂ (Nat.mul_pos he hf)).mul_mem
    ((HahnSeries.mem_puiseuxRamSubfield_iff (Nat.mul_pos he hf)).mpr hs')
    ((HahnSeries.mem_puiseuxRamSubfield_iff (Nat.mul_pos he hf)).mpr ht')

lemma isPuiseux_div {s t : PuiseuxAmbient} (hs : IsPuiseux s) (ht : IsPuiseux t) :
    IsPuiseux (s / t) := by
  rw [div_eq_mul_inv]
  exact isPuiseux_mul hs (isPuiseux_inv ht)

lemma positive_orderTop_of_integral_residue_zero (s : PuiseuxAmbient)
    (hs : 0 ≤ s.orderTop) (hres : s.coeff 0 = 0) : 0 < s.orderTop := by
  by_cases hzero : s = 0
  · simp [hzero]
  have horder : 0 ≤ s.order := HahnSeries.zero_le_orderTop_iff.mp hs
  have hne : s.order ≠ 0 := by
    intro h
    have hlead := HahnSeries.leadingCoeff_ne_zero.mpr hzero
    rw [HahnSeries.leadingCoeff_eq, h] at hlead
    exact hlead hres
  exact HahnSeries.zero_lt_orderTop_of_order (lt_of_le_of_ne horder (Ne.symm hne))

lemma normalize_puiseux_coordinates {n : ℕ} (w : Fin n → PuiseuxAmbient)
    (hw : ∀ j, IsPuiseux (w j)) (hn : ∃ j, w j ≠ 0) :
    ∃ a : PuiseuxAmbient, a ≠ 0 ∧ IsPuiseux a ∧
      (∀ j, 0 ≤ (a * w j).orderTop) ∧ ∃ j, (a * w j).orderTop = 0 := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun j => w j ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨j, hj⟩ := hn
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image S (fun i => (w i).order) hS
  have hj0 : w j ≠ 0 := (Finset.mem_filter.mp hj).2
  let a : PuiseuxAmbient := HahnSeries.single (-(w j).order) (1 : ℂ)
  have ha : a ≠ 0 := by simp [a]
  have hao : a.order = -(w j).order := HahnSeries.order_single one_ne_zero
  refine ⟨a, ha, isPuiseux_single _ _, ?_, j, ?_⟩
  · intro i
    by_cases hi : w i = 0
    · simp [hi]
    · have hle : (w j).order ≤ (w i).order :=
        hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (mul_ne_zero ha hi), HahnSeries.order_mul ha hi, hao]
      have hh : 0 ≤ -(w j).order + (w i).order := by linarith
      exact_mod_cast hh
  · rw [← HahnSeries.order_eq_orderTop_of_ne_zero (mul_ne_zero ha hj0), HahnSeries.order_mul ha hj0, hao]
    simp

end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma series_sub_constant_nonnegative (z : PuiseuxAmbient) (hz : 0 ≤ z.orderTop) (c : ℂ) :
    0 ≤ (z-HahnSeries.C c).orderTop := by
  apply le_trans _ HahnSeries.min_orderTop_le_orderTop_sub
  apply le_min hz
  exact HahnSeries.orderTop_single_le
lemma series_residue_distance_positive (z : PuiseuxAmbient) (hz : 0 ≤ z.orderTop) :
    0 < (z-HahnSeries.C (z.coeff 0)).orderTop := by
  apply positive_orderTop_of_integral_residue_zero _
    (series_sub_constant_nonnegative z hz (z.coeff 0))
  simp
lemma series_away_residue_order_zero (z : PuiseuxAmbient) (hz : 0 ≤ z.orderTop) (c : ℂ)
    (hc : c ≠ z.coeff 0) : (z-HahnSeries.C c).orderTop=0 := by
  have hNonneg := series_sub_constant_nonnegative z hz c
  have hCoeff : (z-HahnSeries.C c).coeff 0 ≠ 0 := by
    simpa using (sub_ne_zero.mpr hc.symm : z.coeff 0-c ≠ 0)
  apply le_antisymm _ hNonneg
  apply le_of_not_gt
  intro hPos
  exact hCoeff (HahnSeries.coeff_eq_zero_of_lt_orderTop hPos)
lemma series_factor_order_le_residue_distance (z : PuiseuxAmbient) (hz : 0 ≤ z.orderTop)
    (c : ℂ) : (z-HahnSeries.C c).orderTop ≤
      (z-HahnSeries.C (z.coeff 0)).orderTop := by
  by_cases hc : c=z.coeff 0
  · rw [hc]
  · rw [series_away_residue_order_zero z hz c hc]
    exact le_of_lt (series_residue_distance_positive z hz)
lemma series_product_order_le_residue_distance (z : PuiseuxAmbient) (hz : 0 ≤ z.orderTop)
    (s : Multiset ℂ) :
    ((s.map (fun c => z-HahnSeries.C c)).prod).orderTop ≤
      s.card • (z-HahnSeries.C (z.coeff 0)).orderTop := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons c s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,HahnSeries.orderTop_mul,Multiset.card_cons,
      add_nsmul,one_nsmul]
    exact (add_le_add (series_factor_order_le_residue_distance z hz c) ih).trans_eq (add_comm _ _)
lemma monic_polynomial_order_le_residue_distance (p : Polynomial ℂ) (hp : p.Monic)
    (z : PuiseuxAmbient) (hz : 0 ≤ z.orderTop) :
    (Polynomial.eval₂ HahnSeries.C z p).orderTop ≤
      p.natDegree • (z-HahnSeries.C (z.coeff 0)).orderTop := by
  have hSplits : p.Splits := IsAlgClosed.splits p
  have hFactor : Polynomial.eval₂ HahnSeries.C z p=
      ((p.roots.map (fun c => z-HahnSeries.C c)).prod) := by
    have h := congrArg (fun q : Polynomial ℂ =>
      Polynomial.eval₂ (HahnSeries.C : ℂ →+* PuiseuxAmbient) z q)
      (hSplits.eq_prod_roots_of_monic hp)
    simpa only [Polynomial.eval₂_multiset_prod,Multiset.map_map,Function.comp_def,
      Polynomial.eval₂_sub,Polynomial.eval₂_X,Polynomial.eval₂_C] using h
  rw [hFactor,hSplits.natDegree_eq_card_roots]
  exact series_product_order_le_residue_distance z hz p.roots
end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma monic_parameter_specialization_proof {n : ℕ} (g : Polynomial ℂ) (hg : g.Monic)
    (hDegreeG : 0 < g.natDegree) (y : Fin n → PuiseuxAmbient) (j : Fin n)
    (p : MvPolynomial (Fin n) ℂ) (D : ℕ) (hDegree : p.totalDegree ≤ D)
    (hG : 0 < (Polynomial.eval₂ HahnSeries.C (y j) g).orderTop)
    (hWeighted : ∀ i,0 <
      ((Polynomial.eval₂ HahnSeries.C (y j) g)*y i^(g.natDegree*D)).orderTop)
    (hValue : 0 < (MvPolynomial.eval₂ HahnSeries.C y p).orderTop) :
    g.eval ((y j).coeff 0)=0 ∧
      0 < (MvPolynomial.eval₂ HahnSeries.C
        (Function.update y j (HahnSeries.C ((y j).coeff 0))) p).orderTop := by
  obtain ⟨hIntegral,hRoot⟩ := approximate_monic_root_residue g hg hDegreeG (y j) hG
  refine ⟨hRoot,?_⟩
  exact suppressed_variable_specialization p y j ((y j).coeff 0)
    (Polynomial.eval₂ HahnSeries.C (y j) g) g.natDegree D hDegreeG hDegree
    (series_residue_distance_positive (y j) hIntegral)
    (monic_polynomial_order_le_residue_distance g hg (y j) hIntegral) hWeighted hValue
end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma algebraic_parameter_specialization_proof {n : ℕ} (g : Polynomial ℂ)
    (hDegreeG : 0 < g.natDegree) (y : Fin n → PuiseuxAmbient) (j : Fin n)
    (p : MvPolynomial (Fin n) ℂ) (D : ℕ) (hDegree : p.totalDegree ≤ D)
    (hG : 0 < (Polynomial.eval₂ HahnSeries.C (y j) g).orderTop)
    (hWeighted : ∀ i,0 <
      ((Polynomial.eval₂ HahnSeries.C (y j) g)*y i^(g.natDegree*D)).orderTop)
    (hValue : 0 < (MvPolynomial.eval₂ HahnSeries.C y p).orderTop) :
    g.eval ((y j).coeff 0)=0 ∧
      0 < (MvPolynomial.eval₂ HahnSeries.C
        (Function.update y j (HahnSeries.C ((y j).coeff 0))) p).orderTop := by
  have hg0 : g ≠ 0 := by
    intro h
    simpa only [h,Polynomial.natDegree_zero,Nat.lt_irrefl] using hDegreeG
  have hLeading : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0
  let normalized := g*Polynomial.C (g.leadingCoeff⁻¹)
  have hMonic : normalized.Monic := Polynomial.monic_mul_leadingCoeff_inv hg0
  have hDegreeNormalized : normalized.natDegree=g.natDegree :=
    Polynomial.natDegree_mul_C (inv_ne_zero hLeading)
  have hConstant : (HahnSeries.C (g.leadingCoeff⁻¹) : PuiseuxAmbient).orderTop=0 := by
    change (HahnSeries.single (0 : ℚ) (g.leadingCoeff⁻¹)).orderTop=0
    exact HahnSeries.orderTop_single (inv_ne_zero hLeading)
  have hEvalOrder (z : PuiseuxAmbient) :
      (Polynomial.eval₂ HahnSeries.C z normalized).orderTop=
        (Polynomial.eval₂ HahnSeries.C z g).orderTop := by
    simp only [normalized,Polynomial.eval₂_mul,Polynomial.eval₂_C,
      HahnSeries.orderTop_mul,hConstant,add_zero]
  have hGNormalized : 0 < (Polynomial.eval₂ HahnSeries.C (y j) normalized).orderTop := by
    rw [hEvalOrder]
    exact hG
  have hWeightedNormalized : ∀ i,0 <
      ((Polynomial.eval₂ HahnSeries.C (y j) normalized)*y i^(normalized.natDegree*D)).orderTop := by
    intro i
    simpa only [HahnSeries.orderTop_mul,hEvalOrder,hDegreeNormalized] using hWeighted i
  obtain ⟨hRoot,hSpecialized⟩ := monic_parameter_specialization_proof normalized hMonic
    (by rw [hDegreeNormalized];exact hDegreeG) y j p D hDegree hGNormalized hWeightedNormalized hValue
  refine ⟨?_,hSpecialized⟩
  change Polynomial.eval ((y j).coeff 0) (g*Polynomial.C (g.leadingCoeff⁻¹))=0 at hRoot
  rw [Polynomial.eval_mul,Polynomial.eval_C] at hRoot
  exact (mul_eq_zero.mp hRoot).resolve_right (inv_ne_zero hLeading)
end APSCounting893.Main
end Component_12

open APSCounting893.Main
theorem solution {n : ℕ} (g : Polynomial ℂ)
    (hDegreeG : 0 < g.natDegree) (y : Fin n → PuiseuxAmbient) (j : Fin n)
    (p : MvPolynomial (Fin n) ℂ) (D : ℕ) (hDegree : p.totalDegree ≤ D)
    (hG : 0 < (Polynomial.eval₂ HahnSeries.C (y j) g).orderTop)
    (hWeighted : ∀ i,0 <
      ((Polynomial.eval₂ HahnSeries.C (y j) g)*y i^(g.natDegree*D)).orderTop)
    (hValue : 0 < (MvPolynomial.eval₂ HahnSeries.C y p).orderTop) :
    g.eval ((y j).coeff 0)=0 ∧
      0 < (MvPolynomial.eval₂ HahnSeries.C
        (Function.update y j (HahnSeries.C ((y j).coeff 0))) p).orderTop := by
  exact APSCounting893.Main.algebraic_parameter_specialization_proof g hDegreeG y j p D hDegree hG hWeighted hValue
