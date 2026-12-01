-- Prove2me | solution 1 for APSCounting893.Main.algebraic_laurent_multivariate_trailing_product
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:18:12.779051+00:00
-- url     : https://prove2.me/submissions/42a456f3-85d4-4cb7-85fa-4726bdb2cfed

import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
import Mathlib
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Theorems.hex_53.hex_e6.Thm_APSCounting893_Main_algebraic_laurent_valuation_residue_model
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open HahnSeries
namespace APSCounting893.Main

noncomputable def nonnegativeHahnRing (K : Type) [Field K] : ValuationSubring (HahnSeries ℚ K) :=
  (AddValuation.toValuation (HahnSeries.addVal ℚ K)).valuationSubring

lemma hahn_coeff_zero_mul_nonnegative {K : Type} [Field K] (x y : HahnSeries ℚ K)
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

noncomputable def hahnResidueHom (K : Type) [Field K] : nonnegativeHahnRing K →+* K where
  toFun x := x.val.coeff 0
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp
  map_mul' x y := hahn_coeff_zero_mul_nonnegative x.val y.val x.property y.property

noncomputable def hahnConstantLift (K : Type) [Field K] : K →+* nonnegativeHahnRing K where
  toFun c := ⟨HahnSeries.C c, by
    change 0 ≤ (HahnSeries.C c : HahnSeries ℚ K).orderTop
    rw [HahnSeries.zero_le_orderTop_iff, HahnSeries.order_C]⟩
  map_zero' := Subtype.ext HahnSeries.C.map_zero
  map_one' := Subtype.ext HahnSeries.C.map_one
  map_add' a b := Subtype.ext (HahnSeries.C.map_add a b)
  map_mul' a b := Subtype.ext (HahnSeries.C.map_mul a b)

lemma hahnResidue_constant {K : Type} [Field K] (c : K) :
    hahnResidueHom K (hahnConstantLift K c) = c := by simp [hahnResidueHom, hahnConstantLift]

lemma hahnResidue_single_one {K : Type} [Field K] :
    ∃ x : nonnegativeHahnRing K, x.val = HahnSeries.single (1 : ℚ) (1 : K) ∧ hahnResidueHom K x = 0 := by
  refine ⟨⟨HahnSeries.single (1 : ℚ) (1 : K), ?_⟩, rfl, ?_⟩
  · change 0 ≤ (HahnSeries.single (1 : ℚ) (1 : K)).orderTop
    rw [HahnSeries.orderTop_single]
    · norm_num
    · exact one_ne_zero
  · simp [hahnResidueHom, HahnSeries.coeff_single_of_ne]

end APSCounting893.Main
end Component_0

section Component_1

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

noncomputable def hahnCoefficientMap {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) : HahnSeries ℚ R →+* HahnSeries ℚ S where
  toFun x := x.map f
  map_zero' := by ext q; simp
  map_one' := by ext q; simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]; split_ifs <;> simp
  map_add' x y := by ext q; simp
  map_mul' x y := HahnSeries.map_mul f.toNonUnitalRingHom

lemma hahnCoefficientMap_coeff {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (x : HahnSeries ℚ R) (q : ℚ) :
    (hahnCoefficientMap f x).coeff q = f (x.coeff q) := rfl

lemma hahnCoefficientMap_single {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (q : ℚ) (r : R) :
    hahnCoefficientMap f (HahnSeries.single q r) = HahnSeries.single q (f r) := by
  ext t
  simp only [hahnCoefficientMap_coeff, HahnSeries.coeff_single]
  split_ifs <;> simp

lemma hahnCoefficientMap_regular {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (x : HahnSeries ℚ R) (hx : 0 ≤ x.orderTop) :
    0 ≤ (hahnCoefficientMap f x).orderTop := by
  apply HahnSeries.le_orderTop_iff_forall.mpr
  intro q hq
  rw [hahnCoefficientMap_coeff, HahnSeries.coeff_eq_zero_of_lt_orderTop (hq.trans_le hx), map_zero]

noncomputable def polynomialToHahn {K : Type} [CommRing K] :
    Polynomial (HahnSeries ℚ K) →+* HahnSeries ℚ (Polynomial K) :=
  Polynomial.eval₂RingHom (hahnCoefficientMap Polynomial.C) (HahnSeries.C Polynomial.X)

lemma polynomialToHahn_C {K : Type} [CommRing K] (x : HahnSeries ℚ K) :
    polynomialToHahn (Polynomial.C x) = hahnCoefficientMap Polynomial.C x := by
  simp [polynomialToHahn]

lemma polynomialToHahn_X {K : Type} [CommRing K] :
    polynomialToHahn (Polynomial.X : Polynomial (HahnSeries ℚ K)) = HahnSeries.C Polynomial.X := by
  simp [polynomialToHahn]

lemma polynomialToHahn_linear {K : Type} [CommRing K] (x : HahnSeries ℚ K) :
    polynomialToHahn (Polynomial.X - Polynomial.C x) =
      HahnSeries.C Polynomial.X - hahnCoefficientMap Polynomial.C x := by
  rw [map_sub, polynomialToHahn_X, polynomialToHahn_C]

lemma hahn_coeff_zero_mul_regular {R : Type} [CommRing R] [IsDomain R]
    (x y : HahnSeries ℚ R) (hx : 0 ≤ x.orderTop) (hy : 0 ≤ y.orderTop) :
    (x*y).coeff 0 = x.coeff 0 * y.coeff 0 := by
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

end APSCounting893.Main
end Component_1

section Component_2

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma hahn_regular_mul {R : Type} [CommRing R] [IsDomain R]
    {x y : HahnSeries ℚ R} (hx : 0 ≤ x.orderTop) (hy : 0 ≤ y.orderTop) :
    0 ≤ (x*y).orderTop := by
  rw [HahnSeries.orderTop_mul]
  exact add_nonneg hx hy

lemma hahn_regular_pow {R : Type} [CommRing R] [IsDomain R]
    {x : HahnSeries ℚ R} (hx : 0 ≤ x.orderTop) (n : ℕ) : 0 ≤ (x^n).orderTop := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact hahn_regular_mul ih hx

lemma hahn_coeff_zero_pow_regular {R : Type} [CommRing R] [IsDomain R]
    {x : HahnSeries ℚ R} (hx : 0 ≤ x.orderTop) (n : ℕ) :
    (x^n).coeff 0 = x.coeff 0 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, hahn_coeff_zero_mul_regular _ _ (hahn_regular_pow hx n) hx, ih, pow_succ]

lemma hahn_regular_prod {R ι : Type} [CommRing R] [IsDomain R]
    (s : Finset ι) (x : ι → HahnSeries ℚ R) (hx : ∀ i ∈ s, 0 ≤ (x i).orderTop) :
    0 ≤ (∏ i ∈ s, x i).orderTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact hahn_regular_mul (hx a (Finset.mem_insert_self _ _))
      (ih (fun i hi => hx i (Finset.mem_insert_of_mem hi)))

lemma hahn_coeff_zero_prod_regular {R ι : Type} [CommRing R] [IsDomain R]
    (s : Finset ι) (x : ι → HahnSeries ℚ R) (hx : ∀ i ∈ s, 0 ≤ (x i).orderTop) :
    (∏ i ∈ s, x i).coeff 0 = ∏ i ∈ s, (x i).coeff 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      hahn_coeff_zero_mul_regular _ _ (hx a (Finset.mem_insert_self _ _))
        (hahn_regular_prod s x (fun i hi => hx i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))]

lemma polynomialToHahn_linear_regular {K : Type} [Field K]
    (x : HahnSeries ℚ K) (hx : 0 ≤ x.orderTop) :
    0 ≤ (polynomialToHahn (Polynomial.X - Polynomial.C x)).orderTop := by
  rw [polynomialToHahn_linear]
  apply le_trans _ HahnSeries.min_orderTop_le_orderTop_sub
  apply le_min
  · rw [HahnSeries.zero_le_orderTop_iff, HahnSeries.order_C]
  · exact hahnCoefficientMap_regular Polynomial.C x hx

lemma polynomialToHahn_linear_coeff_zero {K : Type} [Field K]
    (x : HahnSeries ℚ K) :
    (polynomialToHahn (Polynomial.X - Polynomial.C x)).coeff 0 =
      Polynomial.X - Polynomial.C (x.coeff 0) := by
  rw [polynomialToHahn_linear, HahnSeries.coeff_sub, hahnCoefficientMap_coeff]
  simp [HahnSeries.C_apply]

lemma polynomialToHahn_product_linear_coeff_zero {K ι : Type} [Field K]
    (s : Finset ι) (x : ι → HahnSeries ℚ K) (mu : ι → ℕ)
    (hx : ∀ i ∈ s, 0 ≤ (x i).orderTop) :
    (polynomialToHahn (∏ i ∈ s, (Polynomial.X - Polynomial.C (x i)) ^ mu i)).coeff 0 =
      ∏ i ∈ s, (Polynomial.X - Polynomial.C ((x i).coeff 0)) ^ mu i := by
  rw [map_prod]
  simp only [map_pow]
  rw [hahn_coeff_zero_prod_regular s _ (fun i hi =>
    hahn_regular_pow (polynomialToHahn_linear_regular _ (hx i hi)) _)]
  apply Finset.prod_congr rfl
  intro i hi
  rw [hahn_coeff_zero_pow_regular (polynomialToHahn_linear_regular _ (hx i hi)),
    polynomialToHahn_linear_coeff_zero]

end APSCounting893.Main
end Component_2

section Component_3

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial HahnSeries
namespace APSCounting893.Main

noncomputable def mvPolynomialToHahn {K σ : Type} [CommRing K] :
    MvPolynomial σ (HahnSeries ℚ K) →+* HahnSeries ℚ (MvPolynomial σ K) :=
  MvPolynomial.eval₂Hom (hahnCoefficientMap MvPolynomial.C) (fun i => HahnSeries.C (MvPolynomial.X i))

lemma mvPolynomialToHahn_C {K σ : Type} [CommRing K] (s : HahnSeries ℚ K) :
    mvPolynomialToHahn (MvPolynomial.C s : MvPolynomial σ (HahnSeries ℚ K)) =
      hahnCoefficientMap MvPolynomial.C s := by simp [mvPolynomialToHahn]

lemma mvPolynomialToHahn_X {K σ : Type} [CommRing K] (i : σ) :
    mvPolynomialToHahn (MvPolynomial.X i : MvPolynomial σ (HahnSeries ℚ K)) =
      HahnSeries.C (MvPolynomial.X i) := by simp [mvPolynomialToHahn]

lemma mvPolynomialToHahn_monomial {K σ : Type} [CommRing K]
    (e : σ →₀ ℕ) (s : HahnSeries ℚ K) :
    mvPolynomialToHahn (MvPolynomial.monomial e s) =
      hahnCoefficientMap MvPolynomial.C s * HahnSeries.C (MvPolynomial.monomial e (1 : K)) := by
  classical
  rw [mvPolynomialToHahn,MvPolynomial.eval₂Hom_monomial]
  have hp : e.prod (fun i k => (HahnSeries.C (MvPolynomial.X i) : HahnSeries ℚ (MvPolynomial σ K)) ^ k) =
      HahnSeries.C (MvPolynomial.monomial e (1 : K)) := by
    rw [MvPolynomial.monomial_eq,MvPolynomial.C_1,one_mul]
    simp only [Finsupp.prod,map_prod,map_pow]
  rw [hp]

lemma mvPolynomialToHahn_monomial_coeff {K σ : Type} [CommRing K]
    (e : σ →₀ ℕ) (s : HahnSeries ℚ K) (q : ℚ) :
    (mvPolynomialToHahn (MvPolynomial.monomial e s)).coeff q =
      MvPolynomial.monomial e (s.coeff q) := by
  rw [mvPolynomialToHahn_monomial,HahnSeries.C_apply,HahnSeries.coeff_mul_single,
    sub_zero,hahnCoefficientMap_coeff,MvPolynomial.C_mul_monomial, mul_one]

lemma mvPolynomialToHahn_coeff {K σ : Type} [CommRing K]
    (p : MvPolynomial σ (HahnSeries ℚ K)) (q : ℚ) :
    (mvPolynomialToHahn p).coeff q = ∑ e ∈ p.support, MvPolynomial.monomial e ((p.coeff e).coeff q) := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum,HahnSeries.coeff_sum]
  apply Finset.sum_congr rfl
  intro e he
  exact mvPolynomialToHahn_monomial_coeff e _ q

lemma mvPolynomialToHahn_regular {K σ : Type} [CommRing K] [IsDomain K]
    (p : MvPolynomial σ (HahnSeries ℚ K))
    (hp : ∀ e, 0 ≤ (p.coeff e).orderTop) : 0 ≤ (mvPolynomialToHahn p).orderTop := by
  apply HahnSeries.le_orderTop_iff_forall.mpr
  intro q hq
  rw [mvPolynomialToHahn_coeff]
  apply Finset.sum_eq_zero
  intro e he
  rw [HahnSeries.coeff_eq_zero_of_lt_orderTop (hq.trans_le (hp e)),MvPolynomial.monomial_zero]

end APSCounting893.Main
end Component_3

section Component_4

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma polynomial_hahn_orderTop {R : Type} [CommRing R]
    (p : Polynomial R) (hp : p ≠ 0) :
    (algebraMap (Polynomial R) (HahnSeries ℚ R) p).orderTop = (p.natTrailingDegree : ℚ) := by
  let f := HahnSeries.toPowerSeries.symm (p : PowerSeries R)
  have hnat : f.orderTop = (p.natTrailingDegree : WithTop ℕ) := by
    apply HahnSeries.orderTop_eq_of_le
    · change PowerSeries.coeff p.natTrailingDegree (p : PowerSeries R) ≠ 0
      simpa using (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp)
    · intro j hj
      apply Polynomial.natTrailingDegree_le_of_ne_zero
      change PowerSeries.coeff j (p : PowerSeries R) ≠ 0 at hj
      simpa using hj
  change (HahnSeries.embDomain (Nat.castOrderEmbedding (α := ℚ)) f).orderTop = _
  rw [HahnSeries.orderTop_embDomain, hnat]
  rfl

lemma polynomial_hahn_coeff_nat {R : Type} [CommRing R] (p : Polynomial R) (n : ℕ) :
    (algebraMap (Polynomial R) (HahnSeries ℚ R) p).coeff (n : ℚ) = p.coeff n := by
  rw [Polynomial.algebraMap_hahnSeries_apply, HahnSeries.ofPowerSeries_apply_coeff]
  simp

lemma polynomial_hahn_leadingCoeff {R : Type} [CommRing R] (p : Polynomial R) :
    (algebraMap (Polynomial R) (HahnSeries ℚ R) p).leadingCoeff = p.trailingCoeff := by
  by_cases hp : p = 0
  · simp [hp, Polynomial.trailingCoeff, Polynomial.natTrailingDegree_zero]
  have hh := polynomial_hahn_orderTop p hp
  have ho : (algebraMap (Polynomial R) (HahnSeries ℚ R) p).order = (p.natTrailingDegree : ℚ) := by
    have hp' : algebraMap (Polynomial R) (HahnSeries ℚ R) p ≠ 0 := by
      intro hz
      apply hp
      exact (Polynomial.algebraMap_hahnSeries_injective (Γ := ℚ) (R := R)) (by simpa only [map_zero] using hz)
    rw [HahnSeries.orderTop_of_ne_zero hp'] at hh
    rw [HahnSeries.order_of_ne hp']
    exact WithTop.coe_inj.mp hh
  rw [HahnSeries.leadingCoeff_eq, ho, polynomial_hahn_coeff_nat]
  rfl

end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma mvPolynomialToHahn_map_constants {K σ : Type} [CommRing K]
    (p : MvPolynomial σ K) :
    mvPolynomialToHahn (MvPolynomial.map (HahnSeries.C : K →+* HahnSeries ℚ K) p) = HahnSeries.C p := by
  have hh : (mvPolynomialToHahn (K := K) (σ := σ)).comp
      (MvPolynomial.map (HahnSeries.C : K →+* HahnSeries ℚ K)) = HahnSeries.C := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, MvPolynomial.map_C, mvPolynomialToHahn_C]
      rw [show HahnSeries.C c = HahnSeries.single (0 : ℚ) c from rfl, hahnCoefficientMap_single]
      rfl
    · intro i
      simp only [RingHom.comp_apply, MvPolynomial.map_X, mvPolynomialToHahn_X]
  exact RingHom.congr_fun hh p

lemma polynomial_multivariate_hahn_evaluation {K σ : Type} [CommRing K]
    (p : Polynomial (MvPolynomial σ K)) :
    mvPolynomialToHahn (Polynomial.eval₂
      (MvPolynomial.map (HahnSeries.C : K →+* HahnSeries ℚ K))
      (MvPolynomial.C (HahnSeries.single (1 : ℚ) (1 : K))) p) =
      algebraMap (Polynomial (MvPolynomial σ K)) (HahnSeries ℚ (MvPolynomial σ K)) p := by
  have hh : (mvPolynomialToHahn (K := K) (σ := σ)).comp
      (Polynomial.eval₂RingHom (MvPolynomial.map (HahnSeries.C : K →+* HahnSeries ℚ K))
        (MvPolynomial.C (HahnSeries.single (1 : ℚ) (1 : K)))) =
      algebraMap (Polynomial (MvPolynomial σ K)) (HahnSeries ℚ (MvPolynomial σ K)) := by
    apply Polynomial.ringHom_ext
    · intro q
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        mvPolynomialToHahn_map_constants]
      simp only [Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_C, HahnSeries.ofPowerSeries_C]
    · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        mvPolynomialToHahn_C, hahnCoefficientMap_single]
      simp only [Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_X, HahnSeries.ofPowerSeries_X,
        MvPolynomial.C_1]
  exact RingHom.congr_fun hh p
end APSCounting893.Main
end Component_5

section Component_6

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open HahnSeries
namespace APSCounting893.Main

noncomputable def regularHahnSubring (R : Type) [CommRing R] [IsDomain R] : Subring (HahnSeries ℚ R) where
  carrier := {x | 0 ≤ x.orderTop}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {x y} hx hy := by
    change 0 ≤ (x+y).orderTop
    exact (le_min hx hy).trans HahnSeries.min_orderTop_le_orderTop_add
  neg_mem' hx := by simpa using hx
  mul_mem' hx hy := hahn_regular_mul hx hy

noncomputable def regularHahnResidueHom (R : Type) [CommRing R] [IsDomain R] :
    regularHahnSubring R →+* R where
  toFun x := x.1.coeff 0
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp
  map_mul' x y := by
    apply hahn_coeff_zero_mul_regular
    · exact x.2
    · exact y.2

lemma regularHahnSubring_C {R : Type} [CommRing R] [IsDomain R] (r : R) :
    0 ≤ (HahnSeries.C r : HahnSeries ℚ R).orderTop := by
  rw [HahnSeries.zero_le_orderTop_iff,HahnSeries.order_C]

lemma leadingCoeff_eq_coeff_zero_of_regular {R : Type} [CommRing R] [IsDomain R]
    (x : HahnSeries ℚ R) (hx : 0 ≤ x.orderTop) (hc : x.coeff 0 ≠ 0) : x.leadingCoeff = x.coeff 0 := by
  have htop : x.orderTop = 0 := by
    apply HahnSeries.orderTop_eq_of_le
    · exact hc
    · intro q hq
      by_contra h
      have hqneg : q < 0 := lt_of_not_ge h
      have hcast : (q : WithTop ℚ) < 0 := by exact_mod_cast hqneg
      exact hq (HahnSeries.coeff_eq_zero_of_lt_orderTop (hcast.trans_le hx))
  have hx0 : x ≠ 0 := by intro h; exact hc (by simp [h])
  have ho : x.order = 0 := by
    have hh := HahnSeries.order_eq_orderTop_of_ne_zero hx0
    rw [htop] at hh
    exact_mod_cast hh
  simp only [HahnSeries.leadingCoeff_eq,ho]

end APSCounting893.Main
end Component_6

section Component_7

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial HahnSeries
namespace APSCounting893.Main

noncomputable def coefficientToRegularPolynomialHahn {K σ : Type} [Field K] :
    nonnegativeHahnRing K →+* regularHahnSubring (MvPolynomial σ K) where
  toFun x := ⟨hahnCoefficientMap MvPolynomial.C x.1,hahnCoefficientMap_regular _ _ x.2⟩
  map_zero' := by apply Subtype.ext; exact map_zero _
  map_one' := by apply Subtype.ext; exact map_one _
  map_add' x y := by apply Subtype.ext; exact map_add _ _ _
  map_mul' x y := by apply Subtype.ext; exact map_mul _ _ _

noncomputable def mvPolynomialToRegularHahn {K σ : Type} [Field K] :
    MvPolynomial σ (nonnegativeHahnRing K) →+* regularHahnSubring (MvPolynomial σ K) :=
  MvPolynomial.eval₂Hom coefficientToRegularPolynomialHahn
    (fun i => ⟨HahnSeries.C (MvPolynomial.X i),regularHahnSubring_C _⟩)

lemma mvPolynomialToRegularHahn_C {K σ : Type} [Field K] (x : nonnegativeHahnRing K) :
    mvPolynomialToRegularHahn (MvPolynomial.C x : MvPolynomial σ (nonnegativeHahnRing K)) =
      coefficientToRegularPolynomialHahn x := by
  simp [mvPolynomialToRegularHahn]

lemma mvPolynomialToRegularHahn_X {K σ : Type} [Field K] (i : σ) :
    mvPolynomialToRegularHahn (MvPolynomial.X i : MvPolynomial σ (nonnegativeHahnRing K)) =
      ⟨HahnSeries.C (MvPolynomial.X i),regularHahnSubring_C _⟩ := by
  simp [mvPolynomialToRegularHahn]

lemma mvPolynomialToRegularHahn_underlying {K σ : Type} [Field K]
    (p : MvPolynomial σ (nonnegativeHahnRing K)) :
    (mvPolynomialToRegularHahn p).1 =
      mvPolynomialToHahn (MvPolynomial.map (nonnegativeHahnRing K).subtype p) := by
  have hh : (regularHahnSubring (MvPolynomial σ K)).subtype.comp mvPolynomialToRegularHahn =
      (mvPolynomialToHahn (σ := σ)).comp (MvPolynomial.map (nonnegativeHahnRing K).subtype) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      rw [RingHom.comp_apply,RingHom.comp_apply,mvPolynomialToRegularHahn_C,MvPolynomial.map_C]
      change hahnCoefficientMap MvPolynomial.C x.1 = mvPolynomialToHahn (MvPolynomial.C x.1)
      rw [mvPolynomialToHahn_C]
    · intro i
      rw [RingHom.comp_apply,RingHom.comp_apply,mvPolynomialToRegularHahn_X,MvPolynomial.map_X]
      change HahnSeries.C (MvPolynomial.X i) = mvPolynomialToHahn (MvPolynomial.X i)
      rw [mvPolynomialToHahn_X]
  exact RingHom.congr_fun hh p

lemma mvPolynomialToRegularHahn_residue {K σ : Type} [Field K]
    (p : MvPolynomial σ (nonnegativeHahnRing K)) :
    (mvPolynomialToRegularHahn p).1.coeff 0 = MvPolynomial.map (hahnResidueHom K) p := by
  have hh : (regularHahnResidueHom (MvPolynomial σ K)).comp mvPolynomialToRegularHahn =
      MvPolynomial.map (hahnResidueHom K) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      rw [RingHom.comp_apply,mvPolynomialToRegularHahn_C,MvPolynomial.map_C]
      change (hahnCoefficientMap MvPolynomial.C x.1).coeff 0 = MvPolynomial.C (hahnResidueHom K x)
      rfl
    · intro i
      rw [RingHom.comp_apply,mvPolynomialToRegularHahn_X,MvPolynomial.map_X]
      change (HahnSeries.C (MvPolynomial.X i) : HahnSeries ℚ (MvPolynomial σ K)).coeff 0 = MvPolynomial.X i
      simp [HahnSeries.C_apply]
  exact RingHom.congr_fun hh p

end APSCounting893.Main
end Component_7

section Component_8

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma hahnCoefficientMap_order {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) (x : HahnSeries ℚ R) :
    (hahnCoefficientMap f x).order = x.order := by
  by_cases hx : x = 0
  · simp [hx, map_zero]
  have hxn : x.coeff x.order ≠ 0 := by
    simpa only [← HahnSeries.leadingCoeff_eq] using (HahnSeries.leadingCoeff_ne_zero.mpr hx)
  have hyn : (hahnCoefficientMap f x).coeff x.order ≠ 0 := by
    rw [hahnCoefficientMap_coeff]
    exact fun h => hxn (hf (h.trans f.map_zero.symm))
  have hy : hahnCoefficientMap f x ≠ 0 := fun h => hyn (by simp [h])
  have ho : (hahnCoefficientMap f x).orderTop = (x.order : WithTop ℚ) := by
    apply HahnSeries.orderTop_eq_of_le hyn
    intro q hq
    apply HahnSeries.order_le_of_coeff_ne_zero
    exact fun h => hq (by rw [hahnCoefficientMap_coeff, h, map_zero])
  rw [HahnSeries.orderTop_of_ne_zero hy] at ho
  rw [HahnSeries.order_of_ne hy]
  exact WithTop.coe_inj.mp ho

lemma hahnCoefficientMap_leadingCoeff {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) (x : HahnSeries ℚ R) :
    (hahnCoefficientMap f x).leadingCoeff = f x.leadingCoeff := by
  rw [HahnSeries.leadingCoeff_eq, hahnCoefficientMap_order f hf,
    hahnCoefficientMap_coeff, HahnSeries.leadingCoeff_eq]

lemma polynomialToHahn_product_linear_leadingCoeff {K ι : Type} [Field K]
    (s : Finset ι) (x : ι → HahnSeries ℚ K) (mu : ι → ℕ)
    (hx : ∀ i ∈ s, 0 ≤ (x i).orderTop) :
    (polynomialToHahn (∏ i ∈ s, (Polynomial.X - Polynomial.C (x i)) ^ mu i)).leadingCoeff =
      ∏ i ∈ s, (Polynomial.X - Polynomial.C ((x i).coeff 0)) ^ mu i := by
  let p := ∏ i ∈ s, (Polynomial.X - Polynomial.C (x i)) ^ mu i
  have hreg : 0 ≤ (polynomialToHahn p).orderTop := by
    dsimp only [p]
    rw [map_prod]
    simp only [map_pow]
    exact hahn_regular_prod s _ (fun i hi => hahn_regular_pow (polynomialToHahn_linear_regular _ (hx i hi)) _)
  have hres := polynomialToHahn_product_linear_coeff_zero s x mu hx
  have hn : (polynomialToHahn p).coeff 0 ≠ 0 := by
    rw [hres]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact pow_ne_zero _ (Polynomial.monic_X_sub_C _).ne_zero
  have ho : (polynomialToHahn p).order = 0 := by
    exact le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn)
      (HahnSeries.zero_le_orderTop_iff.mp hreg)
  rw [HahnSeries.leadingCoeff_eq, ho]
  exact hres

lemma polynomialToHahn_scalar_product_leadingCoeff {K ι : Type} [Field K]
    (c : HahnSeries ℚ K) (s : Finset ι) (x : ι → HahnSeries ℚ K) (mu : ι → ℕ)
    (hx : ∀ i ∈ s, 0 ≤ (x i).orderTop) :
    (polynomialToHahn (Polynomial.C c * ∏ i ∈ s, (Polynomial.X - Polynomial.C (x i)) ^ mu i)).leadingCoeff =
      Polynomial.C c.leadingCoeff * ∏ i ∈ s, (Polynomial.X - Polynomial.C ((x i).coeff 0)) ^ mu i := by
  rw [map_mul, polynomialToHahn_C, HahnSeries.leadingCoeff_mul,
    hahnCoefficientMap_leadingCoeff Polynomial.C Polynomial.C_injective,
    polynomialToHahn_product_linear_leadingCoeff s x mu hx]

end APSCounting893.Main
end Component_8

section Component_9

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial HahnSeries
namespace APSCounting893.Main

lemma regular_polynomial_hahn_leadingCoeff {K σ : Type} [Field K]
    (p : MvPolynomial σ (nonnegativeHahnRing K))
    (hp : MvPolynomial.map (hahnResidueHom K) p ≠ 0) :
    (mvPolynomialToHahn (MvPolynomial.map (nonnegativeHahnRing K).subtype p)).leadingCoeff =
      MvPolynomial.map (hahnResidueHom K) p := by
  rw [← mvPolynomialToRegularHahn_underlying]
  have hreg : 0 ≤ (mvPolynomialToRegularHahn p).1.orderTop := (mvPolynomialToRegularHahn p).2
  have hcoeff := mvPolynomialToRegularHahn_residue p
  rw [leadingCoeff_eq_coeff_zero_of_regular _ hreg (by rw [hcoeff]; exact hp),hcoeff]

lemma mvPolynomialToHahn_scalar_regular_product_leadingCoeff {K σ ι : Type} [Field K]
    (c : HahnSeries ℚ K) (s : Finset ι) (p : ι → MvPolynomial σ (nonnegativeHahnRing K)) (μ : ι → ℕ)
    (hp : ∀ i ∈ s, MvPolynomial.map (hahnResidueHom K) (p i) ≠ 0) :
    (mvPolynomialToHahn (MvPolynomial.C c *
      ∏ i ∈ s, MvPolynomial.map (nonnegativeHahnRing K).subtype (p i) ^ μ i)).leadingCoeff =
        MvPolynomial.C c.leadingCoeff * ∏ i ∈ s, MvPolynomial.map (hahnResidueHom K) (p i) ^ μ i := by
  classical
  let P := ∏ i ∈ s, p i ^ μ i
  have hP : MvPolynomial.map (hahnResidueHom K) P ≠ 0 := by
    simp only [P,map_prod,map_pow]
    exact Finset.prod_ne_zero_iff.mpr (fun i hi => pow_ne_zero _ (hp i hi))
  have hmap : (∏ i ∈ s, MvPolynomial.map (nonnegativeHahnRing K).subtype (p i) ^ μ i) =
      MvPolynomial.map (nonnegativeHahnRing K).subtype P := by simp only [P,map_prod,map_pow]
  rw [hmap,map_mul,mvPolynomialToHahn_C,HahnSeries.leadingCoeff_mul,
    hahnCoefficientMap_leadingCoeff MvPolynomial.C (MvPolynomial.C_injective σ K),
    regular_polynomial_hahn_leadingCoeff P hP]
  simp only [P,map_prod,map_pow]

end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma algebraic_laurent_multivariate_trailing_product_proof (K : Type) [Field K] [IsAlgClosed K] :
    ∃ D : LaurentValuationData K,
      ∀ (σ ι : Type) (p : Polynomial (MvPolynomial σ K))
        (c : AlgebraicLaurentField K), c ≠ 0 →
      ∀ (s : Finset ι) (g : ι → MvPolynomial σ D.ring) (μ : ι → ℕ),
        (∀ i ∈ s, MvPolynomial.map D.residue (g i) ≠ 0) →
        Polynomial.eval₂ (MvPolynomial.map (LaurentValuationData.constantEmbedding K))
          (MvPolynomial.C D.parameter.val) p =
          MvPolynomial.C c * ∏ i ∈ s, (MvPolynomial.map D.ring.subtype (g i)) ^ μ i →
        ∃ a : K, a ≠ 0 ∧ p.trailingCoeff =
          MvPolynomial.C a * ∏ i ∈ s, (MvPolynomial.map D.residue (g i)) ^ μ i := by
  classical
  obtain ⟨ψ, v, ρ, hInjective, hBase, hOrder, hBaseOrder, hSurj, hRes, hPositive, hConstants⟩ :=
    algebraic_laurent_valuation_residue_model K
  let D : LaurentValuationData K := ⟨v, ρ, hBaseOrder, hSurj, hPositive, hConstants⟩
  have hC (a : K) : ψ (LaurentValuationData.constantEmbedding K a) = HahnSeries.C a := by
    change ψ (algebraMap (LaurentSeries K) (AlgebraicLaurentField K) (HahnSeries.C a)) = _
    rw [hBase]
    exact HahnSeries.embDomainRingHom_C
  have hT : ψ D.parameter.val = HahnSeries.single (1 : ℚ) (1 : K) := by
    change ψ (algebraMap (LaurentSeries K) (AlgebraicLaurentField K)
      (HahnSeries.single (1 : ℤ) (1 : K))) = _
    rw [hBase]
    simp [HahnSeries.puiseuxRamEmb, HahnSeries.embDomain_single, HahnSeries.ramScale]
  let lift : D.ring →+* nonnegativeHahnRing K :=
    (ψ.comp D.ring.subtype).codRestrict (nonnegativeHahnRing K).toSubring (by
      intro z
      change 0 ≤ (ψ z.val).orderTop
      rw [← hOrder]
      exact z.property)
  have hLiftRes : (hahnResidueHom K).comp lift = D.residue := by
    apply RingHom.ext
    intro z
    exact (hRes z).symm
  refine ⟨D, ?_⟩
  intro σ ι p c hc s g μ hg hFactor
  have hCoeffMap : (MvPolynomial.map ψ).comp
      (MvPolynomial.map (LaurentValuationData.constantEmbedding K) :
        MvPolynomial σ K →+* MvPolynomial σ (AlgebraicLaurentField K)) =
      MvPolynomial.map (HahnSeries.C : K →+* HahnSeries ℚ K) := by
    have hCC : ψ.comp (LaurentValuationData.constantEmbedding K) = HahnSeries.C := RingHom.ext hC
    apply RingHom.ext
    intro q
    simp only [RingHom.comp_apply, MvPolynomial.map_map, hCC]
  have hEval : (MvPolynomial.map ψ) (Polynomial.eval₂
      (MvPolynomial.map (LaurentValuationData.constantEmbedding K))
      (MvPolynomial.C D.parameter.val) p) =
      Polynomial.eval₂ (MvPolynomial.map (HahnSeries.C : K →+* HahnSeries ℚ K))
        (MvPolynomial.C (HahnSeries.single (1 : ℚ) (1 : K))) p := by
    have hh : (MvPolynomial.map ψ : MvPolynomial σ (AlgebraicLaurentField K) →+*
        MvPolynomial σ (HahnSeries ℚ K)).comp
        (Polynomial.eval₂RingHom (MvPolynomial.map (LaurentValuationData.constantEmbedding K))
          (MvPolynomial.C D.parameter.val)) =
        Polynomial.eval₂RingHom (MvPolynomial.map (HahnSeries.C : K →+* HahnSeries ℚ K))
          (MvPolynomial.C (HahnSeries.single (1 : ℚ) (1 : K))) := by
      apply Polynomial.ringHom_ext
      · intro q
        simpa only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
          using RingHom.congr_fun hCoeffMap q
      · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
          MvPolynomial.map_C, hT]
    exact RingHom.congr_fun hh p
  let gH : ι → MvPolynomial σ (nonnegativeHahnRing K) := fun i => MvPolynomial.map lift (g i)
  have hGi (i : ι) : MvPolynomial.map ψ (MvPolynomial.map D.ring.subtype (g i)) =
      MvPolynomial.map (nonnegativeHahnRing K).subtype (gH i) := by
    rw [MvPolynomial.map_map, MvPolynomial.map_map]
    rfl
  have hResidue (i : ι) : MvPolynomial.map (hahnResidueHom K) (gH i) =
      MvPolynomial.map D.residue (g i) := by
    change MvPolynomial.map (hahnResidueHom K) (MvPolynomial.map lift (g i)) = _
    rw [MvPolynomial.map_map, hLiftRes]
  have hMapped := congrArg (MvPolynomial.map ψ) hFactor
  rw [hEval] at hMapped
  simp only [map_mul, map_prod, map_pow, MvPolynomial.map_C, hGi] at hMapped
  have hLeading := congrArg (fun q => (mvPolynomialToHahn q).leadingCoeff) hMapped
  rw [polynomial_multivariate_hahn_evaluation, polynomial_hahn_leadingCoeff,
    mvPolynomialToHahn_scalar_regular_product_leadingCoeff (ψ c) s gH μ
      (fun i hi => by rw [hResidue]; exact hg i hi)] at hLeading
  refine ⟨(ψ c).leadingCoeff, HahnSeries.leadingCoeff_ne_zero.mpr ?_, ?_⟩
  · intro h
    exact hc (hInjective (h.trans ψ.map_zero.symm))
  · simpa only [hResidue] using hLeading
end APSCounting893.Main
end Component_10

open APSCounting893.Main
set_option maxHeartbeats 100000
theorem solution (K : Type) [Field K] [IsAlgClosed K] :
    ∃ D : LaurentValuationData K,
      ∀ (σ ι : Type) (p : Polynomial (MvPolynomial σ K))
        (c : AlgebraicLaurentField K), c ≠ 0 →
      ∀ (s : Finset ι) (g : ι → MvPolynomial σ D.ring) (μ : ι → ℕ),
        (∀ i ∈ s, MvPolynomial.map D.residue (g i) ≠ 0) →
        Polynomial.eval₂ (MvPolynomial.map (LaurentValuationData.constantEmbedding K))
          (MvPolynomial.C D.parameter.val) p =
          MvPolynomial.C c * ∏ i ∈ s, (MvPolynomial.map D.ring.subtype (g i)) ^ μ i →
        ∃ a : K, a ≠ 0 ∧ p.trailingCoeff =
          MvPolynomial.C a * ∏ i ∈ s, (MvPolynomial.map D.residue (g i)) ^ μ i := by
  exact algebraic_laurent_multivariate_trailing_product_proof K

