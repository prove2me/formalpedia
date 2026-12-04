-- Prove2me | solution 1 for BeatingGV42.exists_asymp_optimal
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T13:05:30.557841+00:00
-- url     : https://prove2.me/submissions/8b52fa7c-152f-4a06-97fe-23e0d2d41e88

import Mathlib
import Definitions.hex_a8.hex_64.Def_BeatingGV42_numPlaces
import Definitions.hex_aa.hex_87.Def_BeatingGV42_classNumber
import Definitions.hex_f1.hex_64.Def_BeatingGV42_zeta
import Definitions.hex_a5.hex_ea.Def_BeatingGV42_FunctionFieldOver
import Theorems.hex_e7.hex_c0.Thm_AlgebraicCurve_exists_LPolynomial_of_finite
import Theorems.hex_25.hex_c2.Thm_AlgebraicCurve_sum_divisors_mul_card_places_lt_of_even
import Theorems.hex_f5.hex_92.Thm_AlgebraicCurve_exists_sub_le_sum_divisors_mul_card_places
import Theorems.hex_f0.hex_7b.Thm_AlgebraicCurve_card_effectiveDivisors_mul_eq_sum
import Theorems.hex_d1.hex_71.Thm_AlgebraicCurve_LPolynomial_eval_one_eq_natCard_pic0
import Definitions.hex_79.hex_7d.Def_BeatingGV42_IsAsympExact
import Definitions.hex_cf.hex_38.Def_AlgebraicCurve_DivisorPushPull
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_07.hex_39.Def_AlgebraicCurve_RatFuncPlaces
import Theorems.hex_72.hex_6f.Thm_AlgebraicCurve_Place_sum_ramificationIndex_mul_inertiaDeg
import Definitions.hex_95.hex_86.Def_AlgebraicCurve_RatFuncPlaceInfty
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Theorems.hex_60.hex_e2.Thm_AlgebraicCurve_isCurveOver_ratFunc
import Theorems.hex_89.hex_bb.Thm_AlgebraicCurve_RationalFunctionField_ord_ofHeightOneSpectrum_of_span
import Theorems.hex_8e.hex_3a.Thm_AlgebraicCurve_RationalFunctionField_eq_placeInfty_of_ord_X_neg
import Theorems.hex_07.hex_4b.Thm_AlgebraicCurve_RationalFunctionField_ord_placeInfty_X
import Theorems.hex_7d.hex_ae.Thm_AlgebraicCurve_RationalFunctionField_deg_placeInfty
import Theorems.hex_c0.hex_f2.Thm_P2M_Dup_AlgebraicCurve_RationalFunctionField_eq_ofHeightOneSpectrum_or_eq_placeInfty
import Theorems.hex_e7.hex_ba.Thm_AlgebraicCurve_isCurveOver_of_transcendental_of_perfectField
import Definitions.hex_df.hex_2a.Def_AlgebraicCurve_CanonicalLocalResidueInstanceV2
import Theorems.hex_74.hex_f5.Thm_AlgebraicCurve_residueTheorem_of_perfectField
import Theorems.hex_58.hex_34.Thm_AlgebraicCurve_weilKaehlerAgree_of_residueTheorem
import Theorems.hex_78.hex_65.Thm_AlgebraicCurve_stichtenothGenusExists_of_isCurveOver
import Theorems.hex_e5.hex_95.Thm_AlgebraicCurve_riemannGenusReached_of_stichtenothGenusExists
import Theorems.hex_2f.hex_6c.Thm_AlgebraicCurve_riemannIndexFormula_of_genusReached
import Theorems.hex_ce.hex_c3.Thm_AlgebraicCurve_finrank_omegaSpace_eq_ell_canonical_sub_of_genusReached
import Theorems.hex_9d.hex_fc.Thm_AlgebraicCurve_degree_canonicalDivisor_eq_of_riemannRoch
import Theorems.hex_35.hex_ea.Thm_AlgebraicCurve_genus_eq_genusFF
import Theorems.hex_84.hex_37.Thm_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver
import Theorems.hex_2e.hex_b1.Thm_AlgebraicCurve_dCoordGenerates_of_isCurveOver
import Definitions.hex_3a.hex_42.Def_BeatingGV42_IsAsympOptimal
import Theorems.hex_33.hex_2f.Thm_AlgebraicCurve_localUnitDerivativeRegular_of_isCurveOver
import Theorems.hex_51.hex_f0.Thm_AlgebraicCurve_constantsAreBase_of_deg_eq_one
import Theorems.hex_2d.hex_b5.Thm_AlgebraicCurve_Place_finite_setOf_deg_eq
universe u

section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open AlgebraicCurve Polynomial

namespace BeatingGV42.Dev.BZ

/-! ## Power series: the operator `X d/dX` -/

noncomputable def theta (f : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => (n : ℂ) * PowerSeries.coeff n f

@[simp] lemma coeff_theta (f : PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff n (theta f) = (n : ℂ) * PowerSeries.coeff n f := by
  simp [theta]

lemma theta_mul (f g : PowerSeries ℂ) : theta (f * g) = theta f * g + f * theta g := by
  ext n
  rw [coeff_theta, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    PowerSeries.coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [coeff_theta, coeff_theta, ← hp]
  push_cast
  ring

noncomputable def geo (a : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => if n = 0 then 0 else a ^ n

lemma geo_mul (a : ℂ) : geo a * (1 - PowerSeries.C a * PowerSeries.X) =
    PowerSeries.C a * PowerSeries.X := by
  ext n
  rw [mul_sub, mul_one, map_sub, show geo a * (PowerSeries.C a * PowerSeries.X)
      = PowerSeries.C a * (geo a * PowerSeries.X) by ring,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  rcases n with _ | n
  · simp [geo]
  rw [PowerSeries.coeff_succ_mul_X]
  rcases n with _ | n
  · simp [geo]
  · simp [geo, PowerSeries.coeff_X, pow_succ]
    ring

lemma theta_one_sub (a : ℂ) :
    theta (1 - PowerSeries.C a * PowerSeries.X) =
      - (geo a * (1 - PowerSeries.C a * PowerSeries.X)) := by
  rw [geo_mul]
  ext n
  rw [coeff_theta, map_sub, map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_one,
    PowerSeries.coeff_X]
  rcases n with _ | n
  · simp
  rcases n with _ | n
  · simp
  · simp

lemma theta_prod (s : Multiset ℂ) :
    theta ((s.map fun a => 1 - PowerSeries.C a * PowerSeries.X).prod) =
      - (s.map geo).sum * (s.map fun a => 1 - PowerSeries.C a * PowerSeries.X).prod := by
  induction s using Multiset.induction with
  | empty =>
    ext n
    rcases n with _ | n <;> simp [theta]
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    rw [theta_mul, ih, theta_one_sub]
    ring

lemma coeff_sum_geo (s : Multiset ℂ) (n : ℕ) (hn : n ≠ 0) :
    PowerSeries.coeff n (s.map geo).sum = (s.map fun a => a ^ n).sum := by
  rw [map_multiset_sum, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun a _ => by simp [geo, hn]

/-! ## Reciprocal roots -/

lemma reverse_prod_X_sub_C (s : Multiset ℂ) :
    ((s.map fun a => X - C a).prod).reverse = (s.map fun a => 1 - C a * X).prod := by
  induction s using Multiset.induction with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    rw [← C_1, reverse_C]
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [reverse_mul_of_domain, ih]
    congr 1
    have h : (X - C a : ℂ[X]) = X + C (-a) := by rw [map_neg, sub_eq_add_neg]
    rw [h, reverse_add_C]
    have hX : (X : ℂ[X]).reverse = 1 := by
      have := reverse_mul_X (1 : ℂ[X])
      rw [one_mul] at this
      rw [this, ← C_1, reverse_C]
    rw [hX, natDegree_X, pow_one, map_neg]
    ring

lemma exists_factor (L : ℂ[X]) (h0 : L.coeff 0 = 1) :
    ∃ s : Multiset ℂ, Multiset.card s = L.natDegree ∧
      L = (s.map fun a => 1 - C a * X).prod := by
  have hL0 : L ≠ 0 := by
    intro h
    rw [h] at h0
    simp at h0
  have htr : L.natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero.2 (Or.inr (by rw [h0]; exact one_ne_zero))
  have hmonic : L.reverse.Monic := by
    unfold Monic
    rw [reverse_leadingCoeff, trailingCoeff, htr, h0]
  have hdeg : L.reverse.natDegree = L.natDegree := by
    rw [reverse_natDegree, htr, Nat.sub_zero]
  have hsplit := (IsAlgClosed.splits L.reverse)
  refine ⟨L.reverse.roots, ?_, ?_⟩
  · rw [← hdeg]
    exact (splits_iff_card_roots.1 hsplit)
  · have h1 := hsplit.eq_prod_roots_of_monic hmonic
    rw [← reverse_prod_X_sub_C, ← h1]
    have hrr : L.reverse.reverse = L := by
      ext n
      rw [coeff_reverse, coeff_reverse]
      have : L.reverse.natDegree = L.natDegree := hdeg
      rw [this, revAt_invol]
    exact hrr.symm

/-! ## Dirichlet: power sums with a root outside the unit disc are unbounded -/

lemma exists_pow_near_one {n : ℕ} (u : Fin n → ℂ) (hu : ∀ i, ‖u i‖ = 1) (K : ℕ)
    (ε : ℝ) (hε : 0 < ε) : ∃ k, K ≤ k ∧ 1 ≤ k ∧ ∀ i, ‖u i ^ k - 1‖ < ε := by
  let v : ℕ → (Fin n → ℂ) := fun k i => u i ^ k
  have hv : ∀ k, v k ∈ Metric.closedBall (0 : Fin n → ℂ) 1 := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    simp [v, norm_pow, hu i]
  obtain ⟨z, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : Fin n → ℂ) 1).tendsto_subseq hv
  have hc := hlim.cauchySeq
  rw [Metric.cauchySeq_iff] at hc
  obtain ⟨J, hJ⟩ := hc ε hε
  have hge : K + 1 ≤ φ (J + (K + 1) + φ J) - φ J := by
    have h1 : ∀ a b : ℕ, φ a + b ≤ φ (a + b) := by
      intro a b
      induction b with
      | zero => simp
      | succ b ih =>
        have := hφ (Nat.lt_succ_self (a + b))
        rw [show a + (b + 1) = (a + b).succ by omega]
        omega
    have := h1 J (K + 1 + φ J)
    rw [show J + (K + 1 + φ J) = J + (K + 1) + φ J by omega] at this
    omega
  set b := J + (K + 1) + φ J with hb
  refine ⟨φ b - φ J, by omega, by omega, fun i => ?_⟩
  have h := hJ b (by omega) J le_rfl
  have h2 := (dist_le_pi_dist (v (φ b)) (v (φ J)) i).trans_lt h
  rw [dist_eq_norm] at h2
  have e : u i ^ φ b = u i ^ φ J * u i ^ (φ b - φ J) := by
    rw [← pow_add]; congr 1; omega
  have : v (φ b) i - v (φ J) i = u i ^ φ J * (u i ^ (φ b - φ J) - 1) := by
    simp only [v, e]; ring
  rw [this, norm_mul, norm_pow, hu i, one_pow, one_mul] at h2
  exact h2

lemma norm_le_one_of_powerSum_bounded {n : ℕ} (β : Fin n → ℂ) (C : ℝ) (K : ℕ)
    (h : ∀ k, K ≤ k → |(∑ i, β i ^ k).re| ≤ C) : ∀ i, ‖β i‖ ≤ 1 := by
  intro i0
  by_contra hcon
  push Not at hcon
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (2 * C) hcon
  let u : Fin n → ℂ := fun i => if β i = 0 then 1 else β i / (‖β i‖ : ℂ)
  have hu : ∀ i, ‖u i‖ = 1 := by
    intro i
    by_cases hi : β i = 0
    · simp [u, hi]
    · simp [u, hi]
  obtain ⟨k, hk, hk1, hnear⟩ := exists_pow_near_one u hu (max K M) (1 / 2) (by norm_num)
  have hterm : ∀ i, ‖β i‖ ^ k / 2 ≤ (β i ^ k).re := by
    intro i
    by_cases hi : β i = 0
    · simp [hi, zero_pow (by omega : k ≠ 0)]
    have hn : (‖β i‖ : ℂ) ≠ 0 := by simpa using hi
    have e : β i ^ k = ((‖β i‖ ^ k : ℝ) : ℂ) * u i ^ k := by
      simp only [u, if_neg hi, div_pow]
      push_cast
      field_simp
    have hre : 1 / 2 ≤ (u i ^ k).re := by
      have := hnear i
      have h2 := (Complex.abs_re_le_norm (u i ^ k - 1)).trans_lt this
      rw [Complex.sub_re, Complex.one_re, abs_lt] at h2
      linarith [h2.1]
    rw [e, Complex.re_ofReal_mul]
    have := mul_le_mul_of_nonneg_left hre (pow_nonneg (norm_nonneg (β i)) k)
    linarith
  have h1 : ‖β i0‖ ^ k / 2 ≤ (∑ i, β i ^ k).re := by
    rw [Complex.re_sum]
    refine (hterm i0).trans
      (Finset.single_le_sum (f := fun i => (β i ^ k).re) (fun i _ => ?_) (Finset.mem_univ i0))
    exact le_trans (by positivity) (hterm i)
  have h2 := (le_abs_self _).trans (h k (le_trans (le_max_left _ _) hk))
  have h3 : ‖β i0‖ ^ M ≤ ‖β i0‖ ^ k :=
    pow_le_pow_right₀ hcon.le (le_trans (le_max_right _ _) hk)
  linarith

/-! ## The function field -/

section FF

variable (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F]
    [IsCurveOver k F] [Algebra.EssFiniteType k F]

noncomputable def Npts (n : ℕ) : ℕ :=
  ∑ d ∈ Nat.divisors n, d * BeatingGV42.numPlaces k F d

omit [IsCurveOver k F] [Algebra.EssFiniteType k F] [Finite k] in
lemma Npts_eq (n : ℕ) :
    Npts k F n = ∑ d ∈ Nat.divisors n, d * Nat.card {v : Place k F | v.deg = d} := rfl

/-- The data of the L-polynomial, its reciprocal roots and the point counts. -/
structure ZData (g : ℕ) (q : ℕ) where
  α : Fin (2 * g) → ℂ
  Lc : ℕ → ℤ
  hnorm : ∀ i, ‖α i‖ = Real.sqrt q
  hN : ∀ n, 1 ≤ n → (Npts k F n : ℂ) = (q : ℂ) ^ n + 1 - ∑ i, α i ^ n
  hprod : ∀ t : ℂ, ∑ j ∈ Finset.range (2 * g + 1), (Lc j : ℂ) * t ^ j = ∏ i, (1 - α i * t)
  hfe : ∀ i ≤ 2 * g, Lc (2 * g - i) * (q : ℤ) ^ i = (q : ℤ) ^ g * Lc i
  hh : (∑ j ∈ Finset.range (2 * g + 1), Lc j) = BeatingGV42.classNumber k F
  hZ : (1 - PowerSeries.X) * (1 - PowerSeries.C (q : ℤ) * PowerSeries.X) *
          PowerSeries.mk (fun n : ℕ => (BeatingGV42.effCount k F n : ℤ)) =
        PowerSeries.mk (fun j => if j ≤ 2 * g then Lc j else 0)

lemma exists_zdata (hC : ConstantsAreBase k F) :
    Nonempty (ZData k F (genusFF k F) (Nat.card k)) := by
  obtain ⟨L, hdeg, h0, hfe, hZ⟩ := AlgebraicCurve.exists_LPolynomial_of_finite k F hC
  set g := genusFF k F with hg
  set q := Nat.card k with hq
  have hq1 : 1 < q := Finite.one_lt_card
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have htop : L.coeff (2 * g) = (q : ℤ) ^ g := by
    have := hfe 0 (by omega)
    simpa [h0] using this
  have hnat : L.natDegree = 2 * g := by
    refine le_antisymm hdeg (le_natDegree_of_ne_zero ?_)
    rw [htop]
    exact pow_ne_zero _ (by exact_mod_cast (by omega : q ≠ 0))
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  set LC : ℂ[X] := L.map (Int.castRingHom ℂ) with hLC
  have hLCdeg : LC.natDegree = 2 * g := by rw [hLC, natDegree_map_eq_of_injective hinj, hnat]
  obtain ⟨s, hs, hfac⟩ := exists_factor LC (by simp [hLC, h0])
  rw [hLCdeg] at hs
  have hlen : s.toList.length = 2 * g := by rw [Multiset.length_toList, hs]
  let α : Fin (2 * g) → ℂ := fun i => s.toList.get (Fin.cast hlen.symm i)
  have hsα : s = (Finset.univ : Finset (Fin (2 * g))).val.map α := by
    have h1 : List.ofFn α = s.toList := by
      apply List.ext_get
      · simp [hlen]
      · intro n h1 h2
        simp [α]
    rw [Fin.univ_val_map, h1, Multiset.coe_toList]
  have hsum : ∀ f : ℂ → ℂ, (s.map f).sum = ∑ i, f (α i) := by
    intro f
    rw [hsα, Multiset.map_map]
    rfl
  have hprodm : ∀ {M : Type} [CommMonoid M] (f : ℂ → M), (s.map f).prod = ∏ i, f (α i) := by
    intro M _ f
    rw [hsα, Multiset.map_map]
    rfl
  have hprodC : ∀ t : ℂ, LC.eval t = ∏ i, (1 - α i * t) := by
    intro t
    rw [hfac, eval_multiset_prod, Multiset.map_map, hprodm]
    simp
  have hevalsum : ∀ t : ℂ, LC.eval t = ∑ j ∈ Finset.range (2 * g + 1), (L.coeff j : ℂ) * t ^ j := by
    intro t
    rw [eval_eq_sum_range, hLCdeg]
    simp [hLC]
  -- product of the roots
  have hαprod : ∏ i, (-α i) = ((q : ℂ)) ^ g := by
    have hlead : ∀ t : Multiset ℂ, (∀ a ∈ t, a ≠ 0) →
        ((t.map fun a => 1 - C a * X).prod).leadingCoeff = (t.map fun a => -a).prod := by
      intro t ht
      rw [leadingCoeff_multiset_prod, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun a ha => ?_
      have : (1 - C a * X : ℂ[X]) = C (-a) * X + C 1 := by rw [map_neg, C_1]; ring
      simp only [Function.comp_apply]
      rw [this, leadingCoeff_linear (neg_ne_zero.2 (ht a ha))]
    have hne : ∀ a ∈ s, a ≠ 0 := by
      intro a ha h0a
      obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
      have : LC.natDegree ≤ Multiset.card t := by
        rw [hfac, Multiset.map_cons, Multiset.prod_cons, h0a, map_zero, zero_mul, sub_zero,
          one_mul]
        refine (natDegree_multiset_prod_le _).trans ?_
        rw [Multiset.map_map]
        refine (Multiset.sum_le_card_nsmul _ 1 ?_).trans (by simp)
        intro x hx
        obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 hx
        refine (natDegree_sub_le _ _).trans ?_
        simpa using natDegree_C_mul_X_pow_le b 1
      rw [Multiset.card_cons] at hs
      omega
    have h1 := hlead s hne
    rw [← hfac] at h1
    rw [← hprodm fun a => -a, ← h1, leadingCoeff, hLCdeg, hLC, coeff_map, htop]
    simp
  -- point counts
  have hN : ∀ n, 1 ≤ n → (Npts k F n : ℂ) = (q : ℂ) ^ n + 1 - ∑ i, α i ^ n := by
    set Z : PowerSeries ℂ := PowerSeries.mk (fun n => (BeatingGV42.effCount k F n : ℂ)) with hZdef
    set NS : PowerSeries ℂ :=
      PowerSeries.mk (fun n => if n = 0 then 0 else (Npts k F n : ℂ)) with hNS
    have h1 : theta Z = NS * Z := by
      ext n
      rw [coeff_theta, PowerSeries.coeff_mul]
      have hrec := AlgebraicCurve.card_effectiveDivisors_mul_eq_sum k F n
      have hrec' : n * BeatingGV42.effCount k F n =
          ∑ r ∈ Finset.Icc 1 n, Npts k F r * BeatingGV42.effCount k F (n - r) := hrec
      have hc := congrArg (fun m : ℕ => (m : ℂ)) hrec'
      simp only [Nat.cast_mul, Nat.cast_sum] at hc
      rw [hZdef, PowerSeries.coeff_mk, hc, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
      simp only [hNS, PowerSeries.coeff_mk, if_true, zero_mul, zero_add]
      refine Finset.sum_congr (by ext; simp) fun r hr => ?_
      rw [Finset.mem_Ico] at hr
      rw [if_neg (by omega)]
    have h2 : (1 - PowerSeries.C (1 : ℂ) * PowerSeries.X) *
        (1 - PowerSeries.C (q : ℂ) * PowerSeries.X) * Z
          = (s.map fun a => 1 - PowerSeries.C a * PowerSeries.X).prod := by
      have h3 := congrArg (PowerSeries.map (Int.castRingHom ℂ)) hZ
      have eL : PowerSeries.map (Int.castRingHom ℂ) (L : PowerSeries ℤ) = (LC : PowerSeries ℂ) := by
        rw [hLC, Polynomial.polynomial_map_coe]
      have eZ : PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.mk (fun n : ℕ =>
            (Nat.card {D : AlgebraicCurve.Divisor k F //
                0 ≤ D ∧ AlgebraicCurve.Divisor.degree D = (n : ℤ)} : ℤ))) = Z := by
        ext n
        simp [hZdef, BeatingGV42.effCount]
      have eC : PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.C (q : ℤ))
          = PowerSeries.C (q : ℂ) := by
        rw [PowerSeries.map_C]; simp
      rw [eL, map_mul, map_mul, map_sub, map_sub, map_mul, map_one, PowerSeries.map_X, eC, eZ] at h3
      rw [map_one, one_mul, h3, hfac]
      rw [← coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun a _ => ?_
      simp
    set P1 := (1 - PowerSeries.C (1 : ℂ) * PowerSeries.X) with hP1
    set P2 := (1 - PowerSeries.C (q : ℂ) * PowerSeries.X) with hP2
    set Lp := (s.map fun a => 1 - PowerSeries.C a * PowerSeries.X).prod with hLp
    have h4 : theta Lp = (NS - geo 1 - geo (q : ℂ)) * Lp := by
      rw [← h2, theta_mul, theta_mul, h1, hP1, hP2, theta_one_sub, theta_one_sub]
      ring
    have h5 : theta Lp = - (s.map geo).sum * Lp := theta_prod s
    have hLp0 : Lp ≠ 0 := by
      intro h
      have := congrArg PowerSeries.constantCoeff h
      rw [hLp, map_multiset_prod, Multiset.map_map, map_zero] at this
      have e1 : (s.map (PowerSeries.constantCoeff ∘ fun a => 1 - PowerSeries.C a * PowerSeries.X)).prod
          = 1 := by
        refine Multiset.prod_eq_one fun x hx => ?_
        obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 hx
        simp
      rw [e1] at this
      exact one_ne_zero this
    have h6 : NS - geo 1 - geo (q : ℂ) = - (s.map geo).sum :=
      mul_right_cancel₀ hLp0 (h4.symm.trans h5)
    intro n hn
    have h7 := congrArg (PowerSeries.coeff n) h6
    have hn0 : n ≠ 0 := by omega
    rw [map_sub, map_sub, map_neg, coeff_sum_geo s n hn0] at h7
    rw [hsum fun a => a ^ n] at h7
    simp only [hNS, geo, PowerSeries.coeff_mk, if_neg hn0, one_pow] at h7
    linear_combination h7
  -- Riemann hypothesis
  set sq := Real.sqrt q with hsq
  have hsqpos : 0 < sq := Real.sqrt_pos.2 hqpos
  have hsq2 : sq ^ 2 = q := Real.sq_sqrt hqpos.le
  have hnorm : ∀ i, ‖α i‖ = sq := by
    have hle : ∀ i, ‖α i‖ ≤ sq := by
      obtain ⟨m, hm, c, hlow⟩ := AlgebraicCurve.exists_sub_le_sum_divisors_mul_card_places k F hC
      set β : Fin (2 * g) → ℂ := fun i => α i ^ (2 * m) / (q : ℂ) ^ m with hβ
      have hb : ∀ i, ‖β i‖ ≤ 1 := by
        refine norm_le_one_of_powerSum_bounded β (max c (2 * g + 1)) ((g + 1) ^ 4 + 1)
          fun j hj => ?_
        have hj0 : 0 < j := by omega
        set r := 2 * m * j with hr
        have hr0 : 0 < r := by positivity
        have hjr : j ≤ r := by
          calc j = 1 * j := (one_mul _).symm
          _ ≤ 2 * m * j := Nat.mul_le_mul_right _ (by omega)
        have hsr : sq ^ r = (q : ℝ) ^ (m * j) := by
          rw [hr, mul_assoc, pow_mul, hsq2]
        have e1 : (∑ i, β i ^ j) = (∑ i, α i ^ r) / ((sq ^ r : ℝ) : ℂ) := by
          rw [hsr, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [hβ, div_pow, ← pow_mul, hr]
          push_cast
          rfl
        have e2 : (∑ i, α i ^ r) = (((q : ℝ) ^ r + 1 - (Npts k F r : ℝ) : ℝ) : ℂ) := by
          have := hN r hr0
          push_cast
          linear_combination this
        have e3 : (∑ i, β i ^ j).re = ((q : ℝ) ^ r + 1 - (Npts k F r : ℝ)) / sq ^ r := by
          rw [e1, e2, ← Complex.ofReal_div, Complex.ofReal_re]
        have hsrpos : 0 < sq ^ r := pow_pos hsqpos _
        rw [e3, abs_le, le_div_iff₀ hsrpos, div_le_iff₀ hsrpos]
        have l1 := hlow r hr0 ⟨2 * j, by rw [hr]; ring⟩
        rw [← Npts_eq, ← hq, ← hsq] at l1
        have hbig : (g + 1) ^ 4 < q ^ r := by
          calc (g + 1) ^ 4 < r := by omega
          _ < q ^ r := Nat.lt_pow_self hq1
        have u1 := AlgebraicCurve.sum_divisors_mul_card_places_lt_of_even k F hC r
          ⟨m * j, by rw [hr]; ring⟩ (by rw [← hg, ← hq]; exact hbig)
        rw [← Npts_eq, ← hq, ← hg, ← hsq] at u1
        have hc1 : c * sq ^ r ≤ max c (2 * g + 1) * sq ^ r :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hsrpos.le
        have hc2 : (2 * (g : ℝ) + 1) * sq ^ r ≤ max c (2 * g + 1) * sq ^ r :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hsrpos.le
        constructor
        · rw [neg_mul]; linarith
        · linarith
      intro i
      have := hb i
      simp only [hβ] at this
      rw [norm_div, norm_pow, norm_pow, Complex.norm_natCast, div_le_one (pow_pos hqpos _),
        ← hsq2, ← pow_mul] at this
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hsqpos.le (by omega)).1 this
    intro i0
    refine le_antisymm (hle i0) (not_lt.1 fun hlt => ?_)
    have hp : ∏ i, ‖α i‖ = ∏ _i : Fin (2 * g), sq := by
      have := congrArg norm hαprod
      rw [norm_prod, norm_pow, Complex.norm_natCast] at this
      simp only [norm_neg] at this
      rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul, hsq2]
    have hpos : ∀ i, 0 < ‖α i‖ := by
      intro i
      rw [norm_pos_iff]
      intro h
      have := hαprod
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h, neg_zero])] at this
      exact pow_ne_zero g (by exact_mod_cast (by omega : q ≠ 0)) this.symm
    have := Finset.prod_lt_prod (s := Finset.univ) (f := fun i => ‖α i‖) (g := fun _ => sq)
      (fun i _ => hpos i) (fun i _ => hle i) ⟨i0, Finset.mem_univ _, hlt⟩
    exact absurd hp (ne_of_lt this)
  refine ⟨{ α := α, Lc := L.coeff, hnorm := hnorm, hN := hN, hprod := ?_, hfe := ?_,
            hh := ?_, hZ := ?_ }⟩
  · intro t
    rw [← hevalsum, hprodC]
  · exact hfe
  · have h1 := AlgebraicCurve.LPolynomial_eval_one_eq_natCard_pic0 k F hC L hZ
    rw [eval_eq_sum_range, hnat] at h1
    simpa [BeatingGV42.classNumber] using h1
  · have hco : PowerSeries.mk (fun j => if j ≤ 2 * g then L.coeff j else 0) = (L : PowerSeries ℤ) := by
      ext n
      rw [PowerSeries.coeff_mk, Polynomial.coeff_coe]
      split_ifs with h
      · rfl
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    rw [hco]
    exact hZ

end FF

end BeatingGV42.Dev.BZ
end

section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open AlgebraicCurve Filter Topology


namespace BeatingGV42.Dev.BT

open BeatingGV42.Dev.BZ

lemma sum_weight_succ (a : ℕ → ℝ) (m : ℕ) :
    ∑ r ∈ Finset.Icc 1 (m + 1), (((m + 1 : ℕ) : ℝ) + 1 - r) * a r =
      ∑ r ∈ Finset.Icc 1 m, ((m : ℝ) + 1 - r) * a r + ∑ r ∈ Finset.Icc 1 (m + 1), a r := by
  have h : ∑ r ∈ Finset.Icc 1 (m + 1), ((m : ℝ) + 1 - r) * a r
      = ∑ r ∈ Finset.Icc 1 m, ((m : ℝ) + 1 - r) * a r := by
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    ring
  rw [← h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  push_cast
  ring

lemma sum_range_reflect_pow {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), f (m + 1 - j) = ∑ r ∈ Finset.Icc 1 (m + 1), f r := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ', Finset.sum_Icc_succ_top (by omega)]
    congr 1
    rw [← ih]
    exact Finset.sum_congr rfl fun j _ => by congr 1; omega

lemma normSq_geom (w : ℂ) (hw : ‖w‖ = 1) (m : ℕ) :
    Complex.normSq (∑ j ∈ Finset.range (m + 1), w ^ j) =
      ((m : ℝ) + 1) + 2 * ∑ r ∈ Finset.Icc 1 m, ((m : ℝ) + 1 - r) * (w ^ r).re := by
  have hw1 : w * (starRingEnd ℂ) w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    simp
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Complex.normSq_add, ih, sum_weight_succ]
    have h1 : Complex.normSq (w ^ (m + 1)) = 1 := by
      rw [Complex.normSq_eq_norm_sq, norm_pow, hw]
      simp
    have h2 : ((∑ j ∈ Finset.range (m + 1), w ^ j) * (starRingEnd ℂ) (w ^ (m + 1))).re
        = ∑ r ∈ Finset.Icc 1 (m + 1), (w ^ r).re := by
      have e : (starRingEnd ℂ) ((∑ j ∈ Finset.range (m + 1), w ^ j) * (starRingEnd ℂ) (w ^ (m + 1)))
          = ∑ j ∈ Finset.range (m + 1), w ^ (m + 1 - j) := by
        rw [map_mul, Complex.conj_conj, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have : w ^ (m + 1) = w ^ j * w ^ (m + 1 - j) := by
          rw [← pow_add]; congr 1; omega
        rw [this, map_pow, ← mul_assoc, ← mul_pow, mul_comm ((starRingEnd ℂ) w), hw1, one_pow,
          one_mul]
      have := congrArg Complex.re e
      rw [Complex.conj_re] at this
      rw [this, Complex.re_sum]
      exact sum_range_reflect_pow (fun r => (w ^ r).re) m
    rw [h1, h2]
    push_cast
    ring

section FF

variable (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F]
    [IsCurveOver k F] [Algebra.EssFiniteType k F]

/-- The finite form of the Drinfeld--Vladut inequality. -/
lemma dv_points (hC : ConstantsAreBase k F) (m : ℕ) :
    ∑ r ∈ Finset.Icc 1 m, (1 - (r : ℝ) / (m + 1)) * (Npts k F r : ℝ) / Real.sqrt (Nat.card k) ^ r
      ≤ genusFF k F + ∑ r ∈ Finset.Icc 1 m, (1 - (r : ℝ) / (m + 1)) *
          (Real.sqrt (Nat.card k) ^ r + (Real.sqrt (Nat.card k) ^ r)⁻¹) := by
  obtain ⟨Z⟩ := exists_zdata k F hC
  set g := genusFF k F
  set q := Nat.card k with hq
  set s := Real.sqrt q with hs
  have hq1 : 1 < q := Finite.one_lt_card
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hspos : 0 < s := Real.sqrt_pos.2 hqpos
  have hs2 : s ^ 2 = q := Real.sq_sqrt hqpos.le
  let w : Fin (2 * g) → ℂ := fun i => Z.α i / (s : ℂ)
  have hw : ∀ i, ‖w i‖ = 1 := by
    intro i
    simp only [w, norm_div, Z.hnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hspos]
    exact div_self hspos.ne'
  have hS : ∀ r, 1 ≤ r → ∑ i, (w i ^ r).re = ((q : ℝ) ^ r + 1 - (Npts k F r : ℝ)) / s ^ r := by
    intro r hr
    have e : (∑ i, w i ^ r) = (((((q : ℝ) ^ r + 1 - (Npts k F r : ℝ)) / s ^ r : ℝ)) : ℂ) := by
      have := Z.hN r hr
      have e' : (∑ i, Z.α i ^ r) = (q : ℂ) ^ r + 1 - (Npts k F r : ℂ) := by
        linear_combination this
      simp only [w, div_pow, ← Finset.sum_div, e']
      push_cast
      ring
    rw [← Complex.re_sum, e, Complex.ofReal_re]
  have hpos : 0 ≤ ∑ i, Complex.normSq (∑ j ∈ Finset.range (m + 1), w i ^ j) :=
    Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have hex : ∑ i, Complex.normSq (∑ j ∈ Finset.range (m + 1), w i ^ j)
      = 2 * (g : ℝ) * ((m : ℝ) + 1) + 2 * ∑ r ∈ Finset.Icc 1 m,
          ((m : ℝ) + 1 - r) * (((q : ℝ) ^ r + 1 - (Npts k F r : ℝ)) / s ^ r) := by
    simp only [fun i => normSq_geom (w i) (hw i) m]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    · rw [nsmul_eq_mul]; push_cast; ring
    · congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [← Finset.mul_sum, hS r (Finset.mem_Icc.1 hr).1]
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have key : ∑ r ∈ Finset.Icc 1 m, ((m : ℝ) + 1 - r) * (((q : ℝ) ^ r + 1 - (Npts k F r : ℝ)) / s ^ r)
      = ((m : ℝ) + 1) * (∑ r ∈ Finset.Icc 1 m, (1 - (r : ℝ) / (m + 1)) * (s ^ r + (s ^ r)⁻¹)
        - ∑ r ∈ Finset.Icc 1 m, (1 - (r : ℝ) / (m + 1)) * (Npts k F r : ℝ) / s ^ r) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hsr : s ^ r ≠ 0 := (pow_pos hspos r).ne'
    have e : (q : ℝ) ^ r = s ^ r * s ^ r := by
      rw [← hs2, ← pow_mul, ← pow_add]; congr 1; omega
    rw [e]
    field_simp
  rw [hex, key] at hpos
  have h2 : 0 ≤ ((m : ℝ) + 1) * (2 * ((g : ℝ) +
      (∑ r ∈ Finset.Icc 1 m, (1 - (r : ℝ) / (m + 1)) * (s ^ r + (s ^ r)⁻¹)
        - ∑ r ∈ Finset.Icc 1 m, (1 - (r : ℝ) / (m + 1)) * (Npts k F r : ℝ) / s ^ r))) := by
    nlinarith [hpos]
  have h3 := nonneg_of_mul_nonneg_right h2 hm
  linarith

/-- The same inequality in terms of the numbers of places. -/
lemma dv_places (hC : ConstantsAreBase k F) (m R K : ℕ) (h : R * K ≤ m) :
    ∑ d ∈ Finset.Icc 1 R, (d : ℝ) * (BeatingGV42.numPlaces k F d : ℝ) *
        (∑ j ∈ Finset.Icc 1 K,
          (1 - ((d * j : ℕ) : ℝ) / (m + 1)) / Real.sqrt (Nat.card k) ^ (d * j))
      ≤ genusFF k F + ∑ r ∈ Finset.Icc 1 m, (1 - (r : ℝ) / (m + 1)) *
          (Real.sqrt (Nat.card k) ^ r + (Real.sqrt (Nat.card k) ^ r)⁻¹) := by
  refine le_trans ?_ (dv_points k F hC m)
  set s := Real.sqrt (Nat.card k) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set wt : ℕ → ℝ := fun r => (1 - (r : ℝ) / (m + 1)) / s ^ r with hwt
  have hwt0 : ∀ r, r ≤ m → 0 ≤ wt r := by
    intro r hr
    refine div_nonneg (sub_nonneg.2 ?_) (pow_nonneg hs0 _)
    rw [div_le_one (by positivity)]
    exact_mod_cast (by omega : r ≤ m + 1)
  let f : (Σ _ : ℕ, ℕ) → ℝ := fun x => wt x.1 * ((x.2 : ℝ) * (BeatingGV42.numPlaces k F x.2 : ℝ))
  have hR : ∑ r ∈ Finset.Icc 1 m, (1 - (r : ℝ) / (m + 1)) * (Npts k F r : ℝ) / s ^ r
      = ∑ x ∈ (Finset.Icc 1 m).sigma (fun r => Nat.divisors r), f x := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [f]
    rw [← Finset.mul_sum, Npts]
    push_cast
    simp only [hwt]
    ring
  let e : ℕ × ℕ → (Σ _ : ℕ, ℕ) := fun p => ⟨p.1 * p.2, p.1⟩
  have hL : ∑ d ∈ Finset.Icc 1 R, (d : ℝ) * (BeatingGV42.numPlaces k F d : ℝ) *
        (∑ j ∈ Finset.Icc 1 K, (1 - ((d * j : ℕ) : ℝ) / (m + 1)) / s ^ (d * j))
      = ∑ p ∈ Finset.Icc 1 R ×ˢ Finset.Icc 1 K, f (e p) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [f, e, hwt]
    ring
  have hinj : Set.InjOn e (Finset.Icc 1 R ×ˢ Finset.Icc 1 K : Finset (ℕ × ℕ)) := by
    rintro ⟨a, b⟩ hab ⟨c, d⟩ _ h
    simp only [e, Sigma.mk.injEq, heq_eq_eq] at h
    obtain ⟨h1, rfl⟩ := h
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc] at hab
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) h1
    rw [this]
  rw [hL, hR, ← Finset.sum_image hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro x hx
    obtain ⟨⟨d, j⟩, hp, rfl⟩ := Finset.mem_image.1 hx
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    obtain ⟨⟨hd1, hdR⟩, hj1, hjK⟩ := hp
    simp only [e, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
    refine ⟨⟨Nat.mul_pos hd1 hj1, (Nat.mul_le_mul hdR hjK).trans h⟩, dvd_mul_right _ _, ?_⟩
    exact (Nat.mul_pos hd1 hj1).ne'
  · intro x hx _
    rw [Finset.mem_sigma, Finset.mem_Icc] at hx
    exact mul_nonneg (hwt0 _ hx.1.2) (by positivity)

end FF

lemma tendsto_weight (s : ℝ) (d K : ℕ) :
    Tendsto (fun m : ℕ => ∑ j ∈ Finset.Icc 1 K, (1 - ((d * j : ℕ) : ℝ) / (m + 1)) / s ^ (d * j))
      atTop (𝓝 (∑ j ∈ Finset.Icc 1 K, 1 / s ^ (d * j))) := by
  refine tendsto_finsetSum _ fun j _ => ?_
  have h : Tendsto (fun m : ℕ => ((d * j : ℕ) : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((d * j : ℕ) : ℝ)
    rw [mul_zero] at this
    exact this.congr fun m => by ring
  have := (h.const_sub 1).div_const (s ^ (d * j))
  rwa [sub_zero] at this

end BeatingGV42.Dev.BT

namespace BeatingGV42

open BeatingGV42.Dev.BT BeatingGV42.Dev.BZ

end BeatingGV42
end

section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

open AlgebraicCurve KaehlerDifferential Polynomial WithZero


namespace BeatingGV42.Dev.CT

/-- Standing data: `k` finite with `ℓ ^ 2` elements, `ℓ` a power of the characteristic. -/
structure Good (k : Type u) [Field k] (ℓ : ℕ) : Prop where
  two_le : 2 ≤ ℓ
  card : Nat.card k = ℓ ^ 2
  pw : ∃ p s : ℕ, p.Prime ∧ CharP k p ∧ ℓ = p ^ s

section Alg

variable {k : Type u} [Field k] {ℓ : ℕ}

lemma good_of_isSquare [Finite k] (h : IsSquare (Nat.card k)) :
    Good k (Nat.sqrt (Nat.card k)) := by
  obtain ⟨r, hr⟩ := h
  have hs : Nat.sqrt (Nat.card k) = r := by rw [hr]; exact Nat.sqrt_eq r
  rw [hs]
  have hcard : Nat.card k = r ^ 2 := by rw [hr, sq]
  have : Fintype k := Fintype.ofFinite k
  obtain ⟨p, hp⟩ := CharP.exists k
  obtain ⟨n, hpp, hn⟩ := FiniteField.card k p
  rw [Nat.card_eq_fintype_card] at hcard
  have hdvd : r ∣ p ^ (n : ℕ) := by
    rw [← hn, hcard]; exact dvd_pow_self r two_ne_zero
  obtain ⟨s, -, hs'⟩ := (Nat.dvd_prime_pow hpp).1 hdvd
  have h1 : 1 < Fintype.card k := Fintype.one_lt_card
  have h2 : 2 ≤ r := by
    by_contra hc
    have : r = 0 ∨ r = 1 := by omega
    rcases this with h0 | h0 <;> rw [h0] at hcard <;> omega
  exact ⟨h2, by rw [Nat.card_eq_fintype_card]; exact hcard, p, s, hpp, hp, hs'⟩

variable (G : Good k ℓ)
include G

lemma add_pow_l {R : Type*} [CommRing R] [Nontrivial R] [Algebra k R] (a b : R) :
    (a + b) ^ ℓ = a ^ ℓ + b ^ ℓ := by
  obtain ⟨p, s, hp, hc, hl⟩ := G.pw
  have : Fact p.Prime := ⟨hp⟩
  have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  rw [hl]
  exact add_pow_char_pow a b p s

lemma sub_pow_l {R : Type*} [CommRing R] [Nontrivial R] [Algebra k R] (a b : R) :
    (a - b) ^ ℓ = a ^ ℓ - b ^ ℓ := by
  have h := add_pow_l G (a - b) b
  rw [sub_add_cancel] at h
  rw [h]; ring

lemma cast_l {R : Type*} [CommRing R] [Algebra k R] : (ℓ : R) = 0 := by
  obtain ⟨p, s, hp, hc, hl⟩ := G.pw
  have h0 : (ℓ : k) = 0 := by
    rw [CharP.cast_eq_zero_iff k p, hl]
    refine dvd_pow_self p ?_
    rintro rfl
    have := G.two_le
    simp [hl] at this
  have := congrArg (algebraMap k R) h0
  simpa using this

lemma pow_l_pow_l [Finite k] (a : k) : (a ^ ℓ) ^ ℓ = a := by
  have : Fintype k := Fintype.ofFinite k
  rw [← pow_mul, ← sq, ← G.card, Nat.card_eq_fintype_card, FiniteField.pow_card]

/-- `X^ℓ + X - γ` splits into distinct linear factors over `k` when `γ^ℓ = γ`. -/
lemma exists_roots [Finite k] (γ : k) (hγ : γ ^ ℓ = γ) :
    ∃ T : Finset k, T.card = ℓ ∧ (∀ δ, δ ∈ T ↔ δ ^ ℓ + δ = γ) ∧
      ∏ δ ∈ T, (X - C δ) = X ^ ℓ + X - C γ := by
  classical
  have : Fintype k := Fintype.ofFinite k
  have h2 := G.two_le
  set P : k[X] := X ^ ℓ + X - C γ with hP
  have hdeg : P.degree = (ℓ : ℕ) := by
    have : P = X ^ ℓ + (X - C γ) := by rw [hP]; ring
    rw [this, degree_add_eq_left_of_degree_lt, degree_X_pow]
    rw [degree_X_sub_C, degree_X_pow]; exact_mod_cast h2
  have hnd : P.natDegree = ℓ := natDegree_eq_of_degree_eq_some hdeg
  have hmon : P.Monic := by
    have : P = X ^ ℓ + (X - C γ) := by rw [hP]; ring
    rw [this]
    refine monic_X_pow_add ?_
    rw [degree_X_sub_C]; exact_mod_cast h2
  have hq : Fintype.card k = ℓ * ℓ := by
    rw [← Nat.card_eq_fintype_card, G.card, sq]
  have hdvd : P ∣ (X ^ Fintype.card k - X : k[X]) := by
    have e : (X ^ Fintype.card k - X : k[X]) = P ^ ℓ - P := by
      have h1 : P ^ ℓ = X ^ (ℓ * ℓ) + X ^ ℓ - C γ := by
        rw [hP, sub_pow_l G, add_pow_l G, ← pow_mul, ← C_pow, hγ]
      rw [h1, hq, hP]; ring
    rw [e]
    exact dvd_sub (dvd_pow_self P (by omega)) dvd_rfl
  have hne : (X ^ Fintype.card k - X : k[X]) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero k Fintype.one_lt_card
  have hsplit : (X ^ Fintype.card k - X : k[X]).Splits := by
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq k Fintype.one_lt_card]
    rfl
  have hPs : P.Splits := hsplit.of_dvd hne hdvd
  have hnodup : P.roots.Nodup := by
    refine Multiset.nodup_of_le (roots.le_of_dvd hne hdvd) ?_
    rw [FiniteField.roots_X_pow_card_sub_X]; exact Finset.univ.nodup
  refine ⟨⟨P.roots, hnodup⟩, ?_, fun δ => ?_, ?_⟩
  · show Multiset.card P.roots = ℓ
    rw [← hPs.natDegree_eq_card_roots, hnd]
  · show δ ∈ P.roots ↔ _
    rw [mem_roots hmon.ne_zero, IsRoot, hP]
    simp [sub_eq_zero]
  · show (P.roots.map (fun a => X - C a)).prod = P
    exact (hPs.eq_prod_roots_of_monic hmon).symm

/-- The `ℓ` roots of `X^ℓ + X`. -/
noncomputable def Aset (k : Type u) [Field k] [Finite k] (ℓ : ℕ) : Finset k :=
  letI := Fintype.ofFinite k
  letI := Classical.decEq k
  Finset.univ.filter (fun a => a ^ ℓ + a = 0)

omit G in
lemma mem_Aset [Finite k] {a : k} : a ∈ Aset k ℓ ↔ a ^ ℓ + a = 0 := by
  simp [Aset]

lemma zero_mem_Aset [Finite k] : (0 : k) ∈ Aset k ℓ := by
  have := G.two_le
  rw [mem_Aset, zero_pow (by omega), add_zero]

lemma Aset_spec [Finite k] :
    (Aset k ℓ).card = ℓ ∧ ∏ δ ∈ Aset k ℓ, (X - C δ) = (X ^ ℓ + X : k[X]) := by
  have h2 := G.two_le
  obtain ⟨T, hT, hm, hp⟩ := exists_roots G 0 (zero_pow (by omega))
  have : T = Aset k ℓ := by
    ext a; rw [hm, mem_Aset]
  subst this
  exact ⟨hT, by simpa using hp⟩

lemma prod_sub_Aset [Finite k] {R : Type*} [CommRing R] [Algebra k R] (x : R) :
    ∏ δ ∈ Aset k ℓ, (x - algebraMap k R δ) = x ^ ℓ + x := by
  have h := congrArg (aeval x) (Aset_spec G).2
  simpa [map_prod] using h

end Alg

/-! ### Places -/

section Place

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)

lemma val_eq_exp {f : F} (hf : f ≠ 0) : v.adicValuation f = exp (-v.ord f) := by
  rw [Place.ord, neg_neg, exp_log (v.adicValuation_ne_zero hf)]

lemma ord_of_val {f : F} {m : ℤ} (h : v.adicValuation f = exp m) : v.ord f = -m := by
  rw [Place.ord, h, log_exp]

lemma ne_zero_of_val {f : F} {m : ℤ} (h : v.adicValuation f = exp m) : f ≠ 0 := by
  rintro rfl
  rw [map_zero] at h
  exact exp_ne_zero h.symm

lemma exists_val_exp {f : F} (hf : f ≠ 0) : ∃ m : ℤ, v.adicValuation f = exp m :=
  ⟨_, val_eq_exp v hf⟩

lemma val_const_le (a : K) : v.adicValuation (algebraMap K F a) ≤ 1 := by
  exact v.mem_iff_adicValuation_le_one.1 (v.algebraMap_mem' a)

lemma val_const {a : K} (ha : a ≠ 0) : v.adicValuation (algebraMap K F a) = 1 := by
  refine le_antisymm (val_const_le v a) ?_
  have h := val_const_le v a⁻¹
  rw [map_inv₀, map_inv₀] at h
  have h0 : v.adicValuation (algebraMap K F a) ≠ 0 :=
    v.adicValuation_ne_zero (by simpa using ha)
  rwa [inv_le_one₀ (zero_lt_iff.2 h0)] at h

end Place

end BeatingGV42.Dev.CT
end

section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

open AlgebraicCurve KaehlerDifferential Polynomial WithZero


namespace BeatingGV42.Dev.CT

/-! ### Orders of differentials -/

section Diff

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- `ω` has order `m` at `v`: `ω = h dπ` with `π` a uniformiser and `ord h = m`. -/
def HasOrd (v : Place K F) (ω : Ω[F⁄K]) (m : ℤ) : Prop :=
  ∃ π h : F, v.adicValuation π = exp (-1) ∧ ω = h • D K F π ∧ v.adicValuation h = exp (-m)

lemma exists_dCoord (v : Place K F) :
    ∃ π : F, v.adicValuation π = exp (-1) ∧ v.dCoord = D K F π := by
  refine ⟨_, ?_, rfl⟩
  have h := v.ord_coe_irreducible
    (Exists.choose_spec (IsDiscreteValuationRing.exists_irreducible v.toValuationSubring))
  have h0 : ((Exists.choose
      (IsDiscreteValuationRing.exists_irreducible v.toValuationSubring) :
        v.toValuationSubring) : F) ≠ 0 := by
    intro hc; rw [hc, v.ord_zero] at h; exact zero_ne_one h
  exact (val_eq_exp v h0).trans (congrArg (fun m : ℤ => exp (-m)) h)

variable (hreg : ∀ (w : Place K F) (u : F), u ≠ 0 → w.ord u = 0 →
    ∀ [w.DCoordGenerates], w.differentialCoeff (D K F u) = 0
      ∨ 0 ≤ w.ord (w.differentialCoeff (D K F u)))
include hreg

lemma D_regular (v : Place K F) [v.DCoordGenerates] {f : F} (hf : v.adicValuation f ≤ 1) :
    ∃ h : F, D K F f = h • v.dCoord ∧ v.adicValuation h ≤ 1 := by
  have key : ∀ g : F, v.adicValuation g = 1 →
      ∃ h : F, D K F g = h • v.dCoord ∧ v.adicValuation h ≤ 1 := by
    intro g hg
    have hg' : v.adicValuation g = exp 0 := by rw [exp_zero]; exact hg
    have hg0 := ne_zero_of_val v hg'
    refine ⟨_, (v.differentialCoeff_smul_dCoord _).symm, ?_⟩
    rcases hreg v g hg0 (by rw [ord_of_val v hg', neg_zero]) with h | h
    · rw [h, map_zero]; exact zero_le'
    · by_cases h0 : v.differentialCoeff (D K F g) = 0
      · rw [h0, map_zero]; exact zero_le'
      · rw [val_eq_exp v h0, ← exp_zero, exp_le_exp]; omega
  rcases eq_or_lt_of_le hf with h1 | h1
  · exact key f h1
  · have h2 : v.adicValuation (f + 1) = 1 := by
      rw [add_comm, Valuation.map_one_add_of_lt _ h1]
    obtain ⟨h, he, hv⟩ := key _ h2
    refine ⟨h, ?_, hv⟩
    rw [← he, map_add, (D K F).map_one_eq_zero, add_zero]

lemma HasOrd.ordDifferential_eq {v : Place K F} [v.DCoordGenerates] [Nontrivial Ω[F⁄K]]
    {ω : Ω[F⁄K]} {m : ℤ} (hω : HasOrd v ω m) : v.ordDifferential ω = m := by
  obtain ⟨π, h, hπ, he, hh⟩ := hω
  obtain ⟨π0, hπ0, hd⟩ := exists_dCoord v
  have h00 : π0 ≠ 0 := ne_zero_of_val v hπ0
  set e := π / π0 with hedef
  have he1 : v.adicValuation e = 1 := by
    rw [hedef, map_div₀, hπ, hπ0, div_self exp_ne_zero]
  obtain ⟨h', hh', hv'⟩ := D_regular hreg v he1.le
  have hπe : π = e * π0 := by rw [hedef, div_mul_cancel₀ π h00]
  have hDπ : D K F π = (e + π0 * h') • v.dCoord := by
    conv_lhs => rw [hπe]
    rw [Derivation.leibniz, hh', ← hd, add_smul, mul_smul]
  have hunit : v.adicValuation (e + π0 * h') = 1 := by
    rw [Valuation.map_add_eq_of_lt_left, he1]
    rw [he1, map_mul, hπ0]
    refine lt_of_le_of_lt (mul_le_mul_right hv' _) ?_
    rw [mul_one, ← exp_zero, exp_lt_exp]; omega
  have hcoef : v.differentialCoeff ω = h * (e + π0 * h') :=
    v.differentialCoeff_unique (by rw [he, hDπ, mul_smul])
  have hval : v.adicValuation (h * (e + π0 * h')) = exp (-m) := by
    rw [map_mul, hh, hunit, mul_one]
  rw [Place.ordDifferential, hcoef, ord_of_val v hval, neg_neg]

lemma HasOrd.ne_zero {v : Place K F} [v.DCoordGenerates] [Nontrivial Ω[F⁄K]]
    {ω : Ω[F⁄K]} {m : ℤ} (hω : HasOrd v ω m) : ω ≠ 0 := by
  obtain ⟨π, h, hπ, he, hh⟩ := hω
  obtain ⟨π0, hπ0, hd⟩ := exists_dCoord v
  have h00 : π0 ≠ 0 := ne_zero_of_val v hπ0
  set e := π / π0 with hedef
  have he1 : v.adicValuation e = 1 := by
    rw [hedef, map_div₀, hπ, hπ0, div_self exp_ne_zero]
  obtain ⟨h', hh', hv'⟩ := D_regular hreg v he1.le
  have hπe : π = e * π0 := by rw [hedef, div_mul_cancel₀ π h00]
  have hDπ : D K F π = (e + π0 * h') • v.dCoord := by
    conv_lhs => rw [hπe]
    rw [Derivation.leibniz, hh', ← hd, add_smul, mul_smul]
  have hunit : v.adicValuation (e + π0 * h') = 1 := by
    rw [Valuation.map_add_eq_of_lt_left, he1]
    rw [he1, map_mul, hπ0]
    refine lt_of_le_of_lt (mul_le_mul_right hv' _) ?_
    rw [mul_one, ← exp_zero, exp_lt_exp]; omega
  rw [he, hDπ, smul_smul]
  refine smul_ne_zero (mul_ne_zero ?_ ?_) v.dCoord_ne_zero
  · exact ne_zero_of_val v hh
  · rintro h0
    rw [h0, map_zero] at hunit
    exact zero_ne_one hunit

end Diff

/-! ### Extensions -/

section Ext

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
  [Algebra F F'] [IsScalarTower K F F'] [FiniteDimensional F F']

lemma val_algebraMap (w : Place K F') (a : F) :
    w.adicValuation (algebraMap F F' a)
      = (w.restrict F).adicValuation a ^ w.ramificationIndex F := by
  have he := w.ramificationIndex_pos (F := F)
  rcases eq_or_ne a 0 with rfl | ha
  · rw [map_zero, map_zero, map_zero, zero_pow he.ne']
  have ha' : algebraMap F F' a ≠ 0 := by simpa using ha
  rw [val_eq_exp w ha', val_eq_exp (w.restrict F) ha, w.ord_restrict a, ← exp_nsmul]
  congr 1; rw [nsmul_eq_mul]; ring

lemma HasOrd.map {w : Place K F'} (he : w.ramificationIndex F = 1) {ω : Ω[F⁄K]} {m : ℤ}
    (h : HasOrd (w.restrict F) ω m) : HasOrd w (KaehlerDifferential.map K K F F' ω) m := by
  obtain ⟨π, g, hπ, hω, hg⟩ := h
  refine ⟨algebraMap F F' π, algebraMap F F' g, ?_, ?_, ?_⟩
  · rw [val_algebraMap, he, pow_one, hπ]
  · rw [hω, LinearMap.map_smul, KaehlerDifferential.map_D, algebraMap_smul]
  · rw [val_algebraMap, he, pow_one, hg]

variable [Algebra.IsSeparable F F'] [HasPrincipalDivisors K F']

lemma sum_ef_le (v : Place K F) (S : Finset (Place K F')) (hS : ∀ w ∈ S, w.restrict F = v)
    (hsum : ∑ w ∈ v.fiber F', (w.ramificationIndex F : ℤ) * (w.inertiaDeg F : ℤ)
      = (Module.finrank F F' : ℤ)) :
    ∑ w ∈ S, w.ramificationIndex F * w.inertiaDeg F ≤ Module.finrank F F' := by
  have h : S ⊆ v.fiber F' := fun w hw => Place.mem_fiber.2 (hS w hw)
  have := Finset.sum_le_sum_of_subset_of_nonneg h
    (f := fun w => (w.ramificationIndex F : ℤ) * (w.inertiaDeg F : ℤ))
    (fun _ _ _ => by positivity)
  rw [hsum] at this
  exact_mod_cast this

end Ext

end BeatingGV42.Dev.CT
end

section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

open AlgebraicCurve Polynomial WithZero


namespace BeatingGV42.Dev.CT

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
  [Algebra F F'] [IsScalarTower K F F'] [FiniteDimensional F F'] [Algebra.IsSeparable F F']
  [HasPrincipalDivisors K F'] [∀ w : Place K F', w.FiniteResidue]

omit [Algebra K F] [IsScalarTower K F F'] [FiniteDimensional F F'] [Algebra.IsSeparable F F']
  [HasPrincipalDivisors K F'] [∀ w : Place K F', w.FiniteResidue] in
lemma val_smul (σ : F' ≃ₐ[K] F') (w : Place K F') (f : F') :
    (σ • w).adicValuation (σ f) = w.adicValuation f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rw [val_eq_exp (σ • w) (by simpa using hf), val_eq_exp w hf, w.ord_smul]

omit [FiniteDimensional F F'] [Algebra.IsSeparable F F']
  [HasPrincipalDivisors K F'] [∀ w : Place K F', w.FiniteResidue] [Algebra K F]
  [IsScalarTower K F F'] in
lemma ramificationIndex_smul (σ : F' ≃ₐ[F] F') [Algebra K F] [IsScalarTower K F F']
    (w : Place K F') :
    ((σ.restrictScalars K) • w).ramificationIndex F = w.ramificationIndex F := by
  unfold Place.ramificationIndex
  have h : ∀ f : F, ((σ.restrictScalars K) • w).ord (algebraMap F F' f)
      = w.ord (algebraMap F F' f) := by
    intro f
    conv_lhs => rw [← σ.commutes f]
    exact w.ord_smul (σ.restrictScalars K) _
  simp only [h]

omit [FiniteDimensional F F'] [Algebra.IsSeparable F F']
  [HasPrincipalDivisors K F'] [∀ w : Place K F', w.FiniteResidue] in
lemma restrict_smul [Algebra.IsIntegral F F'] (σ : F' ≃ₐ[F] F') (w : Place K F') :
    ((σ.restrictScalars K) • w).restrict F = w.restrict F := by
  apply Place.ext
  ext x
  rw [Place.restrict_toValuationSubring, Place.restrict_toValuationSubring,
    ValuationSubring.mem_comap, ValuationSubring.mem_comap, Place.smul_toValuationSubring,
    ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  have : (σ.restrictScalars K)⁻¹ • algebraMap F F' x = algebraMap F F' x :=
    σ.symm.commutes x
  rw [this]

lemma inertiaDeg_pos (w : Place K F') : 0 < w.inertiaDeg F := by
  have h := w.deg_restrict_mul_inertiaDeg (F := F)
  have : Module.Finite K w.ResidueField := Place.FiniteResidue.finite
  have h1 : 0 < w.deg := Module.finrank_pos
  rcases Nat.eq_zero_or_pos (w.inertiaDeg F) with h0 | h0
  · rw [h0, mul_zero] at h; omega
  · exact h0

lemma ef_le (w : Place K F') :
    w.ramificationIndex F * w.inertiaDeg F ≤ Module.finrank F F' := by
  have h := sum_ef_le (w.restrict F) {w} (by simp)
    (Place.sum_ramificationIndex_mul_inertiaDeg (w.restrict F))
  simpa using h

lemma exists_above (v : Place K F) : ∃ w : Place K F', w.restrict F = v := by
  have h := Place.sum_ramificationIndex_mul_inertiaDeg (F' := F') v
  by_contra hc
  have : v.fiber F' = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun w hw => hc ⟨w, Place.mem_fiber.1 hw⟩
  rw [this, Finset.sum_empty] at h
  have : 0 < Module.finrank F F' := Module.finrank_pos
  omega

/-- Totally ramified Artin-Schreier step. -/
lemma ext_ramified (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (hdim : Module.finrank F F' ≤ ℓ) (y : F') (u : F)
    (hy : y ^ ℓ + y = algebraMap F F' u) (w : Place K F')
    (hu : (w.restrict F).adicValuation u = exp 1) :
    w.ramificationIndex F = ℓ ∧ w.adicValuation y = exp 1 := by
  have he := w.ramificationIndex_pos (F := F)
  set e := w.ramificationIndex F with hedef
  have hU : w.adicValuation (algebraMap F F' u) = exp (e : ℤ) := by
    rw [val_algebraMap, hu, ← exp_nsmul, nsmul_eq_mul, mul_one]
  have h1 : 1 < w.adicValuation y := by
    by_contra hc
    rw [not_lt] at hc
    have : w.adicValuation (y ^ ℓ + y) ≤ 1 := by
      refine (w.adicValuation.map_add _ _).trans (max_le ?_ hc)
      rw [map_pow]; exact pow_le_one' hc _
    rw [hy, hU, ← exp_zero, exp_le_exp] at this
    omega
  have h2 : w.adicValuation y ^ ℓ = exp (e : ℤ) := by
    rw [← hU, ← hy, Valuation.map_add_eq_of_lt_left, map_pow]
    rw [map_pow]
    exact lt_self_pow₀ h1 (by omega)
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at h1
    exact not_lt_zero' h1
  obtain ⟨m, hm⟩ := exists_val_exp w hy0
  rw [hm, ← exp_nsmul, exp_inj, nsmul_eq_mul] at h2
  have hm1 : 0 < m := by
    rw [hm, ← exp_zero, exp_lt_exp] at h1; exact h1
  have hef := ef_le (F := F) w
  have hf := inertiaDeg_pos (F := F) w
  have hel : e ≤ ℓ := le_trans (le_trans (Nat.le_mul_of_pos_right _ hf) hef) hdim
  have hm2 : m = 1 := by
    have : (ℓ : ℤ) * m ≤ ℓ * 1 := by
      rw [h2, mul_one]; exact_mod_cast hel
    have := le_of_mul_le_mul_left this (by omega)
    omega
  rw [hm2, mul_one] at h2
  exact ⟨by exact_mod_cast h2.symm, by rw [hm, hm2]⟩

/-- Unramified Artin-Schreier step. -/
lemma ext_unramified (ℓ : ℕ) (hdim : Module.finrank F F' ≤ ℓ)
    (T : Finset K) (hT : T.card = ℓ) (h0T : (0 : K) ∈ T)
    (hTsub : ∀ a ∈ T, ∀ b ∈ T, a - b ∈ T)
    (y : F') (σ : K → (F' ≃ₐ[F] F'))
    (hσ : ∀ c ∈ T, σ c y = y + algebraMap K F' c) (w : Place K F') (z : F)
    (hY : w.adicValuation (y - algebraMap F F' z) ≤ 1) :
    w.ramificationIndex F = 1 := by
  classical
  have he := w.ramificationIndex_pos (F := F)
  have hf := inertiaDeg_pos (F := F) w
  set Y := y - algebraMap F F' z with hYdef
  have hconst : ∀ (τ : F' ≃ₐ[F] F') (c : K), τ (algebraMap K F' c) = algebraMap K F' c := by
    intro τ c
    rw [IsScalarTower.algebraMap_apply K F F', τ.commutes]
  have hτY : ∀ (τ : F' ≃ₐ[F] F') (c : K), τ y = y + algebraMap K F' c →
      τ Y = Y + algebraMap K F' c := by
    intro τ c h
    rw [hYdef, map_sub, h, τ.commutes]; ring
  let H : Finset K := T.filter fun c => ∃ τ : F' ≃ₐ[F] F',
    τ y = y + algebraMap K F' c ∧ (τ.restrictScalars K) • w = w
  let w' : K → Place K F' := fun c => ((σ c).restrictScalars K) • w
  let O : Finset (Place K F') := T.image w'
  have h1 : T.card ≤ H.card * O.card := by
    refine Finset.card_le_mul_card_image T H.card fun b hb => ?_
    obtain ⟨a0, ha0, hab⟩ := Finset.mem_image.1 hb
    refine Finset.card_le_card_of_injOn (fun a => a - a0) (fun a ha => ?_)
      (fun a _ b _ h => sub_left_injective h)
    rw [Finset.mem_coe, Finset.mem_filter] at ha
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨hTsub a ha.1 a0 ha0, (σ a).trans (σ a0).symm, ?_, ?_⟩
    · rw [AlgEquiv.trans_apply, hσ a ha.1, AlgEquiv.symm_apply_eq, map_add, hconst,
        hσ a0 ha0, map_sub]
      ring
    · have e1 : ((σ a).trans (σ a0).symm).restrictScalars K
          = ((σ a0).restrictScalars K)⁻¹ * ((σ a).restrictScalars K) := rfl
      rw [e1, mul_smul, inv_smul_eq_iff]
      exact ha.2.trans hab.symm
  have h2 : ∑ x ∈ O, x.ramificationIndex F * x.inertiaDeg F ≤ Module.finrank F F' := by
    refine sum_ef_le (w.restrict F) O (fun x hx => ?_)
      (Place.sum_ramificationIndex_mul_inertiaDeg (w.restrict F))
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
    exact restrict_smul (σ c) w
  have h3 : ∑ x ∈ O, x.ramificationIndex F * x.inertiaDeg F
      = O.card * (w.ramificationIndex F * w.inertiaDeg F) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
    have hr := restrict_smul (K := K) (σ c) w
    have h4 := (w' c).deg_restrict_mul_inertiaDeg (F := F)
    have h5 := w.deg_restrict_mul_inertiaDeg (F := F)
    have h6 : (w' c).deg = w.deg := Place.deg_smul _ _
    have h7 : (w' c).restrict F = w.restrict F := hr
    rw [h7, h6, ← h5] at h4
    have h8 : 0 < (w.restrict F).deg := by
      rcases Nat.eq_zero_or_pos (w.restrict F).deg with h0 | h0
      · rw [h0, zero_mul] at h5
        have : Module.Finite K w.ResidueField := Place.FiniteResidue.finite
        have : 0 < w.deg := Module.finrank_pos
        omega
      · exact h0
    rw [Nat.eq_of_mul_eq_mul_left h8 h4]
    congr 1
    exact ramificationIndex_smul (σ c) w
  have h4 : H.card ≤ w.inertiaDeg F := by
    have hfin : Module.Finite K w.ResidueField := Place.FiniteResidue.finite
    have : Module.Finite (w.restrict F).ResidueField w.ResidueField :=
      Module.Finite.of_restrictScalars_finite K _ _
    have hYm : Y ∈ w.toValuationSubring := w.mem_iff_adicValuation_le_one.2 hY
    set Yb : w.ResidueField := IsLocalRing.residue _ ⟨Y, hYm⟩ with hYb
    set g := minpoly (w.restrict F).ResidueField Yb with hg
    have hint : IsIntegral (w.restrict F).ResidueField Yb := Algebra.IsIntegral.isIntegral _
    obtain ⟨Gp, hGp⟩ := Polynomial.map_surjective
      (IsLocalRing.residue (w.restrict F).toValuationSubring)
      IsLocalRing.residue_surjective g
    set φ := Place.restrictInclusion F w with hφ
    have hres : ∀ t : w.toValuationSubring,
        IsLocalRing.residue _ (Gp.eval₂ φ t)
          = eval₂ (algebraMap (w.restrict F).ResidueField w.ResidueField)
              (IsLocalRing.residue _ t) g := by
      intro t
      rw [hom_eval₂, ← hGp, eval₂_map]
      congr 1
    have hcoe : ∀ t : w.toValuationSubring, ((Gp.eval₂ φ t : w.toValuationSubring) : F')
        = eval₂ ((algebraMap F F').comp (w.restrict F).toValuationSubring.subtype) (t : F') Gp := by
      intro t
      change w.toValuationSubring.subtype (Gp.eval₂ φ t) = _
      rw [hom_eval₂]
      rfl
    have hroot : ∀ c ∈ H, (g.map (algebraMap (w.restrict F).ResidueField w.ResidueField)).IsRoot
        (Yb + algebraMap K w.ResidueField c) := by
      intro c hc
      obtain ⟨τ, hτ, hτw⟩ := (Finset.mem_filter.1 hc).2
      have hmem : Y + algebraMap K F' c ∈ w.toValuationSubring :=
        add_mem hYm (w.algebraMap_mem' c)
      have hQ : w.adicValuation ((Gp.eval₂ φ ⟨Y, hYm⟩ : w.toValuationSubring) : F') < 1 := by
        refine (w.mem_maximalIdeal_iff_adicValuation_lt_one _).1 ?_
        rw [← IsLocalRing.residue_eq_zero_iff, hres, ← hYb, ← aeval_def]
        exact minpoly.aeval _ _
      have hτQ : τ ((Gp.eval₂ φ ⟨Y, hYm⟩ : w.toValuationSubring) : F')
          = ((Gp.eval₂ φ ⟨_, hmem⟩ : w.toValuationSubring) : F') := by
        rw [hcoe, hcoe]
        change τ.toRingEquiv.toRingHom (eval₂ _ _ Gp) = _
        rw [hom_eval₂]
        congr 1
        · ext a
          exact τ.commutes _
        · exact hτY τ c hτ
      have hQ' : w.adicValuation ((Gp.eval₂ φ ⟨_, hmem⟩ : w.toValuationSubring) : F') < 1 := by
        rw [← hτQ]
        have := val_smul (τ.restrictScalars K) w
          ((Gp.eval₂ φ ⟨Y, hYm⟩ : w.toValuationSubring) : F')
        rw [hτw] at this
        exact this.le.trans_lt hQ
      have h0 := (w.mem_maximalIdeal_iff_adicValuation_lt_one _).2 hQ'
      rw [← IsLocalRing.residue_eq_zero_iff, hres] at h0
      have hsplit : IsLocalRing.residue w.toValuationSubring ⟨_, hmem⟩
          = Yb + algebraMap K w.ResidueField c := by
        have : (⟨_, hmem⟩ : w.toValuationSubring)
            = ⟨Y, hYm⟩ + algebraMap K w.toValuationSubring c := Subtype.ext rfl
        rw [this, map_add]
        rfl
      rw [hsplit] at h0
      rw [IsRoot, eval_map]
      exact h0
    have hg0 : g.map (algebraMap (w.restrict F).ResidueField w.ResidueField) ≠ 0 :=
      (Polynomial.map_ne_zero_iff
      (RingHom.injective (algebraMap (w.restrict F).ResidueField w.ResidueField))).2 (minpoly.ne_zero hint)
    have hcard := card_le_degree_of_subset_roots
      (p := g.map (algebraMap (w.restrict F).ResidueField w.ResidueField))
      (Z := H.image fun c => Yb + algebraMap K w.ResidueField c) (by
        intro x hx
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (show x ∈ H.image _ from hx)
        exact (mem_roots hg0).2 (hroot c hc))
    rw [Finset.card_image_of_injective _ (fun a b h =>
      (algebraMap K w.ResidueField).injective (add_left_cancel h)), natDegree_map] at hcard
    exact hcard.trans (minpoly.natDegree_le _)
  have hO : 0 < O.card := Finset.card_pos.2 ⟨w' 0, Finset.mem_image_of_mem _ h0T⟩
  have h9 : O.card * (w.ramificationIndex F * w.inertiaDeg F)
      ≤ O.card * (1 * w.inertiaDeg F) := by
    rw [← h3, one_mul]
    calc _ ≤ Module.finrank F F' := h2
      _ ≤ ℓ := hdim
      _ = T.card := hT.symm
      _ ≤ H.card * O.card := h1
      _ ≤ w.inertiaDeg F * O.card := Nat.mul_le_mul_right _ h4
      _ = _ := mul_comm _ _
  have h10 := Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_left h9 hO) hf
  omega

end BeatingGV42.Dev.CT
end

section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

open AlgebraicCurve KaehlerDifferential Polynomial WithZero


namespace BeatingGV42.Dev.CT

section Funs

variable {F : Type*} [Field F] (ℓ : ℕ)

def fd (x : F) : F := x ^ (ℓ - 1) + 1
def ff (x : F) : F := x ^ (ℓ - 1) / fd ℓ x
def fu (x : F) : F := x ^ ℓ / fd ℓ x
def Sprod (x : ℕ → F) (m : ℕ) : F := ∏ i ∈ Finset.range m, ff ℓ (x i)

/-- Both `x` and `x^(ℓ-1)+1` are nonzero. -/
def NZ (x : F) : Prop := x ≠ 0 ∧ fd ℓ x ≠ 0

variable {ℓ}

lemma pow_pred_mul (hℓ : 2 ≤ ℓ) (x : F) : x ^ (ℓ - 1) * x = x ^ ℓ := by
  rw [← pow_succ]; congr 1; omega

lemma mul_fd (hℓ : 2 ≤ ℓ) (x : F) : x * fd ℓ x = x ^ ℓ + x := by
  rw [fd, mul_add, mul_one, mul_comm x, pow_pred_mul hℓ]

lemma fu_ne_zero {x : F} (h : NZ ℓ x) : fu ℓ x ≠ 0 :=
  div_ne_zero (pow_ne_zero _ h.1) h.2

lemma ff_ne_zero {x : F} (h : NZ ℓ x) : ff ℓ x ≠ 0 :=
  div_ne_zero (pow_ne_zero _ h.1) h.2

lemma Sprod_ne_zero {x : ℕ → F} {m : ℕ} (h : ∀ i < m, NZ ℓ (x i)) : Sprod ℓ x m ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i hi => ff_ne_zero (h i (Finset.mem_range.1 hi))

lemma Sprod_succ (x : ℕ → F) (m : ℕ) : Sprod ℓ x (m + 1) = Sprod ℓ x m * ff ℓ (x m) :=
  Finset.prod_range_succ _ _

variable {F' : Type*} [Field F'] (φ : F →+* F')

lemma map_fd (x : F) : φ (fd ℓ x) = fd ℓ (φ x) := by simp [fd]
lemma map_ff (x : F) : φ (ff ℓ x) = ff ℓ (φ x) := by simp [ff, fd]
lemma map_fu (x : F) : φ (fu ℓ x) = fu ℓ (φ x) := by simp [fu, fd]
lemma map_NZ {x : F} (h : NZ ℓ x) : NZ ℓ (φ x) := by
  refine ⟨(_root_.map_ne_zero φ).2 h.1, ?_⟩
  rw [← map_fd]; exact (_root_.map_ne_zero φ).2 h.2

lemma NZ_of_rel (hℓ : 2 ≤ ℓ) {y : F} {a : F} (h : y ^ ℓ + y = a) (ha : a ≠ 0) : NZ ℓ y := by
  rw [← mul_fd hℓ] at h
  rw [← h] at ha
  exact ⟨left_ne_zero_of_mul ha, right_ne_zero_of_mul ha⟩

end Funs

section DD

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {ℓ : ℕ}

lemma D_step (hℓ : 2 ≤ ℓ) (hc : (ℓ : F) = 0) {x y : F} (hx : fd ℓ x ≠ 0)
    (h : y ^ ℓ + y = fu ℓ x) : D K F y = (ff ℓ x) ^ 2 • D K F x := by
  have hℓF : ∀ ω : Ω[F⁄K], (ℓ : F) • ω = 0 := fun ω => by rw [hc, zero_smul]
  have h1 : D K F (y ^ ℓ + y) = D K F y := by
    rw [map_add, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul F, hℓF, zero_add]
  have h2 : fu ℓ x * fd ℓ x = x ^ ℓ := div_mul_cancel₀ _ hx
  have h3 := congrArg (D K F) h2
  rw [Derivation.leibniz, (D K F).leibniz_pow x ℓ, ← Nat.cast_smul_eq_nsmul F ℓ, hℓF] at h3
  have h4 : D K F (fd ℓ x) = -(x ^ (ℓ - 2)) • D K F x := by
    rw [fd, map_add, (D K F).map_one_eq_zero, add_zero, Derivation.leibniz_pow,
      ← Nat.cast_smul_eq_nsmul F, smul_smul]
    congr 1
    rw [Nat.cast_sub (by omega), hc, Nat.sub_sub]
    ring
  rw [h4, smul_smul] at h3
  have h5 : fd ℓ x • D K F (fu ℓ x) = (fu ℓ x * x ^ (ℓ - 2)) • D K F x := by
    have := eq_neg_of_add_eq_zero_right h3
    rw [this, ← neg_smul]; congr 1; ring
  have h6 := congrArg ((fd ℓ x)⁻¹ • ·) h5
  simp only [smul_smul, inv_mul_cancel₀ hx, one_smul] at h6
  rw [← h1, h, h6]
  congr 1
  have e : x ^ ℓ * x ^ (ℓ - 2) = (x ^ (ℓ - 1)) ^ 2 := by
    rw [← pow_add, ← pow_mul]; congr 1; omega
  rw [ff, fu, div_pow, ← e]
  field_simp

lemma D_tower (hℓ : 2 ≤ ℓ) (hc : (ℓ : F) = 0) (x : ℕ → F) (m : ℕ)
    (hnz : ∀ i < m, fd ℓ (x i) ≠ 0) (hrel : ∀ i < m, x (i + 1) ^ ℓ + x (i + 1) = fu ℓ (x i)) :
    D K F (x m) = (Sprod ℓ x m) ^ 2 • D K F (x 0) := by
  induction m with
  | zero => simp [Sprod]
  | succ m ih =>
    rw [D_step hℓ hc (hnz m (by omega)) (hrel m (by omega)),
      ih (fun i hi => hnz i (by omega)) (fun i hi => hrel i (by omega)), smul_smul,
      Sprod_succ]
    congr 1; ring

end DD

section Val

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {ℓ : ℕ} (v : Place K F)
  (hℓ : 2 ≤ ℓ)

include hℓ

lemma val_fd_pole {x : F} (h : 1 < v.adicValuation x) :
    v.adicValuation (fd ℓ x) = v.adicValuation x ^ (ℓ - 1) := by
  have : 1 < v.adicValuation x ^ (ℓ - 1) := one_lt_pow₀ h (by omega)
  rw [fd, Valuation.map_add_eq_of_lt_left, map_pow]
  rwa [map_pow, map_one]

lemma val_fd_zero {x : F} (h : v.adicValuation x < 1) : v.adicValuation (fd ℓ x) = 1 := by
  have : v.adicValuation (x ^ (ℓ - 1)) < 1 := by
    rw [map_pow]; exact pow_lt_one₀ zero_le' h (by omega)
  rw [fd, add_comm, Valuation.map_one_add_of_lt _ this]

lemma val_fu_pole {x : F} (h : 1 < v.adicValuation x) :
    v.adicValuation (fu ℓ x) = v.adicValuation x := by
  have h0 : v.adicValuation x ≠ 0 := (zero_lt_one.trans h).ne'
  rw [fu, map_div₀, map_pow, val_fd_pole v hℓ h, div_eq_iff (pow_ne_zero _ h0), mul_comm,
    ← pow_succ]
  congr 1; omega

lemma val_ff_pole {x : F} (h : 1 < v.adicValuation x) : v.adicValuation (ff ℓ x) = 1 := by
  have h0 : v.adicValuation x ≠ 0 := (zero_lt_one.trans h).ne'
  rw [ff, map_div₀, map_pow, val_fd_pole v hℓ h, div_self (pow_ne_zero _ h0)]

end Val

section State

variable {k : Type u} [Field k] [Finite k] (ℓ : ℕ) {F : Type u} [Field F] [Algebra k F]

noncomputable def Eord (x0 : F) (v : Place k F) : ℤ :=
  ∑ α ∈ Aset k ℓ, max 0 (v.ord (x0 - algebraMap k F α))

/-- The local state of the tower at a place `v` of level `n`. -/
def State (x : ℕ → F) (n : ℕ) (v : Place k F) : Prop :=
  (v.adicValuation (fu ℓ (x n)) = exp 1 ∧
      (∃ s : ℤ, s ≤ Eord ℓ (x 0) v ∧ v.adicValuation (Sprod ℓ x (n + 1)) = exp s) ∧
      ∃ m : ℤ, m ≤ 2 * Eord ℓ (x 0) v ∧ HasOrd v (D k F (x 0)) m) ∨
  (HasOrd v (D k F (x 0)) 0 ∧ v.adicValuation (x n) = 1 ∧ v.adicValuation (fd ℓ (x n)) = 1) ∨
  (HasOrd v (D k F (x 0)) 0 ∧ v.adicValuation (x 0) = exp (-1) ∧
      ∀ i ≤ n, v.adicValuation (x i) = exp (-(ℓ ^ i : ℕ) : ℤ)) ∨
  (∃ (j : ℕ) (c : k), j ≤ n ∧ HasOrd v (D k F (x 0)) 0 ∧ v.adicValuation (x 0) = exp (-1) ∧
      (∀ i ≤ j, v.adicValuation (x i) = exp (-(ℓ ^ i : ℕ) : ℤ)) ∧
      v.adicValuation (Sprod ℓ x (n + 1)) = exp 1 ∧ c ≠ 0 ∧ c ^ ℓ = c ∧
      v.adicValuation (fu ℓ (x n)
        - ((algebraMap k F c / x j) ^ ℓ + algebraMap k F c / x j)) ≤ 1)

lemma Eord_nonneg (x0 : F) (v : Place k F) : 0 ≤ Eord ℓ x0 v :=
  Finset.sum_nonneg fun _ _ => le_max_left _ _

lemma State.bound {x : ℕ → F} {n : ℕ} {v : Place k F} (h : State ℓ x n v) :
    ∃ m : ℤ, m ≤ 2 * Eord ℓ (x 0) v ∧ HasOrd v (D k F (x 0)) m := by
  have h0 := Eord_nonneg ℓ (x 0) v
  rcases h with ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨j, c, -, h, -⟩
  · exact h
  all_goals exact ⟨0, by omega, h⟩

end State

section Step

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} (G : Good k ℓ)
  {F F' : Type u} [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F'] [FiniteDimensional F F'] [Algebra.IsSeparable F F']
  [HasPrincipalDivisors k F'] [∀ w : Place k F', w.FiniteResidue]
include G

lemma Eord_restrict (x0 : F) (w : Place k F') :
    Eord ℓ (algebraMap F F' x0) w
      = w.ramificationIndex F * Eord ℓ x0 (w.restrict F) := by
  unfold Eord
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [IsScalarTower.algebraMap_apply k F F', ← map_sub, w.ord_restrict,
    mul_max_of_nonneg _ _ (by positivity : (0 : ℤ) ≤ w.ramificationIndex F), mul_zero]

variable (hdim : Module.finrank F F' ≤ ℓ) (σ : k → (F' ≃ₐ[F] F')) {y : F'}
  (hσ : ∀ c ∈ Aset k ℓ, σ c y = y + algebraMap k F' c)

include hdim hσ

lemma step_unram {u : F} (hy : y ^ ℓ + y = algebraMap F F' u) (w : Place k F') (z : F)
    (hz : (w.restrict F).adicValuation (u - (z ^ ℓ + z)) ≤ 1) :
    w.ramificationIndex F = 1 ∧ w.adicValuation (y - algebraMap F F' z) ≤ 1 := by
  have h2 := G.two_le
  have hY : w.adicValuation (y - algebraMap F F' z) ≤ 1 := by
    set Y := y - algebraMap F F' z with hYdef
    have h : Y ^ ℓ + Y = algebraMap F F' (u - (z ^ ℓ + z)) := by
      rw [hYdef, sub_pow_l G, map_sub, map_add, map_pow, ← hy]; ring
    by_contra hc
    rw [not_le] at hc
    have h1 : w.adicValuation (Y ^ ℓ + Y) = w.adicValuation Y ^ ℓ := by
      rw [Valuation.map_add_eq_of_lt_left, map_pow]
      rw [map_pow]; exact lt_self_pow₀ hc (by omega)
    rw [h, val_algebraMap] at h1
    have h3 : 1 < w.adicValuation Y ^ ℓ := one_lt_pow₀ hc (by omega)
    rw [← h1] at h3
    exact absurd h3 (not_lt.2 (pow_le_one' hz _))
  refine ⟨?_, hY⟩
  refine ext_unramified ℓ hdim (Aset k ℓ) (Aset_spec G).1 (zero_mem_Aset G) ?_ y σ hσ w z hY
  intro a ha b hb
  rw [mem_Aset] at ha hb ⊢
  rw [sub_pow_l G]
  linear_combination ha - hb

variable (x : ℕ → F) (x' : ℕ → F') (n : ℕ) (hx' : ∀ i ≤ n, x' i = algebraMap F F' (x i))
  (hlast : x' (n + 1) = y) (hy : y ^ ℓ + y = algebraMap F F' (fu ℓ (x n)))
  (hnz : ∀ i ≤ n, NZ ℓ (x i)) (hrel : ∀ i < n, x (i + 1) ^ ℓ + x (i + 1) = fu ℓ (x i))

include hx' hlast hy hnz hrel

omit hdim hσ [FiniteDimensional F F'] [Algebra.IsSeparable F F']
  [HasPrincipalDivisors k F'] [∀ w : Place k F', w.FiniteResidue] [Algebra k F]
  [IsScalarTower k F F'] [Finite k] [Algebra k F'] hrel G in
lemma Sprod_map : Sprod ℓ x' (n + 1) = algebraMap F F' (Sprod ℓ x (n + 1)) := by
  unfold Sprod
  rw [map_prod]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [map_ff, hx' i (by omega)]

lemma State.step (w : Place k F') (h : State ℓ x n (w.restrict F)) :
    State ℓ x' (n + 1) w := by
  have h2 := G.two_le
  have hS' : Sprod ℓ x' (n + 2) = algebraMap F F' (Sprod ℓ x (n + 1)) * ff ℓ y := by
    rw [Sprod_succ, hlast, Sprod_map x x' n hx' hlast hy hnz]
  have hx0 : x' 0 = algebraMap F F' (x 0) := hx' 0 (Nat.zero_le _)
  have hxn : x' n = algebraMap F F' (x n) := hx' n le_rfl
  have hu0 : algebraMap F F' (fu ℓ (x n)) ≠ 0 :=
    (_root_.map_ne_zero _).2 (fu_ne_zero (hnz n le_rfl))
  have hynz : NZ ℓ y := NZ_of_rel h2 hy hu0
  have hmapD : ∀ a : F, KaehlerDifferential.map k k F F' (D k F a)
      = D k F' (algebraMap F F' a) := fun a => KaehlerDifferential.map_D k k F F' a
  have hv0 : ∀ e : w.ramificationIndex F = 1, ∀ a : F,
      w.adicValuation (algebraMap F F' a) = (w.restrict F).adicValuation a := by
    intro e a
    rw [val_algebraMap, e, pow_one]
  rcases h with ⟨hu, ⟨s, hs, hS⟩, -⟩ | ⟨hD, hxv, hdv⟩ | ⟨hD, hx0v, hxi⟩
    | ⟨j, c, hj, hD, hx0v, hxi, hS, hc0, hc, hz⟩
  · -- totally ramified
    obtain ⟨he, hyv⟩ := ext_ramified ℓ h2 hdim y (fu ℓ (x n)) hy w hu
    have hy1 : 1 < w.adicValuation y := by
      rw [hyv, ← exp_zero, exp_lt_exp]; omega
    have hE : Eord ℓ (x' 0) w = ℓ * Eord ℓ (x 0) (w.restrict F) := by
      rw [hx0, Eord_restrict G, he]
    have hSv : w.adicValuation (Sprod ℓ x' (n + 2)) = exp ((ℓ : ℤ) * s) := by
      rw [hS', map_mul, val_ff_pole w h2 hy1, mul_one, val_algebraMap, he, hS, ← exp_nsmul,
        nsmul_eq_mul]
    have hsE : (ℓ : ℤ) * s ≤ Eord ℓ (x' 0) w := by
      rw [hE]; exact mul_le_mul_of_nonneg_left hs (by positivity)
    refine Or.inl ⟨by rw [hlast, val_fu_pole w h2 hy1, hyv], ⟨_, hsE, hSv⟩, ?_⟩
    refine ⟨2 * ((ℓ : ℤ) * s) - 2, by omega, ?_⟩
    have hrel' : ∀ i < n + 1, x' (i + 1) ^ ℓ + x' (i + 1) = fu ℓ (x' i) := by
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · rw [hx' i (by omega), hx' (i + 1) (by omega), ← map_pow, ← map_add, hrel i hi, map_fu]
      · subst hi
        rw [hlast, hy, hxn, map_fu]
    have hnz' : ∀ i < n + 1, NZ ℓ (x' i) := by
      intro i hi
      rw [hx' i (by omega)]
      exact map_NZ _ (hnz i (by omega))
    have hDt := D_tower (K := k) h2 (cast_l G) x' (n + 1) (fun i hi => (hnz' i hi).2) hrel'
    set S := Sprod ℓ x' (n + 1) with hSdef
    have hS0 : S ≠ 0 := Sprod_ne_zero hnz'
    have hSval : w.adicValuation S = exp ((ℓ : ℤ) * s) := by
      rw [hSdef, Sprod_map x x' n hx' hlast hy hnz, val_algebraMap, he, hS, ← exp_nsmul,
        nsmul_eq_mul]
    have hy0 : y ≠ 0 := hynz.1
    have hDy : D k F' y = (-y ^ 2) • D k F' y⁻¹ := by
      rw [Derivation.leibniz_inv, smul_smul]
      have : -y ^ 2 * -y⁻¹ ^ 2 = 1 := by field_simp
      rw [this, one_smul]
    have hD0 : D k F' (x' 0) = ((S ^ 2)⁻¹ * -y ^ 2) • D k F' y⁻¹ := by
      rw [mul_smul, ← hDy, ← hlast, hDt, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hS0),
        one_smul]
    refine ⟨y⁻¹, _, ?_, hD0, ?_⟩
    · rw [map_inv₀, hyv, ← exp_neg]
    · rw [map_mul, map_inv₀, map_pow, Valuation.map_neg, map_pow, hSval, hyv, ← exp_nsmul,
        ← exp_nsmul, ← exp_neg, ← exp_add]
      congr 1
      simp only [nsmul_eq_mul]; push_cast; ring
  · -- generic
    have huv : (w.restrict F).adicValuation (fu ℓ (x n)) = 1 := by
      rw [fu, map_div₀, map_pow, hxv, hdv, one_pow, div_one]
    obtain ⟨he, hY⟩ := step_unram G hdim σ hσ hy w 0 (by
      rw [zero_pow (by omega), add_zero, sub_zero]; exact huv.le)
    rw [map_zero, sub_zero] at hY
    have hprod : w.adicValuation y * w.adicValuation (fd ℓ y) = 1 := by
      rw [← map_mul, mul_fd h2, hy, hv0 he, huv]
    have hd1 : w.adicValuation (fd ℓ y) ≤ 1 := by
      refine (w.adicValuation.map_add _ _).trans (max_le ?_ (by rw [map_one]))
      rw [map_pow]; exact pow_le_one' hY _
    have hy1 : w.adicValuation y = 1 := by
      refine le_antisymm hY ?_
      rw [← hprod]
      exact mul_le_of_le_one_right' hd1
    refine Or.inr (Or.inl ⟨?_, by rw [hlast, hy1], ?_⟩)
    · have := HasOrd.map he hD
      rwa [hmapD, ← hx0] at this
    · rw [hlast]; rwa [hy1, one_mul] at hprod
  · -- zero tower
    have hxnv := hxi n le_rfl
    have hlt : (w.restrict F).adicValuation (x n) < 1 := by
      rw [hxnv, ← exp_zero, exp_lt_exp]
      have : 0 < ℓ ^ n := pow_pos (by omega) _
      omega
    have huv : (w.restrict F).adicValuation (fu ℓ (x n))
        = exp (-(ℓ ^ (n + 1) : ℕ) : ℤ) := by
      rw [fu, map_div₀, map_pow, hxnv, val_fd_zero _ h2 hlt, div_one, ← exp_nsmul]
      congr 1; rw [nsmul_eq_mul]; push_cast; ring
    have hpos : 0 < ℓ ^ (n + 1) := pow_pos (by omega) _
    have hult : (w.restrict F).adicValuation (fu ℓ (x n)) < 1 := by
      rw [huv, ← exp_zero, exp_lt_exp]; omega
    obtain ⟨he, hY⟩ := step_unram G hdim σ hσ hy w 0 (by
      rw [zero_pow (by omega), add_zero, sub_zero]; exact hult.le)
    rw [map_zero, sub_zero] at hY
    have hDw : HasOrd w (D k F' (x' 0)) 0 := by
      have := HasOrd.map he hD
      rwa [hmapD, ← hx0] at this
    have hprod : w.adicValuation y * w.adicValuation (fd ℓ y)
        = exp (-(ℓ ^ (n + 1) : ℕ) : ℤ) := by
      rw [← map_mul, mul_fd h2, hy, hv0 he, huv]
    have hd1 : w.adicValuation (fd ℓ y) ≤ 1 := by
      refine (w.adicValuation.map_add _ _).trans (max_le ?_ (by rw [map_one]))
      rw [map_pow]; exact pow_le_one' hY _
    have hxi' : ∀ i ≤ n, w.adicValuation (x' i) = exp (-(ℓ ^ i : ℕ) : ℤ) := by
      intro i hi
      rw [hx' i hi, hv0 he, hxi i hi]
    have hx0w : w.adicValuation (x' 0) = exp (-1) := by rw [hx0, hv0 he, hx0v]
    rcases eq_or_lt_of_le hd1 with hd | hd
    · refine Or.inr (Or.inr (Or.inl ⟨hDw, hx0w, fun i hi => ?_⟩))
      rcases Nat.le_succ_iff.1 hi with hi | hi
      · exact hxi' i hi
      · subst hi
        rw [hlast]
        rwa [hd, mul_one] at hprod
    · have hex : ∃ α ∈ Aset k ℓ, w.adicValuation (y - algebraMap k F' α) < 1 := by
        by_contra hc
        push_neg at hc
        have h1 : 1 ≤ w.adicValuation (∏ α ∈ Aset k ℓ, (y - algebraMap k F' α)) := by
          rw [map_prod]
          exact Finset.one_le_prod' fun α hα => hc α hα
        rw [prod_sub_Aset G, hy, hv0 he] at h1
        exact absurd h1 (not_le.2 hult)
      obtain ⟨α, hα, hαv⟩ := hex
      have hα0 : α ≠ 0 := by
        rintro rfl
        rw [map_zero, sub_zero] at hαv
        rw [val_fd_zero w h2 hαv] at hd
        exact lt_irrefl _ hd
      have hαA : α ^ ℓ + α = 0 := mem_Aset.1 hα
      set a := algebraMap k F' α with ha
      set δ := y - a with hδ
      have hy_eq : y = a + δ := by rw [hδ]; ring
      have haA : a ^ ℓ + a = 0 := by
        rw [ha, ← map_pow, ← map_add, hαA, map_zero]
      have hav : w.adicValuation a = 1 := val_const w hα0
      have hy1 : w.adicValuation y = 1 := by
        rw [hy_eq, Valuation.map_add_eq_of_lt_left, hav]
        rwa [hav]
      have hdy : w.adicValuation (fd ℓ y) = w.adicValuation δ := by
        have e : y * fd ℓ y = δ * fd ℓ δ := by
          rw [mul_fd h2, mul_fd h2, hy_eq, add_pow_l G]
          linear_combination haA
        have := congrArg w.adicValuation e
        rwa [map_mul, map_mul, hy1, one_mul, val_fd_zero w h2 hαv, mul_one] at this
      have hδv : w.adicValuation δ = exp (-(ℓ ^ (n + 1) : ℕ) : ℤ) := by
        rw [hy1, one_mul] at hprod
        rw [← hdy, hprod]
      set c : k := α ^ (ℓ + 1) with hcdef
      have hc0 : c ≠ 0 := pow_ne_zero _ hα0
      have hc : c ^ ℓ = c := by
        rw [hcdef, ← pow_mul, mul_comm, pow_mul, pow_succ, pow_l_pow_l G, pow_succ, mul_comm]
      refine Or.inr (Or.inr (Or.inr ⟨n, c, by omega, hDw, hx0w, hxi', ?_, hc0, hc, ?_⟩))
      · have hSn' : (w.restrict F).adicValuation (Sprod ℓ x (n + 1))
            = exp (-((ℓ ^ (n + 1) : ℕ) - 1) : ℤ) := by
          have key : ∀ m ≤ n + 1, (w.restrict F).adicValuation (Sprod ℓ x m)
              = exp (-((ℓ ^ m : ℕ) - 1) : ℤ) := by
            intro m
            induction m with
            | zero => intro _; simp [Sprod]
            | succ m ih =>
              intro hm
              have hmv := hxi m (by omega)
              have hml : (w.restrict F).adicValuation (x m) < 1 := by
                rw [hmv, ← exp_zero, exp_lt_exp]
                have : 0 < ℓ ^ m := pow_pos (by omega) _
                omega
              rw [Sprod_succ, map_mul, ih (by omega), ff, map_div₀, map_pow,
                val_fd_zero _ h2 hml, div_one, hmv, ← exp_nsmul, ← exp_add]
              congr 1
              rw [nsmul_eq_mul, Nat.cast_sub (by omega)]; push_cast; ring
          exact key (n + 1) le_rfl
        rw [hS', map_mul, hv0 he, hSn', ff, map_div₀, map_pow, hy1, one_pow, hdy, hδv,
          one_div, ← exp_neg, ← exp_add]
        congr 1; ring
      · set U := algebraMap F F' (fu ℓ (x n)) with hU
        set X := x' n with hX
        have hX0 : X ≠ 0 := by rw [hxn]; exact (_root_.map_ne_zero _).2 (hnz n le_rfl).1
        have hUv : w.adicValuation U = w.adicValuation δ := by
          rw [hU, hv0 he, huv, hδv]
        have hUX : U = X ^ ℓ / fd ℓ X := by rw [hU, hxn, map_fu]; rfl
        have hinv : (X ^ ℓ)⁻¹ + X⁻¹ = U⁻¹ := by
          rw [hUX, inv_div, fd]
          have e : X ^ ℓ = X ^ (ℓ - 1) * X := (pow_pred_mul h2 X).symm
          have h1 : X ^ (ℓ - 1) ≠ 0 := pow_ne_zero _ hX0
          rw [e]; field_simp; ring
        have huy : fu ℓ y = y ^ (ℓ + 1) / U := by
          rw [← hy, ← mul_fd h2, fu, pow_succ',
            mul_div_mul_left _ _ hynz.1]
        have hcz : (algebraMap k F' c / X) ^ ℓ + algebraMap k F' c / X
            = algebraMap k F' c / U := by
          rw [div_pow, ← map_pow, hc, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
            ← mul_add, hinv]
        have hcF : algebraMap k F' c = a ^ (ℓ + 1) := by rw [hcdef, map_pow]
        rw [hlast, huy, hcz, div_sub_div_same, map_div₀, hUv]
        have hnum : y ^ (ℓ + 1) - algebraMap k F' c
            = a ^ ℓ * δ + a * δ ^ ℓ + δ ^ ℓ * δ := by
          rw [hcF, pow_succ, pow_succ, hy_eq, add_pow_l G]; ring
        have hδ1 : w.adicValuation δ ≤ 1 := hαv.le
        have hδl : w.adicValuation (δ ^ ℓ) ≤ w.adicValuation δ := by
          rw [map_pow]; exact pow_le_of_le_one zero_le' hδ1 (by omega)
        have hb : w.adicValuation (y ^ (ℓ + 1) - algebraMap k F' c) ≤ w.adicValuation δ := by
          rw [hnum]
          refine (w.adicValuation.map_add _ _).trans (max_le
            ((w.adicValuation.map_add _ _).trans (max_le ?_ ?_)) ?_)
          · rw [map_mul, map_pow, hav, one_pow, one_mul]
          · rw [map_mul, hav, one_mul]; exact hδl
          · rw [map_mul]; exact (mul_le_of_le_one_right' hδ1).trans hδl
        exact div_le_one_of_le₀ hb zero_le'
  · -- ramification delayed
    set z : F := algebraMap k F c / x j with hzdef
    obtain ⟨he, hY⟩ := step_unram G hdim σ hσ hy w z hz
    set Z := algebraMap F F' z with hZ
    have hxjv := hxi j le_rfl
    have hpos : 0 < ℓ ^ j := pow_pos (by omega) _
    have hZv : w.adicValuation Z = exp ((ℓ ^ j : ℕ) : ℤ) := by
      rw [hZ, hv0 he, hzdef, map_div₀, val_const _ hc0, hxjv, one_div, ← exp_neg, neg_neg]
    have hZ1 : 1 < w.adicValuation Z := by
      rw [hZv, ← exp_zero, exp_lt_exp]; omega
    have hyv : w.adicValuation y = w.adicValuation Z := by
      have : y = Z + (y - Z) := by ring
      conv_lhs => rw [this]
      exact Valuation.map_add_eq_of_lt_left _ (hY.trans_lt hZ1)
    have hy1 : 1 < w.adicValuation y := by rw [hyv]; exact hZ1
    have hDw : HasOrd w (D k F' (x' 0)) 0 := by
      have := HasOrd.map he hD
      rwa [hmapD, ← hx0] at this
    have hx0w : w.adicValuation (x' 0) = exp (-1) := by rw [hx0, hv0 he, hx0v]
    have hSv : w.adicValuation (Sprod ℓ x' (n + 2)) = exp 1 := by
      rw [hS', map_mul, val_ff_pole w h2 hy1, mul_one, hv0 he, hS]
    have huz : w.adicValuation (fu ℓ y - Z) ≤ 1 := by
      have e : fu ℓ y - Z = (y - Z) - y / fd ℓ y := by
        have hfd := hynz.2
        have h1 : y ^ ℓ + y = y * fd ℓ y := (mul_fd h2 y).symm
        have h3 : fu ℓ y + y / fd ℓ y = y := by
          rw [fu, ← add_div, h1, mul_div_assoc, div_self hfd, mul_one]
        linear_combination h3
      rw [e]
      refine (w.adicValuation.map_sub _ _).trans (max_le hY ?_)
      rw [map_div₀, val_fd_pole w h2 hy1]
      refine div_le_one_of_le₀ ?_ zero_le'
      exact le_self_pow₀ hy1.le (by omega)
    rcases j with _ | j
    · have huv : w.adicValuation (fu ℓ y) = exp 1 := by
        have : fu ℓ y = Z + (fu ℓ y - Z) := by ring
        rw [this, Valuation.map_add_eq_of_lt_left _ (huz.trans_lt hZ1), hZv]
        simp
      have hE : 1 ≤ Eord ℓ (x' 0) w := by
        have h0 : w.ord (x' 0 - algebraMap k F' 0) = 1 := by
          rw [map_zero, sub_zero, ord_of_val w hx0w]; rfl
        have := Finset.single_le_sum
          (f := fun α => max 0 (w.ord (x' 0 - algebraMap k F' α)))
          (fun _ _ => le_max_left _ _) (zero_mem_Aset G)
        rw [h0] at this
        exact le_trans (le_max_right _ _) this
      refine Or.inl ⟨by rw [hlast]; exact huv, ⟨1, hE, hSv⟩, 0, ?_, hDw⟩
      have := Eord_nonneg ℓ (x' 0) w
      omega
    · refine Or.inr (Or.inr (Or.inr ⟨j, c, by omega, hDw, hx0w, fun i hi => ?_, hSv, hc0,
        hc, ?_⟩))
      · rw [hx' i (by omega), hv0 he, hxi i (by omega)]
      · set X := x' (j + 1) with hX
        set W := x' j with hW
        have hXx : X = algebraMap F F' (x (j + 1)) := hx' (j + 1) hj
        have hWx : W = algebraMap F F' (x j) := hx' j (by omega)
        have hX0 : NZ ℓ X := by rw [hXx]; exact map_NZ _ (hnz _ hj)
        have hW0 : NZ ℓ W := by rw [hWx]; exact map_NZ _ (hnz _ (by omega))
        have hXrel : X ^ ℓ + X = fu ℓ W := by
          rw [hXx, hWx, ← map_pow, ← map_add, hrel j (by omega), map_fu]
        have hXv : w.adicValuation X < 1 := by
          rw [hXx, hv0 he, hxjv, ← exp_zero, exp_lt_exp]; omega
        have hZX : Z = algebraMap k F' c / X := by
          rw [hZ, hzdef, map_div₀, ← IsScalarTower.algebraMap_apply, hXx]
        have hinvW : (W ^ ℓ)⁻¹ + W⁻¹ = (fu ℓ W)⁻¹ := by
          rw [fu, inv_div, fd]
          have e : W ^ ℓ = W ^ (ℓ - 1) * W := (pow_pred_mul h2 W).symm
          have h1 : W ^ (ℓ - 1) ≠ 0 := pow_ne_zero _ hW0.1
          have h0 := hW0.1
          rw [e]; field_simp; ring
        have hcz : (algebraMap k F' c / W) ^ ℓ + algebraMap k F' c / W
            = algebraMap k F' c / fu ℓ W := by
          rw [div_pow, ← map_pow, hc, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
            ← mul_add, hinvW]
        have hI2 : X⁻¹ - (fu ℓ W)⁻¹ = X ^ (ℓ - 2) / fd ℓ X := by
          rw [← hXrel, ← mul_fd h2]
          have h0 := hX0.1
          have h1 := hX0.2
          have e : X ^ (ℓ - 1) = X ^ (ℓ - 2) * X := by
            rw [← pow_succ]; congr 1; omega
          field_simp
          rw [fd, e]; ring
        have hreg : w.adicValuation (Z - algebraMap k F' c / fu ℓ W) ≤ 1 := by
          rw [hZX, div_eq_mul_inv, div_eq_mul_inv, ← mul_sub, hI2, map_mul, val_const w hc0,
            one_mul, map_div₀, val_fd_zero w h2 hXv, div_one, map_pow]
          exact pow_le_one' hXv.le _
        rw [hlast, hcz]
        have : fu ℓ y - algebraMap k F' c / fu ℓ W
            = (fu ℓ y - Z) + (Z - algebraMap k F' c / fu ℓ W) := by ring
        rw [this]
        exact (w.adicValuation.map_add _ _).trans (max_le huz hreg)

end Step

end BeatingGV42.Dev.CT
end

section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

open AlgebraicCurve KaehlerDifferential Polynomial WithZero


namespace BeatingGV42.Dev.CT

/-- A level of the Garcia-Stichtenoth tower. -/
structure Lvl (k : Type u) [Field k] [Finite k] (ℓ n : ℕ) where
  F : Type u
  [fF : Field F]
  [ak : Algebra k F]
  [aR : Algebra (RatFunc k) F]
  [tow : IsScalarTower k (RatFunc k) F]
  [fdim : FiniteDimensional (RatFunc k) F]
  [sep : Algebra.IsSeparable (RatFunc k) F]
  [curve : IsCurveOver k F]
  [eft : Algebra.EssFiniteType k F]
  x : ℕ → F
  rank : Module.finrank (RatFunc k) F = ℓ ^ n
  x0 : x 0 = algebraMap (RatFunc k) F RatFunc.X
  nz : ∀ i ≤ n, NZ ℓ (x i)
  rel : ∀ i < n, x (i + 1) ^ ℓ + x (i + 1) = fu ℓ (x i)
  pole : ∃ v : Place k F, v.adicValuation (x n) = exp 1 ∧ v.deg = 1
  rat : ∃ R : Finset (Place k F), ℓ ^ n * (ℓ ^ 2 - ℓ) ≤ R.card ∧
    ∀ v ∈ R, v.deg = 1 ∧ ∃ β : k, β ^ ℓ + β ≠ 0 ∧
      v.adicValuation (x n - algebraMap k F β) < 1
  state : ∀ v : Place k F, State ℓ x n v

attribute [instance] Lvl.fF Lvl.ak Lvl.aR Lvl.tow Lvl.fdim Lvl.sep Lvl.curve Lvl.eft

section Val

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {ℓ : ℕ} (v : Place K F)

lemma val_fd_eq (G : Good K ℓ) {x : F} {α : K} (hx : v.adicValuation x = 1)
    (hα : α ^ ℓ + α = 0) (h : v.adicValuation (x - algebraMap K F α) < 1) :
    v.adicValuation (fd ℓ x) = v.adicValuation (x - algebraMap K F α) := by
  have h2 := G.two_le
  set a := algebraMap K F α with ha
  set δ := x - a with hδ
  have hx_eq : x = a + δ := by rw [hδ]; ring
  have haA : a ^ ℓ + a = 0 := by rw [ha, ← map_pow, ← map_add, hα, map_zero]
  have e : x * fd ℓ x = δ * fd ℓ δ := by
    rw [mul_fd h2, mul_fd h2, hx_eq, add_pow_l G]
    linear_combination haA
  have := congrArg v.adicValuation e
  rwa [map_mul, map_mul, hx, one_mul, val_fd_zero v h2 h, mul_one] at this

end Val

section Base

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} (G : Good k ℓ)

lemma D_aeval_X (p : k[X]) :
    D k (RatFunc k) (algebraMap k[X] (RatFunc k) p)
      = algebraMap k[X] (RatFunc k) (derivative p) • D k (RatFunc k) RatFunc.X := by
  have h := (D k (RatFunc k)).map_aeval p (RatFunc.X : RatFunc k)
  rwa [RatFunc.aeval_X_left_eq_algebraMap, RatFunc.aeval_X_left_eq_algebraMap] at h

omit [Finite k] in
lemma val_poly_le [DecidableEq (RatFunc k)] (w : IsDedekindDomain.HeightOneSpectrum k[X])
    (q : k[X]) :
    (Place.ofHeightOneSpectrum (K := k) (F := RatFunc k) w).adicValuation
      (algebraMap k[X] (RatFunc k) q) ≤ 1 :=
  (Place.mem_iff_adicValuation_le_one _).1
    (RationalFunctionField.algebraMap_mem_ofHeightOneSpectrum k w q)

/-- Facts at a finite place of `k(x)`. -/
lemma finite_place [DecidableEq (RatFunc k)] (w : IsDedekindDomain.HeightOneSpectrum k[X])
    (v : Place k (RatFunc k)) (hv : v = Place.ofHeightOneSpectrum w) :
    HasOrd v (D k (RatFunc k) RatFunc.X) 0 ∧
      ∀ α : k, v.adicValuation (RatFunc.X - algebraMap k (RatFunc k) α) < 1 →
        v.adicValuation (RatFunc.X - algebraMap k (RatFunc k) α) = exp (-1) := by
  have : Fintype k := Fintype.ofFinite k
  obtain ⟨p, hp, hw⟩ := RationalFunctionField.exists_irreducible_span k w
  set π : RatFunc k := algebraMap k[X] (RatFunc k) p with hπdef
  have hπ0 : π ≠ 0 := RatFunc.algebraMap_ne_zero hp.ne_zero
  have hπ : v.adicValuation π = exp (-1) := by
    have h := RationalFunctionField.ord_ofHeightOneSpectrum_of_span w hp.ne_zero hw
    rw [val_eq_exp v hπ0, hv, hπdef, h]
  have hπlt : v.adicValuation π < 1 := by
    rw [hπ, ← exp_zero, exp_lt_exp]; omega
  have hle : ∀ q : k[X], v.adicValuation (algebraMap k[X] (RatFunc k) q) ≤ 1 := by
    intro q; rw [hv]; exact val_poly_le w q
  constructor
  · have hsep : p.Separable := PerfectField.separable_of_irreducible hp
    obtain ⟨a, b, hab⟩ := hsep
    set P' := algebraMap k[X] (RatFunc k) (derivative p) with hP'
    have h1 : v.adicValuation P' = 1 := by
      refine le_antisymm (hle _) ?_
      by_contra hc
      rw [not_le] at hc
      have h := congrArg (fun q => v.adicValuation (algebraMap k[X] (RatFunc k) q)) hab
      simp only [map_add, map_mul, map_one] at h
      have hlt : v.adicValuation (algebraMap k[X] (RatFunc k) a * π
          + algebraMap k[X] (RatFunc k) b * P') < 1 := by
        refine v.adicValuation.map_add_lt ?_ ?_
        · rw [map_mul]
          exact (mul_le_of_le_one_left' (hle a)).trans_lt hπlt
        · rw [map_mul]
          exact (mul_le_of_le_one_left' (hle b)).trans_lt hc
      exact absurd h hlt.ne
    have hP0 : P' ≠ 0 := by
      intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
    refine ⟨π, P'⁻¹, hπ, ?_, ?_⟩
    · rw [hπdef, D_aeval_X, smul_smul, ← hP', inv_mul_cancel₀ hP0, one_smul]
    · rw [map_inv₀, h1, inv_one, neg_zero, exp_zero]
  · intro α hα
    set q : k[X] := X - C α with hq
    have hqX : RatFunc.X - algebraMap k (RatFunc k) α = algebraMap k[X] (RatFunc k) q := by
      rw [hq, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
        RatFunc.algebraMap_eq_C]
    rw [hqX] at hα ⊢
    have hq0 : q ≠ 0 := X_sub_C_ne_zero α
    have hq0' : algebraMap k[X] (RatFunc k) q ≠ 0 := RatFunc.algebraMap_ne_zero hq0
    have hmem : q ∈ w.asIdeal := by
      refine (Place.ord_ofHeightOneSpectrum_ne_zero_iff (K := k) (F := RatFunc k) w hq0).1 ?_
      rw [← hv]
      intro h0
      rw [val_eq_exp v hq0', h0, neg_zero, exp_zero] at hα
      exact lt_irrefl _ hα
    rw [hw, Ideal.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hp.associated_of_dvd (irreducible_X_sub_C α) hmem
    obtain ⟨a, ha, hac⟩ := Polynomial.isUnit_iff.1 c.isUnit
    have hav : v.adicValuation (algebraMap k[X] (RatFunc k) (C a)) = 1 := by
      rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
      exact val_const v ha.ne_zero
    rw [hq, ← hc, ← hac, map_mul, map_mul, ← hπdef, hπ, hav, mul_one]

lemma XsubC_ne (α : k) :
    (RatFunc.X : RatFunc k) - algebraMap k (RatFunc k) α
      = algebraMap k[X] (RatFunc k) (X - C α) := by
  rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

include G

lemma NZ_X : NZ ℓ (RatFunc.X : RatFunc k) := by
  have h2 := G.two_le
  refine ⟨RatFunc.X_ne_zero, ?_⟩
  have e : fd ℓ (RatFunc.X : RatFunc k)
      = algebraMap k[X] (RatFunc k) (X ^ (ℓ - 1) + C 1) := by
    rw [fd, map_add, map_pow, RatFunc.algebraMap_X, C_1, map_one]
  rw [e]
  exact RatFunc.algebraMap_ne_zero (X_pow_add_C_ne_zero (by omega) 1)

lemma state_base (v : Place k (RatFunc k)) :
    State ℓ (fun _ => (RatFunc.X : RatFunc k)) 0 v := by
  classical
  have h2 := G.two_le
  set x : RatFunc k := RatFunc.X with hx
  have hx0 : x ≠ 0 := RatFunc.X_ne_zero
  have hS : Sprod ℓ (fun _ => x) (0 + 1) = ff ℓ x := by simp [Sprod]
  by_cases hpole : 1 < v.adicValuation x
  · have hv : v = RationalFunctionField.placeInfty k := by
      refine RationalFunctionField.eq_placeInfty_of_ord_X_neg v ?_
      rw [val_eq_exp v (hx ▸ hx0), ← exp_zero, exp_lt_exp] at hpole
      rw [← hx]; omega
    have hxv : v.adicValuation x = exp 1 := by
      rw [val_eq_exp v hx0, hv, hx, RationalFunctionField.ord_placeInfty_X, neg_neg]
    have hD : HasOrd v (D k (RatFunc k) x) (-2) := by
      refine ⟨x⁻¹, -x ^ 2, by rw [map_inv₀, hxv, ← exp_neg], ?_, ?_⟩
      · rw [Derivation.leibniz_inv, smul_smul]
        have : -x ^ 2 * -x⁻¹ ^ 2 = 1 := by field_simp
        rw [this, one_smul]
      · rw [Valuation.map_neg, map_pow, hxv, ← exp_nsmul]; rfl
    refine Or.inl ⟨by rw [val_fu_pole v h2 hpole, hxv], ⟨0, Eord_nonneg _ _ _, ?_⟩,
      -2, ?_, hD⟩
    · rw [hS, val_ff_pole v h2 hpole, exp_zero]
    · have := Eord_nonneg ℓ x v
      show (-2 : ℤ) ≤ 2 * Eord ℓ x v
      omega
  · rw [not_lt] at hpole
    obtain ⟨w, hw⟩ : ∃ w : IsDedekindDomain.HeightOneSpectrum k[X],
        v = Place.ofHeightOneSpectrum w := by
      rcases P2M.Dup.AlgebraicCurve.RationalFunctionField.eq_ofHeightOneSpectrum_or_eq_placeInfty
        v with h | h
      · exact h
      · exfalso
        rw [val_eq_exp v hx0, h, hx, RationalFunctionField.ord_placeInfty_X, neg_neg,
          ← exp_zero, exp_le_exp] at hpole
        omega
    obtain ⟨hD, hlin⟩ := finite_place w v hw
    rw [← hx] at hD hlin
    rcases eq_or_lt_of_le hpole with hx1 | hxlt
    · have hd1 : v.adicValuation (fd ℓ x) ≤ 1 := by
        refine (v.adicValuation.map_add _ _).trans (max_le ?_ (by rw [map_one]))
        rw [map_pow]; exact pow_le_one' hx1.le _
      rcases eq_or_lt_of_le hd1 with hd | hd
      · exact Or.inr (Or.inl ⟨hD, hx1, hd⟩)
      · have hex : ∃ α ∈ Aset k ℓ, v.adicValuation (x - algebraMap k (RatFunc k) α) < 1 := by
          by_contra hc
          push_neg at hc
          have h1 : 1 ≤ v.adicValuation
              (∏ α ∈ Aset k ℓ, (x - algebraMap k (RatFunc k) α)) := by
            rw [map_prod]
            exact Finset.one_le_prod' fun α hα => hc α hα
          rw [prod_sub_Aset G, ← mul_fd h2, map_mul, hx1, one_mul] at h1
          exact absurd h1 (not_le.2 hd)
        obtain ⟨α, hα, hαv⟩ := hex
        have hαe := hlin α hαv
        have hdv : v.adicValuation (fd ℓ x) = exp (-1) := by
          rw [val_fd_eq v G hx1 (mem_Aset.1 hα) hαv, hαe]
        have hu : v.adicValuation (fu ℓ x) = exp 1 := by
          rw [fu, map_div₀, map_pow, hx1, one_pow, hdv, one_div, ← exp_neg, neg_neg]
        have hf : v.adicValuation (ff ℓ x) = exp 1 := by
          rw [ff, map_div₀, map_pow, hx1, one_pow, hdv, one_div, ← exp_neg, neg_neg]
        have hE : 1 ≤ Eord ℓ x v := by
          have h0 : v.ord (x - algebraMap k (RatFunc k) α) = 1 := by
            rw [ord_of_val v hαe]; rfl
          have := Finset.single_le_sum
            (f := fun α => max 0 (v.ord (x - algebraMap k (RatFunc k) α)))
            (fun _ _ => le_max_left _ _) hα
          rw [h0] at this
          exact le_trans (le_max_right _ _) this
        refine Or.inl ⟨hu, ⟨1, hE, by rw [hS, hf]⟩, 0, ?_, hD⟩
        have := Eord_nonneg ℓ x v
        show (0 : ℤ) ≤ 2 * Eord ℓ x v
        omega
    · have h := hlin 0 (by rwa [map_zero, sub_zero])
      rw [map_zero, sub_zero] at h
      refine Or.inr (Or.inr (Or.inl ⟨hD, h, fun i hi => ?_⟩))
      obtain rfl : i = 0 := by omega
      simpa using h

lemma base : Nonempty (Lvl k ℓ 0) := by
  classical
  have h2 := G.two_le
  have : IsCurveOver k (RatFunc k) := isCurveOver_ratFunc k
  have : Algebra.EssFiniteType k[X] (RatFunc k) :=
    Algebra.EssFiniteType.of_isLocalization (RatFunc k) (nonZeroDivisors k[X])
  have : Algebra.EssFiniteType k (RatFunc k) := Algebra.EssFiniteType.comp k k[X] (RatFunc k)
  have hpole : ∃ v : Place k (RatFunc k), v.adicValuation RatFunc.X = exp 1 ∧ v.deg = 1 := by
    refine ⟨RationalFunctionField.placeInfty k, ?_,
      RationalFunctionField.deg_placeInfty k⟩
    rw [val_eq_exp _ RatFunc.X_ne_zero, RationalFunctionField.ord_placeInfty_X, neg_neg]
  have : Fintype k := Fintype.ofFinite k
  have hrat : ∃ R : Finset (Place k (RatFunc k)), ℓ ^ 0 * (ℓ ^ 2 - ℓ) ≤ R.card ∧
      ∀ v ∈ R, v.deg = 1 ∧ ∃ β : k, β ^ ℓ + β ≠ 0 ∧
        v.adicValuation (RatFunc.X - algebraMap k (RatFunc k) β) < 1 := by
    let B : Finset k := Finset.univ \ Aset k ℓ
    refine ⟨B.image (RationalFunctionField.placeOfPoint k), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (RationalFunctionField.placeOfPoint_injective k),
        Finset.card_sdiff_of_subset (Finset.subset_univ _), (Aset_spec G).1, Finset.card_univ,
        ← Nat.card_eq_fintype_card, G.card, pow_zero, one_mul]
    · intro v hv
      obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 hv
      rw [Finset.mem_sdiff, mem_Aset] at hβ
      refine ⟨RationalFunctionField.deg_placeOfPoint k β, β, hβ.2, ?_⟩
      set v := RationalFunctionField.placeOfPoint k β with hv'
      have hq0 : (X - C β : k[X]) ≠ 0 := X_sub_C_ne_zero β
      have h : v.ord (algebraMap k[X] (RatFunc k) (X - C β)) = 1 := by
        have := RationalFunctionField.ord_ofHeightOneSpectrum_of_span
          (RationalFunctionField.heightOneSpectrumOfIrreducible k (irreducible_X_sub_C β))
          hq0 rfl
        exact this
      rw [XsubC_ne, val_eq_exp v (RatFunc.algebraMap_ne_zero hq0), h, ← exp_zero,
        exp_lt_exp]
      omega
  exact ⟨{
    F := RatFunc k
    x := fun _ => RatFunc.X
    rank := by rw [Module.finrank_self, pow_zero]
    x0 := rfl
    nz := fun _ _ => NZ_X G
    rel := fun i hi => absurd hi (Nat.not_lt_zero i)
    pole := hpole
    rat := hrat
    state := state_base G }⟩

end Base

end BeatingGV42.Dev.CT
end

section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

open AlgebraicCurve KaehlerDifferential Polynomial WithZero


namespace BeatingGV42.Dev.CT

/-- A finite extension of `k(t)` is a function field of a curve. -/
lemma curve_of_finite (k : Type u) [Field k] [Finite k] (E : Type u) [Field E] [Algebra k E]
    [Algebra (RatFunc k) E] [IsScalarTower k (RatFunc k) E] [FiniteDimensional (RatFunc k) E] :
    IsCurveOver k E ∧ Algebra.EssFiniteType k E := by
  have : Algebra.EssFiniteType k[X] (RatFunc k) :=
    Algebra.EssFiniteType.of_isLocalization (RatFunc k) (nonZeroDivisors k[X])
  have : Algebra.EssFiniteType k (RatFunc k) := Algebra.EssFiniteType.comp k k[X] (RatFunc k)
  refine ⟨?_, Algebra.EssFiniteType.comp k (RatFunc k) E⟩
  set φ : RatFunc k →ₐ[k] E := IsScalarTower.toAlgHom k (RatFunc k) E with hφ
  set x : E := φ RatFunc.X with hx
  have htr : Transcendental k x := by
    have h : Transcendental k (RatFunc.X : RatFunc k) := by
      rw [← RatFunc.algebraMap_X]
      exact (transcendental_algebraMap_iff
        (IsFractionRing.injective k[X] (RatFunc k))).2 (Polynomial.transcendental_X k)
    exact fun halg => h ((isAlgebraic_algHom_iff φ φ.toRingHom.injective).1 halg)
  have hL : IntermediateField.adjoin k ({x} : Set E) = φ.fieldRange := by
    have h := IntermediateField.adjoin_map k ({RatFunc.X} : Set (RatFunc k)) φ
    rw [RatFunc.adjoin_X, Set.image_singleton, ← hx,
      ← AlgHom.fieldRange_eq_map] at h
    exact h.symm
  refine isCurveOver_of_transcendental_of_perfectField htr ?_
  rw [hL]
  let e : RatFunc k ≃+* φ.fieldRange := (AlgEquiv.ofInjectiveField φ).toRingEquiv
  exact Module.Finite.of_equiv_equiv e (RingEquiv.refl E) (by ext a <;> rfl)

section Next

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} (G : Good k ℓ)

variable (ℓ) in
/-- The Artin-Schreier polynomial. -/
noncomputable def asP {F : Type*} [Field F] (u : F) : F[X] := X ^ ℓ + X - C u

include G

lemma asP_monic {F : Type*} [Field F] (u : F) : (asP ℓ u).Monic ∧ (asP ℓ u).natDegree = ℓ := by
  have h2 := G.two_le
  have e : asP ℓ u = X ^ ℓ + (X - C u) := by rw [asP]; ring
  have hd : (X - C u : F[X]).degree < (ℓ : ℕ) := by
    rw [degree_X_sub_C]; exact_mod_cast h2
  refine ⟨e ▸ monic_X_pow_add hd, ?_⟩
  refine natDegree_eq_of_degree_eq_some ?_
  rw [e, degree_add_eq_left_of_degree_lt, degree_X_pow]
  rwa [degree_X_pow]

omit [Finite k] in
lemma asP_separable {F : Type*} [Field F] [Algebra k F] (u : F) : (asP ℓ u).Separable := by
  have hd : derivative (asP ℓ u) = 1 := by
    have h0 : (ℓ : F[X]) = 0 := by
      have := cast_l G (R := F)
      rw [← map_natCast (C : F →+* F[X]), this, map_zero]
    rw [asP, derivative_sub, derivative_add, derivative_X_pow, derivative_X, derivative_C,
      map_natCast, h0, zero_mul, zero_add, sub_zero]
  rw [separable_def, hd]
  exact isCoprime_one_right

lemma irreducible_asP (n : ℕ) (L : Lvl k ℓ n) : Irreducible (asP ℓ (fu ℓ (L.x n))) := by
  have h2 := G.two_le
  set u := fu ℓ (L.x n) with hu
  obtain ⟨hmon, hdeg⟩ := asP_monic G u
  obtain ⟨v0, hv0, -⟩ := L.pole
  have hvx : 1 < v0.adicValuation (L.x n) := by
    rw [hv0, ← exp_zero, exp_lt_exp]; omega
  have hvu : v0.adicValuation u = exp 1 := by rw [hu, val_fu_pole v0 h2 hvx, hv0]
  have hnu : ¬ IsUnit (asP ℓ u) := fun h => by
    have := natDegree_eq_zero_of_isUnit h
    omega
  obtain ⟨g0, hg0, hg0d⟩ := WfDvdMonoid.exists_irreducible_factor hnu hmon.ne_zero
  classical
  set g := normalize g0 with hg
  have hgi : Irreducible g := (associated_normalize g0).irreducible hg0
  have hgm : g.Monic := Polynomial.monic_normalize hg0.ne_zero
  have hgd : g ∣ asP ℓ u := (associated_normalize g0).symm.dvd.trans hg0d
  have : Fact (Irreducible g) := ⟨hgi⟩
  have : Module.Finite L.F (AdjoinRoot g) := hgm.finite_adjoinRoot
  have hsepg : g.Separable := (asP_separable G u).of_dvd hgd
  have : Algebra.IsSeparable L.F (AdjoinRoot g) := by
    have h : IsSeparable L.F (AdjoinRoot.root g) := by
      unfold IsSeparable
      rw [AdjoinRoot.minpoly_root hgi.ne_zero, hgm.leadingCoeff, inv_one, C_1, mul_one]
      exact hsepg
    have h' := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable L.F
      (AdjoinRoot g)).2 h
    rw [IntermediateField.adjoin_root_eq_top] at h'
    exact AlgEquiv.Algebra.isSeparable (IntermediateField.topEquiv (F := L.F) (E := AdjoinRoot g))
  have : FiniteDimensional (RatFunc k) (AdjoinRoot g) := Module.Finite.trans L.F _
  have : Algebra.IsSeparable (RatFunc k) (AdjoinRoot g) :=
    Algebra.IsSeparable.trans (RatFunc k) L.F (AdjoinRoot g)
  obtain ⟨hc, heft⟩ := curve_of_finite k (AdjoinRoot g)
  have hdim : Module.finrank L.F (AdjoinRoot g) = g.natDegree := by
    rw [(AdjoinRoot.powerBasis hgi.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  have hgle : g.natDegree ≤ ℓ := (natDegree_le_of_dvd hgd hmon.ne_zero).trans_eq hdeg
  have hy : (AdjoinRoot.root g) ^ ℓ + AdjoinRoot.root g
      = algebraMap L.F (AdjoinRoot g) u := by
    have h : aeval (AdjoinRoot.root g) (asP ℓ u) = 0 := by
      obtain ⟨q, hq⟩ := hgd
      rw [hq, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    rw [asP, map_sub, map_add, map_pow, aeval_X, aeval_C, sub_eq_zero] at h
    exact h
  obtain ⟨w, hw⟩ := exists_above (K := k) (F' := AdjoinRoot g) v0
  have he := (ext_ramified ℓ h2 (hdim.le.trans hgle) _ u hy w (by rw [hw]; exact hvu)).1
  have hef := ef_le (F := L.F) w
  have hf := inertiaDeg_pos (F := L.F) w
  have hge : ℓ ≤ g.natDegree := by
    calc ℓ = w.ramificationIndex L.F := he.symm
      _ ≤ _ := Nat.le_mul_of_pos_right _ hf
      _ ≤ _ := hef
      _ = _ := hdim
  have : g = asP ℓ u :=
    (eq_of_monic_of_dvd_of_natDegree_le hgm hmon hgd (by omega)).symm
  exact this ▸ hgi

lemma next (n : ℕ) (L : Lvl k ℓ n) : Nonempty (Lvl k ℓ (n + 1)) := by
  classical
  have h2 := G.two_le
  set u := fu ℓ (L.x n) with hu
  obtain ⟨hmon, hdeg⟩ := asP_monic G u
  have hirr : Irreducible (asP ℓ u) := irreducible_asP G n L
  have : Fact (Irreducible (asP ℓ u)) := ⟨hirr⟩
  set g := asP ℓ u with hg
  set F' := AdjoinRoot g with hF'
  have : Module.Finite L.F F' := hmon.finite_adjoinRoot
  have : Algebra.IsSeparable L.F F' := by
    have h : IsSeparable L.F (AdjoinRoot.root g) := by
      unfold IsSeparable
      rw [AdjoinRoot.minpoly_root hirr.ne_zero, hmon.leadingCoeff, inv_one, C_1, mul_one]
      exact asP_separable G u
    have h' := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable L.F F').2 h
    rw [IntermediateField.adjoin_root_eq_top] at h'
    exact AlgEquiv.Algebra.isSeparable (IntermediateField.topEquiv (F := L.F) (E := F'))
  have : FiniteDimensional (RatFunc k) F' := Module.Finite.trans L.F _
  have : Algebra.IsSeparable (RatFunc k) F' := Algebra.IsSeparable.trans (RatFunc k) L.F F'
  obtain ⟨hc, heft⟩ := curve_of_finite k F'
  have hdim : Module.finrank L.F F' = ℓ := by
    rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hdeg]
  set y : F' := AdjoinRoot.root g with hydef
  have hy : y ^ ℓ + y = algebraMap L.F F' u := by
    have h : aeval y g = 0 := by rw [hydef, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    have h' : aeval y (asP ℓ u) = 0 := h
    rw [asP, map_sub, map_add, map_pow, aeval_X, aeval_C, sub_eq_zero] at h'
    exact h'
  have hσex : ∀ c ∈ Aset k ℓ, ∃ τ : F' ≃ₐ[L.F] F', τ y = y + algebraMap k F' c := by
    intro c hc
    rw [mem_Aset] at hc
    have hroot : aeval (y + algebraMap k F' c) g = 0 := by
      have hcF : (algebraMap k F' c) ^ ℓ + algebraMap k F' c = 0 := by
        rw [← map_pow, ← map_add, hc, map_zero]
      have h' : aeval (y + algebraMap k F' c) (asP ℓ u) = 0 := by
        rw [asP, map_sub, map_add, map_pow, aeval_X, aeval_C, add_pow_l G, sub_eq_zero]
        linear_combination hy + hcF
      exact h'
    let τ : F' →ₐ[L.F] F' :=
      AdjoinRoot.liftAlgHom g (Algebra.ofId L.F F') (y + algebraMap k F' c) hroot
    have hτ : Function.Bijective τ := Algebra.IsAlgebraic.algHom_bijective τ
    refine ⟨AlgEquiv.ofBijective τ hτ, ?_⟩
    show τ y = _
    exact AdjoinRoot.liftAlgHom_root _ _ _ _
  let σ : k → (F' ≃ₐ[L.F] F') := fun c =>
    if hc : c ∈ Aset k ℓ then Classical.choose (hσex c hc) else AlgEquiv.refl
  have hσ : ∀ c ∈ Aset k ℓ, σ c y = y + algebraMap k F' c := by
    intro c hc
    simp only [σ, dif_pos hc]
    exact Classical.choose_spec (hσex c hc)
  let x' : ℕ → F' := fun i => if i ≤ n then algebraMap L.F F' (L.x i) else y
  have hx' : ∀ i ≤ n, x' i = algebraMap L.F F' (L.x i) := fun i hi => if_pos hi
  have hlast : x' (n + 1) = y := if_neg (by omega)
  have hynz : NZ ℓ y := NZ_of_rel h2 hy ((_root_.map_ne_zero _).2 (fu_ne_zero (L.nz n le_rfl)))
  have hnz : ∀ i ≤ n + 1, NZ ℓ (x' i) := by
    intro i hi
    rcases Nat.le_succ_iff.1 hi with hi | hi
    · rw [hx' i hi]; exact map_NZ _ (L.nz i hi)
    · rw [show i = n + 1 from hi, hlast]; exact hynz
  have hrel : ∀ i < n + 1, x' (i + 1) ^ ℓ + x' (i + 1) = fu ℓ (x' i) := by
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · rw [hx' i (by omega), hx' (i + 1) (by omega), ← map_pow, ← map_add, L.rel i hi, map_fu]
    · subst hi
      rw [hlast, hy, hx' i le_rfl, hu, map_fu]
  have hpole : ∃ v : Place k F', v.adicValuation (x' (n + 1)) = exp 1 ∧ v.deg = 1 := by
    obtain ⟨v0, hv0, hd0⟩ := L.pole
    have hvx : 1 < v0.adicValuation (L.x n) := by
      rw [hv0, ← exp_zero, exp_lt_exp]; omega
    have hvu : v0.adicValuation u = exp 1 := by rw [hu, val_fu_pole v0 h2 hvx, hv0]
    obtain ⟨w, hw⟩ := exists_above (K := k) (F' := F') v0
    obtain ⟨he, hyv⟩ := ext_ramified ℓ h2 hdim.le y u hy w (by rw [hw]; exact hvu)
    refine ⟨w, by rw [hlast, hyv], ?_⟩
    have hef := ef_le (F := L.F) w
    have hf := inertiaDeg_pos (F := L.F) w
    rw [he, hdim] at hef
    have hf1 : w.inertiaDeg L.F = 1 := by
      have : w.inertiaDeg L.F ≤ 1 :=
        Nat.le_of_mul_le_mul_left (by rwa [mul_one]) (by omega : 0 < ℓ)
      omega
    rw [← w.deg_restrict_mul_inertiaDeg (F := L.F), hw, hd0, hf1]
  have hrat : ∃ R : Finset (Place k F'), ℓ ^ (n + 1) * (ℓ ^ 2 - ℓ) ≤ R.card ∧
      ∀ v ∈ R, v.deg = 1 ∧ ∃ β : k, β ^ ℓ + β ≠ 0 ∧
        v.adicValuation (x' (n + 1) - algebraMap k F' β) < 1 := by
    obtain ⟨R, hRc, hR⟩ := L.rat
    have key : ∀ v ∈ R, ∃ S : Finset (Place k F'), S.card = ℓ ∧
        ∀ w ∈ S, w.restrict L.F = v ∧ w.deg = 1 ∧ ∃ β : k, β ^ ℓ + β ≠ 0 ∧
          w.adicValuation (y - algebraMap k F' β) < 1 := by
      intro v hv
      obtain ⟨hdeg1, β, hβ, hβv⟩ := hR v hv
      set γ : k := β ^ (ℓ + 1) / (β ^ ℓ + β) with hγ
      have hβ0 : β ≠ 0 := by
        rintro rfl
        rw [zero_pow (by omega), add_zero] at hβ
        exact hβ rfl
      have hγ0 : γ ≠ 0 := div_ne_zero (pow_ne_zero _ hβ0) hβ
      have hγl : γ ^ ℓ = γ := by
        have e1 : (β ^ (ℓ + 1)) ^ ℓ = β ^ (ℓ + 1) := by
          rw [← pow_mul, mul_comm, pow_mul, pow_succ, pow_l_pow_l G, pow_succ, mul_comm]
        have e2 : (β ^ ℓ + β) ^ ℓ = β ^ ℓ + β := by
          rw [add_pow_l G, pow_l_pow_l G, add_comm]
        rw [hγ, div_pow, e1, e2]
      obtain ⟨T, hTc, hTm, hTp⟩ := exists_roots G γ hγl
      have hγv : v.adicValuation (u - algebraMap k L.F γ) < 1 := by
        set X0 := L.x n with hX0
        set b := algebraMap k L.F β with hb
        set δ := X0 - b with hδ
        have hX : X0 = b + δ := by rw [hδ]; ring
        have hbv : v.adicValuation b = 1 := val_const v hβ0
        have hXv : v.adicValuation X0 = 1 := by
          rw [hX, Valuation.map_add_eq_of_lt_left, hbv]
          rwa [hbv]
        have hδ1 : v.adicValuation δ ≤ 1 := hβv.le
        have hδl : v.adicValuation (δ ^ ℓ) < 1 := by
          rw [map_pow]; exact pow_lt_one₀ zero_le' hβv (by omega)
        set t := X0 ^ ℓ + X0 with ht
        set s := b ^ ℓ + b with hs
        have hsc : s = algebraMap k L.F (β ^ ℓ + β) := by rw [hs, hb, map_add, map_pow]
        have hsv : v.adicValuation s = 1 := by rw [hsc]; exact val_const v hβ
        have hts : v.adicValuation (t - s) < 1 := by
          have : t - s = δ ^ ℓ + δ := by rw [ht, hs, hX, add_pow_l G]; ring
          rw [this]
          exact v.adicValuation.map_add_lt hδl hβv
        have htv : v.adicValuation t = 1 := by
          have : t = s + (t - s) := by ring
          rw [this, Valuation.map_add_eq_of_lt_left, hsv]
          rwa [hsv]
        have ht0 : t ≠ 0 := by
          intro h0; rw [h0, map_zero] at htv; exact zero_ne_one htv
        have hs0 : s ≠ 0 := by
          intro h0; rw [h0, map_zero] at hsv; exact zero_ne_one hsv
        have hut : u = X0 ^ (ℓ + 1) / t := by
          have hX00 : X0 ≠ 0 := (L.nz n le_rfl).1
          rw [hu, ht, ← mul_fd h2, fu, pow_succ', mul_div_mul_left _ _ hX00]
        have hγs : algebraMap k L.F γ = b ^ (ℓ + 1) / s := by
          rw [hγ, map_div₀, map_pow, ← hsc]
        have hnum : v.adicValuation (X0 ^ (ℓ + 1) - b ^ (ℓ + 1)) < 1 := by
          have e : X0 ^ (ℓ + 1) - b ^ (ℓ + 1)
              = b ^ ℓ * δ + δ ^ ℓ * b + δ ^ ℓ * δ := by
            rw [pow_succ, pow_succ, hX, add_pow_l G]; ring
          rw [e]
          refine v.adicValuation.map_add_lt (v.adicValuation.map_add_lt ?_ ?_) ?_
          · rw [map_mul, map_pow, hbv, one_pow, one_mul]; exact hβv
          · rw [map_mul, hbv, mul_one]; exact hδl
          · rw [map_mul]; exact (mul_le_of_le_one_right' hδ1).trans_lt hδl
        have e : u - algebraMap k L.F γ
            = ((X0 ^ (ℓ + 1) - b ^ (ℓ + 1)) * s - b ^ (ℓ + 1) * (t - s)) / (t * s) := by
          rw [hut, hγs]; field_simp; ring
        rw [e, map_div₀, map_mul, htv, hsv, mul_one, div_one]
        refine v.adicValuation.map_sub_lt ?_ ?_
        · rw [map_mul, hsv, mul_one]; exact hnum
        · rw [map_mul, map_pow, hbv, one_pow, one_mul]; exact hts
      have huv : v.adicValuation u ≤ 1 := by
        have : u = (u - algebraMap k L.F γ) + algebraMap k L.F γ := by ring
        rw [this]
        exact (v.adicValuation.map_add _ _).trans (max_le hγv.le (val_const_le v γ))
      have hun : ∀ w : Place k F', w.restrict L.F = v →
          w.ramificationIndex L.F = 1 ∧ w.adicValuation y ≤ 1 := by
        intro w hw
        have h := step_unram G hdim.le σ hσ hy w 0 (by
          rw [zero_pow (by omega), add_zero, sub_zero, hw]; exact huv)
        rwa [map_zero, sub_zero] at h
      obtain ⟨w, hw⟩ := exists_above (K := k) (F' := F') v
      have hprod : w.adicValuation (∏ δ ∈ T, (y - algebraMap k F' δ)) < 1 := by
        have h : ∏ δ ∈ T, (y - algebraMap k F' δ)
            = algebraMap L.F F' (u - algebraMap k L.F γ) := by
          have h := congrArg (aeval y) hTp
          rw [map_prod] at h
          simp only [map_sub, aeval_X, aeval_C, map_add, map_pow] at h
          rw [h, hy, map_sub, ← IsScalarTower.algebraMap_apply]
        rw [h, val_algebraMap, hw]
        exact pow_lt_one₀ zero_le' hγv (w.ramificationIndex_pos (F := L.F)).ne'
      have hex : ∃ δ0 ∈ T, w.adicValuation (y - algebraMap k F' δ0) < 1 := by
        by_contra hc
        push_neg at hc
        rw [map_prod] at hprod
        exact absurd hprod (not_lt.2 (Finset.one_le_prod' fun δ hδ => hc δ hδ))
      obtain ⟨δ0, hδ0, hδ0v⟩ := hex
      have hex' : ∀ δ ∈ T, ∃ w' : Place k F', w'.restrict L.F = v ∧
          w'.adicValuation (y - algebraMap k F' δ) < 1 := by
        intro δ hδ
        have hcA : δ0 - δ ∈ Aset k ℓ := by
          rw [mem_Aset, sub_pow_l G]
          rw [hTm] at hδ hδ0
          linear_combination hδ0 - hδ
        refine ⟨((σ (δ0 - δ)).restrictScalars k) • w, ?_, ?_⟩
        · rw [restrict_smul]; exact hw
        · have e : y - algebraMap k F' δ
              = (σ (δ0 - δ)).restrictScalars k (y - algebraMap k F' δ0) := by
            rw [map_sub, AlgEquiv.commutes, AlgEquiv.restrictScalars_apply, hσ _ hcA,
              map_sub]
            ring
          rw [e, val_smul]; exact hδ0v
      have : Nonempty (Place k F') := ⟨w⟩
      choose! W hW using hex'
      have hinj : Set.InjOn W T := by
        intro a ha b hb hab
        by_contra hne
        have h1 := (hW a ha).2
        have h3 := (hW b hb).2
        rw [← hab] at h3
        have h4 := (W a).adicValuation.map_sub_lt h3 h1
        have e : (y - algebraMap k F' b) - (y - algebraMap k F' a)
            = algebraMap k F' (a - b) := by rw [map_sub]; ring
        rw [e, val_const _ (sub_ne_zero.2 hne)] at h4
        exact lt_irrefl _ h4
      have hcard : (T.image W).card = ℓ := by rw [Finset.card_image_of_injOn hinj, hTc]
      refine ⟨T.image W, hcard, fun w' hw' => ?_⟩
      obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.1 hw'
      have hres := (hW δ hδ).1
      refine ⟨hres, ?_, δ, ?_, (hW δ hδ).2⟩
      · have hsum := sum_ef_le (F' := F') v (T.image W) (fun x hx => by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
          exact (hW a ha).1) (Place.sum_ramificationIndex_mul_inertiaDeg v)
        rw [hdim] at hsum
        have h1 : ∀ x ∈ T.image W, x.ramificationIndex L.F * x.inertiaDeg L.F
            = x.inertiaDeg L.F := by
          intro x hx
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
          rw [(hun _ (hW a ha).1).1, one_mul]
        rw [Finset.sum_congr rfl h1] at hsum
        have hf1 : (W δ).inertiaDeg L.F = 1 := by
          have hpos : ∀ x ∈ T.image W, 1 ≤ x.inertiaDeg L.F :=
            fun x _ => inertiaDeg_pos (F := L.F) x
          by_contra hne
          have hlt : ∑ x ∈ T.image W, 1 < ∑ x ∈ T.image W, x.inertiaDeg L.F :=
            Finset.sum_lt_sum hpos ⟨W δ, Finset.mem_image_of_mem _ hδ, by
              have := hpos _ (Finset.mem_image_of_mem W hδ); omega⟩
          rw [Finset.sum_const, smul_eq_mul, mul_one, hcard] at hlt
          exact absurd (hlt.trans_le (by convert hsum)) (lt_irrefl _)
        rw [← (W δ).deg_restrict_mul_inertiaDeg (F := L.F), hres, hdeg1, hf1]
      · rw [(hTm δ).1 hδ]; exact hγ0
    choose! S hS using key
    refine ⟨R.biUnion S, ?_, ?_⟩
    · rw [Finset.card_biUnion]
      · rw [Finset.sum_congr rfl (fun v hv => (hS v hv).1), Finset.sum_const, smul_eq_mul]
        calc ℓ ^ (n + 1) * (ℓ ^ 2 - ℓ) = ℓ ^ n * (ℓ ^ 2 - ℓ) * ℓ := by
              rw [pow_succ ℓ n]; ring
          _ ≤ R.card * ℓ := Nat.mul_le_mul_right _ hRc
      · intro a ha b hb hab
        rw [Function.onFun, Finset.disjoint_left]
        intro w hwa hwb
        exact hab (((hS a ha).2 w hwa).1.symm.trans ((hS b hb).2 w hwb).1)
    · intro w hw
      obtain ⟨v, hv, hwv⟩ := Finset.mem_biUnion.1 hw
      obtain ⟨-, h1, h3⟩ := (hS v hv).2 w hwv
      rw [hlast]
      exact ⟨h1, h3⟩
  have hstate : ∀ w : Place k F', State ℓ x' (n + 1) w := fun w =>
    State.step G hdim.le σ hσ L.x x' n hx' hlast (hu ▸ hy) L.nz L.rel w (L.state _)
  exact ⟨{
    F := F'
    x := x'
    rank := by
      rw [← Module.finrank_mul_finrank (RatFunc k) L.F F', L.rank, hdim, pow_succ]
    x0 := by
      rw [hx' 0 (Nat.zero_le _), L.x0, ← IsScalarTower.algebraMap_apply]
    nz := hnz
    rel := hrel
    pole := hpole
    rat := hrat
    state := hstate }⟩

lemma exists_lvl (n : ℕ) : Nonempty (Lvl k ℓ n) := by
  induction n with
  | zero => exact base G
  | succ n ih => exact next G n ih.some

end Next

end BeatingGV42.Dev.CT
end

section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

open AlgebraicCurve KaehlerDifferential

namespace BeatingGV42.Dev.CG


/-- The degree of the divisor of a nonzero differential is `2 genusFF - 2`
(finite-over-`k(t)` separable function field over a perfect field with exact constants). -/
theorem degree_canonical_eq_genusFF
    (K : Type u) [Field K] [PerfectField K] (F : Type u) [Field F] [Algebra K F]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [FiniteDimensional (RatFunc K) F] [Algebra.IsSeparable (RatFunc K) F]
    [IsCurveOver K F] [Algebra.EssFiniteType K F] (hC : ConstantsAreBase K F)
    [Nonempty (Place K F)] [HasCanonicalDivisor (K := K) (F := F)]
    [∀ v : Place K F, v.DCoordGenerates] (ω : Ω[F⁄K]) (hω : ω ≠ 0) :
    Divisor.degree (canonicalDivisorOf (K := K) hω) = 2 * (genusFF K F : ℤ) - 2 := by
  classical
  haveI : IsCurveOver K (RatFunc K) := isCurveOver_ratFunc K
  haveI : Algebra.EssFiniteType (Polynomial K) (RatFunc K) :=
    Algebra.EssFiniteType.of_isLocalization (RatFunc K) (nonZeroDivisors (Polynomial K))
  haveI : Algebra.EssFiniteType K (RatFunc K) :=
    Algebra.EssFiniteType.comp K (Polynomial K) (RatFunc K)
  haveI : HasCanonicalDivisor (K := K) (F := RatFunc K) := hasCanonicalDivisor_of_isCurveOver
  haveI : ∀ v : Place K (RatFunc K), v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  haveI : Nontrivial Ω[F⁄K] := ⟨⟨ω, 0, hω⟩⟩
  have hRT : ResidueTheorem K F := residueTheorem_of_perfectField
  have hWK : WeilKaehlerAgree K F := weilKaehlerAgree_of_residueTheorem hRT
  have hSG : StichtenothGenusExists K F := stichtenothGenusExists_of_isCurveOver hC
  have hGR : RiemannGenusReached K F (genus K F) :=
    riemannGenusReached_of_stichtenothGenusExists hSG hWK hC
  have hRI : RiemannIndexFormula K F := riemannIndexFormula_of_genusReached (fun {_ _} => by
    convert hGR)
  have hWDA : WeilDualityAdelic K F := by
    intro _ _ _ ω' hω' D
    obtain ⟨hne, hfd, D₀, hD₀⟩ := hGR
    haveI := hne
    haveI := hfd
    have h := finrank_omegaSpace_eq_ell_canonical_sub_of_genusReached (K := K) (F := F)
      (by convert hD₀) hWK hω' D
    rw [finrank_omegaSpace_eq_indexOfSpecialty] at h
    exact_mod_cast h
  have hRR : FunctionFieldRiemannRoch K F :=
    functionFieldRiemannRoch_of_riemann_and_duality K F
      (weilDuality_of_riemannIndex_of_adelic K F hRI hWDA)
  have h1 := degree_canonicalDivisor_eq_of_riemannRoch hRR hC hω
  have h2 := genus_eq_genusFF hRR hWDA hC
  rw [h1, h2]

end BeatingGV42.Dev.CG
end

section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

open AlgebraicCurve KaehlerDifferential Polynomial WithZero Filter Topology


namespace BeatingGV42.Dev.CT

variable {k : Type u} [Field k] [Finite k] {ℓ n : ℕ} (G : Good k ℓ) (L : Lvl k ℓ n)

lemma constantsAreBase_lvl : ConstantsAreBase k L.F := by
  obtain ⟨v, -, hv⟩ := L.pole
  exact constantsAreBase_of_deg_eq_one v hv

include G

/-- The zero divisors of `x₀ - α` have total degree `ℓ ^ n`. -/
lemma sum_zeros_le (α : k) (S : Finset (Place k L.F)) :
    ∑ v ∈ S, max 0 (v.ord (L.x 0 - algebraMap k L.F α)) * (v.deg : ℤ) ≤ (ℓ ^ n : ℕ) := by
  classical
  have : IsCurveOver k (RatFunc k) := isCurveOver_ratFunc k
  set v0 := RationalFunctionField.placeOfPoint k α with hv0
  set q : RatFunc k := RatFunc.X - algebraMap k (RatFunc k) α with hq
  have hxq : L.x 0 - algebraMap k L.F α = algebraMap (RatFunc k) L.F q := by
    rw [L.x0, hq, map_sub, ← IsScalarTower.algebraMap_apply]
  have hqpoly : q = algebraMap k[X] (RatFunc k) (X - C α) := XsubC_ne α
  have hq0 : q ≠ 0 := by
    rw [hqpoly]; exact RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero α)
  have hv0q : v0.ord q = 1 := by
    rw [hqpoly]
    exact RationalFunctionField.ord_ofHeightOneSpectrum_of_span
      (RationalFunctionField.heightOneSpectrumOfIrreducible k (irreducible_X_sub_C α))
      (X_sub_C_ne_zero α) rfl
  have hover : ∀ w : Place k L.F, 0 < w.ord (algebraMap (RatFunc k) L.F q) →
      w.restrict (RatFunc k) = v0 := by
    intro w hw
    set v := w.restrict (RatFunc k) with hv
    have he := w.ramificationIndex_pos (F := RatFunc k)
    rw [w.ord_restrict, ← hv] at hw
    have hvq : 0 < v.ord q := pos_of_mul_pos_right hw (by positivity)
    have hvlt : v.adicValuation q < 1 := by
      rw [val_eq_exp v hq0, ← exp_zero, exp_lt_exp]; omega
    rcases P2M.Dup.AlgebraicCurve.RationalFunctionField.eq_ofHeightOneSpectrum_or_eq_placeInfty v
      with ⟨W, hW⟩ | h
    · have hmem : (X - C α : k[X]) ∈ W.asIdeal := by
        refine (Place.ord_ofHeightOneSpectrum_ne_zero_iff (K := k) (F := RatFunc k) W
          (X_sub_C_ne_zero α)).1 ?_
        rw [← hW, ← hqpoly]; omega
      rw [hv0, hW, RationalFunctionField.placeOfPoint_eq_ofHeightOneSpectrum]
      congr 1
      apply IsDedekindDomain.HeightOneSpectrum.ext
      have hmax : (Ideal.span {X - C α} : Ideal k[X]).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X_sub_C α)
      exact (hmax.eq_of_le W.isPrime.ne_top
        ((Ideal.span_singleton_le_iff_mem _).2 hmem)).symm
    · exfalso
      rw [h, hq] at hvlt
      have hX : (RationalFunctionField.placeInfty k).adicValuation
          (RatFunc.X : RatFunc k) = exp 1 := by
        rw [val_eq_exp _ RatFunc.X_ne_zero, RationalFunctionField.ord_placeInfty_X, neg_neg]
      have h1 : 1 < (RationalFunctionField.placeInfty k).adicValuation
          (RatFunc.X : RatFunc k) := by
        rw [hX, ← exp_zero, exp_lt_exp]; omega
      rw [Valuation.map_sub_eq_of_lt_left _ ((val_const_le _ α).trans_lt h1)] at hvlt
      exact lt_asymm h1 hvlt
  have hterm : ∀ w : Place k L.F, w ∈ v0.fiber L.F →
      max 0 (w.ord (L.x 0 - algebraMap k L.F α)) * (w.deg : ℤ)
        = (w.ramificationIndex (RatFunc k) : ℤ) * (w.inertiaDeg (RatFunc k) : ℤ) := by
    intro w hw
    rw [Place.mem_fiber] at hw
    rw [hxq, w.ord_restrict, hw, hv0q, mul_one, max_eq_right (by positivity),
      ← w.deg_restrict_mul_inertiaDeg (F := RatFunc k), hw,
      RationalFunctionField.deg_placeOfPoint, one_mul]
  have hzero : ∀ w ∈ S, w ∉ v0.fiber L.F →
      max 0 (w.ord (L.x 0 - algebraMap k L.F α)) * (w.deg : ℤ) = 0 := by
    intro w _ hw
    rw [Place.mem_fiber] at hw
    have : ¬ 0 < w.ord (L.x 0 - algebraMap k L.F α) := fun h => hw (hover w (hxq ▸ h))
    rw [max_eq_left (by omega), zero_mul]
  calc ∑ v ∈ S, max 0 (v.ord (L.x 0 - algebraMap k L.F α)) * (v.deg : ℤ)
      = ∑ v ∈ S.filter (· ∈ v0.fiber L.F),
          max 0 (v.ord (L.x 0 - algebraMap k L.F α)) * (v.deg : ℤ) := by
        refine (Finset.sum_filter_of_ne fun w hw h => ?_).symm
        by_contra hc
        exact h (hzero w hw hc)
    _ ≤ ∑ v ∈ v0.fiber L.F,
          max 0 (v.ord (L.x 0 - algebraMap k L.F α)) * (v.deg : ℤ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (fun w hw => (Finset.mem_filter.1 hw).2) fun _ _ _ => ?_
        exact mul_nonneg (le_max_left _ _) (by positivity)
    _ = (ℓ ^ n : ℕ) := by
        rw [Finset.sum_congr rfl hterm,
          Place.sum_ramificationIndex_mul_inertiaDeg v0, L.rank]

/-- Genus bound for the `n`-th level. -/
lemma genus_le : genusFF k L.F ≤ ℓ ^ (n + 1) + 1 := by
  classical
  have : HasCanonicalDivisor (K := k) (F := L.F) := hasCanonicalDivisor_of_isCurveOver
  have : ∀ v : Place k L.F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  obtain ⟨v1, -, -⟩ := L.pole
  have : Nonempty (Place k L.F) := ⟨v1⟩
  have hreg : ∀ (w : Place k L.F) (u : L.F), u ≠ 0 → w.ord u = 0 →
      ∀ [w.DCoordGenerates], w.differentialCoeff (D k L.F u) = 0
        ∨ 0 ≤ w.ord (w.differentialCoeff (D k L.F u)) :=
    fun w u h1 h2 _ => localUnitDerivativeRegular_of_isCurveOver w u h1 h2
  set ω := D k L.F (L.x 0) with hω
  have : Nontrivial Ω[L.F⁄k] := inferInstance
  have hω0 : ω ≠ 0 := by
    obtain ⟨m, -, hm⟩ := State.bound ℓ (L.state v1)
    exact HasOrd.ne_zero hreg hm
  have hdeg := CG.degree_canonical_eq_genusFF k L.F (constantsAreBase_lvl L) ω hω0
  set K := canonicalDivisorOf (K := k) hω0 with hK
  have hKle : ∀ v : Place k L.F, K v ≤ 2 * Eord ℓ (L.x 0) v := by
    intro v
    obtain ⟨m, hm, hm'⟩ := State.bound ℓ (L.state v)
    rw [hK, canonicalDivisorOf_apply, HasOrd.ordDifferential_eq hreg hm']
    exact hm
  have h1 : Divisor.degree K = ∑ v ∈ K.support, K v * (v.deg : ℤ) := by
    simp only [Divisor.degree, Finsupp.liftAddHom_apply, Finsupp.sum, AddMonoidHom.coe_mulRight]
  have h2 : Divisor.degree K ≤ 2 * ((ℓ : ℤ) * (ℓ ^ n : ℕ)) := by
    rw [h1]
    calc ∑ v ∈ K.support, K v * (v.deg : ℤ)
        ≤ ∑ v ∈ K.support, (2 * Eord ℓ (L.x 0) v) * (v.deg : ℤ) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hKle v) (by positivity)
      _ = 2 * ∑ α ∈ Aset k ℓ, ∑ v ∈ K.support,
            max 0 (v.ord (L.x 0 - algebraMap k L.F α)) * (v.deg : ℤ) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Eord, mul_assoc, Finset.sum_mul]
      _ ≤ 2 * ∑ α ∈ Aset k ℓ, ((ℓ ^ n : ℕ) : ℤ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact Finset.sum_le_sum fun α _ => sum_zeros_le G L α _
      _ = _ := by rw [Finset.sum_const, (Aset_spec G).1, nsmul_eq_mul]
  have h3 : (genusFF k L.F : ℤ) ≤ (ℓ : ℤ) * (ℓ ^ n : ℕ) + 1 := by
    rw [hdeg] at h2; omega
  have h4 : ((ℓ ^ (n + 1) + 1 : ℕ) : ℤ) = (ℓ : ℤ) * (ℓ ^ n : ℕ) + 1 := by
    push_cast; ring
  omega

lemma numPlaces_ge : ℓ ^ n * (ℓ ^ 2 - ℓ) ≤ BeatingGV42.numPlaces k L.F 1 := by
  obtain ⟨R, hR, h⟩ := L.rat
  have : Finite {v : Place k L.F // v.deg = 1} :=
    (Place.finite_setOf_deg_eq k L.F 1).to_subtype
  refine hR.trans ?_
  unfold BeatingGV42.numPlaces
  have := Nat.card_le_card_of_injective
    (fun v : R => (⟨v.1, (h v.1 v.2).1⟩ : {v : Place k L.F // v.deg = 1}))
    (fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab))
  simpa using this

end BeatingGV42.Dev.CT

namespace BeatingGV42

open BeatingGV42.Dev.CT

theorem chk_exists_asymp_optimal (k : Type u) [Field k] [Finite k] (hQ : IsSquare (Nat.card k)) :
    ∃ Fs : ℕ → FunctionFieldOver k, IsAsympOptimal Fs := by
  set ℓ := Nat.sqrt (Nat.card k) with hℓ
  have G : Good k ℓ := good_of_isSquare hQ
  have h2 := G.two_le
  let L : ∀ n, Lvl k ℓ n := fun n => (exists_lvl G n).some
  let Fs : ℕ → FunctionFieldOver k := fun n =>
    { carrier := (L n).F
      constantsAreBase := constantsAreBase_lvl (L n) }
  refine ⟨Fs, ?_⟩
  set g : ℕ → ℝ := fun n => (genusFF k (Fs n).carrier : ℝ) with hg
  set N : ℕ → ℝ := fun n => (numPlaces k (Fs n).carrier 1 : ℝ) with hN
  have hsq : Real.sqrt (Nat.card k) = ℓ := by
    rw [G.card]; push_cast; exact Real.sqrt_sq (by positivity)
  have hℓR : (2 : ℝ) ≤ ℓ := by exact_mod_cast h2
  have hgup : ∀ n, g n ≤ (ℓ : ℝ) ^ (n + 1) + 1 := by
    intro n
    have := genus_le G (L n)
    simp only [hg]
    exact_mod_cast this
  have hNlo : ∀ n, (ℓ : ℝ) ^ n * ((ℓ : ℝ) ^ 2 - ℓ) ≤ N n := by
    intro n
    have h := numPlaces_ge G (L n)
    have hle : ℓ ≤ ℓ ^ 2 := Nat.le_self_pow two_ne_zero _
    have : ((ℓ ^ n * (ℓ ^ 2 - ℓ) : ℕ) : ℝ) ≤ N n := by
      simp only [hN]; exact_mod_cast h
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hle, Nat.cast_pow] at this
  -- the weighted Drinfeld-Vladut inequality
  set w : ℕ → ℕ → ℝ := fun K m =>
    ∑ j ∈ Finset.Icc 1 K, (1 - ((1 * j : ℕ) : ℝ) / (m + 1)) / (ℓ : ℝ) ^ (1 * j) with hw
  set C : ℕ → ℝ := fun m =>
    ∑ r ∈ Finset.Icc 1 m, (1 - (r : ℝ) / (m + 1)) * ((ℓ : ℝ) ^ r + ((ℓ : ℝ) ^ r)⁻¹) with hC
  have hdv : ∀ n K m, K ≤ m → N n * w K m ≤ g n + C m := by
    intro n K m hKm
    have h := BeatingGV42.Dev.BT.dv_places k (Fs n).carrier (Fs n).constantsAreBase m 1 K
      (by omega)
    rw [hsq, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul] at h
    exact h
  have hNtop : Tendsto N atTop atTop := by
    refine tendsto_atTop_mono hNlo ?_
    refine Tendsto.atTop_mul_const ?_ (tendsto_pow_atTop_atTop_of_one_lt (by linarith))
    nlinarith
  have hw11 : 0 < w 1 1 := by
    simp only [hw, Finset.Icc_self, Finset.sum_singleton]
    refine div_pos ?_ (by positivity)
    norm_num
  have hgtop' : Tendsto g atTop atTop := by
    have h : Tendsto (fun n => N n * w 1 1 + -C 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (hNtop.atTop_mul_const hw11)
    refine tendsto_atTop_mono (fun n => ?_) h
    have := hdv n 1 1 le_rfl
    linarith
  have hgtop : Tendsto (fun n => genusFF k (Fs n).carrier) atTop atTop :=
    tendsto_natCast_atTop_iff.1 hgtop'
  refine ⟨hgtop, ?_⟩
  change Tendsto (fun n => N n / g n) atTop (𝓝 (Real.sqrt (Nat.card k) - 1))
  rw [hsq]
  have hinvg : Tendsto (fun n => (g n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hgtop'
  have hgpos : ∀ᶠ n in atTop, 0 < g n := hgtop'.eventually_gt_atTop 0
  -- lower bound sequence
  set a : ℕ → ℝ := fun n => ((ℓ : ℝ) - 1) / (1 + ((ℓ : ℝ)⁻¹) ^ (n + 1)) with ha
  have hat : Tendsto a atTop (𝓝 ((ℓ : ℝ) - 1)) := by
    have h0 : Tendsto (fun n => ((ℓ : ℝ)⁻¹) ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ (by linarith))).comp (tendsto_add_atTop_nat 1)
    have h := (tendsto_const_nhds (x := (ℓ : ℝ) - 1)).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add h0) (by norm_num)
    rw [add_zero, div_one] at h
    exact h.congr fun n => rfl
  have hlow : ∀ᶠ n in atTop, a n ≤ N n / g n := by
    filter_upwards [hgpos] with n hn
    have hpow : (0 : ℝ) < (ℓ : ℝ) ^ (n + 1) := by positivity
    have e : a n = (ℓ : ℝ) ^ n * ((ℓ : ℝ) ^ 2 - ℓ) / ((ℓ : ℝ) ^ (n + 1) + 1) := by
      have hℓ0 : (ℓ : ℝ) ≠ 0 := by positivity
      simp only [ha, inv_pow]
      field_simp
      ring
    have hnum : 0 ≤ (ℓ : ℝ) ^ n * ((ℓ : ℝ) ^ 2 - ℓ) :=
      mul_nonneg (by positivity) (by nlinarith)
    rw [e]
    calc (ℓ : ℝ) ^ n * ((ℓ : ℝ) ^ 2 - ℓ) / ((ℓ : ℝ) ^ (n + 1) + 1)
        ≤ (ℓ : ℝ) ^ n * ((ℓ : ℝ) ^ 2 - ℓ) / g n :=
          div_le_div_of_nonneg_left hnum hn (hgup n)
      _ ≤ N n / g n := div_le_div_of_nonneg_right (hNlo n) hn.le
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards [hlow, hat.eventually (eventually_gt_nhds hb)] with n h1 h2
    exact h2.trans_le h1
  · intro b hb
    have hs1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
    have hb0 : 0 < b := hs1.trans hb
    -- choose the length of the weighted sum
    have hgeo : Tendsto (fun K : ℕ => ∑ j ∈ Finset.Icc 1 K, 1 / (ℓ : ℝ) ^ (1 * j)) atTop
        (𝓝 (((ℓ : ℝ) - 1)⁻¹)) := by
      have h : ∀ K : ℕ, ∑ j ∈ Finset.Icc 1 K, 1 / (ℓ : ℝ) ^ (1 * j)
          = ((ℓ : ℝ) - 1)⁻¹ * (1 - ((ℓ : ℝ)⁻¹) ^ K) := by
        intro K
        have hℓ0 : (ℓ : ℝ) ≠ 0 := by positivity
        have hℓ1 : (ℓ : ℝ) - 1 ≠ 0 := hs1.ne'
        induction K with
        | zero => simp
        | succ K ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih, one_mul]
          simp only [inv_pow, pow_succ]
          field_simp
          ring
      simp only [h]
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (ℓ : ℝ)⁻¹) (by positivity)
        (inv_lt_one_of_one_lt₀ (by linarith))
      have := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul (((ℓ : ℝ) - 1)⁻¹)
      simpa using this
    have hbinv : b⁻¹ < ((ℓ : ℝ) - 1)⁻¹ := (inv_lt_inv₀ hb0 hs1).2 hb
    obtain ⟨K, hK⟩ := (hgeo.eventually (eventually_gt_nhds hbinv)).exists
    have hwm : Tendsto (fun m => w K m) atTop
        (𝓝 (∑ j ∈ Finset.Icc 1 K, 1 / (ℓ : ℝ) ^ (1 * j))) :=
      BeatingGV42.Dev.BT.tendsto_weight (ℓ : ℝ) 1 K
    obtain ⟨m, hm, hKm⟩ := ((hwm.eventually (eventually_gt_nhds hK)).and
      (eventually_ge_atTop K)).exists
    have hwpos : 0 < w K m := (inv_pos.2 hb0).trans hm
    have hlim : Tendsto (fun n => (1 + C m * (g n)⁻¹) / w K m) atTop (𝓝 (1 / w K m)) := by
      have := ((tendsto_const_nhds (x := (1 : ℝ))).add (hinvg.const_mul (C m))).div_const
        (w K m)
      simpa using this
    have hlt : 1 / w K m < b := by
      rw [one_div]
      exact inv_lt_of_inv_lt₀ hb0 hm
    filter_upwards [hgpos, hlim.eventually (eventually_lt_nhds hlt)] with n hn h1
    refine lt_of_le_of_lt ?_ h1
    rw [le_div_iff₀ hwpos, div_mul_eq_mul_div, div_le_iff₀ hn]
    have e : (1 + C m * (g n)⁻¹) * g n = g n + C m := by
      field_simp
    rw [e]
    exact hdv n K m hKm

end BeatingGV42
end

theorem solution : type_of% @BeatingGV42.chk_exists_asymp_optimal := @BeatingGV42.chk_exists_asymp_optimal
