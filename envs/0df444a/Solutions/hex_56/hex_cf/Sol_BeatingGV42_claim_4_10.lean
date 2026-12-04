-- Prove2me | solution 1 for BeatingGV42.claim_4_10
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T12:15:40.571992+00:00
-- url     : https://prove2.me/submissions/f0d942dc-daf5-4431-9a15-f24da7b6ed6e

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
import Definitions.hex_42.hex_99.Def_BeatingGV42_degClasses
import Theorems.hex_fb.hex_12.Thm_AlgebraicCurve_exists_divisor_degree_eq_one_of_finite
import Definitions.hex_d5.hex_fc.Def_AlgebraicCurve_PlaceEvaluation
import Definitions.hex_3a.hex_42.Def_BeatingGV42_IsAsympOptimal
import Definitions.hex_92.hex_cf.Def_BeatingGV42_goppaCode
import Definitions.hex_f9.hex_a4.Def_BeatingGV42_truncWE
import Definitions.hex_ef.hex_0c.Def_BeatingGV42_Psi
import Theorems.hex_74.hex_53.Thm_BeatingGV42_lemma_4_8
import Theorems.hex_e7.hex_d0.Thm_BeatingGV42_corollary_4_5
import Theorems.hex_72.hex_9f.Thm_BeatingGV42_goppa_params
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

open AlgebraicCurve Polynomial

namespace BeatingGV42.Dev.BP

open BeatingGV42.Dev.BZ

lemma summable_mul_ps (f g : PowerSeries ℝ) (t : ℝ)
    (hf : Summable fun n => ‖PowerSeries.coeff n f * t ^ n‖)
    (hg : Summable fun n => ‖PowerSeries.coeff n g * t ^ n‖) :
    (Summable fun n => ‖PowerSeries.coeff n (f * g) * t ^ n‖) ∧
    ∑' n, PowerSeries.coeff n (f * g) * t ^ n =
      (∑' n, PowerSeries.coeff n f * t ^ n) * (∑' n, PowerSeries.coeff n g * t ^ n) := by
  have e : ∀ n, PowerSeries.coeff n (f * g) * t ^ n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      (PowerSeries.coeff p.1 f * t ^ p.1) * (PowerSeries.coeff p.2 g * t ^ p.2) := by
    intro n
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [← hp, pow_add]
    ring
  constructor
  · refine (summable_norm_sum_mul_antidiagonal_of_summable_norm
      (f := fun n => PowerSeries.coeff n f * t ^ n)
      (g := fun n => PowerSeries.coeff n g * t ^ n) hf hg).congr fun n => ?_
    exact congrArg norm (e n).symm
  · refine (tsum_congr e).trans ?_
    exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (f := fun n => PowerSeries.coeff n f * t ^ n)
      (g := fun n => PowerSeries.coeff n g * t ^ n) hf hg).symm

section FF

variable (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F]
    [IsCurveOver k F] [Algebra.EssFiniteType k F]

variable {k F} {g q : ℕ} (Z : ZData k F g q)

/-- The L-polynomial as a real function. -/
noncomputable def Lval (t : ℝ) : ℝ := ∑ j ∈ Finset.range (2 * g + 1), (Z.Lc j : ℝ) * t ^ j

lemma Lval_prod (t : ℝ) : ((Lval Z t : ℝ) : ℂ) = ∏ i, (1 - Z.α i * (t : ℂ)) := by
  rw [← Z.hprod, Lval]
  push_cast
  rfl

lemma norm_root_mul (hq : 1 < q) (i : Fin (2 * g)) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / (q : ℝ)) :
    ‖Z.α i * (t : ℂ)‖ ≤ Real.sqrt q * t ∧ Real.sqrt q * t < 1 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hs : 1 < Real.sqrt q := by
    rw [Real.lt_sqrt zero_le_one]
    simpa using (by exact_mod_cast hq : (1 : ℝ) < q)
  constructor
  · rw [norm_mul, Z.hnorm, Complex.norm_real, Real.norm_of_nonneg ht]
  · have h2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
    have h3 : Real.sqrt q < q := by nlinarith
    rw [le_div_iff₀ hq0] at ht'
    rcases ht.eq_or_lt with h | h
    · rw [← h, mul_zero]; exact one_pos
    · have := mul_lt_mul_of_pos_right h3 h
      nlinarith

lemma Lval_ne_zero (hq : 1 < q) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / (q : ℝ)) : Lval Z t ≠ 0 := by
  intro h
  have := Lval_prod Z t
  rw [h, Complex.ofReal_zero] at this
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 this.symm
  have h1 := norm_root_mul Z hq i ht ht'
  rw [← sub_eq_zero.1 hi, norm_one] at h1
  linarith [h1.1, h1.2]

lemma Lval_zero (hq : 1 < q) : Lval Z 0 = 1 := by
  have := Lval_prod Z 0
  simp only [Complex.ofReal_zero, mul_zero, sub_zero, Finset.prod_const_one] at this
  exact_mod_cast this

lemma Lval_pos (hq : 1 < q) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / (q : ℝ)) : 0 < Lval Z t := by
  by_contra h
  have hc : ContinuousOn (Lval Z) (Set.Icc 0 t) := by
    refine Continuous.continuousOn ?_
    unfold Lval
    fun_prop
  have := intermediate_value_Icc' ht hc
  have h0 : (0 : ℝ) ∈ Set.Icc (Lval Z t) (Lval Z 0) := by
    rw [Lval_zero Z hq]
    exact ⟨not_lt.1 h, zero_le_one⟩
  obtain ⟨u, hu, hu0⟩ := this h0
  exact Lval_ne_zero Z hq hu.1 (hu.2.trans ht') hu0

lemma Lval_one : Lval Z 1 = (BeatingGV42.classNumber k F : ℝ) := by
  have := congrArg (fun z : ℤ => (z : ℝ)) Z.hh
  simpa [Lval] using this

lemma Lval_fe (hq : 1 < q) : Lval Z 1 = (q : ℝ) ^ g * Lval Z (1 / (q : ℝ)) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have h1 : Lval Z 1 = ∑ j ∈ Finset.range (2 * g + 1), (Z.Lc (2 * g - j) : ℝ) := by
    simp only [Lval, one_pow, mul_one]
    have := Finset.sum_range_reflect (fun j => (Z.Lc j : ℝ)) (2 * g + 1)
    rw [← this]
    rfl
  rw [h1, Lval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have h := congrArg (fun z : ℤ => (z : ℝ)) (Z.hfe j (by omega))
  push_cast at h
  have h2 : (q : ℝ) ^ j ≠ 0 := pow_ne_zero _ hq0
  rw [one_div, inv_pow, ← mul_assoc, ← div_eq_mul_inv, eq_div_iff h2]
  exact h

include Z in
lemma classNumber_pos (hq : 1 < q) : 0 < BeatingGV42.classNumber k F := by
  have h1 : 0 < Lval Z 1 := by
    rw [Lval_fe Z hq]
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    exact mul_pos (pow_pos hq0 _) (Lval_pos Z hq (by positivity) le_rfl)
  rw [Lval_one] at h1
  exact_mod_cast h1

lemma zetaAt_eq (hq : 1 < q) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1 / (q : ℝ)) :
    BeatingGV42.zetaAt k F t = Lval Z t / ((1 - t) * (1 - q * t)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hqt : (q : ℝ) * t < 1 := by
    rw [lt_div_iff₀ hq0] at ht'
    linarith
  have ht1 : t < 1 := lt_of_le_of_lt (le_mul_of_one_le_left ht hq1.le) hqt
  have hqt0 : 0 ≤ (q : ℝ) * t := by positivity
  set Zs : PowerSeries ℝ := PowerSeries.mk fun n => (BeatingGV42.effCount k F n : ℝ) with hZs
  set Ls : PowerSeries ℝ :=
    PowerSeries.mk (fun j => if j ≤ 2 * g then (Z.Lc j : ℝ) else 0) with hLs
  set A : PowerSeries ℝ := PowerSeries.mk (fun _ => 1) with hA
  set B : PowerSeries ℝ := PowerSeries.mk (fun n => (q : ℝ) ^ n) with hB
  have hZ : (1 - PowerSeries.X) * (1 - PowerSeries.C (q : ℝ) * PowerSeries.X) * Zs = Ls := by
    have h := congrArg (PowerSeries.map (Int.castRingHom ℝ)) Z.hZ
    have e1 : PowerSeries.map (Int.castRingHom ℝ)
        (PowerSeries.mk fun n : ℕ => (BeatingGV42.effCount k F n : ℤ)) = Zs := by
      ext n; simp [hZs]
    have e2 : PowerSeries.map (Int.castRingHom ℝ)
        (PowerSeries.mk (fun j => if j ≤ 2 * g then Z.Lc j else 0)) = Ls := by
      ext n
      rw [hLs, PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      split_ifs <;> simp
    have e3 : PowerSeries.map (Int.castRingHom ℝ) (PowerSeries.C (q : ℤ))
        = PowerSeries.C (q : ℝ) := by
      rw [PowerSeries.map_C]; simp
    rwa [map_mul, map_mul, map_sub, map_sub, map_mul, map_one, PowerSeries.map_X, e1, e2, e3] at h
  have hA1 : A * (1 - PowerSeries.X) = 1 := PowerSeries.mk_one_mul_one_sub_eq_one ℝ
  have hB1 : B * (1 - PowerSeries.C (q : ℝ) * PowerSeries.X) = 1 := by
    have h := congrArg (PowerSeries.rescale (q : ℝ)) hA1
    rw [map_mul, map_sub, map_one, PowerSeries.rescale_X] at h
    have : PowerSeries.rescale (q : ℝ) A = B := by
      ext n; simp [hA, hB, PowerSeries.coeff_rescale]
    rwa [this] at h
  have hZs' : Zs = Ls * A * B := by
    rw [← hZ]
    linear_combination (-(B * (1 - PowerSeries.C (q : ℝ) * PowerSeries.X) * Zs)) * hA1 - Zs * hB1
  have sL : Summable fun n => ‖PowerSeries.coeff n Ls * t ^ n‖ := by
    refine summable_of_ne_finset_zero (s := Finset.range (2 * g + 1)) fun n hn => ?_
    rw [Finset.mem_range] at hn
    rw [hLs, PowerSeries.coeff_mk, if_neg (by omega), zero_mul, norm_zero]
  have vL : ∑' n, PowerSeries.coeff n Ls * t ^ n = Lval Z t := by
    rw [tsum_eq_sum (s := Finset.range (2 * g + 1))]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_range] at hn
      rw [hLs, PowerSeries.coeff_mk, if_pos (by omega)]
    · intro n hn
      rw [Finset.mem_range] at hn
      rw [hLs, PowerSeries.coeff_mk, if_neg (by omega), zero_mul]
  have eA : ∀ n, PowerSeries.coeff n A * t ^ n = t ^ n := fun n => by simp [hA]
  have eB : ∀ n, PowerSeries.coeff n B * t ^ n = ((q : ℝ) * t) ^ n := fun n => by
    simp [hB, mul_pow]
  have sA : Summable fun n => ‖PowerSeries.coeff n A * t ^ n‖ := by
    simp only [eA, norm_pow, Real.norm_of_nonneg ht]
    exact summable_geometric_of_lt_one ht ht1
  have sB : Summable fun n => ‖PowerSeries.coeff n B * t ^ n‖ := by
    simp only [eB, norm_pow, Real.norm_of_nonneg hqt0]
    exact summable_geometric_of_lt_one hqt0 hqt
  have vA : ∑' n, PowerSeries.coeff n A * t ^ n = (1 - t)⁻¹ := by
    simp only [eA]
    exact tsum_geometric_of_lt_one ht ht1
  have vB : ∑' n, PowerSeries.coeff n B * t ^ n = (1 - (q : ℝ) * t)⁻¹ := by
    simp only [eB]
    exact tsum_geometric_of_lt_one hqt0 hqt
  obtain ⟨s1, v1⟩ := summable_mul_ps Ls A t sL sA
  obtain ⟨_, v2⟩ := summable_mul_ps (Ls * A) B t s1 sB
  have : BeatingGV42.zetaAt k F t = ∑' n, PowerSeries.coeff n Zs * t ^ n := by
    simp [BeatingGV42.zetaAt, hZs]
  rw [this, hZs', v2, v1, vL, vA, vB, div_eq_mul_inv, mul_inv, mul_assoc]

lemma zetaAt_pos (hq : 1 < q) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1 / (q : ℝ)) :
    0 < BeatingGV42.zetaAt k F t ∧
    Real.log (BeatingGV42.zetaAt k F t) =
      Real.log (Lval Z t) - Real.log (1 - t) - Real.log (1 - q * t) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hqt : (q : ℝ) * t < 1 := by
    rw [lt_div_iff₀ hq0] at ht'
    linarith
  have ht1 : t < 1 := lt_of_le_of_lt (le_mul_of_one_le_left ht hq1.le) hqt
  have a : 0 < 1 - t := by linarith
  have b : 0 < 1 - q * t := by linarith
  have c := Lval_pos Z hq ht ht'.le
  rw [zetaAt_eq Z hq ht ht']
  refine ⟨div_pos c (mul_pos a b), ?_⟩
  rw [Real.log_div c.ne' (mul_pos a b).ne', Real.log_mul a.ne' b.ne']
  ring

end FF

end BeatingGV42.Dev.BP
end

section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open AlgebraicCurve

namespace BeatingGV42.Dev.BD

open BeatingGV42.Dev.BZ BeatingGV42.Dev.BP

variable (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F]
    [IsCurveOver k F] [Algebra.EssFiniteType k F]

omit [Finite k] [Algebra.EssFiniteType k F] in
lemma degree_eq_of_mk_eq (G D : Divisor k F)
    (h : (QuotientAddGroup.mk G : Pic k F) = QuotientAddGroup.mk D) :
    Divisor.degree G = Divisor.degree D := by
  obtain ⟨f, hf, hE⟩ := (QuotientAddGroup.eq.1 h : -G + D ∈ Divisor.principal (K := k) (F := F))
  obtain ⟨E, hE', hdeg⟩ := HasPrincipalDivisors.exists_divisor (K := k) f hf
  have : -G + D = E := by
    ext v
    rw [hE v, hE' v]
  rw [← this, map_add, map_neg] at hdeg
  omega

lemma degClasses_finite_card (hC : ConstantsAreBase k F) (m : ℤ) :
    (BeatingGV42.degClasses k F m).Finite ∧
    Nat.card (BeatingGV42.degClasses k F m) = BeatingGV42.classNumber k F := by
  obtain ⟨Z⟩ := exists_zdata k F hC
  have hpos := classNumber_pos Z (Finite.one_lt_card : 1 < Nat.card k)
  have : Finite (Pic0 k F) := (Nat.card_pos_iff.1 hpos).2
  obtain ⟨D1, hD1⟩ := AlgebraicCurve.exists_divisor_degree_eq_one_of_finite k F hC
  set D0 : Divisor k F := m • D1 with hD0
  have hdeg0 : Divisor.degree D0 = m := by
    rw [hD0, map_zsmul, hD1, smul_eq_mul, mul_one]
  let ι : Pic0 k F →+ Pic k F :=
    QuotientAddGroup.map _ _ (Divisor.degZero (K := k) (F := F)).subtype
      (fun x hx => hx)
  have hι : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨E, rfl⟩ := Pic0.mk_surjective x
    have h1 : (QuotientAddGroup.mk (E : Divisor k F) : Pic k F) = 0 := hx
    rw [QuotientAddGroup.eq_zero_iff] at h1
    exact (QuotientAddGroup.eq_zero_iff _).2 h1
  let e : Pic0 k F → Pic k F := fun x => QuotientAddGroup.mk D0 + ι x
  have he : Function.Injective e := fun x y h => hι (add_left_cancel h)
  have hr : BeatingGV42.degClasses k F m = Set.range e := by
    ext γ
    constructor
    · rintro ⟨G, hG, rfl⟩
      have h0 : G - D0 ∈ Divisor.degZero (K := k) (F := F) := by
        rw [Divisor.mem_degZero, map_sub, hG, hdeg0, sub_self]
      refine ⟨Pic0.mk ⟨G - D0, h0⟩, ?_⟩
      show (QuotientAddGroup.mk D0 : Pic k F) + QuotientAddGroup.mk (G - D0) = QuotientAddGroup.mk G
      rw [← QuotientAddGroup.mk_add, add_sub_cancel]
    · rintro ⟨x, rfl⟩
      obtain ⟨E, rfl⟩ := Pic0.mk_surjective x
      refine ⟨D0 + E.1, ?_, rfl⟩
      rw [map_add, hdeg0, Divisor.mem_degZero.1 E.2, add_zero]
  rw [hr]
  exact ⟨Set.finite_range e, Nat.card_range_of_injective he⟩

end BeatingGV42.Dev.BD
end

section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

open Filter Topology AlgebraicCurve


namespace BeatingGV42.Dev.BC

open BeatingGV42.Dev.BZ BeatingGV42.Dev.BP BeatingGV42.Dev.BD

lemma gibbs_cross (x δ : ℝ) (hx : 0 < x) (hx1 : x < 1) (hδ : 0 < δ) (hδ1 : δ < 1) :
    Real.binEntropy x ≤ Real.binEntropy δ + (x - δ) * (Real.log (1 - δ) - Real.log δ) := by
  have h1 : 0 < 1 - x := by linarith
  have h2 : 0 < 1 - δ := by linarith
  have a := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hδ hx)) hx.le
  have b := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos h2 h1)) h1.le
  have e : x * (δ / x - 1) + (1 - x) * ((1 - δ) / (1 - x) - 1) = 0 := by
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hx.ne', mul_div_cancel₀ _ h1.ne']
    ring
  rw [Real.log_div hδ.ne' hx.ne'] at a
  rw [Real.log_div h2.ne' h1.ne'] at b
  simp only [Real.binEntropy, Real.log_inv]
  nlinarith

lemma choose_le_exp (N w : ℕ) (hw : 0 < w) (hwN : w < N) :
    (N.choose w : ℝ) ≤ Real.exp (N * Real.binEntropy ((w : ℝ) / N)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set x : ℝ := (w : ℝ) / N with hx
  have hx0 : 0 < x := div_pos (by exact_mod_cast hw) hN
  have hx1 : x < 1 := by
    rw [hx, div_lt_one hN]
    exact_mod_cast hwN
  have h1x : 0 < 1 - x := by linarith
  have hbin : (N.choose w : ℝ) * (x ^ w * (1 - x) ^ (N - w)) ≤ 1 := by
    have h := add_pow x (1 - x) N
    rw [add_sub_cancel, one_pow] at h
    refine le_trans ?_ h.symm.le
    refine le_trans (le_of_eq (by ring : _ = x ^ w * (1 - x) ^ (N - w) * (N.choose w : ℝ)))
      (Finset.single_le_sum
        (f := fun m => x ^ m * (1 - x) ^ (N - m) * (N.choose m : ℝ)) (fun m _ => ?_)
        (Finset.mem_range.2 (by omega : w < N + 1)))
    positivity
  have hpos : 0 < x ^ w * (1 - x) ^ (N - w) := mul_pos (pow_pos hx0 _) (pow_pos h1x _)
  have he : Real.exp (N * Real.binEntropy x) = (x ^ w * (1 - x) ^ (N - w))⁻¹ := by
    rw [← Real.exp_log (inv_pos.2 hpos), Real.log_inv,
      Real.log_mul (pow_pos hx0 _).ne' (pow_pos h1x _).ne', Real.log_pow, Real.log_pow]
    congr 1
    have hw' : (w : ℝ) = N * x := by rw [hx]; field_simp
    rw [Nat.cast_sub hwN.le, hw']
    simp only [Real.binEntropy, Real.log_inv]
    ring
  rw [he, ← one_div, le_div_iff₀ hpos]
  exact hbin

end BeatingGV42.Dev.BC

namespace BeatingGV42

open BeatingGV42.Dev.BZ BeatingGV42.Dev.BP BeatingGV42.Dev.BD BeatingGV42.Dev.BC AlgebraicCurve

theorem chk_claim_4_10 {k : Type u} [Field k] [Finite k] (hQ : IsSquare (Nat.card k))
    (q : ℕ) (hq : 2 ≤ q) (hqQ : q ≤ Nat.card k)
    (a : ℝ) (ha : 2 / (Real.sqrt (Nat.card k : ℝ) - 1) < a) (ha1 : a < 1)
    (δ t : ℝ) (hδ : 1 - a < δ) (hδ' : δ < 1 - 1 / (q : ℝ))
    (ht : 0 < t) (ht' : t < 1 / (Nat.card k : ℝ)) (hΨ : Psi (Nat.card k) q a t δ < 0)
    (Fs : ℕ → FunctionFieldOver k) (hFs : IsAsympOptimal Fs)
    (P : ∀ i, Fin (numPlaces k (Fs i).carrier 1) → Place k (Fs i).carrier)
    (hP : ∀ i, Function.Injective (P i)) (hdeg : ∀ i j, (P i j).deg = 1)
    (hall : ∀ i, ∀ v : Place k (Fs i).carrier, v.deg = 1 → ∃ j, P i j = v)
    (G : ∀ i, Pic k (Fs i).carrier → Divisor k (Fs i).carrier)
    (hG : ∀ i, ∀ γ ∈ degClasses k (Fs i).carrier ⌊a * (numPlaces k (Fs i).carrier 1 : ℝ)⌋,
      (QuotientAddGroup.mk (G i γ) : Pic k (Fs i).carrier) = γ ∧ ∀ j, G i γ (P i j) = 0) :
    ∀ᶠ i in atTop,
      (∑ᶠ γ ∈ degClasses k (Fs i).carrier ⌊a * (numPlaces k (Fs i).carrier 1 : ℝ)⌋,
          truncWE q (goppaCode (P i) (G i γ)) ⌈δ * (numPlaces k (Fs i).carrier 1 : ℝ)⌉₊) /
        (classNumber k (Fs i).carrier : ℝ) ≤ 1 := by
  classical
  set Q := Nat.card k with hQdef
  have hQ1 : 1 < Q := Finite.one_lt_card
  have hQR : (1 : ℝ) < Q := by exact_mod_cast hQ1
  have hQ0 : (0 : ℝ) < Q := by linarith
  set s := Real.sqrt Q with hs
  have hs1 : 1 < s := by
    rw [hs, Real.lt_sqrt zero_le_one]
    simpa using hQR
  have hs10 : 0 < s - 1 := by linarith
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have ha0 : 0 < a := lt_trans (div_pos two_pos hs10) ha
  have haS : 2 < a * (s - 1) := (div_lt_iff₀ hs10).1 ha
  have hδ0 : 0 < δ := by linarith
  have hδ1 : δ < 1 := by
    have : (0 : ℝ) < 1 / q := by positivity
    linarith
  have htQ : t * Q < 1 := (lt_div_iff₀ hQ0).1 ht'
  have ht1 : t < 1 := by nlinarith
  set r : ℝ := ((q : ℝ) - 1) / ((Q : ℝ) - 1) with hr
  have hr0 : 0 < r := div_pos (by linarith) (by linarith)
  set c : ℝ := - Psi Q q a t δ with hc
  have hc0 : 0 < c := by linarith
  have h48 := BeatingGV42.lemma_4_8 Fs hFs
  have hg : Tendsto (fun i => (genusFF k (Fs i).carrier : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hFs.1
  have hNg := hFs.2
  rw [← hQdef, ← hs] at hNg
  have hg1 := hg.eventually_ge_atTop 1
  -- `a N > 2 g` and `N → ∞`
  have haN : ∀ᶠ i in atTop,
      2 * (genusFF k (Fs i).carrier : ℝ) < a * (numPlaces k (Fs i).carrier 1 : ℝ) := by
    filter_upwards [(hNg.const_mul a).eventually_const_lt haS, hg1] with i hi hgi
    rw [← mul_div_assoc, lt_div_iff₀ (by linarith)] at hi
    exact hi
  have hNtop : Tendsto (fun i => (numPlaces k (Fs i).carrier 1 : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hg.atTop_mul_const (inv_pos.2 ha0) |>.const_mul_atTop two_pos)
    filter_upwards [haN] with i hi
    rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ ha0, mul_comm (numPlaces k (Fs i).carrier 1 : ℝ)]
    exact hi.le
  have e1 : ∀ᶠ i in atTop, kappa Q - Real.log (classNumber k (Fs i).carrier : ℝ) /
      (numPlaces k (Fs i).carrier 1 : ℝ) < c / 3 := by
    have h := h48.1.const_sub (kappa Q)
    have e : kappa Q - (Real.log (Q : ℝ) / (Real.sqrt (Q : ℝ) - 1) -
        Real.log (1 - 1 / (Q : ℝ))) = 0 := by rw [kappa, sub_self]
    rw [e] at h
    exact h.eventually_lt_const (by linarith)
  have e2 : ∀ᶠ i in atTop, Real.log (zetaAt k (Fs i).carrier t) /
      (numPlaces k (Fs i).carrier 1 : ℝ) + Real.log (1 - t) < c / 3 := by
    have h := (h48.2 t ht ht').add_const (Real.log (1 - t))
    rw [neg_add_cancel] at h
    exact h.eventually_lt_const (by linarith)
  have e3 : ∀ᶠ i in atTop, ((Q : ℝ) - 1) * ((numPlaces k (Fs i).carrier 1 : ℝ) *
      Real.exp (-(c / 3 * (numPlaces k (Fs i).carrier 1 : ℝ)))) < 1 := by
    have h0 : Tendsto (fun x : ℝ => x * Real.exp (-(c / 3 * x))) atTop (𝓝 0) := by
      have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (c / 3) (by linarith)
      refine h.congr fun x => ?_
      rw [Real.rpow_one, neg_mul]
    have h := (h0.comp hNtop).const_mul ((Q : ℝ) - 1)
    rw [mul_zero] at h
    exact h.eventually_lt_const one_pos
  filter_upwards [haN, hg1, e1, e2, e3, hNtop.eventually_gt_atTop 0] with i hai hgi h1i h2i h3i hNi
  set F := (Fs i).carrier
  set N := numPlaces k F 1 with hN
  set g := genusFF k F with hgdef
  have hC : ConstantsAreBase k F := (Fs i).constantsAreBase
  obtain ⟨Z⟩ := exists_zdata k F hC
  have hh : (0 : ℝ) < classNumber k F := by exact_mod_cast classNumber_pos Z hQ1
  have hZpos := (zetaAt_pos Z hQ1 ht.le ht').1
  have haN0 : 0 ≤ a * (N : ℝ) := mul_nonneg ha0.le (Nat.cast_nonneg _)
  set m : ℕ := ⌊a * (N : ℝ)⌋₊ with hm
  have hmZ : ⌊a * (N : ℝ)⌋ = (m : ℤ) := by rw [hm]; exact (Int.natCast_floor_eq_floor haN0).symm
  have hmle : (m : ℝ) ≤ a * N := Nat.floor_le haN0
  have hm2g : 2 * g ≤ m := by
    rw [hm, Nat.le_floor_iff haN0]
    push_cast
    exact hai.le
  have hmN : m < N := by
    have : (m : ℝ) < N := lt_of_le_of_lt hmle (by nlinarith)
    exact_mod_cast this
  have hm2 : 2 * (g : ℤ) - 2 < m := by omega
  rw [hmZ]
  obtain ⟨hfin, hcard⟩ := degClasses_finite_card k F hC (m : ℤ)
  set S := degClasses k F (m : ℤ) with hS
  have hGS : ∀ γ ∈ S, (QuotientAddGroup.mk (G i γ) : Pic k F) = γ ∧ ∀ j, G i γ (P i j) = 0 := by
    intro γ hγ
    exact hG i γ (by rw [← hN, hmZ]; exact hγ)
  set d := ⌈δ * (N : ℝ)⌉₊ with hd
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, div_le_one hh]
  simp only [truncWE, ← hQdef, ← hr]
  rw [Finset.sum_comm]
  -- bound for each weight
  have hw : ∀ w ∈ Finset.Ico 1 d,
      ∑ γ ∈ hfin.toFinset, (weightDist (goppaCode (P i) (G i γ)) w : ℝ) * r ^ w ≤
        (classNumber k F : ℝ) * (((Q : ℝ) - 1) * Real.exp (-(c / 3 * (N : ℝ)))) := by
    intro w hw
    rw [Finset.mem_Ico] at hw
    obtain ⟨hw1, hwd⟩ := hw
    have hwδ : (w : ℝ) < δ * N := Nat.lt_ceil.1 hwd
    have hwN : w < N := by
      have : (w : ℝ) < N := lt_of_lt_of_le hwδ (by nlinarith)
      exact_mod_cast this
    have hRHS : 0 ≤ (classNumber k F : ℝ) * (((Q : ℝ) - 1) * Real.exp (-(c / 3 * (N : ℝ)))) :=
      mul_nonneg hh.le (mul_nonneg (by linarith) (Real.exp_pos _).le)
    rw [← Finset.sum_mul]
    by_cases hsmall : w + m < N
    · refine le_of_eq_of_le ?_ hRHS
      rw [Finset.sum_eq_zero, zero_mul]
      intro γ hγ
      rw [Set.Finite.mem_toFinset] at hγ
      obtain ⟨hmk, hsupp⟩ := hGS γ hγ
      have hdegG : Divisor.degree (G i γ) = (m : ℤ) := by
        obtain ⟨D, hD, hDγ⟩ := hγ
        rw [← hD]
        exact degree_eq_of_mk_eq k F _ _ (hmk.trans hDγ.symm)
      have gp := (BeatingGV42.goppa_params k F hC (P i) (hP i) (hdeg i) (G i γ) hsupp
        (by rw [hdegG, ← hgdef]; exact hm2) (by rw [hdegG]; exact_mod_cast hmN)).2.2
      have : IsEmpty {x : goppaCode (P i) (G i γ) // hammingNorm (x : Fin N → k) = w} := by
        refine ⟨fun ⟨x, hx⟩ => ?_⟩
        have hx0 : (x : Fin N → k) ≠ 0 := by
          intro h
          rw [h, hammingNorm_zero] at hx
          omega
        have := gp x x.2 hx0
        rw [hdegG, hx] at this
        have h1 : (w : ℤ) + (m : ℤ) < (N : ℤ) := by exact_mod_cast hsmall
        have h2 : ((numPlaces k (Fs i).carrier 1 : ℕ) : ℤ) = (N : ℤ) := rfl
        omega
      have h0 : weightDist (goppaCode (P i) (G i γ)) w = 0 := Nat.card_of_isEmpty
      rw [h0, Nat.cast_zero]
    · have h45 := BeatingGV42.corollary_4_5 k F hC (P i) (hP i) (hdeg i) m
        (by rw [← hgdef]; exact hm2) hmN (G i) hGS w hw1 hwN.le t ht (by rw [← hQdef]; exact ht')
      rw [← hS, finsum_mem_eq_finite_toFinset_sum _ hfin, div_le_iff₀ hh, ← hQdef] at h45
      refine le_trans (mul_le_mul_of_nonneg_right h45 (pow_nonneg hr0.le _)) ?_
      set x : ℝ := (w : ℝ) / N with hx
      have hNx : (N : ℝ) * x = w := by rw [hx]; field_simp
      have hxδ : x < δ := by rw [hx, div_lt_iff₀ hNi]; exact hwδ
      have hxa : 1 - a ≤ x := by
        rw [hx, le_div_iff₀ hNi]
        have : (N : ℝ) ≤ w + m := by exact_mod_cast (by omega : N ≤ w + m)
        nlinarith
      have hx0 : 0 < x := div_pos (by exact_mod_cast (by omega : 0 < w)) hNi
      have hx1 : x < 1 := hxδ.trans hδ1
      -- monotonicity of Psi
      have hmono : Psi Q q a t x ≤ -c := by
        have hb := gibbs_cross x δ hx0 hx1 hδ0 hδ1
        have hbr : 0 < Real.log (1 - δ) - Real.log δ - Real.log t + Real.log (1 - t)
            + Real.log r := by
          have h1δ : 0 < 1 - δ := by linarith
          have h1t : 0 < 1 - t := by linarith
          have hprod : 1 < (1 - δ) / δ * ((1 - t) / t) * r := by
            have hq1 : (0 : ℝ) < q - 1 := by linarith
            have hQ1' : (0 : ℝ) < Q - 1 := by linarith
            have hδq : δ * q < q - 1 := by
              have := mul_lt_mul_of_pos_right hδ' (by positivity : (0 : ℝ) < q)
              rwa [sub_mul, one_mul, one_div_mul_cancel (by positivity)] at this
            have A : δ < (1 - δ) * (q - 1) := by nlinarith
            have B : t * (Q - 1) < 1 - t := by nlinarith
            have AB : δ * (t * (Q - 1)) < (1 - δ) * (q - 1) * (1 - t) :=
              mul_lt_mul'' A B hδ0.le (mul_nonneg ht.le hQ1'.le)
            have e : (1 - δ) / δ * ((1 - t) / t) * r
                = (1 - δ) * (q - 1) * (1 - t) / (δ * (t * (Q - 1))) := by
              rw [hr]; field_simp
            rw [e, one_lt_div (mul_pos hδ0 (mul_pos ht hQ1'))]
            exact AB
          have := Real.log_pos hprod
          rw [Real.log_mul (mul_pos (div_pos h1δ hδ0) (div_pos h1t ht)).ne' hr0.ne',
            Real.log_mul (div_pos h1δ hδ0).ne' (div_pos h1t ht).ne',
            Real.log_div h1δ.ne' hδ0.ne', Real.log_div h1t.ne' ht.ne'] at this
          linarith
        have hmul := mul_nonpos_of_nonpos_of_nonneg (by linarith : x - δ ≤ 0) hbr.le
        have hPx : Psi Q q a t x ≤ Psi Q q a t δ := by
          unfold Psi
          rw [← hr]
          nlinarith
        linarith
      have hchoose := choose_le_exp N w (by omega) hwN
      rw [← hx] at hchoose
      have hQ1' : (0 : ℝ) < Q - 1 := by linarith
      have h1t : 0 < 1 - t := by linarith
      have hz : t ^ (-((m : ℤ) - N + w)) = Real.exp (-((m : ℝ) - N + w) * Real.log t) := by
        rw [← Real.rpow_intCast, Real.rpow_def_of_pos ht, mul_comm]
        push_cast
        ring_nf
      have hpw : ∀ y : ℝ, 0 < y → y ^ w = Real.exp (w * Real.log y) := by
        intro y hy
        rw [Real.exp_nat_mul, Real.exp_log hy]
      have hhe : (classNumber k F : ℝ) = Real.exp (Real.log (classNumber k F)) :=
        (Real.exp_log hh).symm
      have hZe : zetaAt k F t = Real.exp (Real.log (zetaAt k F t)) := (Real.exp_log hZpos).symm
      have key : (N : ℝ) * Real.binEntropy x - Real.log (classNumber k F) +
          Real.log (zetaAt k F t) + (-((m : ℝ) - N + w) * Real.log t) + w * Real.log (1 - t) +
          w * Real.log r ≤ -(c / 3 * (N : ℝ)) := by
        have hlt : Real.log t ≤ 0 := Real.log_nonpos ht.le ht1.le
        have hm' : (-((m : ℝ) - N + w) * Real.log t) ≤ -(a * N - N + w) * Real.log t := by
          have := mul_le_mul_of_nonpos_right (by linarith : (m : ℝ) - N + w ≤ a * N - N + w) hlt
          linarith
        have k1 : (N : ℝ) * kappa Q - Real.log (classNumber k F) ≤ c / 3 * N := by
          have := mul_le_mul_of_nonneg_left h1i.le hNi.le
          rw [mul_sub, mul_div_cancel₀ _ hNi.ne'] at this
          linarith
        have k2 : Real.log (zetaAt k F t) + N * Real.log (1 - t) ≤ c / 3 * N := by
          have := mul_le_mul_of_nonneg_left h2i.le hNi.le
          rw [mul_add, mul_div_cancel₀ _ hNi.ne'] at this
          linarith
        have k3 := mul_le_mul_of_nonneg_left hmono hNi.le
        have e : (N : ℝ) * Psi Q q a t x = N * Real.binEntropy x - (a * N + w - N) * Real.log t
            - (N - w) * Real.log (1 - t) - N * kappa Q + w * Real.log r := by
          unfold Psi
          rw [← hr, ← hNx]
          ring
        rw [e] at k3
        nlinarith
      calc ((Q : ℝ) - 1) / (classNumber k F : ℝ) * (N.choose w : ℝ) * zetaAt k F t *
              t ^ (-((m : ℤ) - N + w)) * (1 - t) ^ w * (classNumber k F : ℝ) * r ^ w
          = (classNumber k F : ℝ) * (((Q : ℝ) - 1) * ((N.choose w : ℝ) *
              ((classNumber k F : ℝ)⁻¹ * zetaAt k F t * t ^ (-((m : ℤ) - N + w)) *
                (1 - t) ^ w * r ^ w))) := by
            rw [div_eq_mul_inv]; ring
        _ ≤ (classNumber k F : ℝ) * (((Q : ℝ) - 1) * (Real.exp (N * Real.binEntropy x) *
              ((classNumber k F : ℝ)⁻¹ * zetaAt k F t * t ^ (-((m : ℤ) - N + w)) *
                (1 - t) ^ w * r ^ w))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hchoose ?_) hQ1'.le) hh.le
            have : 0 < t ^ (-((m : ℤ) - N + w)) := zpow_pos ht _
            have := pow_pos h1t w
            have := pow_pos hr0 w
            positivity
        _ ≤ (classNumber k F : ℝ) * (((Q : ℝ) - 1) * Real.exp (-(c / 3 * (N : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hQ1'.le) hh.le
            have einv : (classNumber k F : ℝ)⁻¹ =
                Real.exp (-Real.log (classNumber k F)) := by
              rw [Real.exp_neg, Real.exp_log hh]
            rw [einv, hz, hpw _ h1t, hpw _ hr0]
            conv_lhs => rw [hZe]
            simp only [← Real.exp_add]
            rw [Real.exp_le_exp]
            linarith
  refine le_trans (Finset.sum_le_sum hw) ?_
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hdN : d - 1 ≤ N := by
    have : d ≤ N := by
      rw [hd, Nat.ceil_le]
      nlinarith
    omega
  have hdN' : ((d - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hdN
  have hnn : 0 ≤ (classNumber k F : ℝ) * (((Q : ℝ) - 1) * Real.exp (-(c / 3 * (N : ℝ)))) :=
    mul_nonneg hh.le (mul_nonneg (by linarith) (Real.exp_pos _).le)
  refine le_trans (mul_le_mul_of_nonneg_right hdN' hnn) ?_
  have := mul_le_mul_of_nonneg_left h3i.le hh.le
  rw [mul_one] at this
  refine le_trans (le_of_eq ?_) this
  ring

end BeatingGV42
end

theorem solution : type_of% @BeatingGV42.chk_claim_4_10 := @BeatingGV42.chk_claim_4_10
