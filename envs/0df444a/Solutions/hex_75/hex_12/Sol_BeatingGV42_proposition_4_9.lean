-- Prove2me | solution 1 for BeatingGV42.proposition_4_9
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T12:15:51.20138+00:00
-- url     : https://prove2.me/submissions/bdba7064-487a-445a-b863-91a2099a6e31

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
import Definitions.hex_cc.hex_1e.Def_BeatingGV42_HasCodeFamily
import Definitions.hex_ef.hex_0c.Def_BeatingGV42_Psi
import Definitions.hex_4a.hex_aa.Def_BeatingGV42_rateR
import Theorems.hex_a1.hex_da.Thm_BeatingGV42_exists_asymp_optimal
import Theorems.hex_b9.hex_9e.Thm_BeatingGV42_claim_4_2
import Theorems.hex_56.hex_cf.Thm_BeatingGV42_claim_4_10
import Theorems.hex_06.hex_a2.Thm_BeatingGV42_lemma_4_1
import Theorems.hex_72.hex_9f.Thm_BeatingGV42_goppa_params
import Theorems.hex_2d.hex_b5.Thm_AlgebraicCurve_Place_finite_setOf_deg_eq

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

namespace BeatingGV42.Dev.BR

open BeatingGV42 BeatingGV42.Dev.BD

/-- Proposition 4.9 over a given finite field and a sequence satisfying the standing bounds for
every index. -/
lemma core {k : Type} [Field k] [Finite k] (hQsq : IsSquare (Nat.card k))
    (q : ℕ) (hq : 2 ≤ q) (hqQ : q ≤ Nat.card k)
    (a : ℝ) (ha : 2 / (Real.sqrt (Nat.card k : ℝ) - 1) < a) (ha1 : a < 1)
    (δ t : ℝ) (hδ : 1 - a < δ) (hδ' : δ < 1 - 1 / (q : ℝ))
    (ht : 0 < t) (ht' : t < 1 / (Nat.card k : ℝ)) (hΨ : Psi (Nat.card k) q a t δ < 0)
    (Fs : ℕ → FunctionFieldOver k) (hFs : IsAsympOptimal Fs)
    (hbig : ∀ i, 1 ≤ genusFF k (Fs i).carrier ∧
      2 * (genusFF k (Fs i).carrier : ℝ) < a * (numPlaces k (Fs i).carrier 1 : ℝ)) :
    HasCodeFamily q δ (rateR (Nat.card k) q a) := by
  classical
  set Q := Nat.card k with hQdef
  have hQ1 : 1 < Q := Finite.one_lt_card
  have hQR : (1 : ℝ) < Q := by exact_mod_cast hQ1
  set s := Real.sqrt Q with hs
  have hs1 : 1 < s := by
    rw [hs, Real.lt_sqrt zero_le_one]
    simpa using hQR
  have hs10 : 0 < s - 1 := by linarith
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlq : 0 < Real.log q := Real.log_pos (by linarith)
  have ha0 : 0 < a := lt_trans (div_pos two_pos hs10) ha
  have hδ0 : 0 < δ := by linarith
  have hδ1 : δ < 1 := by
    have : (0 : ℝ) < 1 / q := by positivity
    linarith
  -- basic facts for every index
  have hN0 : ∀ i, 0 < numPlaces k (Fs i).carrier 1 := by
    intro i
    obtain ⟨h1, h2⟩ := hbig i
    have h1' : (1 : ℝ) ≤ genusFF k (Fs i).carrier := by exact_mod_cast h1
    have : (0 : ℝ) < numPlaces k (Fs i).carrier 1 :=
      pos_of_mul_pos_right (by linarith) ha0.le
    exact_mod_cast this
  have hm : ∀ i, ∃ m : ℕ, ⌊a * (numPlaces k (Fs i).carrier 1 : ℝ)⌋ = (m : ℤ) ∧
      2 * (genusFF k (Fs i).carrier : ℤ) - 2 < m ∧ m < numPlaces k (Fs i).carrier 1 ∧
      (m : ℝ) ≤ a * (numPlaces k (Fs i).carrier 1 : ℝ) ∧
      a * (numPlaces k (Fs i).carrier 1 : ℝ) < m + 1 := by
    intro i
    have h0 : 0 ≤ a * (numPlaces k (Fs i).carrier 1 : ℝ) := mul_nonneg ha0.le (Nat.cast_nonneg _)
    have hle := Nat.floor_le h0
    have hNR : (0 : ℝ) < numPlaces k (Fs i).carrier 1 := by exact_mod_cast hN0 i
    refine ⟨⌊a * (numPlaces k (Fs i).carrier 1 : ℝ)⌋₊, (Int.natCast_floor_eq_floor h0).symm,
      ?_, ?_, hle, Nat.lt_floor_add_one _⟩
    · have : 2 * genusFF k (Fs i).carrier ≤ ⌊a * (numPlaces k (Fs i).carrier 1 : ℝ)⌋₊ := by
        rw [Nat.le_floor_iff h0]
        push_cast
        exact (hbig i).2.le
      omega
    · have : (⌊a * (numPlaces k (Fs i).carrier 1 : ℝ)⌋₊ : ℝ) < numPlaces k (Fs i).carrier 1 :=
        lt_of_le_of_lt hle (by nlinarith)
      exact_mod_cast this
  choose m hmfl hm2 hmN hmle hmgt using hm
  have hPex : ∀ i, ∃ P : Fin (numPlaces k (Fs i).carrier 1) → Place k (Fs i).carrier,
      Function.Injective P ∧ (∀ j, (P j).deg = 1) ∧
      ∀ v : Place k (Fs i).carrier, v.deg = 1 → ∃ j, P j = v := by
    intro i
    have : Finite {v : Place k (Fs i).carrier // v.deg = 1} :=
      (AlgebraicCurve.Place.finite_setOf_deg_eq k (Fs i).carrier 1).to_subtype
    let e : {v : Place k (Fs i).carrier // v.deg = 1} ≃ Fin (numPlaces k (Fs i).carrier 1) :=
      Finite.equivFin _
    refine ⟨fun j => (e.symm j).1, fun x y h => e.symm.injective (Subtype.ext h),
      fun j => (e.symm j).2, fun v hv => ⟨e ⟨v, hv⟩, ?_⟩⟩
    simp
  choose P hPinj hPdeg hPall using hPex
  have hGex : ∀ i, ∀ γ : Pic k (Fs i).carrier, ∃ G : Divisor k (Fs i).carrier,
      γ ∈ degClasses k (Fs i).carrier ⌊a * (numPlaces k (Fs i).carrier 1 : ℝ)⌋ →
        (QuotientAddGroup.mk G : Pic k (Fs i).carrier) = γ ∧ ∀ j, G (P i j) = 0 := by
    intro i γ
    by_cases h : γ ∈ degClasses k (Fs i).carrier ⌊a * (numPlaces k (Fs i).carrier 1 : ℝ)⌋
    · rw [hmfl i] at h
      obtain ⟨G, hG⟩ := BeatingGV42.claim_4_2 k (Fs i).carrier (Fs i).constantsAreBase (P i)
        (hPinj i) (hPdeg i) (m i) (hm2 i) (hmN i) γ h
      exact ⟨G, fun _ => hG⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose G hG using hGex
  have h410 := BeatingGV42.claim_4_10 hQsq q hq hqQ a ha ha1 δ t hδ hδ' ht ht' hΨ Fs hFs P
    hPinj hPdeg hPall G (fun i γ hγ => hG i γ hγ)
  obtain ⟨i1, hi1⟩ := eventually_atTop.1 h410
  -- the codes
  have hcode : ∀ i, i1 ≤ i → ∃ C : Finset (Fin (numPlaces k (Fs i).carrier 1) → Fin q),
      MinDistAtLeast C (δ * numPlaces k (Fs i).carrier 1) ∧
      (1 / 2 : ℝ) * (Q : ℝ) ^ ((m i : ℤ) + 1 - genusFF k (Fs i).carrier) *
        ((q : ℝ) / (Q : ℝ)) ^ (numPlaces k (Fs i).carrier 1) ≤ (C.card : ℝ) := by
    intro i hi
    have h := hi1 i hi
    have hC := (Fs i).constantsAreBase
    obtain ⟨hfin, hcard⟩ := degClasses_finite_card k (Fs i).carrier hC (m i : ℤ)
    obtain ⟨Z⟩ := BeatingGV42.Dev.BZ.exists_zdata k (Fs i).carrier hC
    have hh : 0 < classNumber k (Fs i).carrier := BeatingGV42.Dev.BP.classNumber_pos Z hQ1
    have hhR : (0 : ℝ) < classNumber k (Fs i).carrier := by exact_mod_cast hh
    rw [hmfl i, finsum_mem_eq_finite_toFinset_sum _ hfin, div_le_one hhR] at h
    have hcard' : hfin.toFinset.card = classNumber k (Fs i).carrier := by
      rw [← hcard, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
    have hne : hfin.toFinset.Nonempty := Finset.card_pos.1 (by rw [hcard']; exact hh)
    obtain ⟨γ, hγ, hW⟩ := Finset.exists_le_of_sum_le (s := hfin.toFinset)
      (f := fun γ => truncWE q (goppaCode (P i) (G i γ))
        ⌈δ * (numPlaces k (Fs i).carrier 1 : ℝ)⌉₊)
      (g := fun _ => (1 : ℝ)) hne (by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard']
        exact h)
    rw [Set.Finite.mem_toFinset] at hγ
    obtain ⟨hmk, hsupp⟩ := hG i γ (by rw [hmfl i]; exact hγ)
    have hdegG : Divisor.degree (G i γ) = (m i : ℤ) := by
      obtain ⟨D, hD, hDγ⟩ := hγ
      rw [← hD]
      exact degree_eq_of_mk_eq k _ _ _ (hmk.trans hDγ.symm)
    have gp := (BeatingGV42.goppa_params k (Fs i).carrier hC (P i) (hPinj i) (hPdeg i) (G i γ)
      hsupp (by rw [hdegG]; exact hm2 i) (by rw [hdegG]; exact_mod_cast hmN i)).2.1
    rw [hdegG] at gp
    have hNR : (0 : ℝ) < numPlaces k (Fs i).carrier 1 := by exact_mod_cast hN0 i
    have hd1 : 1 ≤ ⌈δ * (numPlaces k (Fs i).carrier 1 : ℝ)⌉₊ :=
      Nat.one_le_ceil_iff.2 (mul_pos hδ0 hNR)
    have hdN : ⌈δ * (numPlaces k (Fs i).carrier 1 : ℝ)⌉₊ ≤ numPlaces k (Fs i).carrier 1 + 1 := by
      refine le_trans (Nat.ceil_le.2 ?_) (Nat.le_succ _)
      nlinarith
    obtain ⟨C, hCd, hCc⟩ := BeatingGV42.lemma_4_1 q hq hqQ (goppaCode (P i) (G i γ))
      ⌈δ * (numPlaces k (Fs i).carrier 1 : ℝ)⌉₊ hd1 hdN hW
    refine ⟨C, fun x hx y hy hxy => (Nat.le_ceil _).trans (hCd x hx y hy hxy), ?_⟩
    have hsize : (Nat.card (goppaCode (P i) (G i γ)) : ℝ)
        = (Q : ℝ) ^ ((m i : ℤ) + 1 - genusFF k (Fs i).carrier) := by
      rw [Module.natCard_eq_pow_finrank (K := k), Nat.cast_pow, ← hQdef, ← gp, zpow_natCast]
    rw [hsize, ← hQdef] at hCc
    exact hCc
  have hcode' : ∀ j, ∃ C : Finset (Fin (numPlaces k (Fs (j + i1)).carrier 1) → Fin q),
      MinDistAtLeast C (δ * numPlaces k (Fs (j + i1)).carrier 1) ∧
      (1 / 2 : ℝ) * (Q : ℝ) ^ ((m (j + i1) : ℤ) + 1 - genusFF k (Fs (j + i1)).carrier) *
        ((q : ℝ) / (Q : ℝ)) ^ (numPlaces k (Fs (j + i1)).carrier 1) ≤ (C.card : ℝ) :=
    fun j => hcode (j + i1) (Nat.le_add_left _ _)
  choose C hCd hCc using hcode'
  -- limits
  have hg : Tendsto (fun i => (genusFF k (Fs i).carrier : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hFs.1
  have hNg := hFs.2
  rw [← hQdef, ← hs] at hNg
  have hNtopR : Tendsto (fun i => (numPlaces k (Fs i).carrier 1 : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop (Eventually.of_forall fun i => ?_)
      (hg.atTop_mul_const (inv_pos.2 ha0) |>.const_mul_atTop two_pos)
    show 2 * ((genusFF k (Fs i).carrier : ℝ) * a⁻¹) ≤ _
    rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ ha0,
      mul_comm (numPlaces k (Fs i).carrier 1 : ℝ)]
    exact (hbig i).2.le
  have hNtop : Tendsto (fun i => numPlaces k (Fs i).carrier 1) atTop atTop :=
    tendsto_natCast_atTop_iff.1 hNtopR
  have hinv : Tendsto (fun i => ((numPlaces k (Fs i).carrier 1 : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hNtopR
  have hgN : Tendsto (fun i => (genusFF k (Fs i).carrier : ℝ) / (numPlaces k (Fs i).carrier 1 : ℝ))
      atTop (𝓝 (s - 1)⁻¹) := (hNg.inv₀ hs10.ne').congr fun i => by rw [inv_div]
  have hmN' : Tendsto (fun i => (m i : ℝ) / (numPlaces k (Fs i).carrier 1 : ℝ)) atTop (𝓝 a) := by
    have h1 : Tendsto (fun i => a - ((numPlaces k (Fs i).carrier 1 : ℝ))⁻¹) atTop (𝓝 a) := by
      have := hinv.const_sub a
      rwa [sub_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun i => ?_)
      (fun i => ?_)
    · have hNR : (0 : ℝ) < numPlaces k (Fs i).carrier 1 := by exact_mod_cast hN0 i
      show a - _ ≤ _
      rw [le_div_iff₀ hNR, sub_mul, inv_mul_cancel₀ hNR.ne']
      linarith [hmgt i]
    · have hNR : (0 : ℝ) < numPlaces k (Fs i).carrier 1 := by exact_mod_cast hN0 i
      show _ ≤ a
      rw [div_le_iff₀ hNR]
      exact hmle i
  set L := Real.log Q / Real.log q with hL
  set b : ℕ → ℝ := fun i =>
    Real.logb q (1 / 2) * ((numPlaces k (Fs i).carrier 1 : ℝ))⁻¹ +
      ((m i : ℝ) / (numPlaces k (Fs i).carrier 1 : ℝ) + ((numPlaces k (Fs i).carrier 1 : ℝ))⁻¹ -
        (genusFF k (Fs i).carrier : ℝ) / (numPlaces k (Fs i).carrier 1 : ℝ)) * L + (1 - L) with hb
  have hblim : Tendsto b atTop (𝓝 (rateR Q q a)) := by
    have h := ((hinv.const_mul (Real.logb q (1 / 2))).add
      (((hmN'.add hinv).sub hgN).mul_const L)).add_const (1 - L)
    have e : Real.logb q (1 / 2) * 0 + (a + 0 - (s - 1)⁻¹) * L + (1 - L) = rateR Q q a := by
      rw [rateR, ← hs, hL]
      ring
    rwa [e] at h
  refine ⟨fun j => numPlaces k (Fs (j + i1)).carrier 1, C,
    hNtop.comp (tendsto_add_atTop_nat i1), hCd, fun ε hε => ?_⟩
  have hev := (hblim.comp (tendsto_add_atTop_nat i1)).eventually_const_lt
    (show rateR Q q a - ε < rateR Q q a by linarith)
  filter_upwards [hev] with j hj
  refine le_of_lt (lt_of_lt_of_le hj ?_)
  simp only [Function.comp_apply, hb]
  have hc := hCc j
  generalize ((C j).card : ℝ) = c at hc ⊢
  generalize j + i1 = i at hc ⊢
  have hNR : (0 : ℝ) < numPlaces k (Fs i).carrier 1 := by exact_mod_cast hN0 i
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have h1 : (0 : ℝ) < (Q : ℝ) ^ ((m i : ℤ) + 1 - genusFF k (Fs i).carrier) := zpow_pos hQ0 _
  have h2 : (0 : ℝ) < ((q : ℝ) / (Q : ℝ)) ^ (numPlaces k (Fs i).carrier 1) :=
    pow_pos (div_pos hq0 hQ0) _
  have h3 : (0 : ℝ) < 1 / 2 * (Q : ℝ) ^ ((m i : ℤ) + 1 - genusFF k (Fs i).carrier) :=
    mul_pos (by norm_num) h1
  have hmono := Real.logb_le_logb_of_le (by linarith : (1 : ℝ) < q) (mul_pos h3 h2) hc
  rw [le_div_iff₀ hNR]
  refine le_trans (le_of_eq ?_) hmono
  rw [Real.logb_mul h3.ne' h2.ne', Real.logb_mul (by norm_num) h1.ne']
  have e1 : Real.logb q ((Q : ℝ) ^ ((m i : ℤ) + 1 - genusFF k (Fs i).carrier))
      = ((m i : ℝ) + 1 - genusFF k (Fs i).carrier) * L := by
    rw [Real.logb, Real.log_zpow, hL]
    push_cast
    ring
  have e2 : Real.logb q (((q : ℝ) / (Q : ℝ)) ^ (numPlaces k (Fs i).carrier 1))
      = (numPlaces k (Fs i).carrier 1 : ℝ) * (1 - L) := by
    rw [Real.logb, Real.log_pow, Real.log_div hq0.ne' hQ0.ne', hL]
    field_simp
  rw [e1, e2]
  field_simp

end BeatingGV42.Dev.BR

namespace BeatingGV42

open Filter

theorem chk_proposition_4_9 (Q q : ℕ) (hQ : IsPrimePow Q) (hQsq : IsSquare Q) (hq : 2 ≤ q)
    (hqQ : q ≤ Q) (a : ℝ) (ha : 2 / (Real.sqrt Q - 1) < a) (ha1 : a < 1) (δ t : ℝ)
    (hδ : 1 - a < δ) (hδ' : δ < 1 - 1 / (q : ℝ)) (ht : 0 < t) (ht' : t < 1 / (Q : ℝ))
    (hΨ : Psi Q q a t δ < 0) :
    HasCodeFamily q δ (rateR Q q a) := by
  obtain ⟨p, n, hp, hn, hpn⟩ := (isPrimePow_nat_iff Q).1 hQ
  haveI : Fact p.Prime := ⟨hp⟩
  have hcard : Nat.card (GaloisField p n) = Q := by
    rw [GaloisField.card p n hn.ne', hpn]
  subst hcard
  obtain ⟨Fs, hFs⟩ := BeatingGV42.exists_asymp_optimal (GaloisField p n) hQsq
  have hQR : (1 : ℝ) < Nat.card (GaloisField p n) := by
    exact_mod_cast (Finite.one_lt_card : 1 < Nat.card (GaloisField p n))
  have hs10 : 0 < Real.sqrt (Nat.card (GaloisField p n)) - 1 := by
    have : 1 < Real.sqrt (Nat.card (GaloisField p n)) := by
      rw [Real.lt_sqrt zero_le_one]
      simpa using hQR
    linarith
  have ha0 : 0 < a := lt_trans (div_pos two_pos hs10) ha
  have haS : 2 < a * (Real.sqrt (Nat.card (GaloisField p n)) - 1) := (div_lt_iff₀ hs10).1 ha
  have hg : Tendsto (fun i => (AlgebraicCurve.genusFF (GaloisField p n) (Fs i).carrier : ℝ))
      atTop atTop := tendsto_natCast_atTop_atTop.comp hFs.1
  have hbig : ∀ᶠ i in atTop, 1 ≤ AlgebraicCurve.genusFF (GaloisField p n) (Fs i).carrier ∧
      2 * (AlgebraicCurve.genusFF (GaloisField p n) (Fs i).carrier : ℝ) <
        a * (numPlaces (GaloisField p n) (Fs i).carrier 1 : ℝ) := by
    filter_upwards [(hFs.2.const_mul a).eventually_const_lt haS, hFs.1.eventually_ge_atTop 1]
      with i hi hgi
    have : (0 : ℝ) < AlgebraicCurve.genusFF (GaloisField p n) (Fs i).carrier := by
      exact_mod_cast hgi
    rw [← mul_div_assoc, lt_div_iff₀ this] at hi
    exact ⟨hgi, hi⟩
  obtain ⟨i0, hi0⟩ := eventually_atTop.1 hbig
  exact BeatingGV42.Dev.BR.core hQsq q hq hqQ a ha ha1 δ t hδ hδ' ht ht' hΨ
    (fun i => Fs (i + i0))
    ⟨hFs.1.comp (tendsto_add_atTop_nat i0), hFs.2.comp (tendsto_add_atTop_nat i0)⟩
    (fun i => hi0 _ (Nat.le_add_left _ _))

end BeatingGV42
end

theorem solution : type_of% @BeatingGV42.chk_proposition_4_9 := @BeatingGV42.chk_proposition_4_9
