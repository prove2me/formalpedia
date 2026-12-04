-- Prove2me | solution 1 for BeatingGV42.lemma_4_8
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T12:15:30.984149+00:00
-- url     : https://prove2.me/submissions/d58a4b9c-16e9-4b2b-89fc-138a998c6311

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
import Definitions.hex_3a.hex_42.Def_BeatingGV42_IsAsympOptimal
import Theorems.hex_ec.hex_fd.Thm_BeatingGV42_theorem_4_7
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

lemma hasSum_log_Lval (hq : 1 < q) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / (q : ℝ)) :
    HasSum (fun n : ℕ => ((Npts k F n : ℝ) - (q : ℝ) ^ n - 1) * t ^ n / n)
      (Real.log (Lval Z t)) := by
  have hlt : ∀ i, ‖Z.α i * (t : ℂ)‖ < 1 := fun i =>
    (norm_root_mul Z hq i ht ht').1.trans_lt (norm_root_mul Z hq i ht ht').2
  have h1 : HasSum (fun n : ℕ => ∑ i : Fin (2 * g), ((Z.α i * (t : ℂ)) ^ n / n).re)
      (∑ i : Fin (2 * g), (-Complex.log (1 - Z.α i * (t : ℂ))).re) :=
    hasSum_sum fun i _ => Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log (hlt i))
  have e1 : Real.log (Lval Z t) = - ∑ i : Fin (2 * g), (-Complex.log (1 - Z.α i * (t : ℂ))).re := by
    have hn : Lval Z t = ∏ i, ‖1 - Z.α i * (t : ℂ)‖ := by
      rw [← norm_prod, ← Lval_prod, Complex.norm_real, Real.norm_of_nonneg
        (Lval_pos Z hq ht ht').le]
    rw [hn, Real.log_prod, ← Finset.sum_neg_distrib]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.neg_re, neg_neg, Complex.log_re]
    · intro i _ h
      rw [norm_eq_zero, sub_eq_zero] at h
      have := hlt i
      rw [← h, norm_one] at this
      exact lt_irrefl _ this
  rw [e1]
  refine h1.neg.congr_fun fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hN := Z.hN n hn
  have e2 : (∑ i : Fin (2 * g), (Z.α i * (t : ℂ)) ^ n / n)
      = ((-(((Npts k F n : ℝ) - (q : ℝ) ^ n - 1) * t ^ n / n) : ℝ) : ℂ) := by
    have e3 : (∑ i, Z.α i ^ n) = (q : ℂ) ^ n + 1 - (Npts k F n : ℂ) := by
      linear_combination hN
    simp only [mul_pow, ← Finset.sum_div, ← Finset.sum_mul, e3]
    push_cast
    ring
  rw [← Complex.re_sum, e2, Complex.ofReal_re, neg_neg]

include Z in
lemma abs_term_le (hq : 1 < q) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    |((Npts k F n : ℝ) - (q : ℝ) ^ n - 1) * t ^ n / n| ≤ 2 * g * (Real.sqrt q * t) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hN := Z.hN n hn
  have e : ((((Npts k F n : ℝ) - (q : ℝ) ^ n - 1) : ℝ) : ℂ) = - ∑ i, Z.α i ^ n := by
    push_cast
    linear_combination hN
  have h1 : |(Npts k F n : ℝ) - (q : ℝ) ^ n - 1| ≤ 2 * g * Real.sqrt q ^ n := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, e, norm_neg]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp [norm_pow, Z.hnorm]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg ht n), Nat.abs_cast]
  refine (div_le_self (by positivity) hn1).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg ht n)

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

lemma log_classNumber (hq : 1 < q) :
    Real.log (BeatingGV42.classNumber k F) =
      g * Real.log q + Real.log (Lval Z (1 / (q : ℝ))) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  rw [← Lval_one Z, Lval_fe Z hq, Real.log_mul (pow_pos hq0 _).ne'
    (Lval_pos Z hq (by positivity) le_rfl).ne', Real.log_pow]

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

open Filter Topology AlgebraicCurve


namespace BeatingGV42.Dev.BL

open BeatingGV42.Dev.BZ BeatingGV42.Dev.BP BeatingGV42.Dev.BT

section

variable {k : Type u} [Field k] [Finite k]

lemma one_lt_sqrt_card : 1 < Real.sqrt (Nat.card k) := by
  rw [Real.lt_sqrt zero_le_one]
  simpa using (by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card k) :
    (1 : ℝ) < Nat.card k)

lemma places_bound (F : Type*) [Field F] [Algebra k F] [IsCurveOver k F]
    [Algebra.EssFiniteType k F] (hC : ConstantsAreBase k F) (d : ℕ) (hd : 1 ≤ d)
    (hg : 1 ≤ genusFF k F) :
    (numPlaces k F d : ℝ) / genusFF k F ≤
      (1 + ∑ r ∈ Finset.Icc 1 d, (1 - (r : ℝ) / (d + 1)) *
          (Real.sqrt (Nat.card k) ^ r + (Real.sqrt (Nat.card k) ^ r)⁻¹)) *
        ((d + 1) * Real.sqrt (Nat.card k) ^ d) := by
  set s := Real.sqrt (Nat.card k) with hs
  have hs1 : 1 < s := one_lt_sqrt_card
  have hs0 : 0 < s := by linarith
  set C := ∑ r ∈ Finset.Icc 1 d, (1 - (r : ℝ) / (d + 1)) * (s ^ r + (s ^ r)⁻¹) with hC'
  have hC0 : 0 ≤ C := by
    refine Finset.sum_nonneg fun r hr => mul_nonneg ?_ (by positivity)
    rw [Finset.mem_Icc] at hr
    rw [sub_nonneg, div_le_one (by positivity)]
    exact_mod_cast (by omega : r ≤ d + 1)
  have h := dv_places k F hC d d 1 (by omega)
  rw [← hs, ← hC'] at h
  have hw : ∀ e ∈ Finset.Icc 1 d, 0 ≤ (e : ℝ) * (numPlaces k F e : ℝ) *
      (∑ j ∈ Finset.Icc 1 1, (1 - ((e * j : ℕ) : ℝ) / (d + 1)) / s ^ (e * j)) := by
    intro e he
    rw [Finset.mem_Icc] at he
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j hj => ?_)
    have hj1 : j = 1 := by simpa using hj
    subst hj1
    refine div_nonneg ?_ (by positivity)
    rw [sub_nonneg, div_le_one (by positivity)]
    exact_mod_cast (by omega : e * 1 ≤ d + 1)
  have h1 := (Finset.single_le_sum hw (Finset.mem_Icc.2 ⟨hd, le_rfl⟩)).trans h
  rw [Finset.Icc_self, Finset.sum_singleton, mul_one] at h1
  have e1 : (1 : ℝ) - (d : ℝ) / (d + 1) = 1 / (d + 1) := by
    field_simp
    ring
  rw [e1] at h1
  have hgR : (1 : ℝ) ≤ genusFF k F := by exact_mod_cast hg
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsd : 0 < s ^ d := pow_pos hs0 _
  have h2 : (numPlaces k F d : ℝ) ≤ ((genusFF k F : ℝ) + C) * ((d + 1) * s ^ d) := by
    have h3 : (numPlaces k F d : ℝ) / ((d + 1) * s ^ d) ≤ (genusFF k F : ℝ) + C := by
      refine le_trans ?_ h1
      have e2 : (d : ℝ) * (numPlaces k F d : ℝ) * (1 / (d + 1) / s ^ d)
          = d * ((numPlaces k F d : ℝ) / ((d + 1) * s ^ d)) := by
        field_simp
      rw [e2]
      exact le_mul_of_one_le_left (by positivity) hdR
    rwa [div_le_iff₀ (by positivity)] at h3
  rw [div_le_iff₀ (by linarith)]
  refine h2.trans ?_
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  nlinarith

variable (Fs : ℕ → FunctionFieldOver k)

lemma tendsto_places (hFs : IsAsympOptimal Fs) (r : ℕ) (hr : 2 ≤ r) :
    Tendsto (fun i => (numPlaces k (Fs i).carrier r : ℝ) / (genusFF k (Fs i).carrier : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨hg, h1⟩ := hFs
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 ((hg.comp hns).eventually_ge_atTop 1)
  set M : ℕ → ℝ := fun d => (1 + ∑ r ∈ Finset.Icc 1 d, (1 - (r : ℝ) / (d + 1)) *
          (Real.sqrt (Nat.card k) ^ r + (Real.sqrt (Nat.card k) ^ r)⁻¹)) *
        ((d + 1) * Real.sqrt (Nat.card k) ^ d) with hM
  set v : ℕ → ℕ → ℝ := fun n d =>
    if d = 0 then 0 else (numPlaces k (Fs (ns (n + N0))).carrier d : ℝ) /
      (genusFF k (Fs (ns (n + N0))).carrier : ℝ) with hv
  have hmem : ∀ n, v n ∈ Set.pi Set.univ (fun d => Set.Icc (0 : ℝ) (max (M d) 0)) := by
    intro n d _
    by_cases hd : d = 0
    · simp [hv, hd]
    simp only [hv, if_neg hd]
    refine ⟨by positivity, le_trans ?_ (le_max_left _ _)⟩
    exact places_bound _ (Fs _).constantsAreBase d (by omega) (hN0 _ (by omega))
  obtain ⟨z, hz, φ, hφ, hlim⟩ :=
    (isCompact_univ_pi fun d => isCompact_Icc (a := (0 : ℝ)) (b := max (M d) 0)).tendsto_subseq hmem
  have hidx : Tendsto (fun j => ns (φ j + N0)) atTop atTop :=
    hns.comp ((tendsto_add_atTop_nat N0).comp hφ.tendsto_atTop)
  have hcomp : ∀ d, 1 ≤ d → Tendsto (fun j =>
      (numPlaces k (Fs (ns (φ j + N0))).carrier d : ℝ) /
        (genusFF k (Fs (ns (φ j + N0))).carrier : ℝ)) atTop (𝓝 (z d)) := by
    intro d hd
    have := (tendsto_pi_nhds.1 hlim) d
    refine this.congr fun j => ?_
    simp only [Function.comp_apply, hv, if_neg (by omega : d ≠ 0)]
  have hex : IsAsympExact (fun j => Fs (ns (φ j + N0))) z := ⟨hg.comp hidx, hcomp⟩
  have hz1 : z 1 = Real.sqrt (Nat.card k) - 1 :=
    tendsto_nhds_unique (hcomp 1 le_rfl) (h1.comp hidx)
  have h47 := BeatingGV42.theorem_4_7 _ z hex r
  have hs1 : 1 < Real.sqrt (Nat.card k) := one_lt_sqrt_card (k := k)
  have hpow : ∀ d : ℕ, (Nat.card k : ℝ) ^ ((d : ℝ) / 2) = Real.sqrt (Nat.card k) ^ d := by
    intro d
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  simp only [hpow] at h47
  set s := Real.sqrt (Nat.card k) with hs
  have hz0 : ∀ d, 0 ≤ z d := fun d => (hz d (Set.mem_univ _)).1
  have hterm : ∀ d ∈ Finset.Icc 1 r, 0 ≤ (d : ℝ) * z d / (s ^ d - 1) := by
    intro d _
    have : 1 ≤ s ^ d := one_le_pow₀ hs1.le
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hz0 d)) (by linarith)
  have hsub : ({1, r} : Finset ℕ) ⊆ Finset.Icc 1 r := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  have h2 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun d hd _ => hterm d hd).trans h47
  rw [Finset.sum_pair (by omega : 1 ≠ r)] at h2
  have e1 : ((1 : ℕ) : ℝ) * z 1 / (s ^ 1 - 1) = 1 := by
    rw [hz1, Nat.cast_one, one_mul, pow_one, div_self (by linarith)]
  rw [e1] at h2
  have hsr : 1 < s ^ r := one_lt_pow₀ hs1 (by omega)
  have hzr : z r = 0 := by
    refine le_antisymm (not_lt.1 fun h => ?_) (hz0 r)
    have : 0 < (r : ℝ) * z r / (s ^ r - 1) :=
      div_pos (mul_pos (by exact_mod_cast (by omega : 0 < r)) h) (by linarith)
    linarith
  refine ⟨fun j => φ j + N0, ?_⟩
  have := hcomp r (by omega)
  rwa [hzr] at this

lemma tendsto_Npts (hFs : IsAsympOptimal Fs) (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (fun i => (Npts k (Fs i).carrier n : ℝ) / (genusFF k (Fs i).carrier : ℝ))
      atTop (𝓝 (Real.sqrt (Nat.card k) - 1)) := by
  have h : ∀ d ∈ n.divisors, Tendsto (fun i => (d : ℝ) *
      ((numPlaces k (Fs i).carrier d : ℝ) / (genusFF k (Fs i).carrier : ℝ))) atTop
      (𝓝 (if d = 1 then Real.sqrt (Nat.card k) - 1 else 0)) := by
    intro d hd
    split_ifs with h1
    · subst h1
      simpa using hFs.2
    · have := Nat.pos_of_mem_divisors hd
      have := (tendsto_places Fs hFs d (by omega)).const_mul (d : ℝ)
      rwa [mul_zero] at this
  have := tendsto_finsetSum _ h
  rw [Finset.sum_ite_eq' n.divisors 1 (fun _ => Real.sqrt (Nat.card k) - 1),
    if_pos (Nat.one_mem_divisors.2 (by omega))] at this
  refine this.congr fun i => ?_
  rw [Npts]
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun d _ => by ring

lemma genus_tendsto_real (hFs : IsAsympOptimal Fs) :
    Tendsto (fun i => (genusFF k (Fs i).carrier : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp hFs.1

/-- `ln L_i(t) / g_i → -(√Q - 1) ln (1 - t)`. -/
lemma tendsto_log_Lval (hFs : IsAsympOptimal Fs)
    (Z : ∀ i, ZData k (Fs i).carrier (genusFF k (Fs i).carrier) (Nat.card k))
    (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1 / (Nat.card k : ℝ)) :
    Tendsto (fun i => Real.log (Lval (Z i) t) / (genusFF k (Fs i).carrier : ℝ)) atTop
      (𝓝 (-(Real.sqrt (Nat.card k) - 1) * Real.log (1 - t))) := by
  have hq : 1 < Nat.card k := Finite.one_lt_card
  have hqR : (1 : ℝ) < Nat.card k := by exact_mod_cast hq
  set s := Real.sqrt (Nat.card k) with hs
  have hs1 : 1 < s := one_lt_sqrt_card
  have ht1 : t < 1 := ht'.trans_lt (by rw [div_lt_one (by linarith)]; exact hqR)
  have hst : s * t < 1 := by
    have h2 : s ^ 2 = Nat.card k := Real.sq_sqrt (by positivity)
    have h3 : s < Nat.card k := by nlinarith
    have h4 := (le_div_iff₀ (by linarith : (0 : ℝ) < Nat.card k)).1 ht'
    have := mul_lt_mul_of_pos_right h3 ht
    linarith
  have hsum : HasSum (fun n : ℕ => (s - 1) * (t ^ n / n)) (-(s - 1) * Real.log (1 - t)) := by
    have h1 := Real.hasSum_pow_div_log_of_abs_lt_one (x := t) (by rw [abs_of_pos ht]; exact ht1)
    have h2 : HasSum (fun n : ℕ => t ^ n / n) (-Real.log (1 - t)) := by
      rw [← hasSum_nat_add_iff' 1]
      simpa using h1
    have := h2.mul_left (s - 1)
    rwa [mul_neg, ← neg_mul] at this
  have hbound : Summable (fun n : ℕ => 2 * (s * t) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) hst).mul_left 2
  have hdom := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun i (n : ℕ) => ((Npts k (Fs i).carrier n : ℝ) - (Nat.card k : ℝ) ^ n - 1) * t ^ n / n /
      (genusFF k (Fs i).carrier : ℝ))
    (g := fun n : ℕ => (s - 1) * (t ^ n / n)) hbound (fun n => ?_) ?_
  · rw [hsum.tsum_eq] at hdom
    refine hdom.congr fun i => ?_
    rw [tsum_div_const, (hasSum_log_Lval (Z i) hq ht.le ht').tsum_eq]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hg := genus_tendsto_real Fs hFs
    have h1 := tendsto_Npts Fs hFs n hn
    have h2 : Tendsto (fun i => ((Nat.card k : ℝ) ^ n + 1) / (genusFF k (Fs i).carrier : ℝ))
        atTop (𝓝 0) := Tendsto.div_atTop tendsto_const_nhds hg
    have h3 := (h1.sub h2).mul_const (t ^ n / n)
    rw [← hs, sub_zero] at h3
    refine h3.congr fun i => ?_
    ring
  · filter_upwards [(genus_tendsto_real Fs hFs).eventually_ge_atTop 1] with i hi n
    have hg0 : (0 : ℝ) < genusFF k (Fs i).carrier := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hg0, div_le_iff₀ hg0]
    refine (abs_term_le (Z i) hq ht.le n).trans (le_of_eq ?_)
    rw [← hs]
    ring

end

end BeatingGV42.Dev.BL

namespace BeatingGV42

open BeatingGV42.Dev.BZ BeatingGV42.Dev.BP BeatingGV42.Dev.BL AlgebraicCurve

theorem chk_lemma_4_8 {k : Type u} [Field k] [Finite k] (Fs : ℕ → FunctionFieldOver k)
    (hFs : IsAsympOptimal Fs) :
    Tendsto (fun i => Real.log (classNumber k (Fs i).carrier : ℝ) /
        (numPlaces k (Fs i).carrier 1 : ℝ)) atTop
      (𝓝 (Real.log (Nat.card k : ℝ) / (Real.sqrt (Nat.card k : ℝ) - 1) -
        Real.log (1 - 1 / (Nat.card k : ℝ)))) ∧
    ∀ t : ℝ, 0 < t → t < 1 / (Nat.card k : ℝ) →
      Tendsto (fun i => Real.log (zetaAt k (Fs i).carrier t) / (numPlaces k (Fs i).carrier 1 : ℝ))
        atTop (𝓝 (-Real.log (1 - t))) := by
  have hq : 1 < Nat.card k := Finite.one_lt_card
  have hqR : (1 : ℝ) < Nat.card k := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < Nat.card k := by linarith
  have Z : ∀ i, ZData k (Fs i).carrier (genusFF k (Fs i).carrier) (Nat.card k) := fun i =>
    Classical.choice (exists_zdata k (Fs i).carrier (Fs i).constantsAreBase)
  have hs1 : 1 < Real.sqrt (Nat.card k) := one_lt_sqrt_card
  have hs0 : Real.sqrt (Nat.card k) - 1 ≠ 0 := by
    have : 0 < Real.sqrt (Nat.card k) - 1 := by linarith
    exact this.ne'
  have hg := genus_tendsto_real Fs hFs
  have hg1 := hg.eventually_ge_atTop 1
  constructor
  · have ht : (0 : ℝ) < 1 / (Nat.card k : ℝ) := by positivity
    have h1 := (tendsto_log_Lval Fs hFs Z _ ht le_rfl).const_add (Real.log (Nat.card k))
    have h2 := h1.div hFs.2 hs0
    have e : (Real.log (Nat.card k) + -(Real.sqrt (Nat.card k) - 1) *
          Real.log (1 - 1 / (Nat.card k : ℝ))) / (Real.sqrt (Nat.card k) - 1)
        = Real.log (Nat.card k : ℝ) / (Real.sqrt (Nat.card k : ℝ) - 1) -
          Real.log (1 - 1 / (Nat.card k : ℝ)) := by
      rw [add_div, neg_mul, neg_div, mul_div_cancel_left₀ _ hs0, ← sub_eq_add_neg]
    rw [e] at h2
    refine h2.congr' ?_
    filter_upwards [hg1] with i hi
    have hg0 : (genusFF k (Fs i).carrier : ℝ) ≠ 0 := by
      have : (0 : ℝ) < genusFF k (Fs i).carrier := by linarith
      exact this.ne'
    simp only [Pi.div_apply]
    rw [log_classNumber (Z i) hq]
    have e2 : Real.log (Nat.card k) + Real.log (Lval (Z i) (1 / (Nat.card k : ℝ))) /
          (genusFF k (Fs i).carrier : ℝ)
        = ((genusFF k (Fs i).carrier : ℝ) * Real.log (Nat.card k) +
            Real.log (Lval (Z i) (1 / (Nat.card k : ℝ)))) / (genusFF k (Fs i).carrier : ℝ) := by
      rw [add_div, mul_div_cancel_left₀ _ hg0]
    rw [e2, div_div_div_cancel_right₀ hg0]
  · intro t ht ht'
    have h1 := tendsto_log_Lval Fs hFs Z t ht ht'.le
    have h3 : Tendsto (fun i => (Real.log (1 - t) + Real.log (1 - (Nat.card k : ℝ) * t)) /
        (genusFF k (Fs i).carrier : ℝ)) atTop (𝓝 0) := Tendsto.div_atTop tendsto_const_nhds hg
    have h2 := (h1.sub h3).div hFs.2 hs0
    have e : (-(Real.sqrt (Nat.card k) - 1) * Real.log (1 - t) - 0) /
          (Real.sqrt (Nat.card k) - 1) = -Real.log (1 - t) := by
      rw [sub_zero, neg_mul, neg_div, mul_div_cancel_left₀ _ hs0]
    rw [e] at h2
    refine h2.congr' ?_
    filter_upwards [hg1] with i hi
    have hg0 : (genusFF k (Fs i).carrier : ℝ) ≠ 0 := by
      have : (0 : ℝ) < genusFF k (Fs i).carrier := by linarith
      exact this.ne'
    simp only [Pi.div_apply]
    rw [(zetaAt_pos (Z i) hq ht.le ht').2, ← sub_div, div_div_div_cancel_right₀ hg0]
    ring

end BeatingGV42
end

theorem solution : type_of% @BeatingGV42.chk_lemma_4_8 := @BeatingGV42.chk_lemma_4_8
