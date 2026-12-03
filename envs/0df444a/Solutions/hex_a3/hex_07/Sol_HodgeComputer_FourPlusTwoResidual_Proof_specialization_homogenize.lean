-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.specialization_homogenize
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T19:05:55.665747+00:00
-- url     : https://prove2.me/submissions/24cf9cf0-d1f5-49c1-93c4-36f5671c4603

import Definitions.hex_38.hex_52.Def_HodgeComputerFPT_Specialization_Part1

set_option autoImplicit false

noncomputable section

namespace FptSpecialization

open MvPolynomial HoldoutConstruction FptSuspension
open scoped BigOperators

/-! ### Part 3: Algebraic homogenization to degree 7 via skew-homogeneity -/

/-- A polynomial `q(u) ∈ (ℂ[z])[u]` is skew-homogeneous of weight `w` if its `u^n`-coefficient
is homogeneous of degree `w + n` in `z`. -/
def SkewHomogeneous (q : PolyS) (w : ℕ) : Prop :=
  ∀ n : ℕ, (q.coeff n).IsHomogeneous (w + n)

theorem skewHomogeneous_sub {p q : PolyS} {w : ℕ}
    (hp : SkewHomogeneous p w) (hq : SkewHomogeneous q w) :
    SkewHomogeneous (p - q) w := fun n => by
  rw [Polynomial.coeff_sub]
  exact (hp n).sub (hq n)

theorem skewHomogeneous_natCast_mul {q : PolyS} {w : ℕ} (k : ℕ)
    (hq : SkewHomogeneous q w) : SkewHomogeneous ((k : PolyS) * q) w := fun n => by
  have hk : (k : PolyS) = Polynomial.C (k : CorePoly) := by simp
  rw [hk, Polynomial.coeff_C_mul]
  have hck : (k : CorePoly) = MvPolynomial.C (k : ℂ) := (map_natCast MvPolynomial.C k).symm
  rw [hck]
  simpa using (MvPolynomial.isHomogeneous_C (Fin 4) (k : ℂ)).mul (hq n)

theorem skewHomogeneous_mul {p q : PolyS} {w₁ w₂ : ℕ}
    (hp : SkewHomogeneous p w₁) (hq : SkewHomogeneous q w₂) :
    SkewHomogeneous (p * q) (w₁ + w₂) := fun n => by
  rw [Polynomial.coeff_mul]
  apply MvPolynomial.IsHomogeneous.sum
  intro x hx
  have hsum : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
  have hmul := (hp x.1).mul (hq x.2)
  have hdeg : (w₁ + x.1) + (w₂ + x.2) = (w₁ + w₂) + n := by omega
  rwa [hdeg] at hmul

theorem skewHomogeneous_derivative {q : PolyS} {w : ℕ}
    (hq : SkewHomogeneous q w) : SkewHomogeneous q.derivative (w + 1) := fun n => by
  rw [Polynomial.coeff_derivative]
  have hdeg : w + (n + 1) = (w + 1) + n := by omega
  have h1 : (q.coeff (n + 1)).IsHomogeneous ((w + 1) + n) := hdeg ▸ hq (n + 1)
  have hck : ((n : CorePoly) + 1) = MvPolynomial.C ((n : ℂ) + 1) := by
    rw [map_add, map_natCast, map_one]
  rw [mul_comm, hck]
  simpa using (MvPolynomial.isHomogeneous_C (Fin 4) ((n : ℂ) + 1)).mul h1

/-- Scaling ring homomorphism `z_i ↦ u * z_i` from `CorePoly` to `PolyS = (ℂ[z])[u]`. -/
def scaleMap : CorePoly →+* PolyS :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X)

private theorem scaleMap_eval_one (p : CorePoly) : (scaleMap p).eval 1 = p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [scaleMap]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, show scaleMap (MvPolynomial.X j) = Polynomial.C (MvPolynomial.X j) * Polynomial.X by
      simp [scaleMap], Polynomial.eval_mul, hp]
    simp

theorem scaleMap_coeff (p : CorePoly) (n : ℕ) :
    (scaleMap p).coeff n = MvPolynomial.homogeneousComponent n p := by
  induction p using MvPolynomial.induction_on generalizing n with
  | C c =>
    rw [show scaleMap (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) by simp [scaleMap]]
    by_cases hn : n = 0
    · subst hn
      simp
    · simp only [Polynomial.coeff_C, hn, ↓reduceIte]
      apply MvPolynomial.ext; intro d
      rw [MvPolynomial.coeff_homogeneousComponent, show (0 : CorePoly).coeff d = 0 from rfl]
      by_cases hd : d.degree = n
      · have hd0 : d ≠ 0 := by intro h0; subst h0; simp at hd; exact hn hd.symm
        simp [hd, MvPolynomial.coeff_C, hd0.symm]
      · simp [hd]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, show scaleMap (MvPolynomial.X i) = Polynomial.C (MvPolynomial.X i) * Polynomial.X by
      simp [scaleMap], ← mul_assoc]
    cases n with
    | zero =>
      rw [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, mul_zero]
      apply MvPolynomial.ext; intro d
      rw [MvPolynomial.coeff_homogeneousComponent, show (0 : CorePoly).coeff d = 0 from rfl]
      by_cases hd : d.degree = 0
      · simp only [hd, ↓reduceIte]
        have hd0 : d = 0 := by
          ext j
          simp only [Finsupp.zero_apply]
          by_cases hj : j ∈ d.support
          · have hsum : ∑ i ∈ d.support, d i = 0 := hd
            have hle : d j ≤ ∑ i ∈ d.support, d i :=
              Finset.single_le_sum (f := fun k => d k) (fun _ _ => Nat.zero_le _) hj
            omega
          · exact Finsupp.notMem_support_iff.mp hj
        subst hd0
        simp [MvPolynomial.coeff_mul_X']
      · simp [hd]
    | succ m =>
      rw [Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, hp]
      apply MvPolynomial.ext; intro d
      rw [MvPolynomial.coeff_homogeneousComponent]
      by_cases hi : i ∈ d.support
      · have hle : Finsupp.single i 1 ≤ d :=
          Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
        have hd_eq : d = (d - Finsupp.single i 1) + Finsupp.single i 1 := (tsub_add_cancel_of_le hle).symm
        have hdeg : ((d - Finsupp.single i 1) + Finsupp.single i 1).degree =
            (d - Finsupp.single i 1).degree + 1 := by
          change ((d - Finsupp.single i 1) + Finsupp.single i 1).sum (fun _ k => k) =
            (d - Finsupp.single i 1).sum (fun _ k => k) + 1
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
            Finsupp.sum_single_index rfl]
        rw [hd_eq, MvPolynomial.coeff_mul_X, MvPolynomial.coeff_mul_X,
          MvPolynomial.coeff_homogeneousComponent]
        simp only [hdeg, Nat.add_right_cancel_iff]
      · have h0 : d i = 0 := Finsupp.notMem_support_iff.mp hi
        have hmul0 (q : CorePoly) : (q * MvPolynomial.X i).coeff d = 0 := by
          rw [MvPolynomial.coeff_mul_X']
          simp [h0]
        rw [hmul0, hmul0]
        split_ifs <;> rfl

theorem skewHomogeneous_scaleMap (p : CorePoly) : SkewHomogeneous (scaleMap p) 0 := fun n => by
  rw [scaleMap_coeff, zero_add]
  exact MvPolynomial.homogeneousComponent_isHomogeneous n p

theorem scaleMap_of_isHomogeneous {p : CorePoly} {k : ℕ} (hp : p.IsHomogeneous k) :
    scaleMap p = Polynomial.X ^ k * Polynomial.C p := by
  apply Polynomial.ext; intro n
  rw [scaleMap_coeff, Polynomial.coeff_X_pow_mul']
  by_cases hn : k ≤ n
  · simp only [hn, ↓reduceIte, Polynomial.coeff_C]
    by_cases heq : n - k = 0
    · have hnk : n = k := by omega
      subst hnk
      simp [MvPolynomial.homogeneousComponent_eq_self hp]
    · simp only [heq, ↓reduceIte]
      apply MvPolynomial.ext; intro d
      rw [MvPolynomial.coeff_homogeneousComponent, show (0 : CorePoly).coeff d = 0 from rfl]
      split_ifs with hd
      · by_contra hne
        have hdk := hp hne
        rw [Finsupp.degree_eq_weight_one] at hd
        have : n = k := hd.symm.trans hdk
        exact heq (by omega)
      · rfl
  · simp only [hn, ↓reduceIte]
    apply MvPolynomial.ext; intro d
    rw [MvPolynomial.coeff_homogeneousComponent, show (0 : CorePoly).coeff d = 0 from rfl]
    split_ifs with hd
    · by_contra hne
      have hdk := hp hne
      rw [Finsupp.degree_eq_weight_one] at hd
      have : n = k := hd.symm.trans hdk
      omega
    · rfl

theorem scaleMap_pderiv (i : Fin 4) (p : CorePoly) :
    polySpatialDeriv i (scaleMap p) = Polynomial.X * scaleMap (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hC : scaleMap (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by simp [scaleMap]
    rw [hC, pderiv_C, map_zero, mul_zero, polySpatialDeriv_C, pderiv_C, map_zero]
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add]
  | mul_X p j hp =>
    have hX : scaleMap (MvPolynomial.X j) = Polynomial.C (MvPolynomial.X j) * Polynomial.X := by
      simp [scaleMap]
    rw [scaleMap.map_mul, hX, (polySpatialDeriv i).leibniz, hp, pderiv_mul, map_add,
      scaleMap.map_mul, scaleMap.map_mul, hX]
    simp only [smul_eq_mul]
    have hdpX : polySpatialDeriv i (Polynomial.C (MvPolynomial.X j : CorePoly) * Polynomial.X) =
        Polynomial.X * scaleMap (pderiv i (MvPolynomial.X j : CorePoly)) := by
      rw [(polySpatialDeriv i).leibniz, polySpatialDeriv_X, polySpatialDeriv_C]
      simp only [smul_eq_mul, mul_zero, zero_add]
      by_cases h : j = i
      · subst h
        simp only [pderiv_X_self, map_one, mul_comm]
      · simp [pderiv_X_of_ne h]
    rw [hdpX]
    ring

/-- Polynomial numerator recursion for `∂_u^k(M / G_tilde) = P_k / G_tilde^(k + 1)`. -/
def homogRec (G_tilde M_u : PolyS) : ℕ → PolyS
  | 0 => M_u
  | k + 1 => G_tilde * (homogRec G_tilde M_u k).derivative -
      ((k + 1 : ℕ) : PolyS) * homogRec G_tilde M_u k * G_tilde.derivative

theorem skewHomogeneous_homogRec {G_tilde M_u : PolyS} {d : ℕ}
    (hG : SkewHomogeneous G_tilde d) (hM : SkewHomogeneous M_u 0) (k : ℕ) :
    SkewHomogeneous (homogRec G_tilde M_u k) (k * (d + 1)) := by
  induction k with
  | zero => simpa [homogRec] using hM
  | succ k ih =>
    unfold homogRec
    have h1 : SkewHomogeneous (G_tilde * (homogRec G_tilde M_u k).derivative) ((k + 1) * (d + 1)) := by
      have hm := skewHomogeneous_mul hG (skewHomogeneous_derivative ih)
      have hdeg : d + (k * (d + 1) + 1) = (k + 1) * (d + 1) := by ring
      rwa [hdeg] at hm
    have h2 : SkewHomogeneous (((k + 1 : ℕ) : PolyS) * homogRec G_tilde M_u k * G_tilde.derivative)
        ((k + 1) * (d + 1)) := by
      have hm := skewHomogeneous_mul (skewHomogeneous_natCast_mul (k + 1) ih)
        (skewHomogeneous_derivative hG)
      have hdeg : k * (d + 1) + (d + 1) = (k + 1) * (d + 1) := by ring
      rwa [hdeg] at hm
    exact skewHomogeneous_sub h1 h2

theorem iterate_ratTimeDeriv_div (G_tilde M_u : PolyS) (hGt_ne : G_tilde ≠ 0) (k : ℕ) :
    ratTimeDeriv^[k] (algebraMap PolyS RatS M_u / algebraMap PolyS RatS G_tilde) =
      algebraMap PolyS RatS (homogRec G_tilde M_u k) / algebraMap PolyS RatS (G_tilde ^ (k + 1)) := by
  have hGt_rat : algebraMap PolyS RatS G_tilde ≠ 0 := fun h =>
    hGt_ne (IsFractionRing.injective PolyS RatS (by simpa using h))
  induction k with
  | zero => simp [homogRec]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih,
      fieldDeriv_div ratTimeDeriv _ _ (by rw [map_pow]; exact pow_ne_zero (k + 1) hGt_rat),
      ratTimeDeriv_algebraMap, ratTimeDeriv_algebraMap]
    simp only [Polynomial.derivative_pow, homogRec, map_sub, map_mul, map_pow, map_natCast]
    exact homogRec_step_field (algebraMap PolyS RatS G_tilde)
      (algebraMap PolyS RatS G_tilde.derivative)
      (algebraMap PolyS RatS (homogRec G_tilde M_u k))
      (algebraMap PolyS RatS (homogRec G_tilde M_u k).derivative) k hGt_rat

/-- Algebraic homogenization of any rational core solution for `(H0, A)` (both homogeneous of
degree 6, `H0 ≠ 0`) to a homogeneous degree-7 polynomial core certificate `(G_hom, M_hom)`. -/
theorem homogenize_core_pde {H0 A : CorePoly}
    (hH0_ne : H0 ≠ 0) (hH0_hom : H0.IsHomogeneous 6) (hA_hom : A.IsHomogeneous 6)
    {G0 : CorePoly} {M0 : Fin 4 → CorePoly} (hG0_ne : G0 ≠ 0)
    (hPDE : 3 * H0 * (G0 * HodgeTestbed.divergence M0 - HodgeTestbed.directional G0 M0) -
            5 * G0 * HodgeTestbed.directional H0 M0 = 3 * H0 * G0 ^ 2 * A) :
    ∃ (k : ℕ) (G_hom : CorePoly) (M_hom : Fin 4 → CorePoly),
      G_hom ≠ 0 ∧ G_hom.IsHomogeneous k ∧ (∀ r, (M_hom r).IsHomogeneous (k + 7)) ∧
      3 * H0 * (G_hom * HodgeTestbed.divergence M_hom - HodgeTestbed.directional G_hom M_hom) -
        5 * G_hom * HodgeTestbed.directional H0 M_hom = 3 * H0 * G_hom ^ 2 * A := by
  let G_u : PolyS := scaleMap G0
  let M_u : Fin 4 → PolyS := fun i => scaleMap (M0 i)
  have hGu_ne : G_u ≠ 0 := by
    intro h0
    have hev := scaleMap_eval_one G0
    rw [show scaleMap G0 = G_u from rfl, h0, Polynomial.eval_zero] at hev
    exact hG0_ne hev.symm
  let d : ℕ := G_u.natTrailingDegree
  have hdvd : Polynomial.X ^ d ∣ G_u :=
    Polynomial.X_pow_dvd_iff.mpr fun j hj => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hj
  obtain ⟨G_tilde, hGu_eq⟩ := hdvd
  have hGt0_ne : G_tilde.coeff 0 ≠ 0 := by
    have hm : G_u.coeff d ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hGu_ne
    have hc : (Polynomial.X ^ d * G_tilde).coeff d = G_tilde.coeff 0 := by
      simpa using Polynomial.coeff_X_pow_mul G_tilde d 0
    rwa [hGu_eq, hc] at hm
  have hGt_ne : G_tilde ≠ 0 := fun h => hGt0_ne (by simp [h])
  have hGt_skew : SkewHomogeneous G_tilde d := fun n => by
    have hc : G_tilde.coeff n = G_u.coeff (d + n) := by
      rw [hGu_eq, add_comm d n, Polynomial.coeff_X_pow_mul]
    rw [hc]
    simpa [G_u] using skewHomogeneous_scaleMap G0 (d + n)
  -- Apply scaleMap to hPDE and cancel u^(d + 6) after multiplying by u.
  have hPDE_u : 3 * Polynomial.C H0 * (G_tilde * (∑ i : Fin 4, polySpatialDeriv i (M_u i)) -
        (∑ i : Fin 4, polySpatialDeriv i G_tilde * M_u i)) -
      5 * G_tilde * (∑ i : Fin 4, polySpatialDeriv i (Polynomial.C H0) * M_u i) =
      3 * Polynomial.C H0 * G_tilde ^ 2 * (Polynomial.X ^ (d + 7) * Polynomial.C A) := by
    have hs := congrArg scaleMap hPDE
    simp only [HodgeTestbed.divergence, HodgeTestbed.directional, map_sub, map_mul, map_pow,
      map_sum, map_ofNat] at hs
    have hscH : scaleMap H0 = Polynomial.X ^ 6 * Polynomial.C H0 := scaleMap_of_isHomogeneous hH0_hom
    have hscA : scaleMap A = Polynomial.X ^ 6 * Polynomial.C A := scaleMap_of_isHomogeneous hA_hom
    have hdp_H (i : Fin 4) :
        Polynomial.X ^ 6 * polySpatialDeriv i (Polynomial.C H0) =
          Polynomial.X * scaleMap (pderiv i H0) := by
      rw [← scaleMap_pderiv i H0, hscH, (polySpatialDeriv i).leibniz, polySpatialDeriv_X_pow i 6]
      simp only [smul_eq_mul, mul_zero, add_zero]
    have hdp_Gt (i : Fin 4) :
        Polynomial.X ^ d * polySpatialDeriv i G_tilde = Polynomial.X * scaleMap (pderiv i G0) := by
      rw [← scaleMap_pderiv i G0, show scaleMap G0 = G_u from rfl, hGu_eq,
        (polySpatialDeriv i).leibniz, polySpatialDeriv_X_pow i d]
      simp only [smul_eq_mul, mul_zero, add_zero]
    have hdp_M (i : Fin 4) :
        polySpatialDeriv i (M_u i) = Polynomial.X * scaleMap (pderiv i (M0 i)) :=
      scaleMap_pderiv i (M0 i)
    have hsX : Polynomial.X * (3 * scaleMap H0 * (G_u * (∑ i : Fin 4, scaleMap (pderiv i (M0 i))) -
          (∑ i : Fin 4, scaleMap (pderiv i G0) * M_u i)) -
        5 * G_u * (∑ i : Fin 4, scaleMap (pderiv i H0) * M_u i)) =
        Polynomial.X * (3 * scaleMap H0 * G_u ^ 2 * scaleMap A) := congrArg (Polynomial.X * ·) hs
    have hsum1 : Polynomial.X * (∑ i : Fin 4, scaleMap (pderiv i (M0 i))) =
        ∑ i : Fin 4, polySpatialDeriv i (M_u i) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; exact (hdp_M i).symm
    have hsum2 : Polynomial.X * (∑ i : Fin 4, scaleMap (pderiv i G0) * M_u i) =
        Polynomial.X ^ d * (∑ i : Fin 4, polySpatialDeriv i G_tilde * M_u i) := by
      rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
      rw [← mul_assoc, ← hdp_Gt i]; ring
    have hsum3 : Polynomial.X * (∑ i : Fin 4, scaleMap (pderiv i H0) * M_u i) =
        Polynomial.X ^ 6 * (∑ i : Fin 4, polySpatialDeriv i (Polynomial.C H0) * M_u i) := by
      rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
      rw [← mul_assoc, ← hdp_H i]; ring
    apply mul_left_cancel₀ (pow_ne_zero (d + 6) (Polynomial.X_ne_zero : (Polynomial.X : PolyS) ≠ 0))
    have hrew_lhs : Polynomial.X * (3 * scaleMap H0 * (G_u * (∑ i : Fin 4, scaleMap (pderiv i (M0 i))) -
          (∑ i : Fin 4, scaleMap (pderiv i G0) * M_u i)) -
        5 * G_u * (∑ i : Fin 4, scaleMap (pderiv i H0) * M_u i)) =
        Polynomial.X ^ (d + 6) * (3 * Polynomial.C H0 * (G_tilde * (∑ i : Fin 4, polySpatialDeriv i (M_u i)) -
          (∑ i : Fin 4, polySpatialDeriv i G_tilde * M_u i)) -
        5 * G_tilde * (∑ i : Fin 4, polySpatialDeriv i (Polynomial.C H0) * M_u i)) := by
      have hsub2 : Polynomial.X * (3 * scaleMap H0 * (G_u * (∑ i : Fin 4, scaleMap (pderiv i (M0 i))) -
            (∑ i : Fin 4, scaleMap (pderiv i G0) * M_u i)) -
          5 * G_u * (∑ i : Fin 4, scaleMap (pderiv i H0) * M_u i)) =
          3 * scaleMap H0 * (G_u * (Polynomial.X * (∑ i : Fin 4, scaleMap (pderiv i (M0 i)))) -
            Polynomial.X * (∑ i : Fin 4, scaleMap (pderiv i G0) * M_u i)) -
          5 * G_u * (Polynomial.X * (∑ i : Fin 4, scaleMap (pderiv i H0) * M_u i)) := by ring
      rw [hsub2, hsum1, hsum2, hsum3, hscH, hGu_eq, pow_add]
      ring
    have hrew_rhs : Polynomial.X * (3 * scaleMap H0 * G_u ^ 2 * scaleMap A) =
        Polynomial.X ^ (d + 6) * (3 * Polynomial.C H0 * G_tilde ^ 2 *
          (Polynomial.X ^ (d + 7) * Polynomial.C A)) := by
      rw [hscH, hscA, hGu_eq]
      have hexp : (Polynomial.X : PolyS) * Polynomial.X ^ 6 * (Polynomial.X ^ d) ^ 2 * Polynomial.X ^ 6 =
          Polynomial.X ^ (d + 6) * Polynomial.X ^ (d + 7) := by
        rw [← pow_mul, ← pow_succ', ← pow_add, ← pow_add, ← pow_add]
        congr 1; omega
      linear_combination (3 * Polynomial.C H0 * G_tilde ^ 2 * Polynomial.C A) * hexp
    rw [← hrew_lhs, ← hrew_rhs]
    exact hsX
  have hH0_rat : algebraMap PolyS RatS (Polynomial.C H0) ≠ 0 := fun h =>
    hH0_ne (Polynomial.C_injective (IsFractionRing.injective PolyS RatS (by simpa using h)))
  have hGt_rat := algebraMap_polyS_ne_zero hGt0_ne
  let W_u : Fin 4 → RatS := fun i => algebraMap PolyS RatS (M_u i) / algebraMap PolyS RatS G_tilde
  have hDH_Wu : twistedDivS (algebraMap PolyS RatS (Polynomial.C H0)) W_u =
      algebraMap PolyS RatS (Polynomial.X ^ (d + 7) * Polynomial.C A) := by
    unfold twistedDivS
    have hdiv_i (i : Fin 4) : ratSpatialDeriv i (W_u i) =
        (algebraMap PolyS RatS (polySpatialDeriv i (M_u i)) * algebraMap PolyS RatS G_tilde -
          algebraMap PolyS RatS (M_u i) * algebraMap PolyS RatS (polySpatialDeriv i G_tilde)) /
          algebraMap PolyS RatS G_tilde ^ 2 := by
      rw [fieldDeriv_div (ratSpatialDeriv i) _ _ hGt_rat,
        ratSpatialDeriv_algebraMap, ratSpatialDeriv_algebraMap]
    simp only [hdiv_i]
    simp only [ratSpatialDeriv_algebraMap, W_u]
    have hsum1 :
        (∑ i : Fin 4,
          (algebraMap PolyS RatS (polySpatialDeriv i (M_u i)) * algebraMap PolyS RatS G_tilde -
            algebraMap PolyS RatS (M_u i) * algebraMap PolyS RatS (polySpatialDeriv i G_tilde)) /
            algebraMap PolyS RatS G_tilde ^ 2) =
        algebraMap PolyS RatS (G_tilde * (∑ i : Fin 4, polySpatialDeriv i (M_u i)) -
            (∑ i : Fin 4, polySpatialDeriv i G_tilde * M_u i)) /
          algebraMap PolyS RatS G_tilde ^ 2 := by
      rw [← Finset.sum_div]; congr 1
      simp only [map_sub, map_mul, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    have hsum2 :
        (∑ i : Fin 4, algebraMap PolyS RatS (M_u i) / algebraMap PolyS RatS G_tilde *
            algebraMap PolyS RatS (polySpatialDeriv i (Polynomial.C H0))) =
        algebraMap PolyS RatS (∑ i : Fin 4, polySpatialDeriv i (Polynomial.C H0) * M_u i) /
          algebraMap PolyS RatS G_tilde := by
      have ht (i : Fin 4) : algebraMap PolyS RatS (M_u i) / algebraMap PolyS RatS G_tilde *
          algebraMap PolyS RatS (polySpatialDeriv i (Polynomial.C H0)) =
          algebraMap PolyS RatS (polySpatialDeriv i (Polynomial.C H0) * M_u i) /
            algebraMap PolyS RatS G_tilde := by
        rw [div_mul_eq_mul_div, ← map_mul, mul_comm (M_u i)]
      simp only [ht, ← Finset.sum_div, map_sum]
    rw [hsum1, hsum2]
    have hc : 3 * algebraMap PolyS RatS (Polynomial.C H0) *
          algebraMap PolyS RatS (G_tilde * (∑ i : Fin 4, polySpatialDeriv i (M_u i)) -
            (∑ i : Fin 4, polySpatialDeriv i G_tilde * M_u i)) -
        5 * algebraMap PolyS RatS G_tilde *
          algebraMap PolyS RatS (∑ i : Fin 4, polySpatialDeriv i (Polynomial.C H0) * M_u i) =
        3 * algebraMap PolyS RatS (Polynomial.C H0) * algebraMap PolyS RatS G_tilde ^ 2 *
          algebraMap PolyS RatS (Polynomial.X ^ (d + 7) * Polynomial.C A) := by
      have h0 := congrArg (algebraMap PolyS RatS) hPDE_u
      simpa only [map_sub, map_mul, map_pow, map_ofNat] using h0
    exact twisted_div_of_cleared_field _ _ _ _ _ hH0_rat hGt_rat three_ne_zero_ratS hc
  have hnab_eq : twistedNablaS (algebraMap PolyS RatS (Polynomial.C H0)) = ratTimeDeriv := by
    funext x
    unfold twistedNablaS
    rw [ratTimeDeriv_algebraMap, Polynomial.derivative_C, map_zero, zero_div, mul_zero, zero_mul, sub_zero]
  have hiter_rhs (n : ℕ) :
      ratTimeDeriv^[n] (algebraMap PolyS RatS (Polynomial.X ^ n * Polynomial.C A)) =
        (n.factorial : RatS) * algebraMap PolyS RatS (Polynomial.C A) := by
    have hgen : ∀ k ≤ n,
        ratTimeDeriv^[k] (algebraMap PolyS RatS (Polynomial.X ^ n * Polynomial.C A)) =
          (n.descFactorial k : RatS) * algebraMap PolyS RatS (Polynomial.X ^ (n - k) * Polynomial.C A) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hk), ratTimeDeriv.leibniz]
        have hd_const : ratTimeDeriv (n.descFactorial k : RatS) = 0 :=
          deriv_natCast_zero ratTimeDeriv (n.descFactorial k)
        rw [hd_const, ratTimeDeriv_algebraMap, Polynomial.derivative_mul, Polynomial.derivative_X_pow,
          Polynomial.derivative_C, mul_zero, add_zero]
        simp only [smul_eq_mul, mul_zero, add_zero, map_mul, map_natCast, map_pow]
        have hsub : n - k - 1 = n - (k + 1) := by omega
        have hdesc : (n.descFactorial (k + 1) : RatS) =
            (n.descFactorial k : RatS) * ((n - k : ℕ) : RatS) := by
          rw [Nat.descFactorial_succ]; push_cast; ring
        rw [hsub, hdesc]; ring
    simpa [Nat.descFactorial_self] using hgen n (le_refl n)
  let N_rec : Fin 4 → PolyS := fun i => homogRec G_tilde (M_u i) (d + 7)
  let G_pow : PolyS := G_tilde ^ (d + 8)
  have hGpow_ne : G_pow ≠ 0 := pow_ne_zero (d + 8) hGt_ne
  have hDH_rec : twistedDivS (algebraMap PolyS RatS (Polynomial.C H0))
      (fun i => algebraMap PolyS RatS (N_rec i) / algebraMap PolyS RatS G_pow) =
      (((d + 7).factorial : ℕ) : RatS) * algebraMap PolyS RatS (Polynomial.C A) := by
    have hcomm := twistedDivS_iterate_twistedNablaS
      (algebraMap PolyS RatS (Polynomial.C H0)) hH0_rat (d + 7) W_u
    rw [hnab_eq, hDH_Wu, hiter_rhs (d + 7)] at hcomm
    rw [← hcomm]
    congr 1
    funext i
    exact (iterate_ratTimeDeriv_div G_tilde (M_u i) hGt_ne (d + 7)).symm
  have hPDE_rec :
      3 * Polynomial.C H0 * (G_pow * (∑ i : Fin 4, polySpatialDeriv i (N_rec i)) -
        (∑ i : Fin 4, polySpatialDeriv i G_pow * N_rec i)) -
      5 * G_pow * (∑ i : Fin 4, polySpatialDeriv i (Polynomial.C H0) * N_rec i) =
      3 * Polynomial.C H0 * G_pow ^ 2 * (((d + 7).factorial : PolyS) * Polynomial.C A) := by
    apply IsFractionRing.injective PolyS RatS
    have hGp_rat : algebraMap PolyS RatS G_pow ≠ 0 := fun h =>
      hGpow_ne (IsFractionRing.injective PolyS RatS (by simpa using h))
    unfold twistedDivS at hDH_rec
    have hdiv_i (i : Fin 4) :
        ratSpatialDeriv i (algebraMap PolyS RatS (N_rec i) / algebraMap PolyS RatS G_pow) =
        (algebraMap PolyS RatS (polySpatialDeriv i (N_rec i)) * algebraMap PolyS RatS G_pow -
          algebraMap PolyS RatS (N_rec i) * algebraMap PolyS RatS (polySpatialDeriv i G_pow)) /
          algebraMap PolyS RatS G_pow ^ 2 := by
      rw [fieldDeriv_div (ratSpatialDeriv i) _ _ hGp_rat,
        ratSpatialDeriv_algebraMap, ratSpatialDeriv_algebraMap]
    simp only [hdiv_i] at hDH_rec
    simp only [ratSpatialDeriv_algebraMap] at hDH_rec
    have hsum1 :
        (∑ i : Fin 4,
          (algebraMap PolyS RatS (polySpatialDeriv i (N_rec i)) * algebraMap PolyS RatS G_pow -
            algebraMap PolyS RatS (N_rec i) * algebraMap PolyS RatS (polySpatialDeriv i G_pow)) /
            algebraMap PolyS RatS G_pow ^ 2) =
        algebraMap PolyS RatS (G_pow * (∑ i : Fin 4, polySpatialDeriv i (N_rec i)) -
            (∑ i : Fin 4, polySpatialDeriv i G_pow * N_rec i)) /
          algebraMap PolyS RatS G_pow ^ 2 := by
      rw [← Finset.sum_div]; congr 1
      simp only [map_sub, map_mul, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    have hsum2 :
        (∑ i : Fin 4, algebraMap PolyS RatS (N_rec i) / algebraMap PolyS RatS G_pow *
            algebraMap PolyS RatS (polySpatialDeriv i (Polynomial.C H0))) =
        algebraMap PolyS RatS (∑ i : Fin 4, polySpatialDeriv i (Polynomial.C H0) * N_rec i) /
          algebraMap PolyS RatS G_pow := by
      have ht (i : Fin 4) : algebraMap PolyS RatS (N_rec i) / algebraMap PolyS RatS G_pow *
          algebraMap PolyS RatS (polySpatialDeriv i (Polynomial.C H0)) =
          algebraMap PolyS RatS (polySpatialDeriv i (Polynomial.C H0) * N_rec i) /
            algebraMap PolyS RatS G_pow := by
        rw [div_mul_eq_mul_div, ← map_mul, mul_comm (N_rec i)]
      simp only [ht, ← Finset.sum_div, map_sum]
    rw [hsum1, hsum2] at hDH_rec
    have hgoal := clear_twisted_div_field _ _ _ _ _ hH0_rat hGp_rat three_ne_zero_ratS hDH_rec
    simpa only [map_sub, map_mul, map_pow, map_ofNat, map_natCast] using hgoal
  let fac : ℂ := ((d + 7).factorial : ℂ)
  have hfac_ne : fac ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d + 7))
  let G_hom : CorePoly := G_tilde.coeff 0 ^ (d + 8)
  let M_hom : Fin 4 → CorePoly := fun i => MvPolynomial.C fac⁻¹ * (N_rec i).coeff 0
  refine ⟨d * (d + 8), G_hom, M_hom, pow_ne_zero (d + 8) hGt0_ne, ?_, ?_, ?_⟩
  · have hGt0_hom : (G_tilde.coeff 0).IsHomogeneous d := by simpa using hGt_skew 0
    simpa [G_hom, Nat.mul_comm] using hGt0_hom.pow (d + 8)
  · intro r
    have hNr : ((N_rec r).coeff 0).IsHomogeneous ((d + 7) * (d + 1)) := by
      simpa using skewHomogeneous_homogRec hGt_skew (skewHomogeneous_scaleMap (M0 r)) (d + 7) 0
    have hdeg : (d + 7) * (d + 1) = d * (d + 8) + 7 := by ring
    rw [hdeg] at hNr
    simpa [M_hom] using (MvPolynomial.isHomogeneous_C (Fin 4) fac⁻¹).mul hNr
  · have h0 := congrArg (Polynomial.constantCoeff (R := CorePoly)) hPDE_rec
    simp only [map_sub, map_mul, map_pow, map_sum, map_ofNat, map_natCast,
      Polynomial.constantCoeff_apply, Polynomial.coeff_C_zero, polySpatialDeriv_coeff] at h0
    have hGpow0 : G_pow.coeff 0 = G_hom := by
      change (Polynomial.constantCoeff (R := CorePoly)) (G_tilde ^ (d + 8)) = _
      rw [map_pow, Polynomial.constantCoeff_apply]
    have hscale_div : HodgeTestbed.divergence M_hom =
        MvPolynomial.C fac⁻¹ * (∑ i : Fin 4, pderiv i ((N_rec i).coeff 0)) := by
      simp only [HodgeTestbed.divergence, M_hom, pderiv_C_mul, Finset.mul_sum]
    have hscale_dirG : HodgeTestbed.directional G_hom M_hom =
        MvPolynomial.C fac⁻¹ * (∑ i : Fin 4, pderiv i G_hom * (N_rec i).coeff 0) := by
      simp only [HodgeTestbed.directional, M_hom, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    have hscale_dirH : HodgeTestbed.directional H0 M_hom =
        MvPolynomial.C fac⁻¹ * (∑ i : Fin 4, pderiv i H0 * (N_rec i).coeff 0) := by
      simp only [HodgeTestbed.directional, M_hom, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hscale_div, hscale_dirG, hscale_dirH]
    rw [hGpow0] at h0
    have hfac_inv : MvPolynomial.C fac⁻¹ * (((d + 7).factorial : ℕ) : CorePoly) = 1 := by
      rw [show (((d + 7).factorial : ℕ) : CorePoly) = MvPolynomial.C fac from
        (map_natCast MvPolynomial.C (d + 7).factorial).symm, ← map_mul,
        inv_mul_cancel₀ hfac_ne, map_one]
    have hmul0 := congrArg (MvPolynomial.C fac⁻¹ * ·) h0
    linear_combination hmul0 + 3 * H0 * G_hom ^ 2 * A * hfac_inv

end FptSpecialization

end

theorem solution {H0 A : FptSuspension.CorePoly}
    (hH0_ne : H0 ≠ 0) (hH0_hom : H0.IsHomogeneous 6) (hA_hom : A.IsHomogeneous 6)
    {G0 : FptSuspension.CorePoly} {M0 : Fin 4 → FptSuspension.CorePoly} (hG0_ne : G0 ≠ 0)
    (hPDE : 3 * H0 * (G0 * HodgeTestbed.divergence M0 - HodgeTestbed.directional G0 M0) -
            5 * G0 * HodgeTestbed.directional H0 M0 = 3 * H0 * G0 ^ 2 * A) :
    ∃ (k : ℕ) (G_hom : FptSuspension.CorePoly) (M_hom : Fin 4 → FptSuspension.CorePoly),
      G_hom ≠ 0 ∧ G_hom.IsHomogeneous k ∧ (∀ r, (M_hom r).IsHomogeneous (k + 7)) ∧
      3 * H0 * (G_hom * HodgeTestbed.divergence M_hom - HodgeTestbed.directional G_hom M_hom) -
        5 * G_hom * HodgeTestbed.directional H0 M_hom = 3 * H0 * G_hom ^ 2 * A :=
  FptSpecialization.homogenize_core_pde hH0_ne hH0_hom hA_hom hG0_ne hPDE
