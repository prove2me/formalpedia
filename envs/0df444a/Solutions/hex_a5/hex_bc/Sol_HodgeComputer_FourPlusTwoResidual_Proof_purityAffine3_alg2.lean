-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_alg2
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:34:30.703571+00:00
-- url     : https://prove2.me/submissions/a40358d1-8d8c-47ed-bc1d-fc5f38683d49

import Definitions.hex_6c.hex_e8.Def_HodgeComputerFPT_PurityAffine3_Core
import Theorems.hex_bf.hex_32.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityAffine3_alg1

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open scoped BigOperators Polynomial

namespace FptCech

open HodgeComputer.CechDeRham

universe u

section Alg2Proof

private lemma exists_clear_denom_poly {B : Type u} [CommRing B] [IsDomain B]
    (p : (FractionRing B)[X]) :
    ∃ (c : B) (P : B[X]), c ≠ 0 ∧
      P.map (algebraMap B (FractionRing B)) = Polynomial.C (algebraMap B (FractionRing B) c) * p :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_alg1.{u}).exists_clear_denom_poly p

lemma poly2Deriv0_monomial {K : Type u} [CommRing K] (n : ℕ) (a : Poly1 K) :
    poly2Deriv0 (Polynomial.monomial n a) = Polynomial.monomial n a.derivative := by
  classical
  unfold poly2Deriv0
  by_cases ha : a = 0
  · subst ha; simp
  · rw [Polynomial.support_monomial n ha, Finset.sum_singleton, Polynomial.coeff_monomial_same]

lemma poly2Deriv0_add {K : Type u} [CommRing K] (p q : Poly2 K) :
    poly2Deriv0 (p + q) = poly2Deriv0 p + poly2Deriv0 q := by
  classical
  have haux : ∀ (s : Finset ℕ) (f : Poly2 K), f.support ⊆ s →
      poly2Deriv0 f = ∑ n ∈ s, Polynomial.monomial n (f.coeff n).derivative := fun s f hsub => by
    unfold poly2Deriv0
    refine Finset.sum_subset hsub fun n _ hn => ?_
    rw [Polynomial.notMem_support_iff.mp hn, map_zero, Polynomial.monomial_zero_right]
  rw [haux (p.support ∪ q.support) (p + q) (Polynomial.support_add),
    haux (p.support ∪ q.support) p Finset.subset_union_left,
    haux (p.support ∪ q.support) q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.coeff_add, map_add, map_add]

lemma poly3Deriv0_monomial {K : Type u} [CommRing K] (n : ℕ) (a : Poly2 K) :
    poly3Deriv0 (Polynomial.monomial n a) = Polynomial.monomial n (poly2Deriv0 a) := by
  classical
  unfold poly3Deriv0
  by_cases ha : a = 0
  · subst ha; simp [poly2Deriv0]
  · rw [Polynomial.support_monomial n ha, Finset.sum_singleton, Polynomial.coeff_monomial_same]

lemma poly3Deriv1_monomial {K : Type u} [CommRing K] (n : ℕ) (a : Poly2 K) :
    poly3Deriv1 (Polynomial.monomial n a) = Polynomial.monomial n a.derivative := by
  classical
  unfold poly3Deriv1
  by_cases ha : a = 0
  · subst ha; simp
  · rw [Polynomial.support_monomial n ha, Finset.sum_singleton, Polynomial.coeff_monomial_same]

lemma poly3Deriv0_add {K : Type u} [CommRing K] (p q : Poly3 K) :
    poly3Deriv0 (p + q) = poly3Deriv0 p + poly3Deriv0 q := by
  classical
  have haux : ∀ (s : Finset ℕ) (f : Poly3 K), f.support ⊆ s →
      poly3Deriv0 f = ∑ n ∈ s, Polynomial.monomial n (poly2Deriv0 (f.coeff n)) := fun s f hsub => by
    unfold poly3Deriv0
    refine Finset.sum_subset hsub fun n _ hn => ?_
    rw [Polynomial.notMem_support_iff.mp hn]
    simp [poly2Deriv0]
  rw [haux (p.support ∪ q.support) (p + q) (Polynomial.support_add),
    haux (p.support ∪ q.support) p Finset.subset_union_left,
    haux (p.support ∪ q.support) q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.coeff_add, poly2Deriv0_add, map_add]

lemma poly3Deriv1_add {K : Type u} [CommRing K] (p q : Poly3 K) :
    poly3Deriv1 (p + q) = poly3Deriv1 p + poly3Deriv1 q := by
  classical
  have haux : ∀ (s : Finset ℕ) (f : Poly3 K), f.support ⊆ s →
      poly3Deriv1 f = ∑ n ∈ s, Polynomial.monomial n (f.coeff n).derivative := fun s f hsub => by
    unfold poly3Deriv1
    refine Finset.sum_subset hsub fun n _ hn => ?_
    rw [Polynomial.notMem_support_iff.mp hn, map_zero, Polynomial.monomial_zero_right]
  rw [haux (p.support ∪ q.support) (p + q) (Polynomial.support_add),
    haux (p.support ∪ q.support) p Finset.subset_union_left,
    haux (p.support ∪ q.support) q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.coeff_add, map_add, map_add]

/-- `K`-algebra chain rule for `Poly1 K ↪ Poly3 K ⟶ R` into `KaehlerDifferential K R`. -/
lemma kaehlerD_poly1 {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]
    (φ : Poly3 K →ₐ[K] R) (a : Poly1 K) :
    KaehlerDifferential.D K R (φ (Polynomial.C (Polynomial.C a))) =
      φ (Polynomial.C (Polynomial.C a.derivative)) •
        KaehlerDifferential.D K R (φ (poly3Y0 K)) := by
  induction a using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_smul]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul_X_pow]
    have hC : φ (Polynomial.C (Polynomial.C (Polynomial.C c))) = algebraMap K R c := φ.commutes c
    have hpow : φ (Polynomial.C (Polynomial.C (Polynomial.C c * Polynomial.X ^ n))) =
        algebraMap K R c * (φ (poly3Y0 K)) ^ n := by
      rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hC]
    rw [hpow, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero,
      Derivation.leibniz_pow]
    cases n with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, zero_mul, map_zero, zero_smul, smul_zero]
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have hC3 : φ (Polynomial.C (Polynomial.C (Polynomial.C (c * ((m + 1 : ℕ) : K))))) =
          algebraMap K R (c * ((m + 1 : ℕ) : K)) := φ.commutes _
      rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hC3, map_mul, map_natCast,
        ← Nat.cast_smul_eq_nsmul R, smul_smul, smul_smul]

/-- `K`-algebra chain rule for `Poly2 K ↪ Poly3 K ⟶ R` into `KaehlerDifferential K R`. -/
lemma kaehlerD_poly2 {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]
    (φ : Poly3 K →ₐ[K] R) (p : Poly2 K) :
    KaehlerDifferential.D K R (φ (Polynomial.C p)) =
      φ (Polynomial.C (poly2Deriv0 p)) •
        KaehlerDifferential.D K R (φ (poly3Y0 K)) +
      φ (Polynomial.C p.derivative) •
        KaehlerDifferential.D K R (φ (poly3Y1 K)) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [poly2Deriv0_add]
    simp only [map_add, hf, hg, add_smul]
    abel
  | monomial n a =>
    rw [poly2Deriv0_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.derivative_C_mul_X_pow, ← Polynomial.C_mul_X_pow_eq_monomial]
    rw [Polynomial.C_mul, Polynomial.C_pow, map_mul, map_pow, Derivation.leibniz,
      kaehlerD_poly1, Derivation.leibniz_pow]
    cases n with
    | zero =>
      simp only [pow_zero, one_smul, zero_smul, Nat.cast_zero, mul_zero, zero_mul,
        map_zero, smul_zero, zero_add, add_zero, mul_one]
    | succ m =>
      simp only [Nat.add_sub_cancel, map_mul, map_pow,
        map_natCast, ← Nat.cast_smul_eq_nsmul R, smul_smul]
      rw [add_comm]
      congr 1
      · congr 1; ring
      · congr 1; ring

/-- `K`-algebra chain rule for `Poly3 K ⟶ R` into `KaehlerDifferential K R`. -/
lemma kaehlerD_poly3 {K R : Type u} [CommRing K] [CommRing R] [Algebra K R]
    (φ : Poly3 K →ₐ[K] R) (q : Poly3 K) :
    KaehlerDifferential.D K R (φ q) =
      φ (poly3Deriv0 q) •
        KaehlerDifferential.D K R (φ (poly3Y0 K)) +
      φ (poly3Deriv1 q) •
        KaehlerDifferential.D K R (φ (poly3Y1 K)) +
      φ q.derivative •
        KaehlerDifferential.D K R (φ (poly3Y2 K)) := by
  induction q using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [poly3Deriv0_add, poly3Deriv1_add]
    simp only [map_add, hf, hg, add_smul]
    abel
  | monomial n p =>
    rw [poly3Deriv0_monomial, poly3Deriv1_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.derivative_C_mul_X_pow, ← Polynomial.C_mul_X_pow_eq_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial]
    rw [map_mul, map_pow, Derivation.leibniz, kaehlerD_poly2, Derivation.leibniz_pow]
    cases n with
    | zero =>
      simp only [pow_zero, one_smul, zero_smul, Nat.cast_zero, mul_zero, zero_mul,
        map_zero, smul_zero, zero_add, add_zero, mul_one]
    | succ m =>
      simp only [Nat.add_sub_cancel, map_mul, map_pow, map_natCast, ← Nat.cast_smul_eq_nsmul R,
        smul_add, smul_smul]
      rw [add_comm]
      congr 1
      · congr 1
        · congr 1; ring
        · congr 1; ring
      · congr 1; ring

lemma charZero_of_ringHom {F₁ F₂ : Type u} [Field F₁] [CharZero F₁] [Field F₂]
    (f : F₁ →+* F₂) : CharZero F₂ :=
  ⟨fun m n h => Nat.cast_injective (R := F₁) (f.injective (by rw [map_natCast, map_natCast, h]))⟩

/-- Lifting a nonzero polynomial along a surjective ring hom while preserving `natDegree` and
mapping `leadingCoeff` to `leadingCoeff`. -/
lemma exists_lift_same_natDegree_of_surjective {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) {q : B[X]} (hq : q ≠ 0) :
    ∃ Q : A[X], Q.map f = q ∧ Q.natDegree = q.natDegree ∧ f Q.leadingCoeff = q.leadingCoeff := by
  classical
  let d := q.natDegree
  have hchoose : ∀ n : ℕ, ∃ a : A, f a = q.coeff n := fun n => hf (q.coeff n)
  choose g hg using hchoose
  let Q' : A[X] := ∑ i ∈ Finset.range (d + 1), Polynomial.monomial i (g i)
  have hQ'_coeff : ∀ n : ℕ, Q'.coeff n = if n ≤ d then g n else 0 := by
    intro n
    have hsum_coeff : Q'.coeff n =
        ∑ i ∈ Finset.range (d + 1), (Polynomial.monomial i (g i)).coeff n :=
      Polynomial.finsetSum_coeff _ _ _
    rw [hsum_coeff]
    simp_rw [Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq' (Finset.range (d + 1)) n g]
    have hiff : n ∈ Finset.range (d + 1) ↔ n ≤ d := by
      rw [Finset.mem_range, Nat.lt_succ_iff]
    by_cases hle : n ≤ d
    · simp only [hiff.mpr hle, hle, ↓reduceIte]
    · simp only [mt hiff.mp hle, hle, ↓reduceIte]
  have hQ'_deg_le : Q'.natDegree ≤ d := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [hQ'_coeff]
    have hnot : ¬(n ≤ d) := not_le.mpr hn
    simp only [hnot, ↓reduceIte]
  have hgd_ne : g d ≠ 0 := fun h0 => Polynomial.leadingCoeff_ne_zero.mpr hq (by
    change q.coeff d = 0
    rw [← hg d, h0, map_zero])
  have hQ'_deg : Q'.natDegree = d := by
    refine le_antisymm hQ'_deg_le (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [hQ'_coeff]
    simp only [le_refl, ↓reduceIte]
    exact hgd_ne
  refine ⟨Q', ?_, hQ'_deg, ?_⟩
  · ext n
    rw [Polynomial.coeff_map, hQ'_coeff]
    by_cases hle : n ≤ d
    · simp only [hle, ↓reduceIte, hg n]
    · simp only [hle, ↓reduceIte, map_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hle)).symm
  · rw [Polynomial.leadingCoeff, hQ'_deg, hQ'_coeff]
    simp only [le_refl, ↓reduceIte, hg d]
    rfl

/-- Single-step polynomial extensionality (avoids nested `ext` recursion and deprecated lemmas). -/
lemma poly_ext {A : Type u} [Semiring A] {p q : A[X]} (h : ∀ n : ℕ, p.coeff n = q.coeff n) :
    p = q := by
  ext n; exact h n

/-- Divisibility characterization of `Poly3 K →+* K₁[X][X]` for any ring hom `π₁ : Poly1 K →+* K₁`
with kernel `(a)` (avoids `Ideal (Poly3 K)` `Semiring` diamond). -/
lemma dvd_CC_iff_map_eq_zero_of_ker {K K₁ : Type u} [CommRing K] [CommRing K₁]
    {a : Poly1 K} (π₁ : Poly1 K →+* K₁) (hker : RingHom.ker π₁ = Ideal.span {a}) (q : Poly3 K) :
    Polynomial.C (Polynomial.C a) ∣ q ↔ q.map (Polynomial.mapRingHom π₁) = 0 := by
  classical
  constructor
  · rintro ⟨r, rfl⟩
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_C]
    have ha0 : π₁ a = 0 := by
      rw [← RingHom.mem_ker, hker]; exact Ideal.subset_span rfl
    rw [ha0, map_zero, map_zero, zero_mul]
  · intro h
    have hcoeff : ∀ n k : ℕ, ∃ c : Poly1 K, (q.coeff n).coeff k = a * c := fun n k => by
      have hn : (q.map (Polynomial.mapRingHom π₁)).coeff n = 0 := by rw [h, Polynomial.coeff_zero]
      rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom] at hn
      have hnk : ((q.coeff n).map π₁).coeff k = 0 := by rw [hn, Polynomial.coeff_zero]
      rw [Polynomial.coeff_map, ← RingHom.mem_ker, hker, Ideal.mem_span_singleton] at hnk
      exact hnk
    choose cf hcf using hcoeff
    let rf : ℕ → Poly2 K := fun n =>
      ∑ k ∈ (q.coeff n).support, Polynomial.monomial k (cf n k)
    have hrf : ∀ n : ℕ, q.coeff n = Polynomial.C a * rf n := fun n => by
      refine poly_ext fun k => ?_
      rw [Polynomial.coeff_C_mul]
      have hsum : (rf n).coeff k = ∑ j ∈ (q.coeff n).support, (Polynomial.monomial j (cf n j)).coeff k :=
        Polynomial.finsetSum_coeff _ _ _
      rw [hsum]
      simp_rw [Polynomial.coeff_monomial]
      rw [Finset.sum_ite_eq' (q.coeff n).support k]
      by_cases hk : k ∈ (q.coeff n).support
      · simp only [hk, ↓reduceIte, hcf n k]
      · simp only [hk, ↓reduceIte, mul_zero, Polynomial.notMem_support_iff.mp hk]
    refine ⟨∑ n ∈ q.support, Polynomial.monomial n (rf n), ?_⟩
    refine poly_ext fun n => ?_
    rw [Polynomial.coeff_C_mul]
    have hsum : (∑ i ∈ q.support, Polynomial.monomial i (rf i)).coeff n =
        ∑ i ∈ q.support, (Polynomial.monomial i (rf i)).coeff n :=
      Polynomial.finsetSum_coeff _ _ _
    rw [hsum]
    simp_rw [Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq' q.support n]
    by_cases hn : n ∈ q.support
    · simp only [hn, ↓reduceIte, hrf n]
    · simp only [hn, ↓reduceIte, mul_zero, Polynomial.notMem_support_iff.mp hn]

/-- Nonvanishing of `B.map π₁` depends only on `RingHom.ker π₁ = Ideal.span {a}`. -/
lemma map_ne_zero_iff_quotient {K K₁ : Type u} [CommRing K] [CommRing K₁]
    {a : Poly1 K} (π₁ : Poly1 K →+* K₁) (hker : RingHom.ker π₁ = Ideal.span {a}) (B : Poly2 K) :
    B.map π₁ ≠ 0 ↔ B.map (Ideal.Quotient.mk (Ideal.span {a})) ≠ 0 := by
  rw [not_iff_not]
  constructor
  · intro h
    refine poly_ext fun n => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_zero, Ideal.Quotient.eq_zero_iff_mem, ← hker,
      RingHom.mem_ker]
    have hn : (B.map π₁).coeff n = 0 := by rw [h, Polynomial.coeff_zero]
    rwa [Polynomial.coeff_map] at hn
  · intro h
    refine poly_ext fun n => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_zero, ← RingHom.mem_ker, hker,
      ← Ideal.Quotient.eq_zero_iff_mem]
    have hn : (B.map (Ideal.Quotient.mk (Ideal.span {a}))).coeff n = 0 := by
      rw [h, Polynomial.coeff_zero]
    rwa [Polynomial.coeff_map] at hn

/-- Level-1 denominator clearing (parameterized by an opaque field `K₁ ≅ Poly1 K ⧸ (a)`):
an ideal membership in `(FractionRing (K₁[X]))[X]` pulls back to an explicit equation in `Poly3 K`
after multiplying by `C B` for some `B : Poly2 K` with `B.map π₁ ≠ 0`. -/
lemma exists_clear_denom_poly3_level1 {K K₁ : Type u} [Field K] [Field K₁]
    {a : Poly1 K} (π₁ : Poly1 K →+* K₁) (hπ₁_surj : Function.Surjective π₁)
    (hker : RingHom.ker π₁ = Ideal.span {a})
    {m : ℕ} (hs : Fin m → Poly3 K) (target : Poly3 K)
    (hmem : ((Polynomial.mapRingHom (algebraMap K₁[X] (FractionRing K₁[X]))).comp
        (Polynomial.mapRingHom (Polynomial.mapRingHom π₁))) target ∈
      Ideal.span (Set.range fun i =>
        ((Polynomial.mapRingHom (algebraMap K₁[X] (FractionRing K₁[X]))).comp
          (Polynomial.mapRingHom (Polynomial.mapRingHom π₁))) (hs i))) :
    ∃ (B : Poly2 K) (W : Poly3 K) (U : Fin m → Poly3 K), B.map π₁ ≠ 0 ∧
      Polynomial.C B * target = W * Polynomial.C (Polynomial.C a) + ∑ i : Fin m, U i * hs i := by
  classical
  let Φ₁ : Poly2 K →+* K₁[X] := Polynomial.mapRingHom π₁
  let Ψ₁ : Poly3 K →+* K₁[X][X] := Polynomial.mapRingHom Φ₁
  let ι₁ : K₁[X] →+* FractionRing K₁[X] := algebraMap K₁[X] (FractionRing K₁[X])
  let Ψ₁F : Poly3 K →+* (FractionRing K₁[X])[X] := (Polynomial.mapRingHom ι₁).comp Ψ₁
  rw [Ideal.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hclear : ∀ i : Fin m, ∃ (bi : K₁[X]) (Ci : K₁[X][X]), bi ≠ 0 ∧
      Ci.map ι₁ = Polynomial.C (ι₁ bi) * c i := fun i => exists_clear_denom_poly (c i)
  choose bf Cf hbf hCf using hclear
  let b : K₁[X] := ∏ i : Fin m, bf i
  have hb_ne : b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hbf i
  have hΦ₁_surj : Function.Surjective Φ₁ := Polynomial.map_surjective π₁ hπ₁_surj
  have hΨ₁_surj : Function.Surjective Ψ₁ := Polynomial.map_surjective Φ₁ hΦ₁_surj
  obtain ⟨B, hB⟩ := hΦ₁_surj b
  have hU_ex : ∀ i : Fin m, ∃ U : Poly3 K,
      Ψ₁ U = Polynomial.C (∏ j ∈ Finset.univ.erase i, bf j) * Cf i :=
    fun i => hΨ₁_surj _
  choose U hU using hU_ex
  have hdiff_F : Ψ₁F (Polynomial.C B * target - ∑ i : Fin m, U i * hs i) = 0 := by
    rw [map_sub Ψ₁F, map_mul Ψ₁F, map_sum Ψ₁F]
    have hCB : Ψ₁F (Polynomial.C B) = Polynomial.C (ι₁ b) := by
      change (Polynomial.mapRingHom ι₁) (Ψ₁ (Polynomial.C B)) = Polynomial.C (ι₁ b)
      have h1 : Ψ₁ (Polynomial.C B) = Polynomial.C (Φ₁ B) := Polynomial.map_C Φ₁
      rw [h1, hB, Polynomial.coe_mapRingHom, Polynomial.map_C]
    rw [hCB, ← hc, Finset.mul_sum]
    rw [sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, ← mul_assoc]
    congr 1
    symm
    change (Ψ₁ (U i)).map ι₁ = Polynomial.C (ι₁ b) * c i
    rw [hU i, Polynomial.map_mul, Polynomial.map_C, hCf i, ← mul_assoc, ← map_mul, ← map_mul]
    congr 2
    exact congrArg ι₁ (Finset.prod_erase_mul Finset.univ bf (Finset.mem_univ i))
  have hdiff_1 : Ψ₁ (Polynomial.C B * target - ∑ i : Fin m, U i * hs i) = 0 := by
    apply Polynomial.map_injective ι₁ (IsFractionRing.injective K₁[X] (FractionRing K₁[X]))
    rw [Polynomial.map_zero]
    exact hdiff_F
  obtain ⟨W, hW⟩ := (dvd_CC_iff_map_eq_zero_of_ker π₁ hker _).mpr hdiff_1
  have hB_ne : B.map π₁ ≠ 0 := by
    change Φ₁ B ≠ 0
    rwa [hB]
  refine ⟨B, W, U, hB_ne, ?_⟩
  calc Polynomial.C B * target
      = (Polynomial.C B * target - ∑ i : Fin m, U i * hs i) + ∑ i : Fin m, U i * hs i := by ring
    _ = Polynomial.C (Polynomial.C a) * W + ∑ i : Fin m, U i * hs i := congrArg (· + _) hW
    _ = W * Polynomial.C (Polynomial.C a) + ∑ i : Fin m, U i * hs i := by ring

/-- Clearing `Poly1 K`-denominators of a polynomial in `(FractionRing (Poly1 K))[X][X]`. -/
lemma exists_clear_denom_poly3_poly1 {K : Type u} [Field K]
    (h : Polynomial (Polynomial (FractionRing (Poly1 K)))) :
    let ι₀ := algebraMap (Poly1 K) (FractionRing (Poly1 K))
    ∃ (c : Poly1 K) (H : Poly3 K), c ≠ 0 ∧
      H.map (Polynomial.mapRingHom ι₀) = Polynomial.C (Polynomial.C (ι₀ c)) * h := by
  classical
  dsimp only
  let F₀ := FractionRing (Poly1 K)
  let ι₀ : Poly1 K →+* F₀ := algebraMap (Poly1 K) F₀
  have hcoeff : ∀ n : ℕ, ∃ (cn : Poly1 K) (Pn : Poly2 K), cn ≠ 0 ∧
      Pn.map ι₀ = Polynomial.C (ι₀ cn) * h.coeff n :=
    fun n => exists_clear_denom_poly (h.coeff n)
  choose cf Pf hcf hPf using hcoeff
  let c : Poly1 K := ∏ n ∈ h.support, cf n
  have hc_ne : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun n _ => hcf n
  let H : Poly3 K :=
    ∑ n ∈ h.support, Polynomial.monomial n (Polynomial.C (∏ k ∈ h.support.erase n, cf k) * Pf n)
  refine ⟨c, H, hc_ne, ?_⟩
  refine poly_ext fun n => ?_
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  have hsum_coeff : H.coeff n = ∑ i ∈ h.support,
      (Polynomial.monomial i (Polynomial.C (∏ k ∈ h.support.erase i, cf k) * Pf i)).coeff n :=
    Polynomial.finsetSum_coeff _ _ _
  rw [hsum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq' h.support n]
  by_cases hn : n ∈ h.support
  · simp only [hn, ↓reduceIte, Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C]
    change Polynomial.C (ι₀ (∏ k ∈ h.support.erase n, cf k)) * (Pf n).map ι₀ =
      Polynomial.C (ι₀ c) * h.coeff n
    rw [hPf n, ← mul_assoc, ← Polynomial.C_mul, ← map_mul]
    congr 2
    exact congrArg ι₀ (Finset.prod_erase_mul h.support cf hn)
  · simp only [hn, ↓reduceIte, map_zero, Polynomial.notMem_support_iff.mp hn, mul_zero]

/-- Level-2 denominator clearing (parameterized by an opaque field `E₁ ≅ F₀[X] ⧸ (p)`):
an ideal membership in `E₁[X]` pulls back to an explicit equation in `Poly3 K` after multiplying
by `C (C c)` for some nonzero `c : Poly1 K`. -/
lemma exists_clear_denom_poly3_mod {K E₁ : Type u} [Field K] [CommRing E₁]
    {P : Poly2 K} {c₀ : Poly1 K} (hc₀ : c₀ ≠ 0) {p : Polynomial (FractionRing (Poly1 K))}
    (hPmap : P.map (algebraMap (Poly1 K) (FractionRing (Poly1 K))) =
      Polynomial.C (algebraMap (Poly1 K) (FractionRing (Poly1 K)) c₀) * p)
    (qP : Polynomial (FractionRing (Poly1 K)) →+* E₁) (hqP_surj : Function.Surjective qP)
    (hker_qP : RingHom.ker qP = Ideal.span {p})
    {m : ℕ} (hs : Fin m → Poly3 K) (target : Poly3 K)
    (hmem : target.map (qP.comp (Polynomial.mapRingHom (algebraMap (Poly1 K) (FractionRing (Poly1 K))))) ∈
      Ideal.span (Set.range fun i =>
        (hs i).map (qP.comp (Polynomial.mapRingHom (algebraMap (Poly1 K) (FractionRing (Poly1 K))))))) :
    ∃ (c : Poly1 K) (W : Poly3 K) (U : Fin m → Poly3 K), c ≠ 0 ∧
      Polynomial.C (Polynomial.C c) * target = W * Polynomial.C P + ∑ i : Fin m, U i * hs i := by
  classical
  let F₀ := FractionRing (Poly1 K)
  let ι₀ : Poly1 K →+* F₀ := algebraMap (Poly1 K) F₀
  let Φ₀ : Poly2 K →+* F₀[X] := Polynomial.mapRingHom ι₀
  let Ψ₀ : Poly3 K →+* F₀[X][X] := Polynomial.mapRingHom Φ₀
  let π₀ : Poly2 K →+* E₁ := qP.comp Φ₀
  rw [Ideal.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨e, he⟩ := hmem
  have hqP_poly_surj : Function.Surjective (Polynomial.mapRingHom qP) :=
    Polynomial.map_surjective qP hqP_surj
  have hu_ex : ∀ i : Fin m, ∃ u : F₀[X][X], u.map qP = e i := fun i => hqP_poly_surj (e i)
  choose u hu using hu_ex
  let diff : F₀[X][X] := Ψ₀ target - ∑ i : Fin m, u i * Ψ₀ (hs i)
  have hdiff0 : diff.map qP = 0 := by
    dsimp only [diff]
    rw [Polynomial.map_sub, Polynomial.map_sum, sub_eq_zero]
    have hmap_comp : ∀ g : Poly3 K, (Ψ₀ g).map qP = g.map π₀ := fun g => by
      change (g.map Φ₀).map qP = g.map (qP.comp Φ₀)
      rw [Polynomial.map_map]
    rw [hmap_comp target, ← he]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.map_mul, hu i, hmap_comp (hs i)]
  have hdiff_coeff : ∀ n : ℕ, ∃ wn : F₀[X], diff.coeff n = p * wn := fun n => by
    have hn : (diff.map qP).coeff n = 0 := by rw [hdiff0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_map, ← RingHom.mem_ker, hker_qP, Ideal.mem_span_singleton] at hn
    exact hn
  choose wf hwf using hdiff_coeff
  let w : F₀[X][X] := ∑ n ∈ diff.support, Polynomial.monomial n (wf n)
  have hw : diff = Polynomial.C p * w := by
    refine poly_ext fun n => ?_
    rw [Polynomial.coeff_C_mul]
    have hsum_coeff : w.coeff n = ∑ i ∈ diff.support, (Polynomial.monomial i (wf i)).coeff n :=
      Polynomial.finsetSum_coeff _ _ _
    rw [hsum_coeff]
    simp_rw [Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq' diff.support n]
    by_cases hn : n ∈ diff.support
    · simp only [hn, ↓reduceIte, hwf n]
    · simp only [hn, ↓reduceIte, mul_zero, Polynomial.notMem_support_iff.mp hn]
  have hc₀F : ι₀ c₀ ≠ 0 := fun h0 =>
    hc₀ (IsFractionRing.injective (Poly1 K) F₀ (by rw [← map_zero ι₀] at h0; exact h0))
  let w' : F₀[X][X] := Polynomial.C (Polynomial.C (ι₀ c₀)⁻¹) * w
  have hlin : ∑ i : Fin m, u i * Ψ₀ (hs i) + w' * Ψ₀ (Polynomial.C P) = Ψ₀ target := by
    have hCP : Ψ₀ (Polynomial.C P) = Polynomial.C (Polynomial.C (ι₀ c₀) * p) := by
      change (Polynomial.C P).map Φ₀ = _
      rw [Polynomial.map_C]
      exact congrArg Polynomial.C hPmap
    have hwp : w' * Ψ₀ (Polynomial.C P) = Polynomial.C p * w := by
      dsimp only [w']
      rw [hCP, Polynomial.C_mul]
      calc Polynomial.C (Polynomial.C (ι₀ c₀)⁻¹) * w *
              (Polynomial.C (Polynomial.C (ι₀ c₀)) * Polynomial.C p)
          = (Polynomial.C (Polynomial.C ((ι₀ c₀)⁻¹ * ι₀ c₀))) * (Polynomial.C p * w) := by
            rw [map_mul, map_mul]; ring
        _ = Polynomial.C p * w := by rw [inv_mul_cancel₀ hc₀F, map_one, map_one, one_mul]
    rw [hwp, ← hw]
    dsimp only [diff]
    ring
  have hclear_u : ∀ i : Fin m, ∃ (ci : Poly1 K) (Ui : Poly3 K), ci ≠ 0 ∧
      Ψ₀ Ui = Polynomial.C (Polynomial.C (ι₀ ci)) * u i :=
    fun i => exists_clear_denom_poly3_poly1 (u i)
  choose cf Uf hcf hUf using hclear_u
  obtain ⟨cw, W, hcw, hW⟩ := exists_clear_denom_poly3_poly1 w'
  let cU : Poly1 K := ∏ i : Fin m, cf i
  have hcU : cU ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hcf i
  let c : Poly1 K := cw * cU
  have hc_ne : c ≠ 0 := mul_ne_zero hcw hcU
  have hEq : ∑ i : Fin m,
        (Polynomial.C (Polynomial.C (cw * ∏ j ∈ Finset.univ.erase i, cf j)) * Uf i) * hs i +
      (Polynomial.C (Polynomial.C cU) * W) * Polynomial.C P =
      Polynomial.C (Polynomial.C c) * target := by
    have hΨ₀_inj : Function.Injective Ψ₀ :=
      Polynomial.map_injective Φ₀ (Polynomial.map_injective ι₀ (IsFractionRing.injective (Poly1 K) F₀))
    apply hΨ₀_inj
    have hCC : ∀ r : Poly1 K, Ψ₀ (Polynomial.C (Polynomial.C r)) = Polynomial.C (Polynomial.C (ι₀ r)) := by
      intro r
      change (Polynomial.C (Polynomial.C r)).map Φ₀ = _
      rw [Polynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_C]
    rw [map_add, map_sum, map_mul, map_mul, map_mul, hCC c, ← hlin, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_mul, hCC, hUf i]
      have hprod_i : ι₀ (cw * ∏ j ∈ Finset.univ.erase i, cf j) * ι₀ (cf i) = ι₀ c := by
        rw [← map_mul]
        congr 1
        dsimp only [c, cU]
        rw [mul_assoc, Finset.prod_erase_mul Finset.univ cf (Finset.mem_univ i)]
      calc Polynomial.C (Polynomial.C (ι₀ (cw * ∏ j ∈ Finset.univ.erase i, cf j))) *
              (Polynomial.C (Polynomial.C (ι₀ (cf i))) * u i) * Ψ₀ (hs i)
          = Polynomial.C (Polynomial.C (ι₀ (cw * ∏ j ∈ Finset.univ.erase i, cf j) * ι₀ (cf i))) *
              (u i * Ψ₀ (hs i)) := by
            rw [Polynomial.C_mul, Polynomial.C_mul]; ring
        _ = Polynomial.C (Polynomial.C (ι₀ c)) * (u i * Ψ₀ (hs i)) := by rw [hprod_i]
    · have hW' : Ψ₀ W = Polynomial.C (Polynomial.C (ι₀ cw)) * w' := hW
      rw [hCC, hW']
      have hprod_w : ι₀ cU * ι₀ cw = ι₀ c := by
        rw [← map_mul, mul_comm cU cw]
      calc Polynomial.C (Polynomial.C (ι₀ cU)) *
              (Polynomial.C (Polynomial.C (ι₀ cw)) * w') * Ψ₀ (Polynomial.C P)
          = Polynomial.C (Polynomial.C (ι₀ cU * ι₀ cw)) * (w' * Ψ₀ (Polynomial.C P)) := by
            rw [Polynomial.C_mul, Polynomial.C_mul]; ring
        _ = Polynomial.C (Polynomial.C (ι₀ c)) * (w' * Ψ₀ (Polynomial.C P)) := by rw [hprod_w]
  refine ⟨c, Polynomial.C (Polynomial.C cU) * W,
    fun i => Polynomial.C (Polynomial.C (cw * ∏ j ∈ Finset.univ.erase i, cf j)) * Uf i,
    hc_ne, ?_⟩
  rw [← hEq, add_comm]

end Alg2Proof

end FptCech

end

universe u

theorem solution : FptCech.PurityAffine3Alg2Bundle.{u} where
  poly2Deriv0_monomial := FptCech.poly2Deriv0_monomial
  poly2Deriv0_add := FptCech.poly2Deriv0_add
  poly3Deriv0_monomial := FptCech.poly3Deriv0_monomial
  poly3Deriv1_monomial := FptCech.poly3Deriv1_monomial
  poly3Deriv0_add := FptCech.poly3Deriv0_add
  poly3Deriv1_add := FptCech.poly3Deriv1_add
  kaehlerD_poly1 := FptCech.kaehlerD_poly1
  kaehlerD_poly2 := FptCech.kaehlerD_poly2
  kaehlerD_poly3 := FptCech.kaehlerD_poly3
  charZero_of_ringHom := FptCech.charZero_of_ringHom
  exists_lift_same_natDegree_of_surjective := FptCech.exists_lift_same_natDegree_of_surjective
  poly_ext := FptCech.poly_ext
  dvd_CC_iff_map_eq_zero_of_ker := FptCech.dvd_CC_iff_map_eq_zero_of_ker
  map_ne_zero_iff_quotient := FptCech.map_ne_zero_iff_quotient
  exists_clear_denom_poly3_level1 := FptCech.exists_clear_denom_poly3_level1
  exists_clear_denom_poly3_poly1 := FptCech.exists_clear_denom_poly3_poly1
  exists_clear_denom_poly3_mod := FptCech.exists_clear_denom_poly3_mod
