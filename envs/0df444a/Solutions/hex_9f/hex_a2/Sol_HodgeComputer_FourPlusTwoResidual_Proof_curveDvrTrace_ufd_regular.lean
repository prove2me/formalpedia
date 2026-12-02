-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.curveDvrTrace_ufd_regular
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:04:12.880291+00:00
-- url     : https://prove2.me/submissions/b66568f5-f33c-422f-8e2a-f1678771fa74

import Definitions.hex_74.hex_83.Def_HodgeComputerFPT_CurveDvrTrace_Base

set_option autoImplicit false

noncomputable section

open scoped TensorProduct Polynomial LaurentPolynomial nonZeroDivisors DirectSum
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace FptCech

open HodgeComputer.CechDeRham

universe u

section DvrRegularityHelpers

/-- Helper: every element of `p • span T (range g)` is a `T`-linear combination of `g` with
coefficients in `p`. -/
private lemma mem_ideal_smul_span_range {T Q : Type*} [CommRing T] [AddCommGroup Q] [Module T Q]
    {m : ℕ} (g : Fin m → Q) (p : Ideal T) {y : Q}
    (hy : y ∈ p • Submodule.span T (Set.range g)) :
    ∃ r : Fin m → T, (∀ j, r j ∈ p) ∧ y = ∑ j : Fin m, r j • g j := by
  refine Submodule.smul_induction_on hy ?_ ?_
  · intro a ha x hx
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, rfl⟩ := hx
    refine ⟨fun j => a * c j, fun j => p.mul_mem_right (c j) ha, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => (mul_smul a (c j) (g j)).symm
  · intro x₁ x₂ ⟨r₁, hr₁, hx₁⟩ ⟨r₂, hr₂, hx₂⟩
    refine ⟨fun j => r₁ j + r₂ j, fun j => p.add_mem (hr₁ j) (hr₂ j), ?_⟩
    simp only [hx₁, hx₂, add_smul, Finset.sum_add_distrib]

/-- Determinant / Cramer trick (Nakayama without localizing): if `Q` is a finitely generated
`T`-module, `p` is a prime ideal of `T`, and `u ∉ p` satisfies `u • Q ⊆ p • Q`, then there exists
`w ∉ p` annihilating `Q`. -/
private lemma exists_annihilator_notMem_of_smul_le {T Q : Type*} [CommRing T]
    [AddCommGroup Q] [Module T Q] [Module.Finite T Q]
    (p : Ideal T) [p.IsPrime] {u : T} (hu : u ∉ p)
    (hsub : ∀ q : Q, u • q ∈ p • (⊤ : Submodule T Q)) :
    ∃ w : T, w ∉ p ∧ ∀ q : Q, w • q = 0 := by
  classical
  obtain ⟨s, hs⟩ := ‹Module.Finite T Q›.fg_top
  let m : ℕ := Fintype.card s
  let e : Fin m ≃ s := (Fintype.equivFin s).symm
  let g : Fin m → Q := fun i => (e i).1
  have hspan : Submodule.span T (Set.range g) = ⊤ := by
    rw [← hs]
    congr 1
    ext x
    simp only [Set.mem_range, Finset.mem_coe, g]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  have hrow : ∀ i : Fin m, ∃ r : Fin m → T,
      (∀ j, r j ∈ p) ∧ u • g i = ∑ j : Fin m, r j • g j := fun i =>
    mem_ideal_smul_span_range g p (by rw [hspan]; exact hsub (g i))
  choose Rmat hRmem hReq using hrow
  let A : Matrix (Fin m) (Fin m) T := Matrix.scalar (Fin m) u - Matrix.of Rmat
  refine ⟨A.det, ?_, ?_⟩
  · -- Show `A.det ∉ p` by reducing modulo `p`
    intro hdet
    have hmk : Ideal.Quotient.mk p A.det = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hdet
    rw [RingHom.map_det] at hmk
    change (A.map (Ideal.Quotient.mk p)).det = 0 at hmk
    have hmapA : A.map (Ideal.Quotient.mk p) =
        Matrix.scalar (Fin m) (Ideal.Quotient.mk p u) := by
      ext i j
      simp only [Matrix.map_apply, A, Matrix.sub_apply, Matrix.of_apply, map_sub,
        Matrix.scalar_apply, Matrix.diagonal_apply]
      have h0 : Ideal.Quotient.mk p (Rmat i j) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (hRmem i j)
      rw [h0, sub_zero]
      split_ifs <;> simp
    rw [hmapA, Matrix.scalar_apply, Matrix.det_diagonal] at hmk
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hmk
    have hu0 : Ideal.Quotient.mk p u ≠ 0 := by
      rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact pow_ne_zero m hu0 hmk
  · -- Show `A.det • q = 0` for all `q : Q` via `adjugate_mul`
    have hAg : ∀ i : Fin m, ∑ j : Fin m, A i j • g j = 0 := by
      intro i
      simp only [A, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.of_apply,
        sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      exact sub_eq_zero.mpr (hReq i)
    have hdetg : ∀ k : Fin m, A.det • g k = 0 := by
      intro k
      have hsum : ∑ i : Fin m, A.adjugate k i • (∑ j : Fin m, A i j • g j) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hAg i, smul_zero]
      have hswap :
          ∑ i : Fin m, A.adjugate k i • (∑ j : Fin m, A i j • g j) =
          ∑ j : Fin m, (A.adjugate * A) k j • g j := by
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_apply, Finset.sum_smul]
      rw [hswap, Matrix.adjugate_mul] at hsum
      simpa [Matrix.smul_apply, Matrix.one_apply, ite_smul] using hsum
    intro q
    have hq : q ∈ Submodule.span T (Set.range g) := by rw [hspan]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hq
    obtain ⟨c, rfl⟩ := hq
    rw [Finset.smul_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [smul_comm, hdetg k, smul_zero]

/-- First-order Taylor expansion for polynomials modulo the square of an ideal:
`P(a + t) - (P(a) + t * P'(a)) ∈ q ^ 2` whenever `t ∈ q`. -/
private lemma aeval_add_sub_mem_sq {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (q : Ideal B) (P : R[X]) (a : B) {t : B} (ht : t ∈ q) :
    Polynomial.aeval (a + t) P -
      (Polynomial.aeval a P + t * Polynomial.aeval a (Polynomial.derivative P)) ∈ q ^ 2 := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    have heq :
        Polynomial.aeval (a + t) (P₁ + P₂) -
          (Polynomial.aeval a (P₁ + P₂) + t * Polynomial.aeval a (Polynomial.derivative (P₁ + P₂))) =
        (Polynomial.aeval (a + t) P₁ -
          (Polynomial.aeval a P₁ + t * Polynomial.aeval a (Polynomial.derivative P₁))) +
        (Polynomial.aeval (a + t) P₂ -
          (Polynomial.aeval a P₂ + t * Polynomial.aeval a (Polynomial.derivative P₂))) := by
      simp only [map_add, mul_add]
      ring
    rw [heq]
    exact (q ^ 2).add_mem h₁ h₂
  | monomial n r =>
    have hpow : ∀ k : ℕ, (a + t) ^ k - (a ^ k + (k : B) * a ^ (k - 1) * t) ∈ q ^ 2 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        cases k with
        | zero => simp
        | succ m =>
          have h1 : (a + t) ^ (m + 1 + 1) -
              (a ^ (m + 1 + 1) + ((m + 1 + 1 : ℕ) : B) * a ^ (m + 1 + 1 - 1) * t) =
              (a + t) * ((a + t) ^ (m + 1) - (a ^ (m + 1) + ((m + 1 : ℕ) : B) * a ^ (m + 1 - 1) * t)) +
              (((m + 1 : ℕ) : B) * a ^ m) * (t * t) := by
            simp only [Nat.add_sub_cancel]
            push_cast
            ring
          rw [h1]
          refine (q ^ 2).add_mem ((q ^ 2).mul_mem_left _ ih) ?_
          rw [pow_two]
          exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul ht ht)
    have hmon :
        Polynomial.aeval (a + t) (Polynomial.monomial n r) -
          (Polynomial.aeval a (Polynomial.monomial n r) +
            t * Polynomial.aeval a (Polynomial.derivative (Polynomial.monomial n r))) =
        algebraMap R B r * ((a + t) ^ n - (a ^ n + (n : B) * a ^ (n - 1) * t)) := by
      cases n with
      | zero => simp
      | succ k =>
        simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial,
          Nat.add_sub_cancel, map_mul, map_natCast]
        ring
    rw [hmon]
    exact (q ^ 2).mul_mem_left _ (hpow n)

/-- Ideal equality from `Associated` (since `⊤` is the unique unit in `Ideal B`). -/
private lemma ideal_eq_of_associated {B : Type*} [CommRing B] {I J : Ideal B}
    (h : Associated I J) : I = J := by
  obtain ⟨u, rfl⟩ := h
  rw [Ideal.isUnit_iff.mp u.isUnit, Ideal.mul_top]

/-- Lift a monic polynomial along a surjective ring hom to a monic polynomial. -/
private lemma exists_monic_lift {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) (p : S[X]) (hp : p.Monic) :
    ∃ P : R[X], P.Monic ∧ P.map f = p := by
  classical
  have hpre : ∀ k : ℕ, ∃ r : R, f r = p.coeff k := fun k => hf (p.coeff k)
  choose c hc using hpre
  let P : R[X] := Polynomial.X ^ p.natDegree +
    ∑ k ∈ Finset.range p.natDegree, Polynomial.monomial k (c k)
  have hcoeff_sum : ∀ m : ℕ,
      (∑ k ∈ Finset.range p.natDegree, Polynomial.monomial k (c k)).coeff m =
        if m < p.natDegree then c m else 0 := by
    intro m
    change Polynomial.lcoeff R m (∑ k ∈ Finset.range p.natDegree, Polynomial.monomial k (c k)) = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases hm : m < p.natDegree
    · simp only [hm, ↓reduceIte]
      rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hbm; simp [hbm]
      · intro h; exact (h (Finset.mem_range.mpr hm)).elim
    · simp only [hm, ↓reduceIte]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hne : b ≠ m := fun h => hm (h ▸ Finset.mem_range.mp hb)
      simp [hne]
  have hcoeff_top : P.coeff p.natDegree = 1 := by
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_X_pow, hcoeff_sum]
    simp
  have hcoeff_gt : ∀ k : ℕ, p.natDegree < k → P.coeff k = 0 := by
    intro k hk
    have h1 : k ≠ p.natDegree := ne_of_gt hk
    have h2 : ¬ k < p.natDegree := not_lt.mpr (le_of_lt hk)
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_X_pow, hcoeff_sum, h1, h2]
    simp
  have hnatDeg : P.natDegree = p.natDegree := by
    refine le_antisymm ?_ ?_
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      exact hcoeff_gt
    · by_cases htriv : Subsingleton R
      · have htrivS : Subsingleton S := hf.subsingleton
        have hp0 : p = 0 := Subsingleton.elim p 0
        rw [hp0, Polynomial.natDegree_zero]
        exact Nat.zero_le _
      · have : Nontrivial R := not_subsingleton_iff_nontrivial.mp htriv
        exact Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_top]; exact one_ne_zero)
  refine ⟨P, ?_, ?_⟩
  · rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hnatDeg, hcoeff_top]
  · ext k
    simp only [P, Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_X_pow, hcoeff_sum,
      map_add]
    by_cases hlt : k < p.natDegree
    · have hne : k ≠ p.natDegree := ne_of_lt hlt
      simp [hne, hlt, hc k]
    · by_cases heq : k = p.natDegree
      · subst heq; simp [hp.coeff_natDegree]
      · have hgt : p.natDegree < k := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        simp [hlt, heq, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

/-- **Local Monogenicity over a Char-0 DVR:** For a char-0 DVR `R` over `K`, finite extension
`M / F` (`F = Frac R`), integral closure `B` of `R` in `M`, and any maximal ideal `q` of `B`,
there exists `a ∈ B` such that `F[a] = M` and `conductor R a ⊄ q`. -/
private lemma exists_conductor_notMem
    {K R F M B : Type u} [Field K] [CharZero K]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Field M] [CommRing B]
    [Algebra K R] [Algebra K F] [Algebra K M] [Algebra K B]
    [Algebra R F] [Algebra F M] [Algebra R M] [Algebra R B] [Algebra B M]
    [IsScalarTower K R F] [IsScalarTower K F M] [IsScalarTower K R M] [IsScalarTower R F M]
    [IsScalarTower K R B] [IsScalarTower K B M] [IsScalarTower R B M]
    [IsFractionRing R F] [FiniteDimensional F M] [IsIntegralClosure B R M]
    (q : Ideal B) [q.IsMaximal] :
    ∃ (a s : B), s ∈ conductor R a ∧ s ∉ q ∧
      Algebra.adjoin F ({algebraMap B M a} : Set M) = ⊤ := by
  classical
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : Algebra.IsSeparable F M := inferInstance
  have : IsDomain B :=
    (IsIntegralClosure.equiv R B M (integralClosure R M)).toMulEquiv.isDomain (integralClosure R M)
  have : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain R F M B
  have : IsFractionRing B M := IsIntegralClosure.isFractionRing_of_finite_extension R F M B
  have : Module.Finite R B := IsIntegralClosure.finite R F M B
  have : Algebra.IsIntegral R B := IsIntegralClosure.isIntegral_algebra R M
  have : Module.IsTorsionFree R M := Module.IsTorsionFree.trans_faithfulSMul R F M
  have : Module.IsTorsionFree R B := IsIntegralClosure.isTorsionFree R M
  -- Every maximal ideal of `B` is nonzero and lies over `m = maximalIdeal R`.
  let m : Ideal R := IsLocalRing.maximalIdeal R
  have hm_eq : ∀ (q' : Ideal B), q'.IsMaximal → q'.under R = m := by
    intro q' hq'
    have hmax : (q'.under R).IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' (algebraMap R B)
        (Algebra.isIntegral_def.mp inferInstance) q'
    exact IsLocalRing.eq_maximalIdeal hmax
  have hq_under : q.under R = m := hm_eq q inferInstance
  have : q.LiesOver m := ⟨hq_under.symm⟩
  -- Residue fields `R ⧸ m → B ⧸ q` form a finite separable extension in char 0.
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  let : Field (B ⧸ q) := Ideal.Quotient.field q
  let : Algebra (R ⧸ m) (B ⧸ q) :=
    Ideal.Quotient.algebraQuotientOfLEComap (le_of_eq hq_under.symm)
  have : IsScalarTower R (R ⧸ m) (B ⧸ q) := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra K (R ⧸ m) := ((Ideal.Quotient.mk m).comp (algebraMap K R)).toAlgebra
  have : CharZero (R ⧸ m) :=
    charZero_of_injective_algebraMap (algebraMap K (R ⧸ m)).injective
  have : Module.Finite (R ⧸ m) (B ⧸ q) := Module.Finite.of_restrictScalars_finite R (R ⧸ m) (B ⧸ q)
  have : Algebra.IsSeparable (R ⧸ m) (B ⧸ q) := inferInstance
  -- Pick a primitive element `ā₀` of `(B ⧸ q) / (R ⧸ m)` and lift its minimal polynomial to `P ∈ R[X]`.
  let pb := Field.powerBasisOfFiniteOfSeparable (R ⧸ m) (B ⧸ q)
  obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective pb.gen
  let Pbar : (R ⧸ m)[X] := minpoly (R ⧸ m) pb.gen
  obtain ⟨P, hPmonic, hPmap⟩ := exists_monic_lift (Ideal.Quotient.mk m) Ideal.Quotient.mk_surjective
    Pbar (minpoly.monic (Algebra.IsIntegral.isIntegral pb.gen))
  -- Check `aeval a₀ P ∈ q` and `aeval a₀ P' ∉ q`.
  have hmk_aeval : ∀ (b : B) (Q : R[X]),
      Ideal.Quotient.mk q (Polynomial.aeval b Q) =
        Polynomial.aeval (Ideal.Quotient.mk q b) (Q.map (Ideal.Quotient.mk m)) := by
    intro b Q
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    congr 1
  have hPa₀_mem : Polynomial.aeval a₀ P ∈ q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hmk_aeval, ha₀, hPmap]
    exact minpoly.aeval (R ⧸ m) pb.gen
  have hP'a₀_notMem : Polynomial.aeval a₀ (Polynomial.derivative P) ∉ q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hmk_aeval, ha₀, ← Polynomial.derivative_map, hPmap]
    exact (Algebra.IsSeparable.isSeparable (R ⧸ m) pb.gen).aeval_derivative_ne_zero
      (minpoly.aeval (R ⧸ m) pb.gen)
  -- Check `q ≠ ⊥` (since `R` is a DVR, its uniformizer maps to a nonzero element of `q`).
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ_mem_m : ϖ ∈ m := (IsLocalRing.mem_maximalIdeal ϖ).mpr hϖ.not_isUnit
  have hϖ_ne : algebraMap R B ϖ ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R B)).mpr hϖ.ne_zero
  have hq_ne_bot : q ≠ ⊥ := by
    intro hbot
    have hmem : algebraMap R B ϖ ∈ q := by
      have : ϖ ∈ q.under R := by rw [hq_under]; exact hϖ_mem_m
      exact this
    rw [hbot, Ideal.mem_bot] at hmem
    exact hϖ_ne hmem
  -- Adjust `a₀` to `a₁` with `a₁ ≡ a₀ (mod q)` and `aeval a₁ P ∈ q \ q^2`.
  have ha₁_ex : ∃ a₁ : B, Ideal.Quotient.mk q a₁ = pb.gen ∧
      Polynomial.aeval a₁ P ∈ q ∧ Polynomial.aeval a₁ P ∉ q ^ 2 := by
    by_cases hsq : Polynomial.aeval a₀ P ∈ q ^ 2
    · -- Pick `t ∈ q \ q^2` (exists since `q ^ 2 < q` in a Dedekind domain).
      have hlt : q ^ 2 < q := by
        refine lt_of_le_of_ne (Ideal.pow_le_self (by norm_num)) fun heq => ?_
        have h1 : q * q = q * ⊤ := by rw [← pow_two, heq, Ideal.mul_top]
        have hqtop : q = ⊤ := mul_left_cancel₀ hq_ne_bot h1
        exact Ideal.IsMaximal.ne_top inferInstance hqtop
      obtain ⟨t, htq, htnsq⟩ := SetLike.exists_of_lt hlt
      refine ⟨a₀ + t, ?_, ?_, ?_⟩
      · rw [map_add, ha₀, Ideal.Quotient.eq_zero_iff_mem.mpr htq, add_zero]
      · have hdiff := aeval_add_sub_mem_sq q P a₀ htq
        have h1 := Ideal.pow_le_self (show 2 ≠ 0 by norm_num) hdiff
        have h2 := q.add_mem h1 (q.add_mem hPa₀_mem
          (q.mul_mem_right (Polynomial.aeval a₀ (Polynomial.derivative P)) htq))
        simpa [sub_add_cancel] using h2
      · intro hmem
        have hdiff := aeval_add_sub_mem_sq q P a₀ htq
        have hprod : t * Polynomial.aeval a₀ (Polynomial.derivative P) ∈ q ^ 2 := by
          have h1 := (q ^ 2).sub_mem ((q ^ 2).sub_mem hmem hdiff) hsq
          simpa using h1
        -- `q^2 ∣ span {t} * span {P'(a₀)}` and `q` is coprime to `span {P'(a₀)}`
        have hcop : IsCoprime q (Ideal.span {Polynomial.aeval a₀ (Polynomial.derivative P)}) := by
          rw [Ideal.isCoprime_iff_sup_eq]
          by_contra hne
          have hqeq : q = q ⊔ Ideal.span {Polynomial.aeval a₀ (Polynomial.derivative P)} :=
            (inferInstance : q.IsMaximal).eq_of_le hne le_sup_left
          exact hP'a₀_notMem (hqeq ▸ Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
        have hcop2 : IsCoprime (q ^ 2) (Ideal.span {Polynomial.aeval a₀ (Polynomial.derivative P)}) :=
          hcop.pow_left
        have hdvd : q ^ 2 ∣ Ideal.span {t} * Ideal.span {Polynomial.aeval a₀ (Polynomial.derivative P)} := by
          rw [Ideal.dvd_iff_le, Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
          exact hprod
        have hdvd_t : q ^ 2 ∣ Ideal.span {t} := hcop2.dvd_of_dvd_mul_right hdvd
        exact htnsq ((Ideal.span_singleton_le_iff_mem (q ^ 2)).mp (Ideal.dvd_iff_le.mp hdvd_t))
    · exact ⟨a₀, ha₀, hPa₀_mem, hsq⟩
  obtain ⟨a₁, ha₁_mk, hPa₁_q, hPa₁_nsq⟩ := ha₁_ex
  -- Collect all other maximal ideals of `B`: they are prime factors of `I_ϖ := span {algebraMap R B ϖ}`.
  let Iϖ : Ideal B := Ideal.span {algebraMap R B ϖ}
  have hIϖ_ne : Iϖ ≠ ⊥ := by
    intro hbot
    exact hϖ_ne ((Ideal.span_singleton_eq_bot).mp hbot)
  let Smax : Finset (Ideal B) := (UniqueFactorizationMonoid.normalizedFactors Iϖ).toFinset
  have hmem_Smax : ∀ (q' : Ideal B), q'.IsMaximal → q' ∈ Smax := by
    intro q' hq'
    have hle : Iϖ ≤ q' := by
      rw [Ideal.span_singleton_le_iff_mem]
      have : ϖ ∈ q'.under R := by rw [hm_eq q' hq']; exact hϖ_mem_m
      exact this
    have hdvd : q' ∣ Iϖ := Ideal.dvd_iff_le.mpr hle
    have hq'_ne : q' ≠ ⊥ := by
      intro hbot
      have : Iϖ ≤ ⊥ := hbot ▸ hle
      exact hIϖ_ne (le_bot_iff.mp this)
    have hq'_prime : Prime q' := (Ideal.prime_iff_isPrime hq'_ne).mpr hq'.isPrime
    obtain ⟨p', hp'mem, hp'assoc⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hIϖ_ne hq'_prime.irreducible hdvd
    have heq : p' = q' := (ideal_eq_of_associated hp'assoc).symm
    subst heq
    exact Multiset.mem_toFinset.mpr hp'mem
  -- Every element of `S' := Smax.erase q` is a prime (hence maximal) ideal `≠ q`.
  let S' : Finset (Ideal B) := Smax.erase q
  let J : Ideal B := ∏ q' ∈ S', q'
  have hJ_cop : IsCoprime (q ^ 2) J := by
    refine IsCoprime.pow_left (IsCoprime.prod_right fun q' hq' => ?_)
    have hq'_ne_q : q' ≠ q := (Finset.mem_erase.mp hq').1
    have hq'_fac : q' ∈ UniqueFactorizationMonoid.normalizedFactors Iϖ :=
      Multiset.mem_toFinset.mp (Finset.mem_erase.mp hq').2
    have hq'_prime : Prime q' :=
      UniqueFactorizationMonoid.prime_of_normalized_factor q' hq'_fac
    have hq'_max : q'.IsMaximal :=
      ((Ideal.prime_iff_isPrime hq'_prime.ne_zero).mp hq'_prime).isMaximal hq'_prime.ne_zero
    rw [Ideal.isCoprime_iff_sup_eq]
    exact Ideal.IsMaximal.coprime_of_ne inferInstance hq'_max hq'_ne_q.symm
  -- Pick `c ∈ {0, 1} ⊆ R` with `mk q a₁ ≠ mk q (algebraMap R B c)`.
  let c : R := if Ideal.Quotient.mk q a₁ = 0 then 1 else 0
  have hc_ne : a₁ - algebraMap R B c ∉ q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← ne_eq, sub_ne_zero]
    dsimp only [c]
    split_ifs with h0
    · rw [h0, map_one, map_one]; exact zero_ne_one
    · rw [map_zero, map_zero]; exact h0
  -- CRT using `x + y = 1` with `x ∈ q^2`, `y ∈ J`: set `a = y * a₁ + x * c`.
  rw [Ideal.isCoprime_iff_exists] at hJ_cop
  obtain ⟨x, hx, y, hy, hxy⟩ := hJ_cop
  let a : B := y * a₁ + x * algebraMap R B c
  have ha_sub_a₁ : a - a₁ ∈ q ^ 2 := by
    have heq : a - a₁ = x * (algebraMap R B c - a₁) := by
      calc a - a₁ = y * a₁ + x * algebraMap R B c - (x + y) * a₁ := by rw [hxy, one_mul]
        _ = x * (algebraMap R B c - a₁) := by ring
    rw [heq]
    exact (q ^ 2).mul_mem_right _ hx
  have ha_sub_c : a - algebraMap R B c ∈ J := by
    have heq : a - algebraMap R B c = y * (a₁ - algebraMap R B c) := by
      calc a - algebraMap R B c = y * a₁ + x * algebraMap R B c - (x + y) * algebraMap R B c := by
            rw [hxy, one_mul]
        _ = y * (a₁ - algebraMap R B c) := by ring
    rw [heq]
    exact J.mul_mem_right _ hy
  have ha_mk : Ideal.Quotient.mk q a = pb.gen := by
    have hq_sub : a - a₁ ∈ q := Ideal.pow_le_self (show 2 ≠ 0 by norm_num) ha_sub_a₁
    rw [← ha₁_mk]
    exact sub_eq_zero.mp (by rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]; exact hq_sub)
  have hPa_sub : Polynomial.aeval a P - Polynomial.aeval a₁ P ∈ q ^ 2 := by
    have h1 := aeval_add_sub_mem_sq q P a₁ (Ideal.pow_le_self (show 2 ≠ 0 by norm_num) ha_sub_a₁)
    rw [add_sub_cancel] at h1
    have h2 : (a - a₁) * Polynomial.aeval a₁ (Polynomial.derivative P) ∈ q ^ 2 :=
      (q ^ 2).mul_mem_right _ ha_sub_a₁
    have h3 := (q ^ 2).add_mem h1 h2
    simpa [sub_add_eq_sub_sub, add_sub_cancel_right] using h3
  have hPa_q : Polynomial.aeval a P ∈ q := by
    have h1 := q.add_mem (Ideal.pow_le_self (show 2 ≠ 0 by norm_num) hPa_sub) hPa₁_q
    simpa [sub_add_cancel] using h1
  have hPa_nsq : Polynomial.aeval a P ∉ q ^ 2 := fun hmem =>
    hPa₁_nsq (by simpa using (q ^ 2).sub_mem hmem hPa_sub)
  have hPa_ne : Polynomial.aeval a P ≠ 0 := fun h0 =>
    hPa_nsq (by rw [h0]; exact (q ^ 2).zero_mem)
  -- `v := a - c` lies outside `q` and inside every other maximal ideal `q' ≠ q`.
  let v : B := a - algebraMap R B c
  have hv_notMem_q : v ∉ q := fun hvq =>
    hc_ne (by
      have h1 := q.sub_mem hvq (Ideal.pow_le_self (show 2 ≠ 0 by norm_num) ha_sub_a₁)
      simpa [v] using h1)
  have hv_mem_other : ∀ (q' : Ideal B), q'.IsMaximal → q' ≠ q → v ∈ q' := by
    intro q' hq' hne
    have hmemS' : q' ∈ S' := Finset.mem_erase.mpr ⟨hne, hmem_Smax q' hq'⟩
    have hJle : J ≤ q' := Ideal.prod_le_inf.trans (Finset.inf_le hmemS')
    exact hJle ha_sub_c
  -- Factor `Ideal.span {aeval a P} = q * K_id` with `¬ q ∣ K_id`, so `v ^ N ∈ K_id`.
  let IP : Ideal B := Ideal.span {Polynomial.aeval a P}
  have hIP_ne : IP ≠ ⊥ := fun hbot => hPa_ne (Ideal.span_singleton_eq_bot.mp hbot)
  have hq_dvd_IP : q ∣ IP := Ideal.dvd_iff_le.mpr (Ideal.span_singleton_le_iff_mem q |>.mpr hPa_q)
  obtain ⟨Kid, hKid⟩ := hq_dvd_IP
  have hKid_ne : Kid ≠ ⊥ := fun h0 => hIP_ne (by rw [hKid, h0, Ideal.mul_bot])
  have hq_not_dvd_Kid : ¬ (q ∣ Kid) := by
    intro hqK
    have hq2 : q ^ 2 ∣ IP := by
      rw [hKid, pow_two]
      exact mul_dvd_mul_left q hqK
    exact hPa_nsq ((Ideal.span_singleton_le_iff_mem (q ^ 2)).mp (Ideal.dvd_iff_le.mp hq2))
  let facK : Multiset (Ideal B) := UniqueFactorizationMonoid.normalizedFactors Kid
  have hfacK_prod : facK.prod = Kid :=
    ideal_eq_of_associated (UniqueFactorizationMonoid.prod_normalizedFactors hKid_ne)
  have hv_pow_Kid : v ^ facK.card ∈ Kid := by
    rw [← hfacK_prod]
    have hprod_mem : ∀ (M : Multiset (Ideal B)), (∀ q' ∈ M, v ∈ q') → v ^ M.card ∈ M.prod := by
      intro M hM
      induction M using Multiset.induction_on with
      | empty => simp
      | cons q' M' ih =>
        rw [Multiset.card_cons, pow_succ', Multiset.prod_cons]
        exact Ideal.mul_mem_mul (hM q' (Multiset.mem_cons_self _ _))
          (ih fun r hr => hM r (Multiset.mem_cons_of_mem hr))
    refine hprod_mem facK fun q' hq' => ?_
    have hq'_prime : Prime q' := UniqueFactorizationMonoid.prime_of_normalized_factor q' hq'
    have hq'_max : q'.IsMaximal :=
      ((Ideal.prime_iff_isPrime hq'_prime.ne_zero).mp hq'_prime).isMaximal hq'_prime.ne_zero
    have hq'_ne : q' ≠ q := by
      intro heq
      subst heq
      exact hq_not_dvd_Kid (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq')
    exact hv_mem_other q' hq'_max hq'_ne
  -- Now apply the Cramer trick to `Q := B ⧸ T.toSubmodule` over `T := Algebra.adjoin R {a}`!
  let T : Subalgebra R B := Algebra.adjoin R ({a} : Set B)
  let pT : Ideal T := q.comap T.val.toRingHom
  have hpT_prime : pT.IsPrime := Ideal.IsPrime.comap T.val.toRingHom
  let vT : T := ⟨v, T.sub_mem (Algebra.subset_adjoin (Set.mem_singleton a)) (T.algebraMap_mem c)⟩
  let uT : T := vT ^ facK.card
  have huT_notMem : uT ∉ pT := by
    have hvT_notMem : vT ∉ pT := hv_notMem_q
    exact fun hu => hvT_notMem (hpT_prime.mem_of_pow_mem facK.card hu)
  have hPa_mem_T : Polynomial.aeval a P ∈ T := by
    rw [Polynomial.aeval_eq_sum_range]
    refine T.sum_mem fun k _ => ?_
    rw [Algebra.smul_def]
    exact T.mul_mem (T.algebraMap_mem _) (T.pow_mem (Algebra.subset_adjoin (Set.mem_singleton a)) k)
  let PaT : T := ⟨Polynomial.aeval a P, hPa_mem_T⟩
  have hPaT_mem : PaT ∈ pT := hPa_q
  -- View `B` as a finite `T`-module and let `Q := B ⧸ T.toSubmodule`.
  let Tsub : Submodule T B :=
    { carrier := (T : Set B)
      add_mem' := T.add_mem
      zero_mem' := T.zero_mem
      smul_mem' := fun t _ hx => T.mul_mem t.2 hx }
  let Q := B ⧸ Tsub
  have : Module.Finite T B := Module.Finite.of_restrictScalars_finite R T B
  have : Module.Finite T Q := Module.Finite.of_surjective (Submodule.mkQ Tsub)
    (Submodule.mkQ_surjective Tsub)
  -- Show `∀ x : Q, uT • x ∈ pT • ⊤`.
  have hsmul_le : ∀ x : Q, uT • x ∈ pT • (⊤ : Submodule T Q) := by
    intro x
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective Tsub x
    -- Since `B / q = (R / m)[ā]`, find `t ∈ T` with `b - t ∈ q`.
    have hsurj : Ideal.Quotient.mk q b ∈ Algebra.adjoin (R ⧸ m) ({pb.gen} : Set (B ⧸ q)) := by
      rw [pb.adjoin_gen_eq_top]; trivial
    have hex_t : ∃ t : T, b - (t : B) ∈ q := by
      refine Algebra.adjoin_induction (p := fun y _ => ∃ t : T, Ideal.Quotient.mk q (t : B) = y)
        ?_ ?_ ?_ ?_ hsurj |> fun ⟨t, ht⟩ => ⟨t, ?_⟩
      · rintro _ rfl
        exact ⟨⟨a, Algebra.subset_adjoin (Set.mem_singleton a)⟩, ha_mk⟩
      · intro rbar
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective rbar
        exact ⟨⟨algebraMap R B r, T.algebraMap_mem r⟩, rfl⟩
      · rintro _ _ _ _ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
        exact ⟨t₁ + t₂, by simp [ht₁, ht₂]⟩
      · rintro _ _ _ _ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
        exact ⟨t₁ * t₂, by simp [ht₁, ht₂]⟩
      · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ht, sub_self]
    obtain ⟨t, hbt⟩ := hex_t
    -- `uT * (b - t) ∈ v^N * q ⊆ Kid * q = IP = span {PaT}`!
    have hprod : (uT : B) * (b - (t : B)) ∈ IP := by
      rw [hKid, mul_comm]
      exact Ideal.mul_mem_mul hv_pow_Kid hbt
    rw [Ideal.mem_span_singleton] at hprod
    obtain ⟨z, hz⟩ := hprod
    have hmk_eq : uT • Submodule.mkQ Tsub b = PaT • Submodule.mkQ Tsub z := by
      have h1 : uT • Submodule.mkQ Tsub b = Submodule.mkQ Tsub ((uT : B) * (b - (t : B))) := by
        rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
        change (uT : B) * b - (uT : B) * (b - (t : B)) ∈ (T : Set B)
        have : (uT : B) * b - (uT : B) * (b - (t : B)) = (uT : B) * (t : B) := by ring
        rw [this]
        exact T.mul_mem uT.2 t.2
      rw [h1, hz, ← map_smul]
      rfl
    rw [hmk_eq]
    exact Submodule.smul_mem_smul hPaT_mem Submodule.mem_top
  obtain ⟨wT, hwT_notMem, hwT_ann⟩ := exists_annihilator_notMem_of_smul_le pT huT_notMem hsmul_le
  refine ⟨a, (wT : B), ?_, hwT_notMem, ?_⟩
  · rw [mem_conductor_iff]
    intro b
    have h0 := hwT_ann (Submodule.mkQ Tsub b)
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    exact h0
  · -- From `s ∈ conductor R a` and `s ≠ 0`, prove `Algebra.adjoin F {algebraMap B M a} = ⊤`!
    have hw_ne : (wT : B) ≠ 0 := fun h0 => hwT_notMem (by change (wT : B) ∈ q; rw [h0]; exact q.zero_mem)
    rw [eq_top_iff]
    intro z _
    obtain ⟨⟨b₁, b₂⟩, hb₂⟩ := IsLocalization.surj B⁰ z
    have hb₂_ne : (b₂ : B) ≠ 0 := nonZeroDivisors.ne_zero b₂.2
    have hwb₁ : (wT : B) * b₁ ∈ Algebra.adjoin R ({a} : Set B) := by
      have h0 := hwT_ann (Submodule.mkQ Tsub b₁)
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
      exact h0
    have hwb₂ : (wT : B) * (b₂ : B) ∈ Algebra.adjoin R ({a} : Set B) := by
      have h0 := hwT_ann (Submodule.mkQ Tsub (b₂ : B))
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
      exact h0
    let A_F : Subalgebra F M := Algebra.adjoin F ({algebraMap B M a} : Set M)
    have hmem_F : ∀ b : B, b ∈ Algebra.adjoin R ({a} : Set B) → algebraMap B M b ∈ A_F := by
      intro b hb
      refine Algebra.adjoin_induction (p := fun y _ => algebraMap B M y ∈ A_F) ?_ ?_ ?_ ?_ hb
      · rintro _ rfl; exact Algebra.subset_adjoin (Set.mem_singleton _)
      · intro r
        rw [← IsScalarTower.algebraMap_apply R B M, IsScalarTower.algebraMap_apply R F M]
        exact A_F.algebraMap_mem _
      · intro u₁ u₂ _ _ h1 h2
        have hadd : algebraMap B M (u₁ + u₂) = algebraMap B M u₁ + algebraMap B M u₂ := map_add _ _ _
        rw [hadd]; exact A_F.add_mem h1 h2
      · intro u₁ u₂ _ _ h1 h2
        have hmul : algebraMap B M (u₁ * u₂) = algebraMap B M u₁ * algebraMap B M u₂ := map_mul _ _ _
        rw [hmul]; exact A_F.mul_mem h1 h2
    have hnum : algebraMap B M ((wT : B) * b₁) ∈ A_F := hmem_F _ hwb₁
    have hden : algebraMap B M ((wT : B) * (b₂ : B)) ∈ A_F := hmem_F _ hwb₂
    have hden_ne : algebraMap B M ((wT : B) * (b₂ : B)) ≠ 0 :=
      (map_ne_zero_iff _ (IsIntegralClosure.algebraMap_injective B R M)).mpr
        (mul_ne_zero hw_ne hb₂_ne)
    -- `A_F` is finite-dimensional over `F`, hence closed under inverses!
    have : FiniteDimensional F A_F := inferInstance
    have hfield : IsField A_F :=
      (Algebra.IsIntegral.isField_iff_isField (R := F) (S := A_F)
        (algebraMap F A_F).injective).mp (Field.toIsField F)
    obtain ⟨inv_den, hinv_den⟩ := hfield.mul_inv_cancel (show (⟨algebraMap B M ((wT : B) * (b₂ : B)), hden⟩ : A_F) ≠ 0 by
      intro h0; exact hden_ne (congrArg Subtype.val h0))
    have hinv_val : (inv_den : M) = (algebraMap B M ((wT : B) * (b₂ : B)))⁻¹ := by
      have h1 : algebraMap B M ((wT : B) * (b₂ : B)) * (inv_den : M) = 1 :=
        congrArg Subtype.val hinv_den
      exact eq_inv_of_mul_eq_one_right h1
    have hz_eq : z = algebraMap B M ((wT : B) * b₁) * (inv_den : M) := by
      rw [hinv_val]
      have h1 : z * algebraMap B M ((wT : B) * (b₂ : B)) = algebraMap B M ((wT : B) * b₁) := by
        rw [map_mul, map_mul, mul_left_comm, mul_comm (algebraMap B M (wT : B))]
        have hb₂' : z * algebraMap B M (b₂ : B) = algebraMap B M b₁ := hb₂
        rw [hb₂', mul_comm]
      exact (eq_mul_inv_iff_mul_eq₀ hden_ne).mpr h1
    rw [hz_eq]
    exact Subalgebra.mul_mem _ hnum inv_den.2

/-- Polynomial chain rule in `Ω[B⁄K]`: for any `g : R[X]` and `a : B`,
`D(aeval a g) - aeval a g' • D(a)` lies in the `B`-span of `range (map K K R B)`. -/
private lemma kaehler_D_aeval_sub_mem_span
    {K R B : Type u} [CommRing K] [CommRing R] [CommRing B]
    [Algebra K R] [Algebra K B] [Algebra R B] [IsScalarTower K R B]
    (a : B) (g : R[X]) :
    KaehlerDifferential.D K B (Polynomial.aeval a g) -
      Polynomial.aeval a (Polynomial.derivative g) • KaehlerDifferential.D K B a ∈
        Submodule.span B (Set.range (KaehlerDifferential.map K K R B)) := by
  let MR : Submodule B (KaehlerDifferential K B) :=
    Submodule.span B (Set.range (KaehlerDifferential.map K K R B))
  induction g using Polynomial.induction_on' with
  | add g₁ g₂ h₁ h₂ =>
    have heq :
        KaehlerDifferential.D K B (Polynomial.aeval a (g₁ + g₂)) -
          Polynomial.aeval a (Polynomial.derivative (g₁ + g₂)) • KaehlerDifferential.D K B a =
        (KaehlerDifferential.D K B (Polynomial.aeval a g₁) -
          Polynomial.aeval a (Polynomial.derivative g₁) • KaehlerDifferential.D K B a) +
        (KaehlerDifferential.D K B (Polynomial.aeval a g₂) -
          Polynomial.aeval a (Polynomial.derivative g₂) • KaehlerDifferential.D K B a) := by
      simp only [map_add, add_smul]
      abel
    rw [heq]
    exact MR.add_mem h₁ h₂
  | monomial n r =>
    cases n with
    | zero =>
      simp only [Polynomial.aeval_monomial, pow_zero, mul_one, Polynomial.derivative_monomial,
        Nat.cast_zero, mul_zero, map_zero, zero_smul, sub_zero]
      exact Submodule.subset_span ⟨KaehlerDifferential.D K R r, KaehlerDifferential.map_D K K R B r⟩
    | succ k =>
      have h1 :
          KaehlerDifferential.D K B (Polynomial.aeval a (Polynomial.monomial (k + 1) r)) -
            Polynomial.aeval a (Polynomial.derivative (Polynomial.monomial (k + 1) r)) •
              KaehlerDifferential.D K B a =
          a ^ (k + 1) • KaehlerDifferential.map K K R B (KaehlerDifferential.D K R r) := by
        simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial,
          Nat.add_sub_cancel, map_mul, map_natCast, Derivation.leibniz, KaehlerDifferential.map_D]
        rw [Derivation.leibniz_pow, Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul B (k + 1),
          smul_smul, smul_smul, add_sub_cancel_left]
      rw [h1]
      exact MR.smul_mem _ (Submodule.subset_span ⟨KaehlerDifferential.D K R r, rfl⟩)

/-- Multiplying any `p`-form `θ ∈ Ω^p_{B/K}` by `s ^ p * f'(a)` (where `s ∈ conductor R a` and
`f = minpoly R a`) lands in the `B`-span of `range (deRhamMap (R → B) p)`. -/
private lemma deRham_conductor_derivative_mem_span
    {K R B : Type u} [CommRing K] [CommRing R] [CommRing B]
    [Algebra K R] [Algebra K B] [Algebra R B] [IsScalarTower K R B]
    (a s : B) (hs : s ∈ conductor R a) (ha : IsIntegral R a) (p : ℕ)
    (θ : deRhamModule K B p) :
    (s ^ p * Polynomial.aeval a (Polynomial.derivative (minpoly R a))) • θ ∈
      Submodule.span B (Set.range (deRhamMap (IsScalarTower.toAlgHom K R B) p)) := by
  let MR : Submodule B (KaehlerDifferential K B) :=
    Submodule.span B (Set.range (KaehlerDifferential.map K K R B))
  let M0 : Submodule B (KaehlerDifferential K B) :=
    MR ⊔ Submodule.span B {KaehlerDifferential.D K B a}
  -- Step 1: `D(x) ∈ M0` for all `x ∈ R[a]`.
  have hD_adjoin : ∀ x ∈ Algebra.adjoin R ({a} : Set B), KaehlerDifferential.D K B x ∈ M0 := by
    intro x hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · rintro _ rfl
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    · intro r
      exact Submodule.mem_sup_left
        (Submodule.subset_span ⟨KaehlerDifferential.D K R r, KaehlerDifferential.map_D K K R B r⟩)
    · intro _ _ _ _ h1 h2
      rw [map_add]; exact M0.add_mem h1 h2
    · intro x y _ _ h1 h2
      rw [Derivation.leibniz]
      exact M0.add_mem (M0.smul_mem _ h2) (M0.smul_mem _ h1)
  -- Step 2: `s • ω ∈ M0` for all `ω ∈ Ω[B⁄K]`.
  have hs_mul : ∀ ω : KaehlerDifferential K B, s • ω ∈ M0 := by
    intro ω
    have hmem : ω ∈ Submodule.span B (Set.range (KaehlerDifferential.D K B)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨b, rfl⟩
      have hsb : s * b ∈ Algebra.adjoin R ({a} : Set B) := hs b
      have hs1 : s ∈ Algebra.adjoin R ({a} : Set B) := conductor_subset_adjoin hs
      have heq : s • KaehlerDifferential.D K B b =
          KaehlerDifferential.D K B (s * b) - b • KaehlerDifferential.D K B s := by
        rw [Derivation.leibniz, add_sub_cancel_right]
      rw [heq]
      exact M0.sub_mem (hD_adjoin _ hsb) (M0.smul_mem _ (hD_adjoin _ hs1))
    · simp
    · intro u v _ _ hu hv; rw [smul_add]; exact M0.add_mem hu hv
    · intro b u _ hu; rw [smul_comm]; exact M0.smul_mem _ hu
  -- Step 3: `f'(a) • D(a) ∈ MR`.
  let f' : B := Polynomial.aeval a (Polynomial.derivative (minpoly R a))
  have hf'_D : f' • KaehlerDifferential.D K B a ∈ MR := by
    have h0 := kaehler_D_aeval_sub_mem_span (K := K) a (minpoly R a)
    rw [minpoly.aeval R a, map_zero, zero_sub] at h0
    simpa [f'] using MR.neg_mem h0
  -- Step 4: Define `E k := Submodule.span B (range (deRhamMap (R → B) k))` viewed inside `DeRhamAlg K B`.
  let E : ℕ → Submodule B (DeRhamAlg K B) := fun k =>
    (Submodule.span B (Set.range (deRhamMap (IsScalarTower.toAlgHom K R B) k))).map
      (⋀[B]^k (KaehlerDifferential K B)).subtype
  have hE_mul : ∀ {k : ℕ} {ω : KaehlerDifferential K B} {x : DeRhamAlg K B},
      ω ∈ MR → x ∈ E k → ExteriorAlgebra.ι B ω * x ∈ E (k + 1) := by
    intro k ω x hω hx
    refine Submodule.span_induction (p := fun ω _ => ExteriorAlgebra.ι B ω * x ∈ E (k + 1))
      ?_ ?_ ?_ ?_ hω
    · rintro _ ⟨η, rfl⟩
      have hmemE : x ∈ Submodule.span B
          ((⋀[B]^k (KaehlerDifferential K B)).subtype ''
            Set.range (deRhamMap (IsScalarTower.toAlgHom K R B) k)) := by
        simpa [E, Submodule.map_span] using hx
      refine Submodule.span_induction
        (p := fun y _ => ExteriorAlgebra.ι B (KaehlerDifferential.map K K R B η) * y ∈ E (k + 1))
        ?_ ?_ ?_ ?_ hmemE
      · rintro _ ⟨_, ⟨ξ, rfl⟩, rfl⟩
        have h1 : ExteriorAlgebra.ι R η ∈ ⋀[R]^1 (KaehlerDifferential K R) := by simp
        have hmul_R : ExteriorAlgebra.ι R η * ξ.1 ∈ ⋀[R]^(k + 1) (KaehlerDifferential K R) := by
          have hm := SetLike.GradedMul.mul_mem h1 ξ.2
          rwa [show 1 + k = k + 1 by omega] at hm
        have hkaeh : kaehlerMap (IsScalarTower.toAlgHom K R B) η =
            KaehlerDifferential.map K K R B η := by
          have hmem' : η ∈ Submodule.span R (Set.range (KaehlerDifferential.D K R)) := by
            rw [KaehlerDifferential.span_range_derivation]; trivial
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem'
          · rintro _ ⟨r, rfl⟩; rw [kaehlerMap_D, KaehlerDifferential.map_D]; rfl
          · simp
          · intro u v _ _ hu hv; simp [map_add, hu, hv]
          · intro r u _ hu; rw [kaehlerMap_smul, map_smul, hu, ← algebraMap_smul B r]; rfl
        have hprod : ExteriorAlgebra.ι B (KaehlerDifferential.map K K R B η) *
            ((⋀[B]^k (KaehlerDifferential K B)).subtype (deRhamMap (IsScalarTower.toAlgHom K R B) k ξ)) =
            (deRhamMap (IsScalarTower.toAlgHom K R B) (k + 1) ⟨ExteriorAlgebra.ι R η * ξ.1, hmul_R⟩).1 := by
          simp [deRhamMap_coe, map_mul, deRhamAlgMap_ι, hkaeh]
        rw [hprod]
        exact ⟨_, Submodule.subset_span ⟨⟨ExteriorAlgebra.ι R η * ξ.1, hmul_R⟩, rfl⟩, rfl⟩
      · simp
      · intro u v _ _ hu hv; rw [mul_add]; exact (E (k + 1)).add_mem hu hv
      · intro b u _ hu; rw [mul_smul_comm]; exact (E (k + 1)).smul_mem b hu
    · simp
    · intro u v _ _ hu hv; rw [map_add, add_mul]; exact (E (k + 1)).add_mem hu hv
    · intro b u _ hu; rw [map_smul, smul_mul_assoc]; exact (E (k + 1)).smul_mem b hu
  -- Step 5: Every `k`-fold wedge of elements in `M0` lies in `E k` (if `k = 0`) or
  -- `E k + ι(Da) * E (k - 1)` (if `k ≥ 1`), so multiplying by `f'` lands in `E k`!
  have hwedge_M0 : ∀ (k : ℕ) (v : Fin k → KaehlerDifferential K B),
      (∀ i, v i ∈ M0) →
      match k with
      | 0 => ExteriorAlgebra.ιMulti B 0 v ∈ E 0
      | m + 1 => ∃ e₁ ∈ E (m + 1), ∃ e₂ ∈ E m,
          ExteriorAlgebra.ιMulti B (m + 1) v = e₁ + ExteriorAlgebra.ι B (KaehlerDifferential.D K B a) * e₂ := by
    intro k
    induction k with
    | zero =>
      intro v _
      dsimp only
      have h1 : ExteriorAlgebra.ιMulti B 0 v = 1 := by simp [ExteriorAlgebra.ιMulti_apply]
      rw [h1]
      have h1R : (1 : DeRhamAlg K R) ∈ ⋀[R]^0 (KaehlerDifferential K R) := by
        have : (1 : DeRhamAlg K R) = ExteriorAlgebra.ιMulti R 0 Fin.elim0 := by
          simp [ExteriorAlgebra.ιMulti_apply]
        rw [this]; exact ExteriorAlgebra.ιMulti_range R 0 (Set.mem_range_self _)
      refine ⟨deRhamMap (IsScalarTower.toAlgHom K R B) 0 ⟨1, h1R⟩,
        Submodule.subset_span ⟨⟨1, h1R⟩, rfl⟩, by simp [deRhamMap_coe]⟩
    | succ m ih =>
      intro v hv
      dsimp only
      have hv0 : v 0 ∈ MR ⊔ Submodule.span B {KaehlerDifferential.D K B a} := hv 0
      rw [Submodule.mem_sup] at hv0
      obtain ⟨r₀, hr₀, d₀, hd₀, hsum0⟩ := hv0
      rw [Submodule.mem_span_singleton] at hd₀
      obtain ⟨c₀, rfl⟩ := hd₀
      have hsplit : ExteriorAlgebra.ιMulti B (m + 1) v =
          ExteriorAlgebra.ι B (v 0) * ExteriorAlgebra.ιMulti B m (Fin.tail v) := by
        simp [ExteriorAlgebra.ιMulti_apply, Fin.tail, Matrix.vecTail]
      rw [hsplit, ← hsum0, map_add, map_smul, add_mul, smul_mul_assoc]
      cases m with
      | zero =>
        have htail : ExteriorAlgebra.ιMulti B 0 (Fin.tail v) ∈ E 0 :=
          ih (Fin.tail v) fun i => hv i.succ
        refine ⟨ExteriorAlgebra.ι B r₀ * ExteriorAlgebra.ιMulti B 0 (Fin.tail v),
          hE_mul hr₀ htail, c₀ • ExteriorAlgebra.ιMulti B 0 (Fin.tail v),
          (E 0).smul_mem c₀ htail, ?_⟩
        rw [mul_smul_comm]
      | succ k =>
        obtain ⟨e₁, he₁, e₂, he₂, htail⟩ := ih (Fin.tail v) fun i => hv i.succ
        rw [htail, mul_add, mul_add, smul_add, ← mul_assoc, ← mul_assoc]
        have hcomm : ExteriorAlgebra.ι B r₀ * ExteriorAlgebra.ι B (KaehlerDifferential.D K B a) =
            -(ExteriorAlgebra.ι B (KaehlerDifferential.D K B a) * ExteriorAlgebra.ι B r₀) :=
          eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap r₀ _)
        have hsq : ExteriorAlgebra.ι B (KaehlerDifferential.D K B a) *
            ExteriorAlgebra.ι B (KaehlerDifferential.D K B a) = 0 :=
          ExteriorAlgebra.ι_sq_zero _
        rw [hcomm, hsq, zero_mul, smul_zero, add_zero, neg_mul, mul_assoc]
        refine ⟨ExteriorAlgebra.ι B r₀ * e₁, hE_mul hr₀ he₁,
          -(ExteriorAlgebra.ι B r₀ * e₂) + c₀ • e₁,
          (E (k + 1)).add_mem ((E (k + 1)).neg_mem (hE_mul hr₀ he₂)) ((E (k + 1)).smul_mem c₀ he₁),
          ?_⟩
        rw [mul_add, mul_neg, mul_smul_comm]
        abel
  -- Step 6: Conclude `(s^p * f') • θ.1 ∈ E p` by span induction on `θ.2`, then pull back to `Submodule`.
  have hmem_E : ((s ^ p * f') • θ).1 ∈ E p := by
    have hstep : ∀ z : DeRhamAlg K B, z ∈ ⋀[B]^p (KaehlerDifferential K B) →
        (s ^ p * f') • z ∈ E p := by
      intro z hz
      rw [← ExteriorAlgebra.ιMulti_span_fixedDegree B p] at hz
      refine Submodule.span_induction (p := fun x _ => (s ^ p * f') • x ∈ E p) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨v, rfl⟩
        have hsp : s ^ p • ExteriorAlgebra.ιMulti B p v =
            ExteriorAlgebra.ιMulti B p (fun i => s • v i) := by
          have haux : ∀ (k : ℕ) (w : Fin k → KaehlerDifferential K B),
              s ^ k • ExteriorAlgebra.ιMulti B k w =
                ExteriorAlgebra.ιMulti B k (fun i => s • w i) := by
            intro k
            induction k with
            | zero => intro w; simp [ExteriorAlgebra.ιMulti_apply]
            | succ k ihk =>
              intro w
              have h1 : ExteriorAlgebra.ιMulti B (k + 1) w =
                  ExteriorAlgebra.ι B (w 0) * ExteriorAlgebra.ιMulti B k (Fin.tail w) := by
                simp [ExteriorAlgebra.ιMulti_apply, Fin.tail, Matrix.vecTail]
              have h2 : ExteriorAlgebra.ιMulti B (k + 1) (fun i => s • w i) =
                  ExteriorAlgebra.ι B (s • w 0) * ExteriorAlgebra.ιMulti B k (fun i => s • Fin.tail w i) := by
                simp [ExteriorAlgebra.ιMulti_apply, Fin.tail, Matrix.vecTail]
              rw [h1, h2, pow_succ', mul_smul, ← mul_smul_comm, ihk (Fin.tail w),
                ← smul_mul_assoc, map_smul]
          exact haux p v
        rw [mul_comm (s ^ p) f', mul_smul, hsp]
        have hM0 := hwedge_M0 p (fun i => s • v i) fun i => hs_mul (v i)
        cases p with
        | zero => exact (E 0).smul_mem f' hM0
        | succ m =>
          obtain ⟨e₁, he₁, e₂, he₂, hEq⟩ := hM0
          rw [hEq, smul_add, ← smul_mul_assoc, ← map_smul]
          exact (E (m + 1)).add_mem ((E (m + 1)).smul_mem f' he₁) (hE_mul hf'_D he₂)
      · simp
      · intro u v _ _ hu hv; rw [smul_add]; exact (E p).add_mem hu hv
      · intro b u _ hu; rw [smul_comm]; exact (E p).smul_mem b hu
    exact hstep θ.1 θ.2
  rcases hmem_E with ⟨y, hy, hyEq⟩
  have hEq : y = (s ^ p * f') • θ := Subtype.ext hyEq
  rwa [← hEq]

end DvrRegularityHelpers

/-- **Char-0 DVR Trace Regularity for Kähler `p`-Forms:**
For a characteristic-0 field `K`, a DVR `R` over `K` with free Kähler module `Ω^1_{R/K}` and
fraction field `F`, a finite field extension `M / F`, and an integral closure `B` of `R` in `M`,
every `θ ∈ Ω^p_{B/K}` satisfies `Tr_{M/F}(map θ) ∈ range (Ω^p_{R/K} → Ω^p_{F/K})`. -/
theorem dvr_trace_deRham_regular
    {K R F M : Type u} [Field K] [CharZero K]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field F] [Field M]
    [Algebra K R] [Algebra K F] [Algebra K M]
    [Algebra R F] [Algebra F M] [Algebra R M]
    [IsScalarTower K R F] [IsScalarTower K F M] [IsScalarTower K R M] [IsScalarTower R F M]
    [IsFractionRing R F] [FiniteDimensional F M]
    [Module.Free R (KaehlerDifferential K R)]
    (B : Type u) [CommRing B] [Algebra K B] [Algebra R B] [Algebra B M]
    [IsScalarTower K R B] [IsScalarTower K B M] [IsScalarTower R B M]
    [IsIntegralClosure B R M]
    (p : ℕ) (θ : deRhamModule K B p) :
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
    have : Algebra.IsSeparable F M := inferInstance
    deRhamTrace K F M p (deRhamMap (IsScalarTower.toAlgHom K B M) p θ) ∈
      LinearMap.range (deRhamMap (IsScalarTower.toAlgHom K R F) p) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : Algebra.IsSeparable F M := inferInstance
  have : IsDomain B :=
    (IsIntegralClosure.equiv R B M (integralClosure R M)).toMulEquiv.isDomain (integralClosure R M)
  have : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain R F M B
  have : IsFractionRing B M := IsIntegralClosure.isFractionRing_of_finite_extension R F M B
  have : Module.IsTorsionFree R M := Module.IsTorsionFree.trans_faithfulSMul R F M
  have : Module.IsTorsionFree R B := IsIntegralClosure.isTorsionFree R M
  have : Module.Free R (deRhamModule K R p) := inferInstance
  -- Choose an `R`-basis of `Ω^p_{R/K}` and base-change to `F`.
  let bR := Module.Free.chooseBasis R (deRhamModule K R p)
  let bF := deRhamBasisFraction (F := F) p bR
  rw [mem_range_deRhamMap_iff_coord_mem (F := F) p bR]
  intro i
  rw [coord_deRhamTrace_eq_trace_coord K F M p bF i]
  let c : M := deRhamCoordBaseChange K F M p bF i (deRhamMap (IsScalarTower.toAlgHom K B M) p θ)
  -- Show `c ∈ FractionalIdeal.dual R F (1 : FractionalIdeal B⁰ M)` via `differentIdeal R B`!
  have hdiff_mul : ∀ d ∈ differentIdeal R B,
      algebraMap B M d * c ∈ Set.range (algebraMap B M) := by
    intro d hd
    -- Consider the denominator ideal `I := {b : B | b * (d * c) ∈ range (algebraMap B M)}`.
    let I : Ideal B :=
      { carrier := {b : B | algebraMap B M b * (algebraMap B M d * c) ∈ Set.range (algebraMap B M)}
        add_mem' := fun {b₁ b₂} ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ =>
          ⟨x₁ + x₂, by rw [map_add, map_add, add_mul, hx₁, hx₂]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := fun r {b} ⟨x, hx⟩ =>
          ⟨r * x, by rw [smul_eq_mul, map_mul, map_mul, mul_assoc, hx]⟩ }
    suffices htop : I = ⊤ by
      have h1 : (1 : B) ∈ I := by rw [htop]; trivial
      simpa [I] using h1
    by_contra hne
    obtain ⟨q, hqmax, hIq⟩ := Ideal.exists_le_maximal I hne
    have : q.IsMaximal := hqmax
    obtain ⟨a, s, hs_cond, hs_notMem, ha_top⟩ := exists_conductor_notMem (K := K) (R := R) (F := F) (M := M) (B := B) q
    have ha_int : IsIntegral R a := IsIntegralClosure.isIntegral R M a
    -- Step A: `(s^p * f'(a)) • θ ∈ span B (range (deRhamMap (R → B) p))`.
    let f' : B := Polynomial.aeval a (Polynomial.derivative (minpoly R a))
    have hspan := deRham_conductor_derivative_mem_span (K := K) (R := R) (B := B) a s hs_cond ha_int p θ
    -- Push forward to `Ω^p_{M/K}` and apply `deRhamCoordBaseChange K F M p bF i`.
    have hcoord_mem : algebraMap B M (s ^ p * f') * c ∈ Set.range (algebraMap B M) := by
      have h1 : algebraMap B M (s ^ p * f') * c =
          deRhamCoordBaseChange K F M p bF i
            (deRhamMap (IsScalarTower.toAlgHom K B M) p ((s ^ p * f') • θ)) := by
        rw [deRhamMap_smul, map_smul, smul_eq_mul]
        rfl
      rw [h1]
      refine Submodule.span_induction
        (p := fun η _ => deRhamCoordBaseChange K F M p bF i
          (deRhamMap (IsScalarTower.toAlgHom K B M) p η) ∈ Set.range (algebraMap B M))
        ?_ ?_ ?_ ?_ hspan
      · rintro _ ⟨ηR, rfl⟩
        have hcomp : deRhamMap (IsScalarTower.toAlgHom K B M) p
            (deRhamMap (IsScalarTower.toAlgHom K R B) p ηR) =
            (1 : M) • deRhamMap (IsScalarTower.toAlgHom K F M) p
              (deRhamMap (IsScalarTower.toAlgHom K R F) p ηR) := by
          rw [one_smul, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
            ← deRhamMap_comp, ← deRhamMap_comp]
          have halg : (IsScalarTower.toAlgHom K B M).comp (IsScalarTower.toAlgHom K R B) =
              (IsScalarTower.toAlgHom K F M).comp (IsScalarTower.toAlgHom K R F) := by
            ext r
            change algebraMap B M (algebraMap R B r) = algebraMap F M (algebraMap R F r)
            rw [← IsScalarTower.algebraMap_apply R B M, ← IsScalarTower.algebraMap_apply R F M]
          rw [halg]
        rw [hcomp, deRhamCoordBaseChange_smul_map, one_mul, deRhamBasisFraction_coord_map]
        rw [← IsScalarTower.algebraMap_apply R F M, IsScalarTower.algebraMap_apply R B M]
        exact ⟨algebraMap R B (bR.coord i ηR), rfl⟩
      · exact ⟨0, by simp⟩
      · rintro _ _ _ _ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
        exact ⟨x₁ + x₂, by rw [map_add, map_add, map_add, hx₁, hx₂]⟩
      · rintro b _ _ ⟨x, hx⟩
        exact ⟨b * x, by
          rw [deRhamMap_smul, map_smul, smul_eq_mul, map_mul, hx]
          rfl⟩
    -- Step B: `s * d ∈ conductor R a * differentIdeal R B = Ideal.span {f'}`.
    have hsd : s * d ∈ Ideal.span {f'} := by
      rw [← conductor_mul_differentIdeal R F M a ha_top]
      exact Ideal.mul_mem_mul hs_cond hd
    rw [Ideal.mem_span_singleton] at hsd
    obtain ⟨b₀, hb₀⟩ := hsd
    -- Step C: `s ^ (p + 1) ∈ I` because `s^(p+1) * (d * c) = b₀ * (s^p * f' * c) ∈ range (algebraMap B M)`!
    have hsp1_mem : s ^ (p + 1) ∈ I := by
      obtain ⟨x, hx⟩ := hcoord_mem
      refine ⟨b₀ * x, ?_⟩
      calc algebraMap B M (b₀ * x)
          = algebraMap B M b₀ * (algebraMap B M (s ^ p * f') * c) := by rw [map_mul, hx]
        _ = algebraMap B M (s ^ p * (f' * b₀)) * c := by simp only [map_mul]; ring
        _ = algebraMap B M (s ^ p * (s * d)) * c := by rw [← hb₀]
        _ = algebraMap B M (s ^ (p + 1)) * (algebraMap B M d * c) := by
          simp only [pow_succ, map_mul]; ring
    have hs_q : s ∈ q := hqmax.isPrime.mem_of_pow_mem (p + 1) (hIq hsp1_mem)
    exact hs_notMem hs_q
  -- Deduce `c ∈ FractionalIdeal.dual R F (1 : FractionalIdeal B⁰ M)`!
  have hc_dual : c ∈ FractionalIdeal.dual R F (1 : FractionalIdeal B⁰ M) := by
    have hD_ne : (differentIdeal R B : FractionalIdeal B⁰ M) ≠ 0 := by
      rw [coeIdeal_differentIdeal R F M B]
      exact inv_ne_zero (FractionalIdeal.dual_ne_zero R F one_ne_zero)
    have hinv : (differentIdeal R B : FractionalIdeal B⁰ M)⁻¹ =
        FractionalIdeal.dual R F (1 : FractionalIdeal B⁰ M) := by
      rw [coeIdeal_differentIdeal R F M B, inv_inv]
    rw [← hinv, FractionalIdeal.mem_inv_iff hD_ne]
    intro y hy
    rw [FractionalIdeal.mem_coeIdeal] at hy
    obtain ⟨d, hd, rfl⟩ := hy
    rw [FractionalIdeal.mem_one_iff]
    rw [mul_comm]
    exact hdiff_mul d hd
  have htr := (FractionalIdeal.mem_dual (one_ne_zero : (1 : FractionalIdeal B⁰ M) ≠ 0)).mp hc_dual
    1 (FractionalIdeal.one_mem_one B⁰)
  simpa [Algebra.traceForm_apply, mul_one] using htr

/-! ## Part 2: Height-1 Prime Intersection for UFDs & Laurent 2-Form Trace Regularity -/

section UfdHeightOne

/-- In a UFD, every nonzero element factors as `ϖ ^ n * b` with `¬ (ϖ ∣ b)` for any prime `ϖ`. -/
private lemma ufd_exists_prime_pow_mul_not_dvd {A : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] {ϖ : A} (hϖ : Prime ϖ) (a : A) (ha : a ≠ 0) :
    ∃ (n : ℕ) (b : A), ¬ (ϖ ∣ b) ∧ a = ϖ ^ n * b := by
  classical
  let : NormalizationMonoid A := UniqueFactorizationMonoid.strongNormalizationMonoid.toNormalizationMonoid
  have haux : ∀ k : ℕ, ∀ x : A, x ≠ 0 →
      (UniqueFactorizationMonoid.normalizedFactors x).card ≤ k →
      ∃ (n : ℕ) (b : A), ¬ (ϖ ∣ b) ∧ x = ϖ ^ n * b := by
    intro k
    induction k with
    | zero =>
      intro x hx hcard
      refine ⟨0, x, fun hdvd => ?_, by simp⟩
      obtain ⟨y, rfl⟩ := hdvd
      have hy : y ≠ 0 := right_ne_zero_of_mul hx
      have hmul := UniqueFactorizationMonoid.normalizedFactors_mul hϖ.ne_zero hy
      have h1 : (UniqueFactorizationMonoid.normalizedFactors (ϖ * y)).card =
          (UniqueFactorizationMonoid.normalizedFactors ϖ).card +
          (UniqueFactorizationMonoid.normalizedFactors y).card := by
        rw [hmul, Multiset.card_add]
      have hϖc : (UniqueFactorizationMonoid.normalizedFactors ϖ).card = 1 := by
        rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hϖ.irreducible,
          Multiset.card_singleton]
      omega
    | succ k ih =>
      intro x hx hcard
      by_cases hdvd : ϖ ∣ x
      · obtain ⟨y, rfl⟩ := hdvd
        have hy : y ≠ 0 := right_ne_zero_of_mul hx
        have hmul := UniqueFactorizationMonoid.normalizedFactors_mul hϖ.ne_zero hy
        have hϖc : (UniqueFactorizationMonoid.normalizedFactors ϖ).card = 1 := by
          rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hϖ.irreducible,
            Multiset.card_singleton]
        have hycard : (UniqueFactorizationMonoid.normalizedFactors y).card ≤ k := by
          have h1 : (UniqueFactorizationMonoid.normalizedFactors (ϖ * y)).card =
              1 + (UniqueFactorizationMonoid.normalizedFactors y).card := by
            rw [hmul, Multiset.card_add, hϖc]
          omega
        obtain ⟨n, b, hnb, hyEq⟩ := ih y hy hycard
        exact ⟨n + 1, b, hnb, by rw [hyEq, pow_succ', mul_assoc]⟩
      · exact ⟨0, x, hdvd, by simp⟩
  exact haux (UniqueFactorizationMonoid.normalizedFactors a).card a ha le_rfl

/-- Localization of a UFD at the principal prime ideal `(ϖ)` of any prime element `ϖ` is a DVR. -/
theorem ufd_atPrime_isDiscreteValuationRing {A : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] {ϖ : A} (hϖ : Prime ϖ) :
    have : (Ideal.span ({ϖ} : Set A)).IsPrime := (Ideal.span_singleton_prime hϖ.ne_zero).mpr hϖ
    IsDiscreteValuationRing (Localization.AtPrime (Ideal.span ({ϖ} : Set A))) := by
  have hp : (Ideal.span ({ϖ} : Set A)).IsPrime := (Ideal.span_singleton_prime hϖ.ne_zero).mpr hϖ
  let p : Ideal A := Ideal.span ({ϖ} : Set A)
  let R := Localization.AtPrime p
  have hinj : Function.Injective (algebraMap A R) :=
    IsLocalization.injective R p.primeCompl_le_nonZeroDivisors
  have : IsDomain R := IsLocalization.isDomain_localization p.primeCompl_le_nonZeroDivisors
  let ϖR : R := algebraMap A R ϖ
  have hϖR_ne : ϖR ≠ 0 := (map_ne_zero_iff _ hinj).mpr hϖ.ne_zero
  have hϖR_notUnit : ¬ IsUnit ϖR := by
    have hmem : ϖR ∈ IsLocalRing.maximalIdeal R :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff R p ϖ).mpr (Ideal.subset_span rfl)
    exact (IsLocalRing.mem_maximalIdeal ϖR).mp hmem
  have hfac : ∀ {x : R}, x ≠ 0 → ∃ (n : ℕ) (u : Rˣ), x = u * ϖR ^ n := by
    intro x hx
    obtain ⟨⟨a, s⟩, hsx⟩ := IsLocalization.surj p.primeCompl x
    have ha_ne : a ≠ 0 := by
      intro ha0
      rw [ha0, map_zero] at hsx
      have hs_ne : algebraMap A R (s : A) ≠ 0 :=
        (map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero (p.primeCompl_le_nonZeroDivisors s.2))
      exact mul_ne_zero hx hs_ne hsx
    obtain ⟨n, b, hnb, rfl⟩ := ufd_exists_prime_pow_mul_not_dvd hϖ a ha_ne
    have hb_mem : b ∈ p.primeCompl := by
      change b ∉ Ideal.span ({ϖ} : Set A)
      rwa [Ideal.mem_span_singleton]
    have hb_unit : IsUnit (algebraMap A R b) := IsLocalization.map_units R ⟨b, hb_mem⟩
    have hs_unit : IsUnit (algebraMap A R (s : A)) := IsLocalization.map_units R s
    let u : Rˣ := hb_unit.unit * hs_unit.unit⁻¹
    refine ⟨n, u, ?_⟩
    have hxEq : x = algebraMap A R (ϖ ^ n * b) * ((hs_unit.unit⁻¹ : Rˣ) : R) := by
      have hs_inv : algebraMap A R (s : A) * ((hs_unit.unit⁻¹ : Rˣ) : R) = 1 :=
        hs_unit.unit.mul_inv
      calc x = x * (algebraMap A R (s : A) * ((hs_unit.unit⁻¹ : Rˣ) : R)) := by
              rw [hs_inv, mul_one]
        _ = (x * algebraMap A R (s : A)) * ((hs_unit.unit⁻¹ : Rˣ) : R) := by rw [mul_assoc]
        _ = algebraMap A R (ϖ ^ n * b) * ((hs_unit.unit⁻¹ : Rˣ) : R) := by rw [hsx]
    rw [hxEq, map_mul, map_pow]
    change ϖR ^ n * (hb_unit.unit : R) * ((hs_unit.unit⁻¹ : Rˣ) : R) =
      ((hb_unit.unit : R) * ((hs_unit.unit⁻¹ : Rˣ) : R)) * ϖR ^ n
    ring
  have hϖR_irr : Irreducible ϖR := by
    refine ⟨hϖR_notUnit, fun x y hxy => ?_⟩
    have hx : x ≠ 0 := left_ne_zero_of_mul (hxy ▸ hϖR_ne)
    have hy : y ≠ 0 := right_ne_zero_of_mul (hxy ▸ hϖR_ne)
    obtain ⟨m, u, rfl⟩ := hfac hx
    obtain ⟨k, v, rfl⟩ := hfac hy
    have hEq : ϖR = ((u * v : Rˣ) : R) * ϖR ^ (m + k) := by
      calc ϖR = (u : R) * ϖR ^ m * ((v : R) * ϖR ^ k) := hxy
        _ = ((u : R) * (v : R)) * (ϖR ^ m * ϖR ^ k) := by ring
        _ = ((u * v : Rˣ) : R) * ϖR ^ (m + k) := by rw [Units.val_mul, pow_add]
    have hmk1 : m + k = 1 := by
      by_contra hne
      rcases Nat.eq_zero_or_pos (m + k) with h0 | hpos
      · rw [h0, pow_zero, mul_one] at hEq
        exact hϖR_notUnit (hEq ▸ (u * v).isUnit)
      · have hge2 : 2 ≤ m + k := by omega
        have h1 : ϖR * 1 = ϖR * (((u * v : Rˣ) : R) * ϖR ^ (m + k - 1)) := by
          rw [mul_one, ← mul_left_comm, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m + k)]
          exact hEq
        have h1' : (1 : R) = ((u * v : Rˣ) : R) * ϖR ^ (m + k - 1) :=
          mul_left_cancel₀ hϖR_ne h1
        have hpow_unit : IsUnit (ϖR ^ (m + k - 1)) :=
          isUnit_of_mul_isUnit_right (h1'.symm ▸ isUnit_one)
        exact hϖR_notUnit ((isUnit_pow_iff (by omega : m + k - 1 ≠ 0)).mp hpow_unit)
    rcases (by omega : m = 0 ∨ k = 0) with rfl | rfl
    · left; simp [u.isUnit]
    · right; simp [v.isUnit]
  exact IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨ϖR, hϖR_irr, fun {x} hx => by
      obtain ⟨n, u, hu⟩ := hfac hx
      exact ⟨n, u, by rw [hu, mul_comm]⟩⟩

/-- **UFD Height-1 Intersection Away from `g`:** In a UFD `A₀` with fraction field `F`, an element
`x ∈ F` that is integral at every height-1 prime `(ϖ)` not dividing `g ≠ 0` lies in `A₀[g⁻¹]`. -/
lemma ufd_mem_away_of_mem_atPrime {A₀ F : Type*} [CommRing A₀] [IsDomain A₀]
    [UniqueFactorizationMonoid A₀] [Field F] [Algebra A₀ F] [IsFractionRing A₀ F]
    {g : A₀} (_hg : g ≠ 0) {x : F}
    (hloc : ∀ (ϖ : A₀), Prime ϖ → ¬ (ϖ ∣ g) →
      ∃ (a s : A₀), ¬ (ϖ ∣ s) ∧ algebraMap A₀ F s * x = algebraMap A₀ F a) :
    ∃ (N : ℕ) (r : A₀), (algebraMap A₀ F g) ^ N * x = algebraMap A₀ F r := by
  classical
  let : NormalizationMonoid A₀ := UniqueFactorizationMonoid.strongNormalizationMonoid.toNormalizationMonoid
  have hinj : Function.Injective (algebraMap A₀ F) := IsFractionRing.injective A₀ F
  have haux : ∀ k : ℕ, ∀ (y : F) (a d : A₀), d ≠ 0 →
      algebraMap A₀ F d * y = algebraMap A₀ F a →
      (UniqueFactorizationMonoid.normalizedFactors d).card ≤ k →
      (∀ (ϖ : A₀), Prime ϖ → ¬ (ϖ ∣ g) →
        ∃ (a' s' : A₀), ¬ (ϖ ∣ s') ∧ algebraMap A₀ F s' * y = algebraMap A₀ F a') →
      ∃ (N : ℕ) (r : A₀), (algebraMap A₀ F g) ^ N * y = algebraMap A₀ F r := by
    intro k
    induction k with
    | zero =>
      intro y a d hd hdy hcard _
      have hd_unit : IsUnit d := by
        by_contra hnu
        have hne : UniqueFactorizationMonoid.normalizedFactors d ≠ 0 := by
          intro h0
          have hass := UniqueFactorizationMonoid.prod_normalizedFactors hd
          rw [h0, Multiset.prod_zero] at hass
          exact hnu (associated_one_iff_isUnit.mp hass.symm)
        have hpos : 0 < (UniqueFactorizationMonoid.normalizedFactors d).card :=
          Multiset.card_pos.mpr hne
        omega
      obtain ⟨u, rfl⟩ := hd_unit
      refine ⟨0, ((u⁻¹ : A₀ˣ) : A₀) * a, ?_⟩
      rw [pow_zero, one_mul, map_mul]
      calc y = (algebraMap A₀ F ((u⁻¹ : A₀ˣ) : A₀) * algebraMap A₀ F (u : A₀)) * y := by
              rw [← map_mul, Units.inv_mul, map_one, one_mul]
        _ = algebraMap A₀ F ((u⁻¹ : A₀ˣ) : A₀) * (algebraMap A₀ F (u : A₀) * y) := by rw [mul_assoc]
        _ = algebraMap A₀ F ((u⁻¹ : A₀ˣ) : A₀) * algebraMap A₀ F a := by rw [hdy]
    | succ k ih =>
      intro y a d hd hdy hcard hyloc
      by_cases hd_unit : IsUnit d
      · obtain ⟨u, rfl⟩ := hd_unit
        refine ⟨0, ((u⁻¹ : A₀ˣ) : A₀) * a, ?_⟩
        rw [pow_zero, one_mul, map_mul]
        calc y = (algebraMap A₀ F ((u⁻¹ : A₀ˣ) : A₀) * algebraMap A₀ F (u : A₀)) * y := by
                rw [← map_mul, Units.inv_mul, map_one, one_mul]
          _ = algebraMap A₀ F ((u⁻¹ : A₀ˣ) : A₀) * (algebraMap A₀ F (u : A₀) * y) := by rw [mul_assoc]
          _ = algebraMap A₀ F ((u⁻¹ : A₀ˣ) : A₀) * algebraMap A₀ F a := by rw [hdy]
      · -- Pick a prime factor `ϖ` of `d`.
        have hne_fac : UniqueFactorizationMonoid.normalizedFactors d ≠ 0 := by
          intro h0
          have hass := UniqueFactorizationMonoid.prod_normalizedFactors hd
          rw [h0, Multiset.prod_zero] at hass
          exact hd_unit (associated_one_iff_isUnit.mp hass.symm)
        obtain ⟨ϖ, hϖmem⟩ := Multiset.exists_mem_of_ne_zero hne_fac
        have hϖ : Prime ϖ := UniqueFactorizationMonoid.prime_of_normalized_factor ϖ hϖmem
        have hϖd : ϖ ∣ d := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hϖmem
        obtain ⟨d', rfl⟩ := hϖd
        have hd' : d' ≠ 0 := right_ne_zero_of_mul hd
        have hcard' : (UniqueFactorizationMonoid.normalizedFactors d').card ≤ k := by
          have hmul := UniqueFactorizationMonoid.normalizedFactors_mul hϖ.ne_zero hd'
          have hϖc : (UniqueFactorizationMonoid.normalizedFactors ϖ).card = 1 := by
            rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hϖ.irreducible,
              Multiset.card_singleton]
          have h1 : (UniqueFactorizationMonoid.normalizedFactors (ϖ * d')).card =
              1 + (UniqueFactorizationMonoid.normalizedFactors d').card := by
            rw [hmul, Multiset.card_add, hϖc]
          omega
        by_cases hϖg : ϖ ∣ g
        · -- Case 1: `ϖ ∣ g`, so `g * y` cancels `ϖ` from the denominator!
          obtain ⟨h, hh⟩ := hϖg
          have hgdy : algebraMap A₀ F d' * (algebraMap A₀ F g * y) = algebraMap A₀ F (a * h) := by
            have h1 : algebraMap A₀ F ϖ * (algebraMap A₀ F d' * (algebraMap A₀ F g * y)) =
                algebraMap A₀ F ϖ * algebraMap A₀ F (a * h) := by
              calc algebraMap A₀ F ϖ * (algebraMap A₀ F d' * (algebraMap A₀ F g * y))
                  = algebraMap A₀ F g * (algebraMap A₀ F (ϖ * d') * y) := by
                      simp only [map_mul]; ring
                _ = algebraMap A₀ F g * algebraMap A₀ F a := by rw [hdy]
                _ = algebraMap A₀ F ϖ * algebraMap A₀ F (a * h) := by
                      rw [hh]; simp only [map_mul]; ring
            exact mul_left_cancel₀ ((map_ne_zero_iff _ hinj).mpr hϖ.ne_zero) h1
          have hgloc : ∀ (q : A₀), Prime q → ¬ (q ∣ g) →
              ∃ (a' s' : A₀), ¬ (q ∣ s') ∧
                algebraMap A₀ F s' * (algebraMap A₀ F g * y) = algebraMap A₀ F a' := by
            intro q hq hqg
            obtain ⟨a', s', hqs', hsy⟩ := hyloc q hq hqg
            exact ⟨g * a', s', hqs', by rw [mul_left_comm, hsy, map_mul]⟩
          obtain ⟨N, r, hNr⟩ := ih (algebraMap A₀ F g * y) (a * h) d' hd' hgdy hcard' hgloc
          refine ⟨N + 1, r, ?_⟩
          rw [pow_succ, mul_assoc]
          exact hNr
        · -- Case 2: `¬ (ϖ ∣ g)`, so `y` is integral at `(ϖ)` and `ϖ ∣ a`!
          obtain ⟨r₀, s₀, hϖs₀, hs₀y⟩ := hyloc ϖ hϖ hϖg
          have hmul_eq : a * s₀ = r₀ * (ϖ * d') := by
            apply hinj
            have h1 : algebraMap A₀ F (a * s₀) = algebraMap A₀ F (r₀ * (ϖ * d')) := by
              calc algebraMap A₀ F (a * s₀)
                  = algebraMap A₀ F s₀ * (algebraMap A₀ F (ϖ * d') * y) := by
                      rw [hdy, map_mul, mul_comm]
                _ = algebraMap A₀ F (ϖ * d') * (algebraMap A₀ F s₀ * y) := by ring
                _ = algebraMap A₀ F (ϖ * d') * algebraMap A₀ F r₀ := by rw [hs₀y]
                _ = algebraMap A₀ F (r₀ * (ϖ * d')) := by rw [← map_mul, mul_comm]
            exact h1
          have hϖ_as : ϖ ∣ a * s₀ := ⟨r₀ * d', by rw [hmul_eq]; ring⟩
          have hϖa : ϖ ∣ a := (hϖ.dvd_or_dvd hϖ_as).resolve_right hϖs₀
          obtain ⟨a', rfl⟩ := hϖa
          have hdy' : algebraMap A₀ F d' * y = algebraMap A₀ F a' := by
            apply mul_left_cancel₀ ((map_ne_zero_iff _ hinj).mpr hϖ.ne_zero)
            simpa [map_mul, mul_assoc] using hdy
          exact ih y a' d' hd' hdy' hcard' hyloc
  obtain ⟨⟨a, d⟩, hdx⟩ := IsLocalization.surj A₀⁰ x
  have hdx' : algebraMap A₀ F (d : A₀) * x = algebraMap A₀ F a := by
    rw [mul_comm]; exact hdx
  exact haux (UniqueFactorizationMonoid.normalizedFactors (d : A₀)).card x a d
    (nonZeroDivisors.ne_zero d.2) hdx' le_rfl hloc

/-- **UFD-Away Trace Regularity:** For a char-0 field `K`, a UFD `A₀` over `K` with free
`Ω^1_{A₀/K}`, `g ≠ 0` in `A₀`, localization `A = A₀[g⁻¹]`, fraction field `F = Frac(A₀) = Frac(A)`,
finite field extension `M / F`, and ANY integral `A`-algebra `B` mapping into `M`, every
`θ ∈ Ω^p_{B/K}` has `Tr_{M/F}(map θ) ∈ range (Ω^p_{A/K} → Ω^p_{F/K})`. -/
theorem ufd_away_trace_deRham_regular
    {K A₀ A F M : Type u} [Field K] [CharZero K]
    [CommRing A₀] [IsDomain A₀] [UniqueFactorizationMonoid A₀]
    [CommRing A] [IsDomain A] [Field F] [Field M]
    [Algebra K A₀] [Algebra K A] [Algebra K F] [Algebra K M]
    [Algebra A₀ A] [Algebra A₀ F] [Algebra A F] [Algebra F M] [Algebra A₀ M] [Algebra A M]
    [IsScalarTower K A₀ A] [IsScalarTower K A₀ F] [IsScalarTower K A F]
    [IsScalarTower K F M] [IsScalarTower K A₀ M] [IsScalarTower K A M]
    [IsScalarTower A₀ A F] [IsScalarTower A₀ F M] [IsScalarTower A F M] [IsScalarTower A₀ A M]
    {g : A₀} (hg : g ≠ 0) [IsLocalization.Away g A]
    [IsFractionRing A₀ F] [IsFractionRing A F]
    [FiniteDimensional F M]
    [Module.Free A₀ (KaehlerDifferential K A₀)]
    (B : Type u) [CommRing B] [Algebra K B] [Algebra A B] [Algebra B M]
    [IsScalarTower K A B] [IsScalarTower K B M] [IsScalarTower A B M]
    [Algebra.IsIntegral A B]
    (p : ℕ) (θ : deRhamModule K B p) :
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
    have : Algebra.IsSeparable F M := inferInstance
    deRhamTrace K F M p (deRhamMap (IsScalarTower.toAlgHom K B M) p θ) ∈
      LinearMap.range (deRhamMap (IsScalarTower.toAlgHom K A F) p) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : Algebra.IsSeparable F M := inferInstance
  have : Algebra.FormallyEtale A₀ A :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := A) (Submonoid.powers g)
  have : Module.Free A₀ (deRhamModule K A₀ p) := inferInstance
  let bA₀ := Module.Free.chooseBasis A₀ (deRhamModule K A₀ p)
  let bA := (bA₀.baseChange A).map (deRhamModuleBaseChange K A₀ A p)
  let bF := deRhamBasisFraction (F := F) p bA₀
  have hbA_apply : ∀ i, bA i = deRhamMap (IsScalarTower.toAlgHom K A₀ A) p (bA₀ i) := by
    intro i
    dsimp only [bA]
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply]
    change (1 : A) • deRhamMap (IsScalarTower.toAlgHom K A₀ A) p (bA₀ i) = _
    rw [one_smul]
  have hbF_eq : deRhamBasisFraction (F := F) p bA = bF := by
    ext i
    rw [deRhamBasisFraction_apply, deRhamBasisFraction_apply, hbA_apply, ← LinearMap.comp_apply,
      ← deRhamMap_comp]
    have halg : (IsScalarTower.toAlgHom K A F).comp (IsScalarTower.toAlgHom K A₀ A) =
        IsScalarTower.toAlgHom K A₀ F := by
      ext x
      change algebraMap A F (algebraMap A₀ A x) = algebraMap A₀ F x
      rw [← IsScalarTower.algebraMap_apply A₀ A F]
    rw [halg]
  rw [mem_range_deRhamMap_iff_coord_mem (F := F) p bA]
  intro i
  rw [hbF_eq]
  -- Apply `ufd_mem_away_of_mem_atPrime` to `x := bF.coord i (deRhamTrace ... θ)`!
  let x : F := bF.coord i (deRhamTrace K F M p (deRhamMap (IsScalarTower.toAlgHom K B M) p θ))
  have hloc : ∀ (ϖ : A₀), Prime ϖ → ¬ (ϖ ∣ g) →
      ∃ (a s : A₀), ¬ (ϖ ∣ s) ∧ algebraMap A₀ F s * x = algebraMap A₀ F a := by
    intro ϖ hϖ hϖg
    have hp : (Ideal.span ({ϖ} : Set A₀)).IsPrime := (Ideal.span_singleton_prime hϖ.ne_zero).mpr hϖ
    let pI : Ideal A₀ := Ideal.span ({ϖ} : Set A₀)
    let R := Localization.AtPrime pI
    have : IsDomain R := IsLocalization.isDomain_localization pI.primeCompl_le_nonZeroDivisors
    have : IsDiscreteValuationRing R := ufd_atPrime_isDiscreteValuationRing hϖ
    -- Equip `R` with compatible `A`, `F`, `M` algebras (`Algebra K R` and `IsScalarTower K A₀ R` come from `Localization`).
    have hunit_F : ∀ s : pI.primeCompl, IsUnit (algebraMap A₀ F (s : A₀)) := by
      intro s
      exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective A₀ F)).mpr
        (nonZeroDivisors.ne_zero (pI.primeCompl_le_nonZeroDivisors s.2)))
    let fRF : R →+* F := IsLocalization.lift hunit_F
    let algRF : Algebra R F := fRF.toAlgebra
    have hA₀RF : IsScalarTower A₀ R F :=
      IsScalarTower.of_algebraMap_eq fun a => (IsLocalization.lift_eq hunit_F a).symm
    have hKRF : IsScalarTower K R F :=
      IsScalarTower.of_algebraMap_eq fun k => by
        change algebraMap K F k = fRF (algebraMap K R k)
        rw [IsScalarTower.algebraMap_apply K A₀ R, IsLocalization.lift_eq,
          ← IsScalarTower.algebraMap_apply K A₀ F]
    let algRM : Algebra R M := ((algebraMap F M).comp fRF).toAlgebra
    have hRFM : IsScalarTower R F M := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hKRM : IsScalarTower K R M :=
      IsScalarTower.of_algebraMap_eq fun k => by
        change algebraMap K M k = algebraMap F M (fRF (algebraMap K R k))
        rw [IsScalarTower.algebraMap_apply K A₀ R, IsLocalization.lift_eq,
          ← IsScalarTower.algebraMap_apply K A₀ F,
          ← IsScalarTower.algebraMap_apply K F M]
    have hA₀RM : IsScalarTower A₀ R M :=
      IsScalarTower.of_algebraMap_eq fun a => by
        change algebraMap A₀ M a = algebraMap F M (fRF (algebraMap A₀ R a))
        rw [IsLocalization.lift_eq, ← IsScalarTower.algebraMap_apply A₀ F M]
    have hFracR : IsFractionRing R F :=
      IsFractionRing.isFractionRing_of_isDomain_of_isLocalization pI.primeCompl R F
    -- `A → R` exists because `g ∉ pI` so `algebraMap A₀ R g` is a unit in `R`!
    have hg_mem : g ∈ pI.primeCompl := by
      change g ∉ Ideal.span ({ϖ} : Set A₀)
      rwa [Ideal.mem_span_singleton]
    have hg_unit : IsUnit (algebraMap A₀ R g) := IsLocalization.map_units R ⟨g, hg_mem⟩
    let fAR : A →+* R := IsLocalization.Away.lift g hg_unit
    let algAR : Algebra A R := fAR.toAlgebra
    have hA₀AR : IsScalarTower A₀ A R :=
      IsScalarTower.of_algebraMap_eq fun a => (IsLocalization.Away.lift_eq g hg_unit a).symm
    have hARF : IsScalarTower A R F :=
      IsScalarTower.of_algebraMap_eq fun a => by
        have hcomp : fRF.comp fAR = algebraMap A F := by
          apply IsLocalization.ringHom_ext (Submonoid.powers g)
          ext y
          simp only [RingHom.comp_apply, fAR, fRF, IsLocalization.Away.lift_eq,
            IsLocalization.lift_eq, ← IsScalarTower.algebraMap_apply A₀ A F]
        exact (RingHom.congr_fun hcomp a).symm
    have hARM : IsScalarTower A R M :=
      IsScalarTower.of_algebraMap_eq fun a => by
        change algebraMap A M a = algebraMap F M (algebraMap R F (algebraMap A R a))
        rw [← IsScalarTower.algebraMap_apply A R F, ← IsScalarTower.algebraMap_apply A F M]
    -- `Ω^1_{R/K}` is free over `R` since `R` is a localization of `A₀`!
    have : Algebra.FormallyEtale A₀ R :=
      Algebra.FormallyEtale.of_isLocalization (Rₘ := R) pI.primeCompl
    have : Module.Free R (KaehlerDifferential K R) :=
      Module.Free.of_equiv (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A₀ R)
    -- Every element of `B` maps into `B_ϖ := integralClosure R M`!
    let Bϖ := integralClosure R M
    let φB : B →ₐ[K] Bϖ :=
      { toFun := fun b => ⟨algebraMap B M b, by
          have hintA : IsIntegral A (algebraMap B M b) :=
            IsIntegral.map (IsScalarTower.toAlgHom A B M) (Algebra.IsIntegral.isIntegral b)
          exact IsIntegral.tower_top (R := A) hintA⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        commutes' := fun k => Subtype.ext (by
          change algebraMap B M (algebraMap K B k) = algebraMap K M k
          rw [← IsScalarTower.algebraMap_apply K B M]) }
    have hφB_comp : (IsScalarTower.toAlgHom K Bϖ M).comp φB = IsScalarTower.toAlgHom K B M := by
      ext b; rfl
    have hreg := dvr_trace_deRham_regular (K := K) (R := R) (F := F) (M := M) Bϖ p (deRhamMap φB p θ)
    rw [← LinearMap.comp_apply, ← deRhamMap_comp, hφB_comp] at hreg
    -- Identify the `R`-basis of `Ω^p_{R/K}` with `bF` over `F`!
    let bR := (bA₀.baseChange R).map (deRhamModuleBaseChange K A₀ R p)
    have hbR_eq : deRhamBasisFraction (F := F) p bR = bF := by
      ext j
      rw [deRhamBasisFraction_apply, deRhamBasisFraction_apply]
      have hbRj : bR j = deRhamMap (IsScalarTower.toAlgHom K A₀ R) p (bA₀ j) := by
        dsimp only [bR]
        rw [Module.Basis.map_apply, Module.Basis.baseChange_apply]
        change (1 : R) • deRhamMap (IsScalarTower.toAlgHom K A₀ R) p (bA₀ j) = _
        rw [one_smul]
      rw [hbRj, ← LinearMap.comp_apply, ← deRhamMap_comp]
      have halg : (IsScalarTower.toAlgHom K R F).comp (IsScalarTower.toAlgHom K A₀ R) =
          IsScalarTower.toAlgHom K A₀ F := by
        ext y
        change fRF (algebraMap A₀ R y) = algebraMap A₀ F y
        exact IsLocalization.lift_eq hunit_F y
      rw [halg]
    have hx_mem : x ∈ Set.range (algebraMap R F) := by
      have hcoord := (mem_range_deRhamMap_iff_coord_mem (F := F) p bR _).mp hreg i
      rwa [hbR_eq] at hcoord
    obtain ⟨rR, hrR⟩ := hx_mem
    obtain ⟨⟨a, s⟩, hsr⟩ := IsLocalization.surj pI.primeCompl rR
    have hs_not_dvd : ¬ (ϖ ∣ (s : A₀)) := by
      have hmem : (s : A₀) ∉ pI := s.2
      rwa [Ideal.mem_span_singleton] at hmem
    refine ⟨a, s, hs_not_dvd, ?_⟩
    have hrR' : fRF rR = x := hrR
    calc algebraMap A₀ F (s : A₀) * x
        = fRF (algebraMap A₀ R (s : A₀)) * fRF rR := by
            rw [IsLocalization.lift_eq, hrR']
      _ = fRF (rR * algebraMap A₀ R (s : A₀)) := by rw [← map_mul, mul_comm]
      _ = fRF (algebraMap A₀ R a) := by rw [hsr]
      _ = algebraMap A₀ F a := IsLocalization.lift_eq hunit_F a
  obtain ⟨N, r, hNr⟩ := ufd_mem_away_of_mem_atPrime (F := F) hg hloc
  -- Since `IsLocalization.Away g A`, `g ^ N` is a unit in `A`, so `x ∈ range (algebraMap A F)`!
  have hgA : IsUnit (algebraMap A₀ A g) := IsLocalization.Away.algebraMap_isUnit g
  refine ⟨algebraMap A₀ A r * ((hgA.unit⁻¹ : Aˣ) : A) ^ N, ?_⟩
  have h1 : (algebraMap A₀ F g) ^ N * algebraMap A F (algebraMap A₀ A r * ((hgA.unit⁻¹ : Aˣ) : A) ^ N) =
      algebraMap A₀ F r := by
    rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply A₀ A F, mul_left_comm, ← mul_pow,
      IsScalarTower.algebraMap_apply A₀ A F g, ← map_mul]
    have hu : algebraMap A₀ A g * ((hgA.unit⁻¹ : Aˣ) : A) = 1 := hgA.unit.mul_inv
    rw [hu, map_one, one_pow, mul_one]
  have hgF_ne : (algebraMap A₀ F g) ^ N ≠ 0 :=
    pow_ne_zero N ((map_ne_zero_iff _ (IsFractionRing.injective A₀ F)).mpr hg)
  exact mul_left_cancel₀ hgF_ne (h1.trans hNr.symm)

end UfdHeightOne

end FptCech

end

open HodgeComputer.CechDeRham FptCech

universe u

theorem solution
    {K A₀ A F M : Type u} [Field K] [CharZero K]
    [CommRing A₀] [IsDomain A₀] [UniqueFactorizationMonoid A₀]
    [CommRing A] [IsDomain A] [Field F] [Field M]
    [Algebra K A₀] [Algebra K A] [Algebra K F] [Algebra K M]
    [Algebra A₀ A] [Algebra A₀ F] [Algebra A F] [Algebra F M] [Algebra A₀ M] [Algebra A M]
    [IsScalarTower K A₀ A] [IsScalarTower K A₀ F] [IsScalarTower K A F]
    [IsScalarTower K F M] [IsScalarTower K A₀ M] [IsScalarTower K A M]
    [IsScalarTower A₀ A F] [IsScalarTower A₀ F M] [IsScalarTower A F M] [IsScalarTower A₀ A M]
    {g : A₀} (hg : g ≠ 0) [IsLocalization.Away g A]
    [IsFractionRing A₀ F] [IsFractionRing A F]
    [FiniteDimensional F M]
    [Module.Free A₀ (KaehlerDifferential K A₀)]
    (B : Type u) [CommRing B] [Algebra K B] [Algebra A B] [Algebra B M]
    [IsScalarTower K A B] [IsScalarTower K B M] [IsScalarTower A B M]
    [Algebra.IsIntegral A B]
    (p : ℕ) (θ : deRhamModule K B p) :
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
    have : Algebra.IsSeparable F M := inferInstance
    deRhamTrace K F M p (deRhamMap (IsScalarTower.toAlgHom K B M) p θ) ∈
      LinearMap.range (deRhamMap (IsScalarTower.toAlgHom K A F) p) :=
  FptCech.ufd_away_trace_deRham_regular hg B p θ
