-- Prove2me | solution 1 for APSCounting893.Main.Supplement.nonaps_equivalent_integrality
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:58:08.656862+00:00
-- url     : https://prove2.me/submissions/664a547d-8d6d-4b10-a3c8-560cb7d9368f

import Definitions.hex_cc.hex_01.Def_APSCounting893_Main_Supplement_Certificates
import Definitions.hex_66.hex_6b.Def_APSCounting893_Main_Supplement_DecisionProblems
import Definitions.hex_50.hex_08.Def_APSCounting893_Main_BinaryPowerCircuitBuilder
import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_12.hex_08.Def_APSCounting893_Main_ModularJacobianComputation
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_68.hex_44.Def_APSCounting893_Main_SparseCircuitBuilder
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Theorems.hex_a6.hex_21.Thm_APSCounting893_Main_native_polynomial_simulation

section
set_option autoImplicit false

namespace APSCounting893.Main.Supplement.Dev.Cert

open MvPolynomial

variable {K : Type} [Field K] {n m : ℕ}

theorem coeff_lift (F : PolynomialMap K n m) (c : generatedAlgebra F) :
    ∃ a : Polynomials K m, aeval F a = (c : Polynomials K n) := by
  have h : (c : Polynomials K n) ∈ (aeval (R := K) F).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact c.2
  exact h

theorem certificateSubstitute_rename (F : PolynomialMap K n m) (f : Polynomials K n)
    (a : Polynomials K m) :
    certificateSubstitute F f (rename Sum.inl a) = extendPolynomial (aeval F a) := by
  have h : (certificateSubstitute F f).comp (rename (R := K) Sum.inl).toRingHom
      = ((rename (R := K) Fin.castSucc).toRingHom).comp (aeval (R := K) F).toRingHom := by
    apply ringHom_ext
    · intro r; simp [certificateSubstitute]
    · intro i; simp [certificateSubstitute, extendPolynomial]
  have := congrArg (fun g => g a) h
  simpa [extendPolynomial] using this

theorem certificateSlice_rename (a : Polynomials K m) :
    certificateSlice (rename Sum.inl a) = a := by
  have h : (certificateSlice (K := K) (m := m)).comp (rename (R := K) Sum.inl).toRingHom
      = RingHom.id _ := by
    apply ringHom_ext
    · intro r; simp [certificateSlice]
    · intro i; simp [certificateSlice]
  have := congrArg (fun g => g a) h
  simpa using this

/-- the certificate built from lifts `a i` of the coefficients of a monic relation -/
noncomputable def certOf (d : ℕ) (a : ℕ → Polynomials K m) : Certificate K m :=
  ∑ i ∈ Finset.range (d + 1),
    rename Sum.inl (a i) * X (Sum.inr 0) ^ (d - i) * (1 - X (Sum.inr 1)) ^ i

theorem certOf_slice (d : ℕ) (a : ℕ → Polynomials K m) (hd : a d = 1) :
    certificateSlice (certOf d a) = 1 := by
  have hU : ∀ j : Fin 2, certificateSlice (K := K) (m := m) (X (Sum.inr j)) = 0 := by
    intro j; simp [certificateSlice]
  rw [certOf, map_sum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  · simp [map_mul, certificateSlice_rename, hd, hU]
  · intro i hi
    have : d - i ≠ 0 := by simp at hi; omega
    simp [map_mul, map_pow, hU, zero_pow this]

theorem certOf_substitute (F : PolynomialMap K n m) (f : Polynomials K n)
    (d : ℕ) (a : ℕ → Polynomials K m)
    (h : ∑ i ∈ Finset.range (d + 1), aeval F (a i) * f ^ i = 0) :
    certificateSubstitute F f (certOf d a) = 0 := by
  have hU : certificateSubstitute F f (X (Sum.inr 0)) = freshVariable n := by
    simp [certificateSubstitute]
  have hV : certificateSubstitute F f (1 - X (Sum.inr 1))
      = freshVariable n * extendPolynomial f := by
    simp [certificateSubstitute]
  have key : certificateSubstitute F f (certOf d a)
      = freshVariable n ^ d * extendPolynomial (∑ i ∈ Finset.range (d + 1), aeval F (a i) * f ^ i) := by
    have hsum : extendPolynomial (∑ i ∈ Finset.range (d + 1), aeval F (a i) * f ^ i)
        = ∑ i ∈ Finset.range (d + 1), extendPolynomial (aeval F (a i)) * extendPolynomial f ^ i := by
      simp only [extendPolynomial, map_sum, map_mul, map_pow]
    rw [certOf, map_sum, hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ d := by simp at hi; omega
    rw [map_mul, map_mul, map_pow, map_pow, certificateSubstitute_rename, hU, hV, mul_pow]
    have : freshVariable (K := K) n ^ d = freshVariable n ^ (d - i) * freshVariable n ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi']
    rw [this]; ring
  rw [key, h]; simp [extendPolynomial]

theorem cert_of_integral (F : PolynomialMap K n m) (f : Polynomials K n)
    (h : IntegralOverGenerators F f) : ∃ Q : Certificate K m, GlobalCertificate F f Q := by
  obtain ⟨p, hp, hpf⟩ := h
  have hl : ∀ i : ℕ, ∃ a : Polynomials K m, aeval F a = (p.coeff i : Polynomials K n) ∧
      (i = p.natDegree → a = 1) := by
    intro i
    by_cases hi : i = p.natDegree
    · refine ⟨1, ?_, fun _ => rfl⟩
      rw [hi, Polynomial.coeff_natDegree, hp.leadingCoeff]; simp
    · obtain ⟨a, ha⟩ := coeff_lift F (p.coeff i)
      exact ⟨a, ha, fun h => absurd h hi⟩
  choose a ha ha1 using hl
  refine ⟨certOf p.natDegree a, certOf_substitute F f _ a ?_, certOf_slice _ a (ha1 _ rfl)⟩
  rw [Polynomial.eval₂_eq_sum_range] at hpf
  rw [← hpf]
  exact Finset.sum_congr rfl (fun i _ => by rw [ha i]; rfl)

/-- If `Q(F, 1/f, 0) = 0` in the fraction field and `Q(Y,0,0) = 1` then `f` is integral. -/
theorem integral_of_reciprocal (F : PolynomialMap K n m) (f : Polynomials K n) (hf : f ≠ 0)
    (Q : Certificate K m) (hs : certificateSlice Q = 1)
    (L : Type) [Field L] [Algebra (Polynomials K n) L] [IsFractionRing (Polynomials K n) L]
    (φ : Certificate K m →+* L)
    (hC : ∀ r, φ (C r) = algebraMap (Polynomials K n) L (C r))
    (hY : ∀ i, φ (X (Sum.inl i)) = algebraMap (Polynomials K n) L (F i))
    (hU : φ (X (Sum.inr 0)) = (algebraMap (Polynomials K n) L f)⁻¹)
    (hV : φ (X (Sum.inr 1)) = 0)
    (h0 : φ Q = 0) : IntegralOverGenerators F f := by
  let R := generatedAlgebra F
  have hF : ∀ i, F i ∈ R := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  let c : K →+* R := algebraMap K R
  let χ : Certificate K m →+* Polynomial R :=
    eval₂Hom (Polynomial.C.comp c)
      (Sum.elim (fun i => Polynomial.C ⟨F i, hF i⟩)
        (fun j : Fin 2 => if j = 0 then Polynomial.X else 0))
  let ι : R →+* L := (algebraMap (Polynomials K n) L).comp R.val.toRingHom
  have hfL : algebraMap (Polynomials K n) L f ≠ 0 := by
    simpa using (map_ne_zero_iff _ (IsFractionRing.injective (Polynomials K n) L)).2 hf
  have h1 : (Polynomial.eval₂RingHom ι (algebraMap (Polynomials K n) L f)⁻¹).comp χ = φ := by
    apply ringHom_ext
    · intro r
      rw [hC]
      simp [χ, ι, c]
    · intro i
      rcases i with i | j
      · simp [χ, ι, hY]
      · fin_cases j
        · simp [χ, hU]
        · simp [χ, hV]
  have h2 : (Polynomial.evalRingHom (0 : R)).comp χ
      = (eval₂Hom c (fun i => (⟨F i, hF i⟩ : R))).comp (certificateSlice (K := K) (m := m)) := by
    apply ringHom_ext
    · intro r; simp [χ, certificateSlice]
    · intro i
      rcases i with i | j
      · simp [χ, certificateSlice]
      · fin_cases j <;> simp [χ, certificateSlice]
  have h3 : (χ Q).coeff 0 = 1 := by
    have := congrArg (fun g => g Q) h2
    simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, hs, map_one] at this
    rw [Polynomial.coeff_zero_eq_eval_zero]; exact this
  have h4 : Polynomial.eval₂ ι (algebraMap (Polynomials K n) L f)⁻¹ (χ Q) = 0 := by
    have := congrArg (fun g => g Q) h1
    simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom] at this
    rw [this, h0]
  have h5 : Polynomial.eval₂ ι (algebraMap (Polynomials K n) L f) (χ Q).reverse = 0 := by
    letI : Invertible (algebraMap (Polynomials K n) L f)⁻¹ := invertibleOfNonzero (inv_ne_zero hfL)
    have := (Polynomial.eval₂_reverse_eq_zero_iff ι (algebraMap (Polynomials K n) L f)⁻¹ (χ Q)).2 h4
    simpa [invOf_eq_inv] using this
  have h6 : (χ Q).reverse.Monic := by
    have h0' : (χ Q).coeff 0 ≠ 0 := by rw [h3]; exact one_ne_zero
    have hnt : (χ Q).natTrailingDegree = 0 :=
      Nat.le_zero.1 (Polynomial.natTrailingDegree_le_of_ne_zero h0')
    unfold Polynomial.Monic
    rw [Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff, hnt, h3]
  have h7 : IsIntegral R (algebraMap (Polynomials K n) L f) := by
    refine ⟨(χ Q).reverse, h6, ?_⟩
    exact h5
  exact (isIntegral_algebraMap_iff (IsFractionRing.injective (Polynomials K n) L)).1 h7

theorem integral_of_cert (F : PolynomialMap K n m) (f : Polynomials K n)
    (Q : Certificate K m) (h : GlobalCertificate F f Q) : IntegralOverGenerators F f := by
  by_cases hf : f = 0
  · rw [hf]; exact isIntegral_zero
  obtain ⟨hsub, hs⟩ := h
  let L := FractionRing (Polynomials K n)
  let a := algebraMap (Polynomials K n) L
  let ψ : Polynomials K (n + 1) →+* L :=
    eval₂Hom (a.comp C) (Fin.snoc (fun i : Fin n => a (X i)) (a f)⁻¹)
  have hψext : ∀ g : Polynomials K n, ψ (extendPolynomial g) = a g := by
    intro g
    have : ψ.comp (rename (R := K) Fin.castSucc).toRingHom = a := by
      apply ringHom_ext
      · intro r; simp [ψ]
      · intro i; simp [ψ]
    exact congrArg (fun h => h g) this
  have hψz : ψ (freshVariable n) = (a f)⁻¹ := by simp [ψ, freshVariable]
  have hfL : a f ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomials K n) L)).2 hf
  refine integral_of_reciprocal F f hf Q hs L (ψ.comp (certificateSubstitute F f)) ?_ ?_ ?_ ?_ ?_
  · intro r
    have : certificateSubstitute F f (C r) = extendPolynomial (C r) := by
      simp [certificateSubstitute, extendPolynomial]
    rw [RingHom.comp_apply, this, hψext]
  · intro i
    have : certificateSubstitute F f (X (Sum.inl i)) = extendPolynomial (F i) := by
      simp [certificateSubstitute]
    rw [RingHom.comp_apply, this, hψext]
  · have : certificateSubstitute F f (X (Sum.inr 0)) = freshVariable n := by
      simp [certificateSubstitute]
    rw [RingHom.comp_apply, this, hψz]
  · have : certificateSubstitute F f (X (Sum.inr 1)) = 1 - freshVariable n * extendPolynomial f := by
      simp [certificateSubstitute]
    rw [RingHom.comp_apply, this, map_sub, map_one, map_mul, hψz, hψext, inv_mul_cancel₀ hfL, sub_self]
  · rw [RingHom.comp_apply, hsub, map_zero]

end APSCounting893.Main.Supplement.Dev.Cert

namespace APSCounting893.Main.Supplement

end APSCounting893.Main.Supplement
end

section
set_option autoImplicit false

namespace APSCounting893.Main.Supplement.Dev.Degree

open MvPolynomial

variable {K : Type} [Field K]

/- ### Linear Noether normalization -/

theorem exists_eval_ne_zero {σ : Type} [Finite σ] [Infinite K] (p : MvPolynomial σ K) (hp : p ≠ 0) :
    ∃ x : σ → K, eval x p ≠ 0 := by
  by_contra h
  push Not at h
  exact hp (MvPolynomial.funext (fun x => by rw [h x, map_zero]))

theorem coeff_prod_sum {R ι : Type} [CommRing R] (s : Finset ι) (f : ι → Polynomial R) (d : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
      Polynomial.coeff_mul_add_eq_of_natDegree_le (h a (Finset.mem_insert_self _ _))
        (le_trans (Polynomial.natDegree_prod_le _ _)
          (Finset.sum_le_sum (fun i hi => h i (Finset.mem_insert_of_mem hi)))),
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]

/-- A nontrivial relation among `F` makes the last element integral over linear combinations. -/
theorem integral_last [Infinite K] {B : Type} [CommRing B] [Algebra K B] {m : ℕ}
    (F : Fin (m+1) → B) (h : ¬ AlgebraicIndependent K F) :
    ∃ c : Fin m → K, IsIntegral
      (Algebra.adjoin K (Set.range (fun j : Fin m => F j.castSucc - c j • F (Fin.last m)))) (F (Fin.last m)) := by
  rw [algebraicIndependent_iff] at h
  push Not at h
  obtain ⟨p, hp0, hpne⟩ := h
  set d := p.totalDegree with hd
  set top := homogeneousComponent d p with htop
  have htop0 : top ≠ 0 := by
    intro h0
    have hs : p.support.Nonempty := support_nonempty.2 hpne
    obtain ⟨s, hs1, hs2⟩ := Finset.exists_mem_eq_sup p.support hs (fun s => s.sum fun _ e => e)
    have : coeff s top = coeff s p := by
      rw [htop, coeff_homogeneousComponent, if_pos]
      rw [hd, totalDegree, hs2, Finsupp.degree_apply]; rfl
    rw [h0, coeff_zero] at this
    exact mem_support_iff.1 hs1 this.symm
  have hhom : top.IsHomogeneous d := homogeneousComponent_isHomogeneous _ _
  -- a point with last coordinate one where the top part does not vanish
  have hpt : ∃ c : Fin m → K, eval (Fin.snoc c (1:K) : Fin (m+1) → K) top ≠ 0 := by
    have hx : top * X (Fin.last m) ≠ 0 := mul_ne_zero htop0 (X_ne_zero _)
    obtain ⟨x, hx'⟩ := exists_eval_ne_zero _ hx
    rw [map_mul, eval_X] at hx'
    have hlast : x (Fin.last m) ≠ 0 := right_ne_zero_of_mul hx'
    refine ⟨fun j => x j.castSucc / x (Fin.last m), fun h0 => left_ne_zero_of_mul hx' ?_⟩
    have hscale : (fun i => x (Fin.last m) * (Fin.snoc (fun j => x j.castSucc / x (Fin.last m)) (1:K) : Fin (m+1) → K) i) = x := by
      funext i
      induction i using Fin.lastCases with
      | last => simp
      | cast j => simp [mul_div_cancel₀ _ hlast]
    have key : ∀ (t : K) (y : Fin (m+1) → K), eval (fun i => t * y i) top = t ^ d * eval y top := by
      intro t y
      rw [eval_eq, eval_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s hs => ?_)
      have hdeg : ∑ i ∈ s.support, s i = d := by
        have := hhom (mem_support_iff.1 hs)
        rw [Finsupp.weight_apply] at this
        simpa [Finsupp.sum] using this
      simp only [mul_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
      ring
    rw [← hscale, key, h0, mul_zero]
  obtain ⟨c, hc⟩ := hpt
  refine ⟨c, ?_⟩
  set G := fun j : Fin m => F j.castSucc - c j • F (Fin.last m) with hG
  set R := Algebra.adjoin K (Set.range G) with hR
  have hGR : ∀ j, G j ∈ R := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  let w : Fin (m+1) → Polynomial R := Fin.snoc
    (fun j => Polynomial.C ⟨G j, hGR j⟩ + Polynomial.C (algebraMap K R (c j)) * Polynomial.X) Polynomial.X
  let P : Polynomial R := aeval w p
  have hP : Polynomial.aeval (F (Fin.last m)) P = 0 := by
    have : ((Polynomial.aeval (R := R) (F (Fin.last m))).restrictScalars K).comp (aeval w) = aeval F := by
      apply algHom_ext
      intro i
      induction i using Fin.lastCases with
      | last => simp [w]
      | cast j =>
        simp only [AlgHom.comp_apply, aeval_X, AlgHom.restrictScalars_apply, w, Fin.snoc_castSucc,
          map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        rw [← IsScalarTower.algebraMap_apply K R B]
        change G j + algebraMap K B (c j) * F (Fin.last m) = F j.castSucc
        simp [hG, Algebra.smul_def]
    have := congrArg (fun g => g p) this
    simpa [P] using this.trans hp0
  -- leading coefficient of P
  have hw : ∀ i, (w i).natDegree ≤ 1 := by
    intro i
    induction i using Fin.lastCases with
    | last => simp only [w, Fin.snoc_last]; exact Polynomial.natDegree_X_le
    | cast j =>
      simp only [w, Fin.snoc_castSucc]
      refine Polynomial.natDegree_add_le_of_degree_le (by simp) ?_
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le
  have hw1 : ∀ i, (w i).coeff 1 = algebraMap K R ((Fin.snoc c (1:K) : Fin (m+1) → K) i) := by
    intro i
    induction i using Fin.lastCases with
    | last => simp [w]
    | cast j => simp [w, Polynomial.coeff_C]
  have hprod : ∀ s : Fin (m+1) →₀ ℕ,
      (∏ i ∈ s.support, w i ^ s i).natDegree ≤ ∑ i ∈ s.support, s i ∧
      (∏ i ∈ s.support, w i ^ s i).coeff (∑ i ∈ s.support, s i)
        = algebraMap K R (∏ i ∈ s.support, (Fin.snoc c (1:K) : Fin (m+1) → K) i ^ s i) := by
    intro s
    have hpow : ∀ i, (w i ^ s i).natDegree ≤ s i := fun i =>
      le_trans Polynomial.natDegree_pow_le (by simpa using Nat.mul_le_mul_left (s i) (hw i))
    refine ⟨le_trans (Polynomial.natDegree_prod_le _ _) (Finset.sum_le_sum (fun i _ => hpow i)), ?_⟩
    rw [coeff_prod_sum _ _ _ (fun i _ => hpow i), map_prod]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have := Polynomial.coeff_pow_of_natDegree_le (m := s i) (hw i)
    rw [mul_one] at this
    rw [this, hw1, map_pow]
  have hPsum : P = ∑ s ∈ p.support, Polynomial.C (algebraMap K R (coeff s p)) * ∏ i ∈ s.support, w i ^ s i := by
    show aeval w p = _
    rw [aeval_def, eval₂_eq]
    rfl
  have hsdeg : ∀ s ∈ p.support, ∑ i ∈ s.support, s i ≤ d := by
    intro s hs
    exact le_totalDegree hs
  have hPdeg : P.natDegree ≤ d := by
    rw [hPsum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun s hs => ?_)
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans (hprod s).1 (hsdeg s hs))
  have hPd : P.coeff d = algebraMap K R (eval (Fin.snoc c (1:K) : Fin (m+1) → K) top) := by
    have htopsum : eval (Fin.snoc c (1:K) : Fin (m+1) → K) top
        = ∑ s ∈ p.support, if ∑ i ∈ s.support, s i = d then
            coeff s p * ∏ i ∈ s.support, (Fin.snoc c (1:K) : Fin (m+1) → K) i ^ s i else 0 := by
      rw [htop, homogeneousComponent_apply, map_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [Finsupp.degree_apply]
      split_ifs with h1
      · rw [eval_monomial]; rfl
      · rfl
    rw [hPsum, Polynomial.finsetSum_coeff, htopsum, map_sum]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    rw [Polynomial.coeff_C_mul]
    split_ifs with h1
    · rw [← h1, (hprod s).2, map_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt, mul_zero, map_zero]
      exact lt_of_le_of_lt (hprod s).1 (lt_of_le_of_ne (hsdeg s hs) h1)
  set a := eval (Fin.snoc c (1:K) : Fin (m+1) → K) top with ha
  refine ⟨Polynomial.C (algebraMap K R a⁻¹) * P, ?_, ?_⟩
  · apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one d
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) hPdeg
    · rw [Polynomial.coeff_C_mul, hPd, ← map_mul, inv_mul_cancel₀ hc, map_one]
  · change Polynomial.aeval (F (Fin.last m)) (Polynomial.C (algebraMap K R a⁻¹) * P) = 0
    rw [map_mul, hP, mul_zero]

theorem noether [Infinite K] {B : Type} [CommRing B] [Nontrivial B] [Algebra K B] : ∀ (m : ℕ) (F : Fin m → B),
    ∃ (r : ℕ) (c : Fin r → Fin m → K), r ≤ m ∧
      AlgebraicIndependent K (fun k => ∑ j, c k j • F j) ∧
      ∀ j, IsIntegral (Algebra.adjoin K (Set.range (fun k => ∑ j, c k j • F j))) (F j) := by
  classical
  have self : ∀ (m : ℕ) (F : Fin m → B), AlgebraicIndependent K F →
      ∃ (r : ℕ) (c : Fin r → Fin m → K), r ≤ m ∧
      AlgebraicIndependent K (fun k => ∑ j, c k j • F j) ∧
      ∀ j, IsIntegral (Algebra.adjoin K (Set.range (fun k => ∑ j, c k j • F j))) (F j) := by
    intro m F h
    have e : (fun k : Fin m => ∑ j, (if k = j then (1:K) else 0) • F j) = F := by
      funext k; simp [ite_smul]
    refine ⟨m, fun k j => if k = j then 1 else 0, le_rfl, ?_, ?_⟩
    · rw [e]; exact h
    · intro j; rw [e]
      exact isIntegral_algebraMap (R := Algebra.adjoin K (Set.range F)) (A := B)
        (x := ⟨F j, Algebra.subset_adjoin ⟨j, rfl⟩⟩)
  intro m
  induction m with
  | zero =>
    intro F
    by_cases h : AlgebraicIndependent K F
    · exact self 0 F h
    · exact absurd (algebraicIndependent_empty_type_iff.2 (algebraMap K B).injective) h
  | succ m ih =>
    intro F
    by_cases h : AlgebraicIndependent K F
    · exact self _ F h
    obtain ⟨c, hc⟩ := integral_last F h
    set G := fun j : Fin m => F j.castSucc - c j • F (Fin.last m) with hG
    obtain ⟨r, e, hr, hind, hint⟩ := ih G
    let e' : Fin r → Fin (m+1) → K := fun k => Fin.snoc (e k) (-∑ j, e k j * c j)
    have heq : (fun k => ∑ j, e' k j • F j) = (fun k => ∑ j, e k j • G j) := by
      funext k
      rw [Fin.sum_univ_castSucc]
      simp only [e', Fin.snoc_castSucc, Fin.snoc_last, hG, smul_sub, Finset.sum_sub_distrib,
        neg_smul, Finset.sum_smul, smul_smul]
      rw [sub_eq_add_neg]
    refine ⟨r, e', Nat.le_succ_of_le hr, ?_, ?_⟩
    · rw [heq]; exact hind
    · intro j
      rw [heq]
      set S := Algebra.adjoin K (Set.range (fun k => ∑ j, e k j • G j)) with hS
      have hGint : ∀ x ∈ Algebra.adjoin K (Set.range G), IsIntegral S x := by
        intro x hx
        induction hx using Algebra.adjoin_induction with
        | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hint i
        | algebraMap a =>
          rw [IsScalarTower.algebraMap_apply K S B]; exact isIntegral_algebraMap
        | add x y _ _ hx hy => exact hx.add hy
        | mul x y _ _ hx hy => exact hx.mul hy
      have hlast : IsIntegral S (F (Fin.last m)) := by
        let T := Algebra.adjoin K (Set.range G)
        let U : Subalgebra S B := integralClosure S B
        have hTU : ∀ t : T, (t : B) ∈ U := fun t => hGint _ t.2
        let φ : T →+* U := (T.val.toRingHom).codRestrict U.toSubring hTU
        obtain ⟨q, hq, hqe⟩ := hc
        have hFU : IsIntegral U (F (Fin.last m)) := by
          refine ⟨q.map φ, hq.map φ, ?_⟩
          rw [Polynomial.eval₂_map]
          exact hqe
        haveI : Algebra.IsIntegral S U := integralClosure.AlgebraIsIntegral
        exact isIntegral_trans (R := S) (A := U) _ hFU
      induction j using Fin.lastCases with
      | last => exact hlast
      | cast j =>
        have : F j.castSucc = G j + c j • F (Fin.last m) := by simp [hG]
        rw [this]
        refine (hGint _ (Algebra.subset_adjoin ⟨j, rfl⟩)).add ?_
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply K S B]
        exact isIntegral_algebraMap.mul hlast

/- ### counting monomials -/

noncomputable def monos (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) : Finset (σ →₀ ℕ) :=
  (Finset.univ : Finset (Sym (Option σ) N)).image
    (fun s => Multiset.toFinsupp (s.1.filterMap id))

theorem mem_monos {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} (a : σ →₀ ℕ) :
    a ∈ monos σ N ↔ Multiset.card (Finsupp.toMultiset a) ≤ N := by
  classical
  unfold monos
  rw [Finset.mem_image]
  constructor
  · rintro ⟨s, -, rfl⟩
    rw [Multiset.toFinsupp_toMultiset]
    refine le_trans ?_ (le_of_eq s.2)
    induction (s.1) using Multiset.induction with
    | empty => simp
    | cons x t ih =>
      cases x with
      | none => simp; omega
      | some x => simp; omega
  · intro h
    refine ⟨⟨(Finsupp.toMultiset a).map some
        + Multiset.replicate (N - Multiset.card (Finsupp.toMultiset a)) none, ?_⟩,
      Finset.mem_univ _, ?_⟩
    · rw [Multiset.card_add, Multiset.card_map, Multiset.card_replicate]; omega
    · change Multiset.toFinsupp (Multiset.filterMap id (_ + _)) = a
      have h1 : ∀ t : Multiset σ, Multiset.filterMap id (t.map some) = t := by
        intro t; rw [Multiset.filterMap_map]
        exact Multiset.filterMap_some t
      have h2 : ∀ k, Multiset.filterMap id (Multiset.replicate k (none : Option σ)) = 0 := by
        intro k; induction k with
        | zero => simp
        | succ k ih => rw [Multiset.replicate_succ, Multiset.filterMap_cons_none _ _ (by rfl), ih]
      rw [Multiset.filterMap_add, h1, h2, add_zero, Finsupp.toMultiset_toFinsupp]

theorem card_monos (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) :
    (monos σ N).card = (Fintype.card σ + N).choose N := by
  classical
  unfold monos
  rw [Finset.card_image_of_injective, Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_option]
  · congr 1; omega
  · intro s t h
    have h' := Multiset.toFinsupp.injective h
    apply Subtype.ext
    have recon : ∀ u : Multiset (Option σ),
        u = (u.filterMap id).map some + Multiset.replicate (Multiset.card u - Multiset.card (u.filterMap id)) none
          ∧ Multiset.card (u.filterMap id) ≤ Multiset.card u := by
      intro u
      induction u using Multiset.induction with
      | empty => simp
      | cons x u ih =>
        obtain ⟨ih1, ih2⟩ := ih
        cases x with
        | none =>
          rw [Multiset.filterMap_cons_none _ _ (by rfl)]
          refine ⟨?_, by rw [Multiset.card_cons]; omega⟩
          rw [Multiset.card_cons, Nat.succ_sub ih2, Multiset.replicate_succ, Multiset.add_cons, ← ih1]
        | some x =>
          rw [Multiset.filterMap_cons_some _ _ _ (b := x) (by rfl)]
          refine ⟨?_, by rw [Multiset.card_cons, Multiset.card_cons]; omega⟩
          rw [Multiset.card_cons, Multiset.card_cons, Nat.succ_sub_succ, Multiset.map_cons,
            Multiset.cons_add, ← ih1]
    change s.1.filterMap id = t.1.filterMap id at h'
    rw [(recon s.1).1, (recon t.1).1, h', s.2, t.2]

theorem totalDegree_le_of_monos {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} (p : MvPolynomial σ K)
    (h : p.support ⊆ monos σ N) : p.totalDegree ≤ N := by
  refine Finset.sup_le (fun a ha => ?_)
  have := (mem_monos a).1 (h ha)
  rwa [Finsupp.card_toMultiset] at this

theorem support_subset_monos {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} (p : MvPolynomial σ K)
    (h : p.totalDegree ≤ N) : p.support ⊆ monos σ N := by
  intro a ha
  rw [mem_monos, Finsupp.card_toMultiset]
  exact le_trans (le_totalDegree ha) h

/-- more monomials in the source than in the target -/
theorem count_lt (r D : ℕ) (hD : 0 < D) :
    (r + 1 + ((r+2) * D ^ (r+1)) * D).choose (((r+2) * D ^ (r+1)) * D)
      < (r + 2 + (r+2) * D ^ (r+1)).choose ((r+2) * D ^ (r+1)) := by
  set N := (r+2) * D ^ (r+1) with hN
  rw [Nat.choose_symm_add.symm, Nat.choose_symm_add.symm]
  -- now: choose (r+1 + N*D) (r+1) < choose (r+2 + N) (r+2)
  have hA : (r+1 + N*D).choose (r+1) * (r+1).factorial = ∏ j ∈ Finset.range (r+1), (N*D + 1 + j) := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, ← Nat.ascFactorial_eq_prod_range]
    have := Nat.add_descFactorial_eq_ascFactorial (N*D) (r+1)
    rw [add_comm (r+1)]; exact this
  have hB : (r+2 + N).choose (r+2) * (r+2).factorial = ∏ j ∈ Finset.range (r+2), (N + 1 + j) := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, ← Nat.ascFactorial_eq_prod_range]
    have := Nat.add_descFactorial_eq_ascFactorial N (r+2)
    rw [add_comm (r+2)]; exact this
  have key : (∏ j ∈ Finset.range (r+1), (N*D + 1 + j)) * (r+2)
      < ∏ j ∈ Finset.range (r+2), (N + 1 + j) := by
    have h1 : (∏ j ∈ Finset.range (r+1), (N*D + 1 + j)) ≤ D^(r+1) * ∏ j ∈ Finset.range (r+1), (N + 1 + (j+1)) := by
      have : D^(r+1) * ∏ j ∈ Finset.range (r+1), (N + 1 + (j+1))
          = ∏ j ∈ Finset.range (r+1), D * (N + 1 + (j+1)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      rw [this]
      refine Finset.prod_le_prod' (fun j _ => ?_)
      have : 1 + j ≤ D * (1 + (j+1)) := le_trans (by omega) (Nat.le_mul_of_pos_left _ hD)
      nlinarith
    rw [Finset.prod_range_succ' (fun j => N + 1 + j) (r+1)]
    have hpos : 0 < ∏ j ∈ Finset.range (r+1), (N + 1 + (j+1)) :=
      Finset.prod_pos (fun j _ => by omega)
    calc (∏ j ∈ Finset.range (r+1), (N*D + 1 + j)) * (r+2)
        ≤ (D^(r+1) * ∏ j ∈ Finset.range (r+1), (N + 1 + (j+1))) * (r+2) := Nat.mul_le_mul_right _ h1
      _ = (∏ j ∈ Finset.range (r+1), (N + 1 + (j+1))) * N := by rw [hN]; ring
      _ < (∏ j ∈ Finset.range (r+1), (N + 1 + (j+1))) * (N + 1 + 0) :=
          Nat.mul_lt_mul_of_pos_left (by omega) hpos
  rw [← hA, ← hB] at key
  have hf : (r+2).factorial = (r+2) * (r+1).factorial := Nat.factorial_succ (r+1)
  rw [hf] at key
  have : (r+1 + N*D).choose (r+1) * ((r+2) * (r+1).factorial)
      < (r+2 + N).choose (r+2) * ((r+2) * (r+1).factorial) := by
    refine lt_of_eq_of_lt ?_ key
    ring
  exact lt_of_mul_lt_mul_right this (Nat.zero_le _)

/-- a nonzero annihilator of small degree, by counting -/
theorem exists_annihilator {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (φ : σ → MvPolynomial τ K) (D N : ℕ) (hφ : ∀ i, (φ i).totalDegree ≤ D)
    (hcount : (Fintype.card τ + N * D).choose (N * D) < (Fintype.card σ + N).choose N) :
    ∃ P : MvPolynomial σ K, P ≠ 0 ∧ P.totalDegree ≤ N ∧ aeval φ P = 0 := by
  classical
  let S := restrictSupport K (monos σ N : Set (σ →₀ ℕ))
  let T := restrictSupport K (monos τ (N*D) : Set (τ →₀ ℕ))
  have hmap : ∀ P ∈ S, aeval φ P ∈ T := by
    intro P hP
    have hdeg : P.totalDegree ≤ N := totalDegree_le_of_monos P (Finset.coe_subset.1 hP)
    have : (aeval φ P).totalDegree ≤ N * D := by
      rw [aeval_def, eval₂_eq]
      refine le_trans (totalDegree_finsetSum_le (d := N*D) (fun s hs => ?_)) le_rfl
      refine le_trans (totalDegree_mul _ _) ?_
      rw [MvPolynomial.algebraMap_eq, totalDegree_C, zero_add]
      refine le_trans (totalDegree_finset_prod _ _) ?_
      have hs' : ∑ i ∈ s.support, s i ≤ N := le_trans (le_totalDegree hs) hdeg
      calc ∑ i ∈ s.support, (φ i ^ s i).totalDegree ≤ ∑ i ∈ s.support, s i * D :=
            Finset.sum_le_sum (fun i _ => le_trans (totalDegree_pow _ _) (Nat.mul_le_mul_left _ (hφ i)))
        _ = (∑ i ∈ s.support, s i) * D := by rw [Finset.sum_mul]
        _ ≤ N * D := Nat.mul_le_mul_right _ hs'
    exact Finset.coe_subset.2 (support_subset_monos _ this)
  let L : S →ₗ[K] T := ((aeval φ).toLinearMap.domRestrict S).codRestrict T (fun P => hmap _ P.2)
  have bS : Module.Basis (monos σ N : Set (σ →₀ ℕ)) K S := basisRestrictSupport K _
  have bT : Module.Basis (monos τ (N*D) : Set (τ →₀ ℕ)) K T := basisRestrictSupport K _
  haveI : Module.Finite K S := Module.Finite.of_basis bS
  haveI : Module.Finite K T := Module.Finite.of_basis bT
  have hS : Module.finrank K S = (Fintype.card σ + N).choose N := by
    rw [Module.finrank_eq_card_basis bS, ← card_monos σ N]
    simp
  have hT : Module.finrank K T = (Fintype.card τ + N*D).choose (N*D) := by
    rw [Module.finrank_eq_card_basis bT, ← card_monos τ (N*D)]
    simp
  have : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by rw [hS, hT]; exact hcount)
  obtain ⟨⟨P, hP⟩, hker, hne⟩ := (Submodule.ne_bot_iff _).1 this
  refine ⟨P, fun h => hne (Subtype.ext h), totalDegree_le_of_monos P (Finset.coe_subset.1 hP), ?_⟩
  exact congrArg Subtype.val (LinearMap.mem_ker.1 hker)

/- ### an annihilator of small degree for the original system -/

/-- exchange the two layers of variables -/
noncomputable def swapVars (R σ τ : Type) [CommRing R] :
    MvPolynomial σ (MvPolynomial τ R) ≃ₐ[R] MvPolynomial τ (MvPolynomial σ R) :=
  ((sumAlgEquiv R σ τ).symm.trans (renameEquiv R (Equiv.sumComm σ τ))).trans (sumAlgEquiv R τ σ)

theorem swapVars_CC (R σ τ : Type) [CommRing R] (c : R) : swapVars R σ τ (C (C c)) = C (C c) :=
  (swapVars R σ τ).commutes c

theorem swapVars_CX (R σ τ : Type) [CommRing R] (i : τ) : swapVars R σ τ (C (X i)) = X i := by
  unfold swapVars
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, sumAlgEquiv_symm_C_X, renameEquiv_apply, rename_X]
  exact sumAlgEquiv_X_inl _ _ _ _

theorem swapVars_X (R σ τ : Type) [CommRing R] (i : σ) : swapVars R σ τ (X i) = C (X i) := by
  unfold swapVars
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, sumAlgEquiv_symm_X, renameEquiv_apply, rename_X]
  exact sumAlgEquiv_X_inr _ _ _ _

theorem coeff_swapVars (R σ τ : Type) [CommRing R] (q : MvPolynomial σ (MvPolynomial τ R))
    (s : σ →₀ ℕ) (t : τ →₀ ℕ) : coeff s (coeff t (swapVars R σ τ q)) = coeff t (coeff s q) := by
  classical
  induction q using MvPolynomial.induction_on' with
  | monomial a b =>
    induction b using MvPolynomial.induction_on' with
    | monomial c d =>
      have h : swapVars R σ τ (monomial a (monomial c d)) = monomial c (monomial a d) := by
        have e1 : ∀ (σ' τ' : Type) (a : σ' →₀ ℕ) (c : τ' →₀ ℕ),
            (monomial a (monomial c d) : MvPolynomial σ' (MvPolynomial τ' R))
              = C (C d) * C (∏ i ∈ c.support, X i ^ c i) * ∏ i ∈ a.support, X i ^ a i := by
          intro σ' τ' a c
          rw [monomial_eq, monomial_eq, map_mul]; rfl
        rw [e1 σ τ a c, e1 τ σ c a, map_mul, map_mul, swapVars_CC]
        simp only [map_prod, map_pow, swapVars_CX, swapVars_X]
        ring
      rw [h]
      simp only [coeff_monomial]
      split_ifs <;> simp_all [coeff_monomial]
    | add p q hp hq =>
      simp only [map_add, coeff_add] at hp hq ⊢
      rw [hp, hq]
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem exists_small_relation {n r Δ : ℕ} (g : Fin r → MvPolynomial (Fin n) K)
    (hg : AlgebraicIndependent K g) (f : MvPolynomial (Fin n) K) (hΔ : 0 < Δ)
    (hgd : ∀ k, (g k).totalDegree ≤ Δ) (hfd : f.totalDegree + 1 ≤ Δ)
    (hf : IsIntegral (Algebra.adjoin K (Set.range g)) f) :
    ∃ P : MvPolynomial (Fin r ⊕ Fin 2) K, P ≠ 0 ∧ P.totalDegree ≤ (r+2) * Δ^(r+1) ∧
      aeval (Sum.elim (fun k => rename (Sum.inl : Fin n → Fin n ⊕ Unit) (g k))
        (fun j : Fin 2 => if j = 0 then X (Sum.inr ())
          else 1 - X (Sum.inr ()) * rename Sum.inl f)) P = 0 := by
  classical
  let L := FractionRing (MvPolynomial (Fin n) K)
  let ι : MvPolynomial (Fin n) K →ₐ[K] L := IsScalarTower.toAlgHom K _ L
  have hι : Function.Injective ι := IsFractionRing.injective (MvPolynomial (Fin n) K) L
  let G : Fin r → L := fun k => ι (g k)
  let x : Fin n → L := fun i => ι (X i)
  have hGind : AlgebraicIndependent K G := hg.map' hι
  have hxind : AlgebraicIndependent K x := (algebraicIndependent_X (Fin n) K).map' hι
  have hfr : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range x)) L := by
    refine ⟨fun z => ?_⟩
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin n) K) z
    have hmem : ∀ p : MvPolynomial (Fin n) K, ι p ∈ Algebra.adjoin K (Set.range x) := by
      intro p
      rw [Algebra.adjoin_range_eq_range_aeval K x]
      refine ⟨p, ?_⟩
      have : aeval (R := K) x = ι := algHom_ext (fun i => by simp [x])
      exact congrArg (fun h => h p) this
    have h1 : IsAlgebraic (Algebra.adjoin K (Set.range x)) (ι a) :=
      isAlgebraic_algebraMap (⟨ι a, hmem a⟩ : Algebra.adjoin K (Set.range x))
    have h2 : IsAlgebraic (Algebra.adjoin K (Set.range x)) (ι b)⁻¹ :=
      (isAlgebraic_algebraMap (⟨ι b, hmem b⟩ : Algebra.adjoin K (Set.range x))).inv
    rw [div_eq_mul_inv]
    exact h1.mul h2
  have htrdeg : Algebra.trdeg K L = n := by
    have hB : IsTranscendenceBasis K x := by
      rw [hxind.isTranscendenceBasis_iff_isAlgebraic]; exact hfr
    have := hB.cardinalMk_eq_trdeg
    rw [Cardinal.mk_fin] at this
    exact this.symm
  have hrn : r ≤ n := by
    have := hGind.cardinalMk_le_trdeg
    rw [htrdeg, Cardinal.mk_fin] at this
    exact_mod_cast this
  have halg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range G ∪ Set.range x)) L := by
    have hle : Algebra.adjoin K (Set.range x) ≤ Algebra.adjoin K (Set.range G ∪ Set.range x) :=
      Algebra.adjoin_mono Set.subset_union_right
    refine ⟨fun z => ?_⟩
    letI := (Subalgebra.inclusion hle).toRingHom.toAlgebra
    haveI : IsScalarTower (Algebra.adjoin K (Set.range x))
        (Algebra.adjoin K (Set.range G ∪ Set.range x)) L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    exact (hfr.isAlgebraic z).extendScalars (Subalgebra.inclusion_injective hle)
  have hGon : AlgebraicIndepOn K id (Set.range G) := hGind.coe_range
  obtain ⟨Bs, hGB, hBt, hB⟩ := exists_isTranscendenceBasis_between (R := K) (A := L)
    (Set.range G) (Set.range G ∪ Set.range x) Set.subset_union_left hGon
  have hBcard : Cardinal.mk Bs = n := by
    have := hB.cardinalMk_eq_trdeg; rwa [htrdeg] at this
  have hBfin : Bs.Finite := by
    rw [← Cardinal.lt_aleph0_iff_set_finite, hBcard]; exact Cardinal.natCast_lt_aleph0
  let S : Finset (Fin n) := Finset.univ.filter (fun i => x i ∈ Bs ∧ x i ∉ Set.range G)
  have hxinj : Function.Injective x := hxind.injective
  have hdiff : Bs \ Set.range G = x '' (S : Set (Fin n)) := by
    ext z
    constructor
    · rintro ⟨hzB, hzG⟩
      rcases hBt hzB with h | ⟨i, rfl⟩
      · exact absurd h hzG
      · exact ⟨i, by simp only [S, Finset.coe_filter, Finset.mem_univ, true_and]; exact ⟨hzB, hzG⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      simp only [S, Finset.coe_filter, Finset.mem_univ, true_and] at hi
      exact hi
  have hScard : S.card = n - r := by
    have h1 : (Bs \ Set.range G).ncard = S.card := by
      rw [hdiff, Set.ncard_image_of_injective _ hxinj, Set.ncard_coe_finset]
    have h2 : Bs.ncard = n := by
      rw [← Nat.card_coe_set_eq, Nat.card, hBcard, Cardinal.toNat_natCast]
    have h3 : (Set.range G).ncard = r := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hGind.injective, Set.ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [← h1, Set.ncard_sdiff hGB (Set.finite_range G), h2, h3]
  have hTcard : (Sᶜ).card = r := by
    rw [Finset.card_compl, Fintype.card_fin, hScard]; omega
  -- independence of g and the x_S
  have hind : AlgebraicIndependent K (Sum.elim g (fun i : {i // i ∈ S} => (X i.1 : MvPolynomial (Fin n) K))) := by
    apply AlgebraicIndependent.of_comp ι
    have hmem : ∀ s : Fin r ⊕ {i // i ∈ S},
        (ι ∘ Sum.elim g (fun i : {i // i ∈ S} => (X i.1 : MvPolynomial (Fin n) K))) s ∈ Bs := by
      rintro (k | i)
      · exact hGB ⟨k, rfl⟩
      · have := i.2; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this.1
    have hinj : Function.Injective (fun s => (⟨_, hmem s⟩ : Bs)) := by
      rintro (k | i) (k' | i') h
      · exact congrArg Sum.inl (hGind.injective (Subtype.ext_iff.1 h))
      · have := i'.2; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact absurd ⟨k, Subtype.ext_iff.1 h⟩ this.2
      · have := i.2; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact absurd ⟨k', (Subtype.ext_iff.1 h).symm⟩ this.2
      · exact congrArg Sum.inr (Subtype.ext (hxinj (Subtype.ext_iff.1 h)))
    have := hB.1.comp _ hinj
    exact this
  -- add the new variable u
  let E := MvPolynomial (Fin n ⊕ Unit) K
  let ren : MvPolynomial (Fin n) K →ₐ[K] E := rename Sum.inl
  let u : E := X (Sum.inr ())
  let v : E := 1 - u * ren f
  let xS : {i // i ∈ S} → E := fun i => X (Sum.inl i.1)
  let gu : Fin r ⊕ Unit → E := Sum.elim (fun k => ren (g k)) (fun _ => u)
  have hind2 : AlgebraicIndependent K (Sum.elim gu xS) := by
    let w : (Fin r ⊕ {i // i ∈ S}) ⊕ Unit → E :=
      Sum.elim (fun s => ren (Sum.elim g (fun i : {i // i ∈ S} => X i.1) s)) (fun _ => u)
    have hw : AlgebraicIndependent K w := by
      let e1 : MvPolynomial (Fin n ⊕ Unit) K ≃ₐ[K] MvPolynomial Unit (MvPolynomial (Fin n) K) :=
        (renameEquiv K (Equiv.sumComm (Fin n) Unit)).trans (sumAlgEquiv K Unit (Fin n))
      apply AlgebraicIndependent.of_comp e1.toAlgHom
      have : (e1.toAlgHom ∘ w) = Sum.elim
          (fun s => algebraMap (MvPolynomial (Fin n) K) (MvPolynomial Unit (MvPolynomial (Fin n) K))
            (Sum.elim g (fun i : {i // i ∈ S} => X i.1) s))
          (fun _ : Unit => X ()) := by
        funext s
        rcases s with s | s
        · have : e1.toAlgHom.comp ren = IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K)
              (MvPolynomial Unit (MvPolynomial (Fin n) K)) := by
            apply algHom_ext
            intro i
            simp [e1, ren, sumAlgEquiv_X_inr, MvPolynomial.algebraMap_eq]
          exact congrArg (fun h => h (Sum.elim g (fun i : {i // i ∈ S} => X i.1) s)) this
        · simp [w, u, e1, sumAlgEquiv_X_inl]
      rw [this]
      have hX : AlgebraicIndependent (MvPolynomial (Fin n) K)
          (fun _ : Unit => (X () : MvPolynomial Unit (MvPolynomial (Fin n) K))) :=
        algebraicIndependent_X Unit (MvPolynomial (Fin n) K)
      have h3 := hind.sumElim_comp hX
      have h4 := h3.comp _ (Equiv.sumComm _ _).injective
      have e : (Sum.elim (fun _ : Unit => (X () : MvPolynomial Unit (MvPolynomial (Fin n) K)))
            (algebraMap (MvPolynomial (Fin n) K) (MvPolynomial Unit (MvPolynomial (Fin n) K)) ∘
              Sum.elim g (fun i : {i // i ∈ S} => (X i.1 : MvPolynomial (Fin n) K))))
          ∘ (Equiv.sumComm (Fin r ⊕ {i // i ∈ S}) Unit)
          = Sum.elim (fun s => algebraMap (MvPolynomial (Fin n) K) (MvPolynomial Unit (MvPolynomial (Fin n) K))
              (Sum.elim g (fun i : {i // i ∈ S} => X i.1) s)) (fun _ : Unit => X ()) := by
        funext s; rcases s with s | s <;> rfl
      rwa [e] at h4
    have : Sum.elim gu xS = w ∘ (Sum.elim (Sum.elim (fun k => Sum.inl (Sum.inl k)) (fun _ => Sum.inr ()))
        (fun i => Sum.inl (Sum.inr i))) := by
      funext s
      rcases s with (k | _) | i
      · rfl
      · rfl
      · exact (rename_X _ _).symm
    rw [this]
    refine hw.comp _ ?_
    rintro ((a | a) | a) ((b | b) | b) h <;> simp_all
  have hxSind : AlgebraicIndependent (Algebra.adjoin K (Set.range gu)) xS := by
    have h3 : AlgebraicIndependent K (Sum.elim xS gu) := by
      have := hind2.comp _ (Equiv.sumComm {i // i ∈ S} (Fin r ⊕ Unit)).injective
      have e : Sum.elim gu xS ∘ (Equiv.sumComm {i // i ∈ S} (Fin r ⊕ Unit)) = Sum.elim xS gu := by
        funext s; rcases s with s | s <;> rfl
      rwa [e] at this
    exact (AlgebraicIndependent.sumElim_iff.1 h3).2
  -- v is algebraic over K[g,u]
  set B0 := Algebra.adjoin K (Set.range gu) with hB0
  have hvint : IsIntegral B0 v := by
    have hu : u ∈ B0 := Algebra.subset_adjoin ⟨Sum.inr (), rfl⟩
    have hfint : IsIntegral B0 (ren f) := by
      have hmem : ∀ a ∈ Algebra.adjoin K (Set.range g), ren a ∈ B0 := by
        intro a ha
        induction ha using Algebra.adjoin_induction with
        | mem y hy => obtain ⟨k, rfl⟩ := hy; exact Algebra.subset_adjoin ⟨Sum.inl k, rfl⟩
        | algebraMap c => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ _
        | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
        | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
      let φ : Algebra.adjoin K (Set.range g) →+* B0 :=
        (ren.toRingHom.comp (Algebra.adjoin K (Set.range g)).val.toRingHom).codRestrict B0.toSubring
          (fun a => hmem _ a.2)
      obtain ⟨p, hp, hpe⟩ := hf
      refine ⟨p.map φ, hp.map φ, ?_⟩
      rw [Polynomial.eval₂_map]
      have : (algebraMap B0 E).comp φ = ren.toRingHom.comp
          (algebraMap (Algebra.adjoin K (Set.range g)) (MvPolynomial (Fin n) K)) := rfl
      rw [this]
      have h2 := Polynomial.hom_eval₂ p
        (algebraMap (Algebra.adjoin K (Set.range g)) (MvPolynomial (Fin n) K)) ren.toRingHom f
      rw [hpe, map_zero] at h2
      exact h2.symm
    have huint : IsIntegral B0 u := isIntegral_algebraMap (x := (⟨u, hu⟩ : B0))
    exact isIntegral_one.sub (huint.mul hfint)
  set B1 := Algebra.adjoin B0 ({v} : Set E) with hB1
  haveI hB1int : Algebra.IsIntegral B0 B1 :=
    Algebra.IsIntegral.adjoin (fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact hvint)
  have hxS1 : AlgebraicIndependent B1 xS := hxSind.extendScalars B1
  -- counting over the field K(x_S)
  let A := MvPolynomial {i // i ∈ S} K
  let F := FractionRing A
  let T := {i // i ∉ S}
  let split : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial T A :=
    (renameEquiv K ((Equiv.sumCompl (fun i => i ∈ S)).symm.trans (Equiv.sumComm _ _))).trans
      (sumAlgEquiv K T {i // i ∈ S})
  have hsplitS : ∀ i : {i // i ∈ S}, split (X i.1) = C (X i) := by
    intro i
    have : (Equiv.sumCompl (fun i => i ∈ S)).symm i.1 = Sum.inl i := Equiv.sumCompl_symm_apply_of_pos i.2
    simp only [split, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, Equiv.trans_apply, this, Equiv.sumComm_apply, Sum.swap_inl]
    apply sumAlgEquiv_X_inr
  have hsplitT : ∀ i : T, split (X i.1) = X i := by
    intro i
    have : (Equiv.sumCompl (fun i => i ∈ S)).symm i.1 = Sum.inr i := Equiv.sumCompl_symm_apply_of_neg i.2
    simp only [split, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, Equiv.trans_apply, this, Equiv.sumComm_apply, Sum.swap_inr]
    apply sumAlgEquiv_X_inl
  have hsplitdeg : ∀ p : MvPolynomial (Fin n) K, (split p).totalDegree ≤ p.totalDegree := by
    intro p
    have hX : ∀ i, (split (X i)).totalDegree ≤ 1 := by
      intro i
      by_cases hi : i ∈ S
      · rw [hsplitS ⟨i, hi⟩, totalDegree_C]; exact Nat.zero_le _
      · rw [hsplitT ⟨i, hi⟩, totalDegree_X]
    have hsum : split p = ∑ s ∈ p.support, C (C (coeff s p)) * ∏ i ∈ s.support, split (X i) ^ s i := by
      conv_lhs => rw [p.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
      simp only [map_pow]
      congr 1
      exact split.commutes (coeff s p)
    rw [hsum]
    refine totalDegree_finsetSum_le (fun s hs => ?_)
    refine le_trans (totalDegree_mul _ _) ?_
    rw [totalDegree_C, zero_add]
    refine le_trans (totalDegree_finset_prod _ _) ?_
    refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) (le_totalDegree hs)
    refine le_trans (totalDegree_pow _ _) ?_
    exact le_trans (Nat.mul_le_mul_left _ (hX i)) (le_of_eq (mul_one _))
  let τ := T ⊕ Unit
  let toF : MvPolynomial T A →+* MvPolynomial τ F :=
    (rename (R := F) (Sum.inl : T → τ)).toRingHom.comp (MvPolynomial.map (algebraMap A F))
  have htoFdeg : ∀ p : MvPolynomial (Fin n) K, (toF (split p)).totalDegree ≤ p.totalDegree := by
    intro p
    refine le_trans (totalDegree_rename_le _ _) (le_trans ?_ (hsplitdeg p))
    exact Finset.sup_mono (support_map_subset _ _)
  let φF : Fin r ⊕ Fin 2 → MvPolynomial τ F :=
    Sum.elim (fun k => toF (split (g k)))
      (fun j : Fin 2 => if j = 0 then X (Sum.inr ()) else 1 - X (Sum.inr ()) * toF (split f))
  have hφF : ∀ i, (φF i).totalDegree ≤ Δ := by
    rintro (k | j)
    · exact le_trans (htoFdeg _) (hgd k)
    · fin_cases j
      · simp [φF, totalDegree_X]; omega
      · simp only [φF, Fin.mk_one, Sum.elim_inr, one_ne_zero, if_false]
        refine le_trans (totalDegree_sub _ _) (max_le (by simp) ?_)
        refine le_trans (totalDegree_mul _ _) ?_
        rw [totalDegree_X, add_comm]
        exact le_trans (Nat.add_le_add_right (htoFdeg _) 1) hfd
  have hcardτ : Fintype.card τ = r + 1 := by
    have : Fintype.card T = r := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, ← Finset.card_compl]
      exact hTcard
    simp [τ, this]
  have hcardσ : Fintype.card (Fin r ⊕ Fin 2) = r + 2 := by simp
  obtain ⟨P, hP0, hPd, hPe⟩ := exists_annihilator φF Δ ((r+2) * Δ^(r+1)) hφF
    (by rw [hcardτ, hcardσ]; exact count_lt r Δ hΔ)
  -- clear denominators
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A)
    (P.support.image (fun s => coeff s P))
  have hrange : C (algebraMap A F (d : A)) * P ∈ Set.range (MvPolynomial.map (σ := Fin r ⊕ Fin 2) (algebraMap A F)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨s, hs, rfl⟩ := mem_coeffs_iff.1 hc
    rw [coeff_C_mul]
    have hsP : s ∈ P.support := by
      rw [mem_support_iff] at hs ⊢
      rw [coeff_C_mul] at hs
      exact right_ne_zero_of_mul hs
    obtain ⟨a, ha⟩ := hd _ (Finset.mem_image_of_mem _ hsP)
    exact ⟨a, by rw [ha, Algebra.smul_def]⟩
  obtain ⟨P', hP'⟩ := hrange
  have hinjAF : Function.Injective (algebraMap A F) := IsFractionRing.injective A F
  have hd0 : algebraMap A F (d : A) ≠ 0 :=
    (map_ne_zero_iff _ hinjAF).2 (nonZeroDivisors.coe_ne_zero d)
  have hP'0 : P' ≠ 0 := by
    intro h
    rw [h, map_zero] at hP'
    exact (mul_ne_zero ((map_ne_zero_iff _ (C_injective _ _)).2 hd0) hP0) hP'.symm
  have hP'supp : P'.support ⊆ P.support := by
    intro s hs
    rw [mem_support_iff] at hs ⊢
    intro h
    apply hs
    apply hinjAF
    have := congrArg (coeff s) hP'
    rwa [coeff_map, coeff_C_mul, h, mul_zero, ← map_zero (algebraMap A F)] at this
  have hP'd : P'.totalDegree ≤ (r+2) * Δ^(r+1) := le_trans (Finset.sup_mono hP'supp) hPd
  -- the relation over A, transported back
  let φA : Fin r ⊕ Fin 2 → MvPolynomial τ A :=
    Sum.elim (fun k => rename Sum.inl (split (g k)))
      (fun j : Fin 2 => if j = 0 then X (Sum.inr ()) else 1 - X (Sum.inr ()) * rename Sum.inl (split f))
  have hmapφ : ∀ i, MvPolynomial.map (algebraMap A F) (φA i) = φF i := by
    rintro (k | j)
    · simp [φA, φF, toF, map_rename]
    · fin_cases j
      · simp [φA, φF]
      · simp [φA, φF, toF, map_rename]
  have hPA : aeval φA P' = 0 := by
    apply MvPolynomial.map_injective (algebraMap A F) hinjAF
    rw [map_zero]
    have hh : (MvPolynomial.map (σ := τ) (algebraMap A F)).comp (aeval (R := A) φA).toRingHom
        = (aeval (R := F) φF).toRingHom.comp (MvPolynomial.map (σ := Fin r ⊕ Fin 2) (algebraMap A F)) := by
      apply ringHom_ext
      · intro a; simp [MvPolynomial.algebraMap_eq]
      · intro i; simp [hmapφ]
    have := congrArg (fun h => h P') hh
    refine this.trans ?_
    show aeval φF (MvPolynomial.map (algebraMap A F) P') = 0
    rw [hP', map_mul, hPe, mul_zero]
  -- back to K[x,u]
  let back : MvPolynomial τ A →+* E :=
    eval₂Hom (aeval (R := K) xS).toRingHom (Sum.elim (fun i => X (Sum.inl i.1)) (fun _ => u))
  have hback : ∀ p : MvPolynomial (Fin n) K, back (rename Sum.inl (split p)) = ren p := by
    intro p
    have : (back.comp (rename (R := A) (Sum.inl : T → τ)).toRingHom).comp split.toRingEquiv.toRingHom
        = ren.toRingHom := by
      apply ringHom_ext
      · intro c
        have : split (C c) = C (C c) := split.commutes c
        change back (rename Sum.inl (split (C c))) = ren (C c)
        rw [this]
        simp only [back, ren, eval₂Hom_C, rename_C, rename_C]
        change aeval xS (C c) = rename Sum.inl (C c)
        rw [aeval_C, rename_C]; rfl
      · intro i
        change back (rename Sum.inl (split (X i))) = ren (X i)
        by_cases hi : i ∈ S
        · rw [hsplitS ⟨i, hi⟩]; simp only [back, ren, rename_C, eval₂Hom_C]
          exact (aeval_X _ _).trans (rename_X _ _).symm
        · rw [hsplitT ⟨i, hi⟩]; simp only [back, ren, rename_X, eval₂Hom_X', Sum.elim_inl]
          exact (rename_X _ _).symm
    exact congrArg (fun h => h p) this
  let ψ : Fin r ⊕ Fin 2 → E :=
    Sum.elim (fun k => ren (g k)) (fun j : Fin 2 => if j = 0 then u else v)
  have hbackφ : ∀ i, back (φA i) = ψ i := by
    rintro (k | j)
    · exact hback _
    · fin_cases j
      · simp [φA, ψ, back]
      · change back (1 - X (Sum.inr ()) * rename Sum.inl (split f)) = v
        rw [map_sub, map_one, map_mul, hback]
        simp [back, v]
  have hrel : eval₂ (aeval (R := K) xS).toRingHom ψ P' = 0 := by
    have hh : back.comp (aeval (R := A) φA).toRingHom = eval₂Hom (aeval (R := K) xS).toRingHom ψ := by
      apply ringHom_ext
      · intro a; simp [back, MvPolynomial.algebraMap_eq]
      · intro i; simp [hbackφ]
    have := congrArg (fun h => h P') hh
    change back (aeval φA P') = eval₂ _ _ P' at this
    rw [hPA, map_zero] at this
    exact this.symm
  -- split P' by powers of the x_S
  let swap := swapVars K (Fin r ⊕ Fin 2) {i // i ∈ S}
  have hψmem : ∀ q : MvPolynomial (Fin r ⊕ Fin 2) K, aeval ψ q ∈ B1.restrictScalars K := by
    intro q
    have hB0B1 : ∀ y ∈ B0, y ∈ B1 := fun y hy => B1.algebraMap_mem ⟨y, hy⟩
    induction q using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C]
      exact hB0B1 _ (Subalgebra.algebraMap_mem B0 c)
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, aeval_X]
      refine mul_mem hp ?_
      rcases i with k | j
      · exact hB0B1 _ (Algebra.subset_adjoin ⟨Sum.inl k, rfl⟩)
      · fin_cases j
        · exact hB0B1 _ (Algebra.subset_adjoin ⟨Sum.inr (), rfl⟩)
        · exact Algebra.subset_adjoin (Set.mem_singleton v)
  let ψ1 : MvPolynomial (Fin r ⊕ Fin 2) K →+* B1 :=
    (aeval (R := K) ψ).toRingHom.codRestrict (B1.restrictScalars K).toSubring hψmem
  have hsw : eval₂Hom (aeval (R := K) xS).toRingHom ψ
      = (eval₂Hom (algebraMap B1 E) xS).comp ((MvPolynomial.map ψ1).comp swap.toRingEquiv.toRingHom) := by
    have key : ∀ q : MvPolynomial (Fin r ⊕ Fin 2) A, eval₂Hom (aeval (R := K) xS).toRingHom ψ q
        = ((eval₂Hom (algebraMap B1 E) xS).comp ((MvPolynomial.map ψ1).comp swap.toRingEquiv.toRingHom)) q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a =>
        induction a using MvPolynomial.induction_on with
        | C c =>
          have : swap (C (C c)) = C (C c) := swapVars_CC _ _ _ c
          change _ = eval₂Hom (algebraMap B1 E) xS (MvPolynomial.map ψ1 (swap (C (C c))))
          rw [this, map_C, eval₂Hom_C, eval₂Hom_C]
          change aeval xS (C c) = aeval ψ (C c)
          rw [aeval_C, aeval_C]
        | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
        | mul_X p i hp =>
          have hX : swap (C (X i)) = X i := swapVars_CX _ _ _ i
          have h1 : eval₂Hom (aeval (R := K) xS).toRingHom ψ (C (X i))
              = ((eval₂Hom (algebraMap B1 E) xS).comp ((MvPolynomial.map ψ1).comp swap.toRingEquiv.toRingHom)) (C (X i)) := by
            change _ = eval₂Hom (algebraMap B1 E) xS (MvPolynomial.map ψ1 (swap (C (X i))))
            rw [hX, map_X, eval₂Hom_X', eval₂Hom_C]
            change aeval xS (X i) = _
            rw [aeval_X]
          rw [map_mul C, map_mul, map_mul, hp, h1]
      | add p q hp hq => rw [map_add, map_add, hp, hq]
      | mul_X p i hp =>
        have hX : swap (X i) = C (X i) := swapVars_X _ _ _ i
        have h1 : eval₂Hom (aeval (R := K) xS).toRingHom ψ (X i)
            = ((eval₂Hom (algebraMap B1 E) xS).comp ((MvPolynomial.map ψ1).comp swap.toRingEquiv.toRingHom)) (X i) := by
          change _ = eval₂Hom (algebraMap B1 E) xS (MvPolynomial.map ψ1 (swap (X i)))
          rw [hX, map_C, eval₂Hom_C, eval₂Hom_X']
          change ψ i = aeval ψ (X i)
          rw [aeval_X]
        rw [map_mul, map_mul, hp, h1]
    exact RingHom.ext key
  have hzero : MvPolynomial.map ψ1 (swap P') = 0 := by
    have h1 : aeval (R := B1) xS (MvPolynomial.map ψ1 (swap P')) = 0 := by
      have := congrArg (fun h => h P') hsw
      exact this.symm.trans hrel
    exact (algebraicIndependent_iff.1 hxS1) _ h1
  have hswap0 : swap P' ≠ 0 := (map_ne_zero_iff swap swap.injective).2 hP'0
  obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 hswap0
  refine ⟨coeff β (swap P'), hβ, ?_, ?_⟩
  · -- degree
    have hcoeff : ∀ s, coeff s (coeff β (swap P')) = coeff β (coeff s P') := by
      intro s
      exact coeff_swapVars K _ _ P' s β
    refine Finset.sup_le (fun s hs => ?_)
    have : coeff s P' ≠ 0 := by
      intro h
      rw [mem_support_iff, hcoeff, h, coeff_zero] at hs
      exact hs rfl
    exact le_trans (le_totalDegree (mem_support_iff.2 this)) hP'd
  · have := congrArg (coeff β) hzero
    rw [coeff_map, coeff_zero] at this
    exact congrArg Subtype.val this

end APSCounting893.Main.Supplement.Dev.Degree
end

section
set_option autoImplicit false

namespace APSCounting893.Main.Supplement.Dev.Bound

open MvPolynomial APSCounting893.Main.Supplement.Dev

variable {K : Type} [Field K]

/- ### descent of certificates along a field extension -/

section descent
variable {k : Type} [Field k] [Algebra k K]

noncomputable def coeffMap {σ : Type} (φ : K →ₗ[k] k) (p : MvPolynomial σ K) : MvPolynomial σ k :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ (map_zero φ) (AddMonoidAlgebra.coeff p))

theorem coeff_coeffMap {σ : Type} (φ : K →ₗ[k] k) (p : MvPolynomial σ K) (s : σ →₀ ℕ) :
    coeff s (coeffMap φ p) = φ (coeff s p) := rfl

theorem coeffMap_mul_map {σ : Type} (φ : K →ₗ[k] k) (p : MvPolynomial σ K) (q : MvPolynomial σ k) :
    coeffMap φ (p * map (algebraMap k K) q) = coeffMap φ p * q := by
  classical
  ext s
  rw [coeff_coeffMap, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [coeff_map, coeff_coeffMap, mul_comm (coeff x.1 p), ← Algebra.smul_def, map_smul, smul_eq_mul,
    mul_comm]

theorem coeffMap_add {σ : Type} (φ : K →ₗ[k] k) (p q : MvPolynomial σ K) :
    coeffMap φ (p + q) = coeffMap φ p + coeffMap φ q := by
  ext s; simp [coeff_coeffMap]

theorem coeffMap_zero {σ : Type} (φ : K →ₗ[k] k) : coeffMap φ (0 : MvPolynomial σ K) = 0 := by
  ext s; simp [coeff_coeffMap]

theorem coeffMap_C {σ : Type} (φ : K →ₗ[k] k) (a : K) :
    coeffMap φ (C a : MvPolynomial σ K) = C (φ a) := by
  classical
  ext s; rw [coeff_coeffMap, coeff_C, coeff_C]; split_ifs <;> simp

theorem coeffMap_aevalLike {σ τ : Type} (φ : K →ₗ[k] k)
    (ψk : MvPolynomial σ k →+* MvPolynomial τ k) (ψK : MvPolynomial σ K →+* MvPolynomial τ K)
    (hC : ∀ a : K, ψK (C a) = C a) (hCk : ∀ a : k, ψk (C a) = C a)
    (hX : ∀ i, ψK (X i) = map (algebraMap k K) (ψk (X i))) (Q : MvPolynomial σ K) :
    coeffMap φ (ψK Q) = ψk (coeffMap φ Q) := by
  have hmap : ∀ q : MvPolynomial σ k, ψK (map (algebraMap k K) q) = map (algebraMap k K) (ψk q) := by
    intro q
    have : ψK.comp (map (algebraMap k K)) = (map (algebraMap k K)).comp ψk := by
      apply ringHom_ext
      · intro r; simp [hC, hCk]
      · intro i; simp [hX]
    exact congrArg (fun h => h q) this
  induction Q using MvPolynomial.induction_on' with
  | monomial s a =>
    have h1 : (monomial s a : MvPolynomial σ K) = C a * map (algebraMap k K) (monomial s 1) := by
      rw [map_monomial, map_one, C_mul_monomial, mul_one]
    rw [h1, map_mul, hC, hmap, coeffMap_mul_map, coeffMap_mul_map, map_mul, coeffMap_C, coeffMap_C, hCk]
  | add p q hp hq => rw [map_add, coeffMap_add, coeffMap_add, map_add, hp, hq]

theorem descend {n m : ℕ} (F : PolynomialMap k n m) (f : Polynomials k n)
    (Q : Certificate K m)
    (hQ : GlobalCertificate (fun i => map (algebraMap k K) (F i)) (map (algebraMap k K) f) Q) :
    ∃ Qk : Certificate k m, GlobalCertificate F f Qk ∧ Qk.totalDegree ≤ Q.totalDegree := by
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap k K)
    (LinearMap.ker_eq_bot.2 (algebraMap k K).injective)
  have hφ1 : φ 1 = 1 := by
    have := congrArg (fun g => g 1) hφ
    simpa using this
  refine ⟨coeffMap φ Q, ⟨?_, ?_⟩, ?_⟩
  · have h := coeffMap_aevalLike φ (certificateSubstitute F f)
      (certificateSubstitute (fun i => map (algebraMap k K) (F i)) (map (algebraMap k K) f))
      (fun a => by simp [certificateSubstitute]) (fun a => by simp [certificateSubstitute])
      (fun i => by
        rcases i with i | j
        · simp [certificateSubstitute, extendPolynomial, map_rename]
        · fin_cases j <;> simp [certificateSubstitute, extendPolynomial, freshVariable, map_rename]) Q
    rw [← h, hQ.1, coeffMap_zero]
  · have h := coeffMap_aevalLike φ (certificateSlice (K := k) (m := m))
      (certificateSlice (K := K) (m := m))
      (fun a => by simp [certificateSlice]) (fun a => by simp [certificateSlice])
      (fun i => by rcases i with i | j <;> simp [certificateSlice]) Q
    rw [← h, hQ.2, ← C_1, coeffMap_C, hφ1, C_1]
  · refine Finset.sup_mono (fun s hs => ?_)
    rw [mem_support_iff, coeff_coeffMap] at hs
    rw [mem_support_iff]
    intro h
    exact hs (by rw [h, map_zero])

end descent

/- ### the Gauss step -/

theorem dvd_of_irreducible_of_ker {A E : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [CommRing E] [IsDomain E] (κ : Polynomial A →+* E)
    (hinj : ∀ a : A, κ (Polynomial.C a) = 0 → a = 0)
    (p π : Polynomial A) (hp : Irreducible p) (hpk : κ p = 0) (hπk : κ π = 0) (hπ : π ≠ 0) :
    p ∣ π := by
  classical
  letI : NormalizedGCDMonoid A := Classical.choice inferInstance
  have hpdeg : p.natDegree ≠ 0 := by
    intro h
    have hC := Polynomial.eq_C_of_natDegree_eq_zero h
    rw [hC] at hpk
    have := hinj _ hpk
    rw [this, map_zero] at hC
    exact hp.ne_zero hC
  have hprim : p.IsPrimitive := hp.isPrimitive hpdeg
  let FL := FractionRing A
  let ι := algebraMap A FL
  have hirr : Irreducible (p.map ι) := (hprim.irreducible_iff_irreducible_map_fraction_map).1 hp
  have hprimπ := π.isPrimitive_primPart
  have hπeq := π.eq_C_content_mul_primPart
  have hc0 : π.content ≠ 0 := fun h => hπ (Polynomial.content_eq_zero_iff.1 h)
  have hppk : κ π.primPart = 0 := by
    rw [hπeq, map_mul] at hπk
    rcases mul_eq_zero.1 hπk with h | h
    · exact absurd (hinj _ h) hc0
    · exact h
  have hdvd : p.map ι ∣ π.primPart.map ι := by
    by_contra hnd
    have hco : IsCoprime (p.map ι) (π.primPart.map ι) := (hirr.coprime_iff_not_dvd).2 hnd
    obtain ⟨a, b, hab⟩ := hco
    obtain ⟨da, hda, ha⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) a
    obtain ⟨db, hdb, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) b
    set a' := IsLocalization.integerNormalization (nonZeroDivisors A) a with ha'
    set b' := IsLocalization.integerNormalization (nonZeroDivisors A) b with hb'
    have key : Polynomial.C db * a' * p + Polynomial.C da * b' * π.primPart
        = Polynomial.C (da * db) := by
      apply Polynomial.map_injective ι (IsFractionRing.injective A FL)
      have ha2 : a'.map ι = Polynomial.C (ι da) * a := by
        rw [ha]; ext i; simp [Polynomial.coeff_C_mul, Algebra.smul_def, ι]
      have hb2 : b'.map ι = Polynomial.C (ι db) * b := by
        rw [hb]; ext i; simp [Polynomial.coeff_C_mul, Algebra.smul_def, ι]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ha2, hb2, map_mul]
      linear_combination (Polynomial.C (ι da) * Polynomial.C (ι db)) * hab
    have := congrArg κ key
    simp only [map_add, map_mul, hpk, hppk, mul_zero, add_zero] at this
    have h0 := hinj (da * db) (by rw [map_mul Polynomial.C, map_mul]; exact this.symm)
    exact mul_ne_zero (nonZeroDivisors.ne_zero hda) (nonZeroDivisors.ne_zero hdb) h0
  have h1 : p ∣ π.primPart :=
    hprim.dvd_of_fraction_map_dvd_fraction_map hdvd
  rw [hπeq]
  exact Dvd.dvd.mul_left h1 _

/- ### the certificate of bounded degree -/

def eU (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n+1) :=
  (Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans finSumFinEquiv

theorem eU_inr (n : ℕ) : eU n (Sum.inr ()) = Fin.last n := by
  ext; simp [eU]

def splitV (r : ℕ) : Fin r ⊕ Fin 2 ≃ Option (Fin r ⊕ Unit) where
  toFun := Sum.elim (fun i => some (Sum.inl i)) (fun j => if j = 0 then some (Sum.inr ()) else none)
  invFun o := o.elim (Sum.inr 1) (Sum.elim Sum.inl (fun _ => Sum.inr 0))
  left_inv := by
    rintro (i | j)
    · rfl
    · fin_cases j <;> rfl
  right_inv := by
    rintro (_ | (i | _)) <;> rfl

theorem indep_add_var {n : ℕ} {ι : Type} (y : ι → MvPolynomial (Fin n) K) (hy : AlgebraicIndependent K y) :
    AlgebraicIndependent K (Sum.elim (fun s => rename (Sum.inl : Fin n → Fin n ⊕ Unit) (y s))
      (fun _ : Unit => X (Sum.inr ()))) := by
  let e1 : MvPolynomial (Fin n ⊕ Unit) K ≃ₐ[K] MvPolynomial Unit (MvPolynomial (Fin n) K) :=
    (renameEquiv K (Equiv.sumComm (Fin n) Unit)).trans (sumAlgEquiv K Unit (Fin n))
  apply AlgebraicIndependent.of_comp e1.toAlgHom
  have e : (e1.toAlgHom ∘ Sum.elim (fun s => rename (Sum.inl : Fin n → Fin n ⊕ Unit) (y s))
        (fun _ : Unit => X (Sum.inr ())))
      = Sum.elim (fun s => algebraMap (MvPolynomial (Fin n) K) (MvPolynomial Unit (MvPolynomial (Fin n) K)) (y s))
          (fun _ : Unit => X ()) := by
    funext s
    rcases s with s | s
    · have : e1.toAlgHom.comp (rename (R := K) Sum.inl) = IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K)
          (MvPolynomial Unit (MvPolynomial (Fin n) K)) := by
        apply algHom_ext
        intro i
        simp [e1, sumAlgEquiv_X_inr, MvPolynomial.algebraMap_eq]
      exact congrArg (fun h => h (y s)) this
    · simp [e1, sumAlgEquiv_X_inl]
  rw [e]
  have hX : AlgebraicIndependent (MvPolynomial (Fin n) K)
      (fun _ : Unit => (X () : MvPolynomial Unit (MvPolynomial (Fin n) K))) :=
    algebraicIndependent_X Unit (MvPolynomial (Fin n) K)
  have h4 := (hy.sumElim_comp hX).comp _ (Equiv.sumComm _ _).injective
  have e' : (Sum.elim (fun _ : Unit => (X () : MvPolynomial Unit (MvPolynomial (Fin n) K)))
        (algebraMap (MvPolynomial (Fin n) K) (MvPolynomial Unit (MvPolynomial (Fin n) K)) ∘ y))
      ∘ (Equiv.sumComm ι Unit)
      = Sum.elim (fun s => algebraMap (MvPolynomial (Fin n) K) (MvPolynomial Unit (MvPolynomial (Fin n) K)) (y s))
          (fun _ : Unit => X ()) := by
    funext s; rcases s with s | s <;> rfl
  rwa [e'] at h4

set_option maxHeartbeats 1000000 in
theorem small_cert {n m r Δ : ℕ} (g : PolynomialMap K n r) (hg : AlgebraicIndependent K g)
    (f : Polynomials K n) (hΔ : 0 < Δ) (hgd : ∀ k, (g k).totalDegree ≤ Δ)
    (hfd : f.totalDegree + 1 ≤ Δ) (hf : IntegralOverGenerators g f) :
    ∃ Q : Certificate K r, GlobalCertificate g f Q ∧ Q.totalDegree ≤ (r+2) * Δ^(r+1) := by
  classical
  obtain ⟨P, hP0, hPd, hPe⟩ := Degree.exists_small_relation g hg f hΔ hgd hfd hf
  obtain ⟨C0, hC0, hC0s⟩ := Dev.Cert.cert_of_integral g f hf
  set κ := certificateSubstitute g f with hκ
  have hPκ : κ P = 0 := by
    have : κ = ((rename (R := K) (eU n)).toRingHom).comp
        (aeval (R := K) (Sum.elim (fun k => rename (Sum.inl : Fin n → Fin n ⊕ Unit) (g k))
          (fun j : Fin 2 => if j = 0 then X (Sum.inr ())
            else 1 - X (Sum.inr ()) * rename Sum.inl f))).toRingHom := by
      have hren : ∀ p : Polynomials K n, rename (eU n) (rename Sum.inl p) = extendPolynomial p := by
        intro p
        rw [rename_rename]; rfl
      apply ringHom_ext
      · intro a; simp [hκ, certificateSubstitute, MvPolynomial.algebraMap_eq]
      · intro i
        rcases i with k | j
        · simp [hκ, certificateSubstitute, hren]
        · fin_cases j
          · simp [hκ, certificateSubstitute, freshVariable, eU_inr]
          · simp [hκ, certificateSubstitute, freshVariable, eU_inr, hren]
    rw [this, RingHom.comp_apply]
    change rename (eU n) (aeval _ P) = 0
    rw [hPe, map_zero]
  have hC00 : C0 ≠ 0 := by
    intro h; rw [h, map_zero] at hC0s; exact zero_ne_one hC0s
  obtain ⟨q, hqirr, hqdvd, hqκ⟩ : ∃ q : Certificate K r, Irreducible q ∧ q ∣ C0 ∧ κ q = 0 := by
    have hprod := UniqueFactorizationMonoid.factors_prod hC00
    have h0 : κ (UniqueFactorizationMonoid.factors C0).prod = 0 := by
      obtain ⟨u, hu⟩ := hprod.symm
      rw [← hu, map_mul, hC0, zero_mul]
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
    obtain ⟨q, hq, hq0⟩ := h0
    exact ⟨q, UniqueFactorizationMonoid.irreducible_of_factor q hq,
      UniqueFactorizationMonoid.dvd_of_mem_factors hq, hq0⟩
  -- q divides the small relation P
  have hqP : q ∣ P := by
    let A := MvPolynomial (Fin r ⊕ Unit) K
    let e2 : Certificate K r ≃ₐ[K] Polynomial A :=
      (renameEquiv K (splitV r)).trans (optionEquivLeft K (Fin r ⊕ Unit))
    have hinj : ∀ a : A, (κ.comp e2.symm.toRingEquiv.toRingHom) (Polynomial.C a) = 0 → a = 0 := by
      intro a ha
      let fam : Fin r ⊕ Unit → Polynomials K (n+1) :=
        fun s => rename (eU n) (Sum.elim (fun s => rename (Sum.inl : Fin n → Fin n ⊕ Unit) (g s))
          (fun _ : Unit => X (Sum.inr ())) s)
      have hfam : AlgebraicIndependent K fam :=
        (indep_add_var g hg).map' (f := rename (R := K) (eU n)) (rename_injective _ (eU n).injective)
      have h1 : ∀ i : Fin r ⊕ Unit, e2.symm (Polynomial.C (X i)) = X ((splitV r).symm (some i)) := by
        intro i
        apply e2.injective
        rw [AlgEquiv.apply_symm_apply]
        change _ = optionEquivLeft K (Fin r ⊕ Unit) (renameEquiv K (splitV r) (X ((splitV r).symm (some i))))
        rw [renameEquiv_apply, rename_X, Equiv.apply_symm_apply, optionEquivLeft_X_some]
      have h2 : ∀ c : K, e2.symm (Polynomial.C (C c)) = C c := fun c => e2.symm.commutes c
      have hΦ : (κ.comp e2.symm.toRingEquiv.toRingHom).comp Polynomial.C = (aeval (R := K) fam).toRingHom := by
        apply ringHom_ext
        · intro c
          have e3 : (aeval (R := K) fam).toRingHom (C c) = C c := aeval_C _ _
          rw [e3]
          show κ (e2.symm (Polynomial.C (C c))) = C c
          rw [h2]
          simp [hκ, certificateSubstitute]
        · intro i
          have e3 : (aeval (R := K) fam).toRingHom (X i) = fam i := aeval_X _ _
          rw [e3]
          show κ (e2.symm (Polynomial.C (X i))) = fam i
          rw [h1]
          rcases i with k | u
          · have : fam (Sum.inl k) = extendPolynomial (g k) := by
              simp only [fam, Sum.elim_inl, rename_rename]; rfl
            rw [this]
            show κ (X (Sum.inl k)) = extendPolynomial (g k)
            simp [hκ, certificateSubstitute]
          · have : fam (Sum.inr u) = freshVariable n := by
              simp only [fam, Sum.elim_inr, rename_X, eU_inr]; rfl
            rw [this]
            show κ (X (Sum.inr 0)) = freshVariable n
            simp [hκ, certificateSubstitute]
      have : (aeval (R := K) fam).toRingHom a = 0 := by rw [← hΦ]; exact ha
      exact (algebraicIndependent_iff.1 hfam) a this
    have hk : ∀ x : Certificate K r, κ x = 0 → (κ.comp e2.symm.toRingEquiv.toRingHom) (e2 x) = 0 := by
      intro x hx
      change κ (e2.symm (e2 x)) = 0
      rw [AlgEquiv.symm_apply_apply, hx]
    have h := dvd_of_irreducible_of_ker (κ.comp e2.symm.toRingEquiv.toRingHom) hinj (e2 q) (e2 P)
      ((MulEquiv.irreducible_iff e2.toRingEquiv.toMulEquiv).2 hqirr) (hk q hqκ) (hk P hPκ)
      ((map_ne_zero_iff e2 e2.injective).2 hP0)
    have := map_dvd e2.symm.toRingEquiv.toRingHom h
    change e2.symm (e2 q) ∣ e2.symm (e2 P) at this
    simpa using this
  have hqd : q.totalDegree ≤ (r+2) * Δ^(r+1) := by
    obtain ⟨s, hs⟩ := hqP
    have hs0 : s ≠ 0 := by
      intro h; rw [h, mul_zero] at hs; exact hP0 hs
    have := totalDegree_mul_of_isDomain hqirr.ne_zero hs0
    rw [← hs] at this
    omega
  have hunit : IsUnit (certificateSlice q) := by
    have := map_dvd (certificateSlice (K := K) (m := r)) hqdvd
    rw [hC0s] at this
    exact isUnit_of_dvd_one this
  obtain ⟨c, hc, hcq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 hunit
  have hc0 : c ≠ 0 := hc.ne_zero
  refine ⟨C c⁻¹ * q, ⟨?_, ?_⟩, ?_⟩
  · rw [← hκ, map_mul, hqκ, mul_zero]
  · have : certificateSlice (C c⁻¹ : Certificate K r) = C c⁻¹ := by simp [certificateSlice]
    rw [map_mul, this, hcq, ← map_mul, inv_mul_cancel₀ hc0, map_one]
  · refine le_trans (totalDegree_mul _ _) ?_
    rw [totalDegree_C, zero_add]
    exact hqd

theorem isIntegral_over_trans {B : Type} [CommRing B] [Algebra K B] (S R : Subalgebra K B)
    (hR : ∀ x ∈ R, IsIntegral S x) (f : B) (hf : IsIntegral R f) : IsIntegral S f := by
  let U : Subalgebra S B := integralClosure S B
  let φ : R →+* U := R.val.toRingHom.codRestrict U.toSubring (fun t => hR _ t.2)
  obtain ⟨p, hp, hpe⟩ := hf
  have hfU : IsIntegral U f := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hpe
  haveI : Algebra.IsIntegral S U := integralClosure.AlgebraIsIntegral
  exact isIntegral_trans (R := S) (A := U) _ hfU

theorem totalDegree_aeval_le_of_le_one {σ τ : Type} (w : σ → MvPolynomial τ K)
    (hw : ∀ i, (w i).totalDegree ≤ 1) (p : MvPolynomial σ K) :
    (aeval w p).totalDegree ≤ p.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le (fun s hs => ?_)
  refine le_trans (totalDegree_mul _ _) ?_
  rw [MvPolynomial.algebraMap_eq, totalDegree_C, zero_add]
  refine le_trans (totalDegree_finsetProd _ _) ?_
  refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) (le_totalDegree hs)
  exact le_trans (totalDegree_pow _ _) (le_trans (Nat.mul_le_mul_left _ (hw i)) (le_of_eq (mul_one _)))

theorem bounded_cert_infinite [Infinite K] {n m : ℕ} (F : PolynomialMap K n m) (f : Polynomials K n)
    (hint : IntegralOverGenerators F f) :
    ∃ r : ℕ, r ≤ m ∧ r ≤ generatorRank F ∧ ∃ Q : Certificate K m, GlobalCertificate F f Q ∧
      Q.totalDegree ≤ (r+2) * certificateDelta F f ^ (r+1) := by
  classical
  obtain ⟨r, c, hrm, hind, hFint⟩ := Degree.noether (K := K) (B := Polynomials K n) m F
  set g : PolynomialMap K n r := fun k => ∑ j, c k j • F j with hg
  set S := Algebra.adjoin K (Set.range g) with hS
  have hRint : ∀ x ∈ generatedAlgebra F, IsIntegral S x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hFint i
    | algebraMap a =>
      rw [IsScalarTower.algebraMap_apply K S (Polynomials K n)]; exact isIntegral_algebraMap
    | add x y _ _ hx hy => exact hx.add hy
    | mul x y _ _ hx hy => exact hx.mul hy
  have hfint : IntegralOverGenerators g f := isIntegral_over_trans S (generatedAlgebra F) hRint f hint
  have hΔ : 0 < certificateDelta F f := by unfold certificateDelta; omega
  have hgd : ∀ k, (g k).totalDegree ≤ certificateDelta F f := by
    intro k
    refine totalDegree_finsetSum_le (fun j _ => le_trans (totalDegree_smul_le _ _) ?_)
    unfold certificateDelta
    exact le_trans (Finset.le_sup (f := fun i => (F i).totalDegree) (Finset.mem_univ j)) (le_max_left _ _)
  have hfd : f.totalDegree + 1 ≤ certificateDelta F f := le_max_right _ _
  obtain ⟨Q0, ⟨h1, h2⟩, h3⟩ := small_cert (m := m) g hind f hΔ hgd hfd hfint
  have hrank : r ≤ generatorRank F := by
    let A := generatedAlgebra F
    have hgA : ∀ k, g k ∈ A := by
      intro k
      show g k ∈ Algebra.adjoin K (Set.range F)
      exact Subalgebra.sum_mem _ (fun j _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self j)) _)
    let gA : Fin r → generatedAlgebra F := fun k => (⟨g k, hgA k⟩ : generatedAlgebra F)
    have hgAind : AlgebraicIndependent K gA := AlgebraicIndependent.of_comp A.val hind
    let FA := FractionRing A
    have hgF : AlgebraicIndependent K (fun k => algebraMap A FA (gA k)) :=
      hgAind.map' (f := IsScalarTower.toAlgHom K A FA) (IsFractionRing.injective A FA)
    have hle := hgF.cardinalMk_le_trdeg
    have hfin : Algebra.trdeg K FA < Cardinal.aleph0 := by
      let L := FractionRing (Polynomials K n)
      let j : A →ₐ[K] L := (IsScalarTower.toAlgHom K (Polynomials K n) L).comp A.val
      have hj : Function.Injective j :=
        (IsFractionRing.injective (Polynomials K n) L).comp Subtype.val_injective
      let J : FA →ₐ[K] L := IsFractionRing.liftAlgHom (g := j) hj
      have h4 := trdeg_le_of_injective J J.toRingHom.injective
      have h5 : Algebra.trdeg K L = n := by
        have hX : AlgebraicIndependent K (fun i : Fin n => algebraMap (Polynomials K n) L (X i)) :=
          (algebraicIndependent_X (Fin n) K).map'
            (f := IsScalarTower.toAlgHom K (Polynomials K n) L) (IsFractionRing.injective _ L)
        have hB : IsTranscendenceBasis K (fun i : Fin n => algebraMap (Polynomials K n) L (X i)) := by
          rw [hX.isTranscendenceBasis_iff_isAlgebraic]
          refine ⟨fun z => ?_⟩
          obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Polynomials K n) z
          set R0 := Algebra.adjoin K (Set.range (fun i : Fin n => algebraMap (Polynomials K n) L (X i)))
          have hmem : ∀ p : Polynomials K n, algebraMap (Polynomials K n) L p ∈ R0 := by
            intro p
            induction p using MvPolynomial.induction_on with
            | C a => exact Subalgebra.algebraMap_mem R0 a
            | add p q hp hq => rw [map_add]; exact add_mem hp hq
            | mul_X p i hp => rw [map_mul]; exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)
          have h1 : IsAlgebraic R0 (algebraMap (Polynomials K n) L a) :=
            isAlgebraic_algebraMap (⟨_, hmem a⟩ : R0)
          have h2 : IsAlgebraic R0 (algebraMap (Polynomials K n) L b)⁻¹ :=
            (isAlgebraic_algebraMap (⟨_, hmem b⟩ : R0)).inv
          rw [div_eq_mul_inv]
          exact h1.mul h2
        have := hB.cardinalMk_eq_trdeg
        rw [Cardinal.mk_fin] at this
        exact this.symm
      rw [h5] at h4
      exact lt_of_le_of_lt h4 (Cardinal.natCast_lt_aleph0)
    have := Cardinal.toNat_le_toNat hle hfin
    rwa [Cardinal.mk_fin, Cardinal.toNat_natCast] at this
  let w : Fin r ⊕ Fin 2 → Certificate K m :=
    Sum.elim (fun k => ∑ j, C (c k j) * X (Sum.inl j)) (fun j => X (Sum.inr j))
  refine ⟨r, hrm, hrank, aeval w Q0, ⟨?_, ?_⟩, ?_⟩
  · have : (certificateSubstitute F f).comp (aeval (R := K) w).toRingHom = certificateSubstitute g f := by
      apply ringHom_ext
      · intro a; simp [certificateSubstitute, MvPolynomial.algebraMap_eq]
      · intro i
        rcases i with k | j
        · simp [certificateSubstitute, w, hg, extendPolynomial, map_sum, smul_eq_C_mul]
        · fin_cases j <;> simp [certificateSubstitute, w]
    exact (congrArg (fun h => h Q0) this).trans h1
  · have : (certificateSlice (K := K) (m := m)).comp (aeval (R := K) w).toRingHom
        = (aeval (R := K) (fun k => ∑ j, C (c k j) * X j : Fin r → Polynomials K m)).toRingHom.comp
            (certificateSlice (K := K) (m := r)) := by
      apply ringHom_ext
      · intro a; simp [certificateSlice, MvPolynomial.algebraMap_eq]
      · intro i
        rcases i with k | j
        · simp [certificateSlice, w, map_sum]
        · simp [certificateSlice, w]
    refine (congrArg (fun h => h Q0) this).trans ?_
    rw [RingHom.comp_apply, h2, map_one]
  · refine le_trans (totalDegree_aeval_le_of_le_one w ?_ Q0) h3
    rintro (k | j)
    · refine totalDegree_finsetSum_le (fun j _ => le_trans (totalDegree_mul _ _) ?_)
      rw [totalDegree_C, totalDegree_X]
    · simp [w, totalDegree_X]

end APSCounting893.Main.Supplement.Dev.Bound

namespace APSCounting893.Main.Supplement

end APSCounting893.Main.Supplement
end

section
set_option autoImplicit false

namespace APSCounting893.Main.Supplement.Dev.Powered

open MvPolynomial APSCounting893.Main

variable {K : Type} [Field K] {n m : ℕ}

theorem aps_iff [Infinite K] (G : PolynomialMap K n m) :
    AlgebraicAPS G ↔ ∀ P : Polynomials K m, aeval G P = 0 → eval 0 P = 0 := by
  have key : ∀ P : Polynomials K m, (∀ y ∈ Set.range (evaluate G), eval y P = 0) ↔ aeval G P = 0 := by
    intro P
    have h : ∀ x : Fin n → K, eval (evaluate G x) P = eval x (aeval G P) := by
      intro x
      have : (eval x).comp (aeval (R := K) G).toRingHom = eval (evaluate G x) := by
        apply ringHom_ext
        · intro a; simp [MvPolynomial.algebraMap_eq]
        · intro i; simp [evaluate]
      exact (congrArg (fun h => h P) this).symm
    constructor
    · intro hP
      refine MvPolynomial.funext (fun x => ?_)
      rw [map_zero, ← h]
      exact hP _ ⟨x, rfl⟩
    · rintro hP y ⟨x, rfl⟩
      rw [h, hP, map_zero]
  unfold AlgebraicAPS imageClosure RSCapacity.zClosure
  rw [MvPolynomial.mem_zeroLocus_iff]
  constructor
  · intro h P hP
    have := h P (MvPolynomial.mem_vanishingIdeal_iff.2 (fun y hy => (key P).2 hP y hy))
    exact this
  · intro h P hP
    exact h P ((key P).1 (MvPolynomial.mem_vanishingIdeal_iff.1 hP))

theorem ps_castAdd (F : PolynomialMap K n m) (f : Polynomials K n) (M : ℕ) (i : Fin m) :
    poweredSystem F f M (i.castAdd 2) = freshVariable n * extendPolynomial (F i) ^ M := by
  simp [poweredSystem]

theorem ps_U (F : PolynomialMap K n m) (f : Polynomials K n) (M : ℕ) :
    poweredSystem F f M ((0 : Fin 2).natAdd m) = freshVariable n := by
  unfold poweredSystem; rw [Fin.addCases_right]; rfl

theorem ps_V (F : PolynomialMap K n m) (f : Polynomials K n) (M : ℕ) :
    poweredSystem F f M ((1 : Fin 2).natAdd m) = 1 - freshVariable n * extendPolynomial f := by
  unfold poweredSystem; rw [Fin.addCases_right]; rfl

/-- integrality from an annihilator of the powered system with nonzero constant term -/
theorem integral_of_annihilator (F : PolynomialMap K n m) (f : Polynomials K n) (M : ℕ)
    (P : Polynomials K (m+2)) (hP : aeval (poweredSystem F f M) P = 0) (h0 : eval 0 P ≠ 0) :
    IntegralOverGenerators F f := by
  by_cases hf : f = 0
  · rw [hf]; exact isIntegral_zero
  let R := generatedAlgebra F
  have hF : ∀ i, F i ∈ R := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  let c : K →+* R := algebraMap K R
  let L := FractionRing (Polynomials K n)
  let a := algebraMap (Polynomials K n) L
  have hfL : a f ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomials K n) L)).2 hf
  let w : Fin (m+2) → Polynomial R := Fin.addCases
    (fun i => Polynomial.C (⟨F i, hF i⟩ ^ M) * Polynomial.X)
    (fun j : Fin 2 => if j = 0 then Polynomial.X else 0)
  let χ : Polynomials K (m+2) →+* Polynomial R := eval₂Hom (Polynomial.C.comp c) w
  let ι : R →+* L := a.comp R.val.toRingHom
  let ψ : Polynomials K (n+1) →+* L :=
    eval₂Hom (a.comp C) (Fin.snoc (fun i : Fin n => a (X i)) (a f)⁻¹)
  have hψext : ∀ g : Polynomials K n, ψ (extendPolynomial g) = a g := by
    intro g
    have : ψ.comp (rename (R := K) Fin.castSucc).toRingHom = a := by
      apply ringHom_ext
      · intro r; simp [ψ]
      · intro i; simp [ψ]
    exact congrArg (fun h => h g) this
  have hψz : ψ (freshVariable n) = (a f)⁻¹ := by simp [ψ, freshVariable]
  have h1 : (Polynomial.eval₂RingHom ι (a f)⁻¹).comp χ
      = ψ.comp (aeval (R := K) (poweredSystem F f M)).toRingHom := by
    apply ringHom_ext
    · intro r
      have : ψ (C r) = a (C r) := by simp [ψ]
      simp only [RingHom.comp_apply, χ, eval₂Hom_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, MvPolynomial.algebraMap_eq, this]
      rfl
    · intro i
      simp only [RingHom.comp_apply, χ, eval₂Hom_X', Polynomial.coe_eval₂RingHom,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
      induction i using Fin.addCases with
      | left i =>
        simp only [w, Fin.addCases_left, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
          ps_castAdd, map_mul, map_pow, hψext, hψz]
        rw [mul_comm, Polynomial.eval₂_pow, Polynomial.eval₂_C]
        rfl
      | right j =>
        fin_cases j
        · simp only [w, Fin.addCases_right, Fin.zero_eta, if_true, Polynomial.eval₂_X, ps_U, hψz]
        · simp only [w, Fin.addCases_right, Fin.mk_one, one_ne_zero, if_false, Polynomial.eval₂_zero,
            ps_V, map_sub, map_one, map_mul, hψz, hψext]
          rw [inv_mul_cancel₀ hfL, sub_self]
  have h2 : (Polynomial.evalRingHom (0 : R)).comp χ = c.comp (eval (0 : Fin (m+2) → K)) := by
    apply ringHom_ext
    · intro r; simp [χ]
    · intro i
      induction i using Fin.addCases with
      | left i => simp [χ, w]
      | right j => fin_cases j <;> simp [χ, w]
  have h3 : (χ P).coeff 0 = c (eval 0 P) := by
    have := congrArg (fun g => g P) h2
    rw [Polynomial.coeff_zero_eq_eval_zero]; exact this
  have h4 : Polynomial.eval₂ ι (a f)⁻¹ (χ P) = 0 := by
    have := congrArg (fun g => g P) h1
    refine this.trans ?_
    change ψ (aeval (poweredSystem F f M) P) = 0
    rw [hP, map_zero]
  have h5 : Polynomial.eval₂ ι (a f) (χ P).reverse = 0 := by
    letI : Invertible (a f)⁻¹ := invertibleOfNonzero (inv_ne_zero hfL)
    have := (Polynomial.eval₂_reverse_eq_zero_iff ι (a f)⁻¹ (χ P)).2 h4
    rw [invOf_eq_inv, inv_inv] at this
    exact this
  have hnt : (χ P).natTrailingDegree = 0 := by
    refine Nat.le_zero.1 (Polynomial.natTrailingDegree_le_of_ne_zero ?_)
    rw [h3]
    intro h
    exact h0 (c.injective (by rw [h, map_zero]))
  have hlead : (χ P).reverse.leadingCoeff = c (eval 0 P) := by
    rw [Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff, hnt, h3]
  have h6 : (Polynomial.C (c (eval 0 P)⁻¹) * (χ P).reverse).Monic := by
    apply Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
    rw [hlead, ← map_mul, inv_mul_cancel₀ h0, map_one]
  have h7 : IsIntegral R (a f) := by
    refine ⟨_, h6, ?_⟩
    rw [Polynomial.eval₂_mul]
    change _ * Polynomial.eval₂ ι (a f) (χ P).reverse = 0
    rw [h5, mul_zero]
  exact (isIntegral_algebraMap_iff (IsFractionRing.injective (Polynomials K n) L)).1 h7

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- from a certificate of degree `< M`, an annihilator of the powered system with constant `≠ 0` -/
theorem annihilator_of_cert (F : PolynomialMap K n m) (f : Polynomials K n) (M : ℕ)
    (Q : Certificate K m) (hQ : GlobalCertificate F f Q) (hM : Q.totalDegree < M) :
    ∃ P : Polynomials K (m+2), aeval (poweredSystem F f M) P = 0 ∧ eval 0 P ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hf : f ≠ 0 := by
    intro hf
    have := hcon (X ((1 : Fin 2).natAdd m) - 1) (by
      rw [map_sub, aeval_X, map_one, ps_V, hf]; simp [extendPolynomial])
    simp at this
  set G := poweredSystem F f M with hG
  let R' := Algebra.adjoin K (Set.range G)
  have hGR : ∀ j, G j ∈ R' := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  let g : Fin (m+2) → R' := fun j => ⟨G j, hGR j⟩
  let 𝔪 : Ideal R' := Ideal.span (Set.range g)
  have hsur : ∀ r : R', ∃ A : Polynomials K (m+2), aeval G A = (r : Polynomials K (n+1)) := by
    intro r
    have : (r : Polynomials K (n+1)) ∈ (aeval (R := K) G).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact r.2
    exact this
  have h𝔪 : 𝔪 ≠ ⊤ := by
    intro h
    have h1 : (1 : R') ∈ 𝔪 := h ▸ Submodule.mem_top
    obtain ⟨a, ha⟩ := (Ideal.mem_span_range_iff_exists_fun).1 h1
    choose A hA using fun j => hsur (a j)
    have := hcon (1 - ∑ j, A j * X j) (by
      have h2 := congrArg (fun r : R' => (r : Polynomials K (n+1))) ha
      simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, OneMemClass.coe_one] at h2
      rw [map_sub, map_one, map_sum]
      have : ∑ j, aeval G (A j * X j) = 1 := by
        rw [← h2]
        exact Finset.sum_congr rfl (fun j _ => by rw [map_mul, hA, aeval_X])
      rw [this, sub_self])
    simp at this
  have hmax : 𝔪.IsMaximal := by
    refine Ideal.isMaximal_iff.2 ⟨fun h => h𝔪 ((Ideal.eq_top_iff_one _).2 h), fun J x hJ hx hxJ => ?_⟩
    -- every element is a constant modulo 𝔪
    have hconst : ∀ r : R', ∃ c : K, r - algebraMap K R' c ∈ 𝔪 := by
      intro r
      obtain ⟨r, hr⟩ := r
      induction hr using Algebra.adjoin_induction with
      | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        refine ⟨0, ?_⟩
        rw [map_zero, sub_zero]
        exact Ideal.subset_span (Set.mem_range_self j)
      | algebraMap c => exact ⟨c, by
          have : (⟨algebraMap K (Polynomials K (n+1)) c, Subalgebra.algebraMap_mem R' c⟩ : R')
              = algebraMap K R' c := rfl
          rw [this, sub_self]; exact zero_mem _⟩
      | add y z hy hz ihy ihz =>
        obtain ⟨c, hc⟩ := ihy
        obtain ⟨d, hd⟩ := ihz
        refine ⟨c + d, ?_⟩
        have : (⟨y + z, add_mem hy hz⟩ : R') - algebraMap K R' (c+d)
            = (⟨y, hy⟩ - algebraMap K R' c) + (⟨z, hz⟩ - algebraMap K R' d) := by
          have e : (⟨y + z, add_mem hy hz⟩ : R') = ⟨y, hy⟩ + ⟨z, hz⟩ := rfl
          rw [e, map_add]; ring
        rw [this]; exact add_mem hc hd
      | mul y z hy hz ihy ihz =>
        obtain ⟨c, hc⟩ := ihy
        obtain ⟨d, hd⟩ := ihz
        refine ⟨c * d, ?_⟩
        have : (⟨y * z, mul_mem hy hz⟩ : R') - algebraMap K R' (c*d)
            = (⟨y, hy⟩ - algebraMap K R' c) * ⟨z, hz⟩ + algebraMap K R' c * (⟨z, hz⟩ - algebraMap K R' d) := by
          have e : (⟨y * z, mul_mem hy hz⟩ : R') = ⟨y, hy⟩ * ⟨z, hz⟩ := rfl
          rw [e, map_mul]; ring
        rw [this]
        exact add_mem (Ideal.mul_mem_right _ _ hc) (Ideal.mul_mem_left _ _ hd)
    obtain ⟨c, hc⟩ := hconst x
    have hc0 : c ≠ 0 := by
      intro h
      rw [h, map_zero, sub_zero] at hc
      exact hx hc
    have h2 : algebraMap K R' c ∈ J := by
      have := J.sub_mem hxJ (hJ hc)
      rwa [sub_sub_cancel] at this
    have := J.mul_mem_left (algebraMap K R' c⁻¹) h2
    rwa [← map_mul, inv_mul_cancel₀ hc0, map_one] at this
  -- the monomials of the certificate
  set N := Q.totalDegree with hN
  let z : Polynomials K (n+1) := freshVariable n
  let ef : Polynomials K (n+1) := extendPolynomial f
  let J := Q.support.filter (fun s => s (Sum.inr 1) = 0 ∧ s (Sum.inr 0) ≠ 0)
  let T : (Fin m ⊕ Fin 2 →₀ ℕ) → Polynomials K (n+1) :=
    fun s => (∏ i, extendPolynomial (F i) ^ s (Sum.inl i)) * z ^ s (Sum.inr 0)
  have hdeg : ∀ s ∈ Q.support, (∑ i, s (Sum.inl i)) + s (Sum.inr 0) + s (Sum.inr 1) ≤ N := by
    intro s hs
    have := le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type, Fin.sum_univ_two] at this
    omega
  have hTpow : ∀ s ∈ J, ∃ t : R', (t : Polynomials K (n+1)) = T s ^ M ∧ t ∈ 𝔪 := by
    intro s hs
    obtain ⟨hsQ, -, hb⟩ := Finset.mem_filter.1 hs
    have hd := hdeg s hsQ
    set α := ∑ i, s (Sum.inl i) with hα
    set b := s (Sum.inr 0) with hbdef
    have hαM : α < M := by omega
    have hbM : M ≤ b * M := Nat.le_mul_of_pos_left M (Nat.pos_of_ne_zero hb)
    obtain ⟨e, he⟩ : ∃ e, b * M = α + (e + 1) := ⟨b * M - α - 1, by omega⟩
    let zR : R' := g ((0 : Fin 2).natAdd m)
    refine ⟨(∏ i, g (i.castAdd 2) ^ s (Sum.inl i)) * zR ^ (e+1), ?_, ?_⟩
    · have h1 : ((g ((0 : Fin 2).natAdd m) : R') : Polynomials K (n+1)) = z := ps_U F f M
      have h2 : ∀ i, ((g (i.castAdd 2) : R') : Polynomials K (n+1)) = z * extendPolynomial (F i) ^ M :=
        fun i => ps_castAdd F f M i
      simp only [MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, zR, h1, h2, T,
        mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow, ← pow_mul]
      rw [Finset.prod_pow_eq_pow_sum, ← hα, ← hbdef, he, pow_add]
      have : ∏ i, extendPolynomial (F i) ^ (M * s (Sum.inl i))
          = ∏ i, extendPolynomial (F i) ^ (s (Sum.inl i) * M) :=
        Finset.prod_congr rfl (fun i _ => by rw [mul_comm])
      rw [this]; ring
    · exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self _)) _ (Nat.succ_pos _))
  -- the integral extension
  let S := Algebra.adjoin R' (T '' (J : Set _))
  have hMpos : 0 < M := by omega
  haveI : Algebra.IsIntegral R' S := by
    refine Algebra.IsIntegral.adjoin (fun y hy => ?_)
    obtain ⟨s, hs, rfl⟩ := hy
    obtain ⟨t, ht, -⟩ := hTpow s hs
    refine IsIntegral.of_pow hMpos ?_
    rw [← ht]
    exact isIntegral_algebraMap
  have hinj : Function.Injective (algebraMap R' S) := by
    intro x y h
    exact Subtype.ext (congrArg (fun s : S => (s : Polynomials K (n+1))) h)
  obtain ⟨Qn, hQn, hover⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := S) 𝔪
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)
  have hmem : ∀ r ∈ 𝔪, algebraMap R' S r ∈ Qn := by
    intro r hr
    rw [← hover] at hr
    exact hr
  have hTS : ∀ s ∈ J, T s ∈ S := fun s hs => Algebra.subset_adjoin ⟨s, hs, rfl⟩
  let tS : J → S := fun s => ⟨T s.1, hTS s.1 s.2⟩
  have htQ : ∀ s : J, tS s ∈ Qn := by
    intro s
    obtain ⟨t, ht, htm⟩ := hTpow s.1 s.2
    have : tS s ^ M = algebraMap R' S t := by
      apply Subtype.ext
      change T s.1 ^ M = (t : Polynomials K (n+1))
      exact ht.symm
    exact hQn.isPrime.mem_of_pow_mem M (this ▸ hmem t htm)
  let vR : R' := g ((1 : Fin 2).natAdd m)
  have hvR : (vR : Polynomials K (n+1)) = 1 - z * ef := ps_V F f M
  let yS : S := 1 - algebraMap R' S vR
  have hyS : (yS : Polynomials K (n+1)) = z * ef := by
    change 1 - (vR : Polynomials K (n+1)) = z * ef
    rw [hvR, sub_sub_cancel]
  -- the identity `Q(F, 1/f, 0) = 0`, cleared of denominators
  have hbase : ∑ s ∈ Q.support.filter (fun s => s (Sum.inr 1) = 0),
      C (coeff s Q) * (∏ i, F i ^ s (Sum.inl i)) * f ^ (N - s (Sum.inr 0)) = 0 := by
    let L := FractionRing (Polynomials K n)
    let a := algebraMap (Polynomials K n) L
    have ha : Function.Injective a := IsFractionRing.injective (Polynomials K n) L
    have hfL : a f ≠ 0 := (map_ne_zero_iff _ ha).2 hf
    let ψ : Polynomials K (n+1) →+* L :=
      eval₂Hom (a.comp C) (Fin.snoc (fun i : Fin n => a (X i)) (a f)⁻¹)
    have hψext : ∀ h : Polynomials K n, ψ (extendPolynomial h) = a h := by
      intro h
      have : ψ.comp (rename (R := K) Fin.castSucc).toRingHom = a := by
        apply ringHom_ext
        · intro r; simp [ψ]
        · intro i; simp [ψ]
      exact congrArg (fun q => q h) this
    have hψz : ψ (freshVariable n) = (a f)⁻¹ := by simp [ψ, freshVariable]
    let val : Fin m ⊕ Fin 2 → L := Sum.elim (fun i => a (F i)) (fun j => if j = 0 then (a f)⁻¹ else 0)
    have hcomp : ψ.comp (certificateSubstitute F f) = eval₂Hom (a.comp C) val := by
      apply ringHom_ext
      · intro r
        simp [certificateSubstitute, ψ, val]
      · intro i
        rcases i with i | j
        · simp [certificateSubstitute, val, hψext]
        · fin_cases j
          · simp [certificateSubstitute, val, hψz]
          · simp [certificateSubstitute, val, hψz, hψext, inv_mul_cancel₀ hfL]
    have h0 : eval₂ (a.comp C) val Q = 0 := by
      have := congrArg (fun q => q Q) hcomp
      change ψ (certificateSubstitute F f Q) = eval₂ (a.comp C) val Q at this
      rw [← this, hQ.1, map_zero]
    apply ha
    rw [map_zero, map_sum]
    have h1 : eval₂ (a.comp C) val Q * a f ^ N = ∑ s ∈ Q.support.filter (fun s => s (Sum.inr 1) = 0),
        a (C (coeff s Q) * (∏ i, F i ^ s (Sum.inl i)) * f ^ (N - s (Sum.inr 0))) := by
      rw [eval₂_eq', Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun s hs => ?_)
      rw [Fintype.prod_sum_type, Fin.prod_univ_two]
      simp only [val, Sum.elim_inl, Sum.elim_inr, one_ne_zero, if_true, if_false]
      by_cases h2 : s (Sum.inr 1) = 0
      · have hb : s (Sum.inr 0) ≤ N := by have := hdeg s hs; omega
        rw [if_pos h2, h2, pow_zero, mul_one, map_mul, map_mul, map_prod, map_pow]
        simp only [map_pow, RingHom.comp_apply]
        have : a f ^ N = a f ^ (N - s (Sum.inr 0)) * a f ^ s (Sum.inr 0) := by
          rw [← pow_add, Nat.sub_add_cancel hb]
        rw [this, inv_pow]
        have hne : a f ^ s (Sum.inr 0) ≠ 0 := pow_ne_zero _ hfL
        rw [show ∀ (A P Y X : L), A * (P * Y⁻¹) * (X * Y) = (A*P)*X * (Y⁻¹ * Y) from
          fun _ _ _ _ => by ring, inv_mul_cancel₀ hne, mul_one]
      · rw [if_neg h2, zero_pow h2]; ring
    rw [← h1, h0, zero_mul]
  have hslice : ∀ s ∈ Q.support, s (Sum.inr 1) = 0 → s (Sum.inr 0) = 0 → s = 0 ∧ coeff s Q = 1 := by
    intro s hs h1 h0
    let t : Fin m →₀ ℕ := s.comapDomain Sum.inl Sum.inl_injective.injOn
    have hst : s = t.mapDomain Sum.inl := by
      ext x
      rcases x with i | j
      · rw [Finsupp.mapDomain_apply Sum.inl_injective]; rfl
      · rw [Finsupp.mapDomain_of_notMem_range]
        · fin_cases j <;> assumption
        · simp
    have hco : ∀ u : Fin m →₀ ℕ, coeff u (certificateSlice Q) = coeff (u.mapDomain Sum.inl) Q := by
      intro u
      have : ∀ p : Certificate K m, coeff u (certificateSlice p) = coeff (u.mapDomain Sum.inl) p := by
        intro p
        induction p using MvPolynomial.induction_on' with
        | monomial d c =>
          have hsl : certificateSlice (monomial d c) = if (d (Sum.inr 0) = 0 ∧ d (Sum.inr 1) = 0)
              then monomial (d.comapDomain Sum.inl Sum.inl_injective.injOn) c else 0 := by
            have e : certificateSlice (monomial d c)
                = C c * ((∏ i : Fin m, X i ^ d (Sum.inl i)) * ∏ j : Fin 2, (0 : Polynomials K m) ^ d (Sum.inr j)) := by
              unfold certificateSlice
              rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
              rfl
            rw [e, Fin.prod_univ_two]
            split_ifs with h
            · rw [h.1, h.2, pow_zero, mul_one, mul_one, monomial_eq,
                Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
              rfl
            · rcases not_and_or.1 h with h | h
              · rw [zero_pow h]; ring
              · rw [zero_pow h]; ring
          have hiff : ((d (Sum.inr 0) = 0 ∧ d (Sum.inr 1) = 0) ∧ d.comapDomain Sum.inl Sum.inl_injective.injOn = u)
              ↔ d = u.mapDomain Sum.inl := by
            constructor
            · rintro ⟨⟨h0, h1⟩, h⟩
              ext x
              rcases x with i | j
              · rw [Finsupp.mapDomain_apply Sum.inl_injective, ← h]; rfl
              · rw [Finsupp.mapDomain_of_notMem_range]
                · fin_cases j <;> assumption
                · simp
            · intro h
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · rw [h, Finsupp.mapDomain_of_notMem_range]; simp
              · rw [h, Finsupp.mapDomain_of_notMem_range]; simp
              · ext i
                rw [Finsupp.comapDomain_apply, h, Finsupp.mapDomain_apply Sum.inl_injective]
          rw [hsl, coeff_monomial]
          by_cases h : d = u.mapDomain Sum.inl
          · obtain ⟨h1, h2⟩ := hiff.2 h
            rw [if_pos h, if_pos h1, coeff_monomial, if_pos h2]
          · rw [if_neg h]
            split_ifs with h1
            · rw [coeff_monomial, if_neg (fun h2 => h (hiff.1 ⟨h1, h2⟩))]
            · rw [coeff_zero]
        | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq]
      exact this Q
    have h2 := hco t
    rw [← hst, hQ.2, coeff_one] at h2
    have hsc : coeff s Q ≠ 0 := mem_support_iff.1 hs
    by_cases ht : (0 : Fin m →₀ ℕ) = t
    · rw [if_pos ht] at h2
      refine ⟨?_, h2.symm⟩
      rw [hst, ← ht, Finsupp.mapDomain_zero]
    · rw [if_neg ht] at h2
      exact absurd h2.symm hsc
  have h0mem : (0 : Fin m ⊕ Fin 2 →₀ ℕ) ∈ Q.support ∧ coeff 0 Q = 1 := by
    have : coeff 0 Q = 1 := by
      have h := congrArg (fun p => constantCoeff p) hQ.2
      have h2 : (constantCoeff (R := K) (σ := Fin m)).comp (certificateSlice (K := K) (m := m))
          = constantCoeff := by
        apply ringHom_ext
        · intro r; simp [certificateSlice]
        · intro i; rcases i with i | j <;> simp [certificateSlice]
      have h3 := congrArg (fun q => q Q) h2
      change constantCoeff (certificateSlice Q) = constantCoeff Q at h3
      rw [← constantCoeff_eq, ← h3]
      simpa using h
    exact ⟨mem_support_iff.2 (by rw [this]; exact one_ne_zero), this⟩
  have hsplit : Q.support.filter (fun s => s (Sum.inr 1) = 0) = insert 0 J := by
    ext s
    simp only [J, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hs, h1⟩
      by_cases h0 : s (Sum.inr 0) = 0
      · exact Or.inl (hslice s hs h1 h0).1
      · exact Or.inr ⟨hs, h1, h0⟩
    · rintro (rfl | ⟨hs, h1, -⟩)
      · exact ⟨h0mem.1, rfl⟩
      · exact ⟨hs, h1⟩
  have h0J : (0 : Fin m ⊕ Fin 2 →₀ ℕ) ∉ J := by simp [J]
  rw [hsplit, Finset.sum_insert h0J] at hbase
  have h00 : C (coeff 0 Q) * (∏ i, F i ^ (0 : Fin m ⊕ Fin 2 →₀ ℕ) (Sum.inl i))
      * f ^ (N - (0 : Fin m ⊕ Fin 2 →₀ ℕ) (Sum.inr 0)) = f ^ N := by
    rw [h0mem.2]; simp
  rw [h00] at hbase
  have hbase2 : (z * ef) ^ N + ∑ s ∈ J, C (coeff s Q) * T s * (z * ef) ^ (N - s (Sum.inr 0)) = 0 := by
    have := congrArg (fun p => z ^ N * extendPolynomial p) hbase
    have he0 : extendPolynomial (0 : Polynomials K n) = 0 := map_zero (rename Fin.castSucc)
    simp only [he0, mul_zero] at this
    rw [← this]
    have he : ∀ p : Polynomials K n, extendPolynomial p = rename Fin.castSucc p := fun _ => rfl
    simp only [he, map_add, map_sum, map_mul, map_pow, map_prod, rename_C]
    rw [mul_add, Finset.mul_sum, mul_pow]
    congr 1
    refine Finset.sum_congr rfl (fun s hs => ?_)
    have hsQ := (Finset.mem_filter.1 hs).1
    have hb : s (Sum.inr 0) ≤ N := by have := hdeg s hsQ; omega
    have hz : z ^ N = z ^ s (Sum.inr 0) * z ^ (N - s (Sum.inr 0)) := by
      rw [← pow_add, Nat.add_sub_cancel' hb]
    have hef : ef = rename Fin.castSucc f := rfl
    simp only [T, he, mul_pow, hef]
    rw [hz]; ring
  have hfin : yS ^ N ∈ Qn := by
    have : yS ^ N = -∑ s : J, algebraMap R' S (algebraMap K R' (coeff s.1 Q)) * tS s * yS ^ (N - s.1 (Sum.inr 0)) := by
      apply Subtype.ext
      have h1 : ((∑ s : J, algebraMap R' S (algebraMap K R' (coeff s.1 Q)) * tS s * yS ^ (N - s.1 (Sum.inr 0)) : S)
          : Polynomials K (n+1)) = ∑ s ∈ J, C (coeff s Q) * T s * (z * ef) ^ (N - s (Sum.inr 0)) := by
        rw [AddSubmonoidClass.coe_finsetSum]
        rw [← Finset.sum_coe_sort J (fun s => C (coeff s Q) * T s * (z * ef) ^ (N - s (Sum.inr 0)))]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [MulMemClass.coe_mul, MulMemClass.coe_mul, SubmonoidClass.coe_pow, hyS]
        rfl
      rw [SubmonoidClass.coe_pow, hyS, NegMemClass.coe_neg, h1]
      exact eq_neg_of_add_eq_zero_left hbase2
    rw [this]
    exact neg_mem (Ideal.sum_mem _ (fun s _ => Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (htQ s))))
  have hyQ : yS ∈ Qn := hQn.isPrime.mem_of_pow_mem N hfin
  have h1 : (1 : S) ∈ Qn := by
    have hv : algebraMap R' S vR ∈ Qn := hmem _ (Ideal.subset_span (Set.mem_range_self _))
    have := Qn.add_mem hyQ hv
    have e : yS + algebraMap R' S vR = 1 := by simp only [yS]; ring
    rwa [e] at this
  exact hQn.ne_top ((Ideal.eq_top_iff_one _).2 h1)

end APSCounting893.Main.Supplement.Dev.Powered
end

section
set_option autoImplicit false

namespace APSCounting893.Main.Supplement.Dev.Circ

open MvPolynomial APSCounting893.Main APSCounting893.Main.Supplement

variable (P : CoefficientPresentation) {n : ℕ}

noncomputable abbrev ι : MvPolynomial (Fin n) P.Field →+* CircuitFunctionField P n :=
  algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n)

lemma ι_inj : Function.Injective (ι P (n := n)) := IsFractionRing.injective _ _

noncomputable def V (gs : List (ArithmeticGate n)) : Option (List (CircuitFunctionField P n)) :=
  gs.foldl (fun acc g => do
    let prior ← acc
    let value ← gateValue P prior g
    return prior ++ [value]) (some [])

lemma circuitValues_eq (C : ArithmeticCircuit n) : circuitValues P C = V P C.gates := rfl

lemma V_nil : V P ([] : List (ArithmeticGate n)) = some [] := rfl

lemma V_snoc (gs : List (ArithmeticGate n)) (g : ArithmeticGate n) :
    V P (gs ++ [g]) = (V P gs).bind (fun pr => (gateValue P pr g).map (fun v => pr ++ [v])) := by
  unfold V
  rw [List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  cases hh : List.foldl (fun acc g => do
    let prior ← acc
    let value ← gateValue P prior g
    return prior ++ [value]) (some []) gs with
  | none => rfl
  | some pr =>
    cases h2 : gateValue P pr g with
    | none => simp [h2]
    | some v => simp [h2]

lemma V_step {gs : List (ArithmeticGate n)} {vs : List (CircuitFunctionField P n)}
    (h : V P gs = some vs) (g : ArithmeticGate n) (v : CircuitFunctionField P n)
    (hv : gateValue P vs g = some v) : V P (gs ++ [g]) = some (vs ++ [v]) := by
  rw [V_snoc, h]
  simp [hv]

lemma V_length (gs : List (ArithmeticGate n)) (vs : List (CircuitFunctionField P n))
    (h : V P gs = some vs) : vs.length = gs.length := by
  induction gs using List.reverseRecOn generalizing vs with
  | nil => rw [V_nil] at h; cases h; rfl
  | append_singleton gs g ih =>
    rw [V_snoc] at h
    obtain ⟨pr, hpr, h'⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.1 h'
    simp [ih pr hpr]

/-! ### polynomial-valued prefixes -/

def PV (gs : List (ArithmeticGate n)) (ps : List (MvPolynomial (Fin n) P.Field)) : Prop :=
  V P gs = some (ps.map (ι P))

lemma PV_length {gs : List (ArithmeticGate n)} {ps : List (MvPolynomial (Fin n) P.Field)}
    (h : PV P gs ps) : ps.length = gs.length := by
  simpa using V_length P gs _ h

lemma PV_var {gs : List (ArithmeticGate n)} {ps : List (MvPolynomial (Fin n) P.Field)}
    (h : PV P gs ps) (i : Fin n) : PV P (gs ++ [.variable i]) (ps ++ [X i]) := by
  unfold PV
  rw [List.map_append]
  exact V_step P h _ _ rfl

lemma PV_const {gs : List (ArithmeticGate n)} {ps : List (MvPolynomial (Fin n) P.Field)}
    (h : PV P gs ps) (cs : List ℚ) :
    PV P (gs ++ [.constant cs]) (ps ++ [C (P.scalar cs)]) := by
  unfold PV
  rw [List.map_append]
  exact V_step P h _ _ rfl

lemma PV_add {gs : List (ArithmeticGate n)} {ps : List (MvPolynomial (Fin n) P.Field)}
    (h : PV P gs ps) {a b : ℕ} {p q : MvPolynomial (Fin n) P.Field}
    (ha : ps[a]? = some p) (hb : ps[b]? = some q) :
    PV P (gs ++ [.add a b]) (ps ++ [p + q]) := by
  unfold PV
  rw [List.map_append]
  apply V_step P h
  simp [gateValue, ha, hb]

lemma PV_mul {gs : List (ArithmeticGate n)} {ps : List (MvPolynomial (Fin n) P.Field)}
    (h : PV P gs ps) {a b : ℕ} {p q : MvPolynomial (Fin n) P.Field}
    (ha : ps[a]? = some p) (hb : ps[b]? = some q) :
    PV P (gs ++ [.mul a b]) (ps ++ [p * q]) := by
  unfold PV
  rw [List.map_append]
  apply V_step P h
  simp [gateValue, ha, hb]

lemma get_mono {α : Type} {l l' : List α} (h : l <+: l') {i : ℕ} {a : α} (ha : l[i]? = some a) :
    l'[i]? = some a := by
  obtain ⟨t, rfl⟩ := h
  have hi : i < l.length := (List.getElem?_eq_some_iff.1 ha).1
  rw [List.getElem?_append_left hi, ha]

lemma get_last {α : Type} (l : List α) (a : α) {i : ℕ} (hi : i = l.length) :
    (l ++ [a])[i]? = some a := by
  subst hi; simp

/-! ### computing circuits -/

def ConstOK (g : ArithmeticGate n) : Prop :=
  match g with | .constant cs => P.ValidScalar cs | _ => True

def Computes (C : ArithmeticCircuit n) (fs : List (MvPolynomial (Fin n) P.Field)) : Prop :=
  (∀ g ∈ C.gates, ConstOK P g) ∧ ∃ vs, V P C.gates = some vs ∧
    List.Forall₂ (fun o f => vs[o]? = some (ι P f)) C.outputs fs

lemma computes_spec {C : ArithmeticCircuit n} {fs : List (MvPolynomial (Fin n) P.Field)}
    (h : Computes P C fs) :
    ValidCircuit P C ∧ C.outputs.length = fs.length ∧
      ∀ (j : Fin C.outputs.length) (hj : j.val < fs.length),
        circuitPolynomials P C j = fs[j.val] := by
  obtain ⟨hc, vs, hvs, h2⟩ := h
  have hlen := h2.length_eq
  have hget : ∀ (j : Fin C.outputs.length) (hj : j.val < fs.length),
      vs[C.outputs[j]]? = some (ι P fs[j.val]) := by
    intro j hj
    exact h2.get j.isLt hj
  refine ⟨⟨fun g hg => hc g hg, vs, ?_, ?_⟩, hlen, ?_⟩
  · rw [circuitValues_eq]; exact hvs
  · intro o ho
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
    have hi' : i < fs.length := hlen ▸ hi
    exact ⟨_, fs[i], hget ⟨i, hi⟩ hi', rfl⟩
  · intro j hj
    have hv : ((circuitValues P C).getD [])[C.outputs[j]]?.getD 0 = ι P fs[j.val] := by
      rw [circuitValues_eq, hvs]
      simp only [Option.getD_some]
      rw [hget j hj]
      rfl
    have hex : ∃ f : MvPolynomial (Fin n) P.Field,
        algebraMap _ (CircuitFunctionField P n) f =
          ((circuitValues P C).getD [])[C.outputs[j]]?.getD 0 := ⟨_, hv.symm⟩
    unfold circuitPolynomials
    simp only
    rw [dif_pos hex]
    exact ι_inj P ((Classical.choose_spec hex).trans hv)

lemma computes_of_valid {C : ArithmeticCircuit n} (h : ValidCircuit P C) :
    ∃ fs, Computes P C fs := by
  obtain ⟨hc, vs, hvs, ho⟩ := h
  have : ∀ l : List ℕ, (∀ o ∈ l, o ∈ C.outputs) →
      ∃ fs : List (MvPolynomial (Fin n) P.Field),
        List.Forall₂ (fun o f => vs[o]? = some (ι P f)) l fs := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨[], .nil⟩
    | cons o l ih =>
      intro hl
      obtain ⟨fs, hfs⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      obtain ⟨v, f, hv, hf⟩ := ho o (hl o List.mem_cons_self)
      exact ⟨f :: fs, .cons (by rw [hv, ← hf]) hfs⟩
  obtain ⟨fs, hfs⟩ := this C.outputs (fun _ h => h)
  exact ⟨fs, fun g hg => hc g hg, vs, by rwa [← circuitValues_eq], hfs⟩

/-! ### constants -/

lemma degree_pos : 0 < P.degree := by
  cases P with
  | rational => exact Nat.one_pos
  | number f hf => exact hf.natDegree_pos
  | finite p hp f hf =>
    haveI : Fact p.Prime := ⟨hp⟩
    exact hf.natDegree_pos

lemma valid_zero : P.ValidScalar [0] := by
  refine ⟨degree_pos P, ?_⟩
  cases P with
  | rational => trivial
  | number f hf => trivial
  | finite p hp f hf =>
    intro q hq
    rw [List.mem_singleton] at hq
    subst hq
    have := hp.pos
    exact ⟨rfl, le_rfl, by simpa using this⟩

lemma valid_one : P.ValidScalar [1] := by
  refine ⟨degree_pos P, ?_⟩
  cases P with
  | rational => trivial
  | number f hf => trivial
  | finite p hp f hf =>
    intro q hq
    rw [List.mem_singleton] at hq
    subst hq
    have := hp.one_lt
    exact ⟨rfl, by decide, by simpa using this⟩

lemma scalar_single (q : ℚ) : P.scalar [q] = (q.num : P.Field) / (q.den : P.Field) := by
  unfold CoefficientPresentation.scalar
  simp

lemma scalar_zero : P.scalar [0] = 0 := by rw [scalar_single]; simp

lemma scalar_one : P.scalar [1] = 1 := by rw [scalar_single]; simp

/-! ### sparse circuits -/

def Ext (gs : List (ArithmeticGate n)) (ps : List (MvPolynomial (Fin n) P.Field))
    (gs' : List (ArithmeticGate n)) (ps' : List (MvPolynomial (Fin n) P.Field)) : Prop :=
  ps <+: ps' ∧ PV P gs' ps' ∧ ((∀ g ∈ gs, ConstOK P g) → ∀ g ∈ gs', ConstOK P g)

lemma ok_snoc {gs : List (ArithmeticGate n)} {g : ArithmeticGate n}
    (h : ∀ g ∈ gs, ConstOK P g) (hg : ConstOK P g) : ∀ g' ∈ gs ++ [g], ConstOK P g' := by
  intro g' hg'
  rcases List.mem_append.1 hg' with h' | h'
  · exact h g' h'
  · rw [List.mem_singleton] at h'; subst h'; exact hg

lemma power_fold (bits : List Bool) (gs : List (ArithmeticGate n)) (a b : ℕ)
    (ps : List (MvPolynomial (Fin n) P.Field)) (A B : MvPolynomial (Fin n) P.Field)
    (h : PV P gs ps) (hA : ps[a]? = some A) (hB : ps[b]? = some B) :
    let result := bits.foldl
      (fun (state : List (ArithmeticGate n) × ℕ × ℕ) (bit : Bool) =>
        let product := if bit then emitGate state.1 (.mul state.2.1 state.2.2)
          else (state.1, state.2.1)
        let square := emitGate product.1 (.mul state.2.2 state.2.2)
        (square.1, (product.2, square.2))) (gs, (a, b))
    ∃ ps', Ext P gs ps result.1 ps' ∧
      ps'[result.2.1]? = some (A * B ^ bits.foldr Nat.bit 0) := by
  induction bits generalizing gs a b ps A B with
  | nil =>
    exact ⟨ps, ⟨List.prefix_refl _, h, id⟩, by simpa using hA⟩
  | cons bit rest ih =>
    intro result
    cases bit with
    | false =>
      have h1 := PV_mul P h hB hB
      have hlen := PV_length P h
      obtain ⟨ps', ⟨hpre, hpv, hok⟩, hres⟩ := ih (gs ++ [.mul b b]) a gs.length
        (ps ++ [B * B]) A (B * B) h1 (get_mono (List.prefix_append _ _) hA)
        (get_last _ _ hlen.symm)
      refine ⟨ps', ⟨(List.prefix_append _ _).trans hpre, hpv,
        fun h0 => hok (ok_snoc P h0 trivial)⟩, ?_⟩
      refine hres.trans (congrArg some ?_)
      rw [List.foldr_cons, Nat.bit_val]
      simp only [Bool.toNat_false, add_zero]
      rw [pow_mul, sq]
    | true =>
      have h1 := PV_mul P h hA hB
      have hlen := PV_length P h
      have hB1 := get_mono (List.prefix_append ps [A * B]) hB
      have h2 := PV_mul P h1 hB1 hB1
      have hlen1 := PV_length P h1
      obtain ⟨ps', ⟨hpre, hpv, hok⟩, hres⟩ := ih (gs ++ [.mul a b] ++ [.mul b b]) gs.length
        (gs ++ [ArithmeticGate.mul a b]).length
        (ps ++ [A * B] ++ [B * B]) (A * B) (B * B) h2
        (get_mono (List.prefix_append _ _) (get_last _ _ hlen.symm))
        (get_last _ _ hlen1.symm)
      refine ⟨ps', ⟨((List.prefix_append _ _).trans (List.prefix_append _ _)).trans hpre, hpv,
        fun h0 => hok (ok_snoc P (ok_snoc P h0 trivial) trivial)⟩, ?_⟩
      refine hres.trans (congrArg some ?_)
      rw [List.foldr_cons, Nat.bit_val]
      simp only [Bool.toNat_true]
      rw [pow_succ, pow_mul, sq]
      ring

lemma power_spec (gs : List (ArithmeticGate n)) (w e : ℕ)
    (ps : List (MvPolynomial (Fin n) P.Field)) (B : MvPolynomial (Fin n) P.Field)
    (h : PV P gs ps) (hB : ps[w]? = some B) :
    ∃ ps', Ext P gs ps (powerWire gs w e).1 ps' ∧
      ps'[(powerWire gs w e).2]? = some (B ^ e) := by
  have h1 := PV_const P h [1]
  have hlen := PV_length P h
  obtain ⟨ps', ⟨hpre, hpv, hok⟩, hres⟩ := power_fold P e.bits (gs ++ [.constant [1]]) gs.length w
    (ps ++ [C (P.scalar [1])]) (C (P.scalar [1])) B h1 (get_last _ _ hlen.symm)
    (get_mono (List.prefix_append _ _) hB)
  refine ⟨ps', ⟨(List.prefix_append _ _).trans hpre, hpv,
    fun h0 => hok (ok_snoc P h0 (valid_one P))⟩, ?_⟩
  refine hres.trans (congrArg some ?_)
  rw [scalar_one, map_one, one_mul]
  congr 1
  have : ∀ m : ℕ, m.bits.foldr Nat.bit 0 = m := by
    intro m
    induction m using Nat.binaryRec' with
    | zero => simp
    | bit b m hm ih => rw [Nat.bits_append_bit m b hm, List.foldr_cons, ih]
  exact this e

lemma term_fold (e : Fin n → ℕ) (l : List (Fin n)) (gs : List (ArithmeticGate n)) (a : ℕ)
    (ps : List (MvPolynomial (Fin n) P.Field)) (A : MvPolynomial (Fin n) P.Field)
    (h : PV P gs ps) (hA : ps[a]? = some A) :
    let result := l.foldl
      (fun (state : List (ArithmeticGate n) × ℕ) (i : Fin n) =>
        if e i = 0 then state else
          let v := emitGate state.1 (.variable i)
          let pw := powerWire v.1 v.2 (e i)
          emitGate pw.1 (.mul state.2 pw.2)) (gs, a)
    ∃ ps', Ext P gs ps result.1 ps' ∧
      ps'[result.2]? = some (A * (l.map (fun i => (X i : MvPolynomial (Fin n) P.Field) ^ e i)).prod) := by
  induction l generalizing gs a ps A with
  | nil => exact ⟨ps, ⟨List.prefix_refl _, h, id⟩, by simpa using hA⟩
  | cons i l ih =>
    intro result
    by_cases hi : e i = 0
    · obtain ⟨ps', hE, hres⟩ := ih gs a ps A h hA
      have hr : result = l.foldl
          (fun (state : List (ArithmeticGate n) × ℕ) (i : Fin n) =>
            if e i = 0 then state else
              let v := emitGate state.1 (.variable i)
              let pw := powerWire v.1 v.2 (e i)
              emitGate pw.1 (.mul state.2 pw.2)) (gs, a) := by
        simp only [result, List.foldl_cons, if_pos hi]
      rw [hr]
      refine ⟨ps', hE, hres.trans (congrArg some ?_)⟩
      rw [List.map_cons, List.prod_cons, hi, pow_zero, one_mul]
    · have h1 := PV_var P h i
      have hlen := PV_length P h
      obtain ⟨ps2, ⟨hpre2, hpv2, hok2⟩, hres2⟩ := power_spec P (gs ++ [.variable i]) gs.length (e i)
        (ps ++ [X i]) (X i) h1 (get_last _ _ hlen.symm)
      generalize hpw : powerWire (gs ++ [ArithmeticGate.variable i]) gs.length (e i) = pw at hpv2 hok2 hres2
      have hpre : ps <+: ps2 := (List.prefix_append _ _).trans hpre2
      have h3 := PV_mul P hpv2 (get_mono hpre hA) hres2
      have hlen2 := PV_length P hpv2
      obtain ⟨ps', ⟨hpre', hpv', hok'⟩, hres⟩ := ih (pw.1 ++ [.mul a pw.2]) pw.1.length
        (ps2 ++ [A * X i ^ e i]) (A * X i ^ e i) h3 (get_last _ _ hlen2.symm)
      have hr : result = l.foldl
          (fun (state : List (ArithmeticGate n) × ℕ) (i : Fin n) =>
            if e i = 0 then state else
              let v := emitGate state.1 (.variable i)
              let pw := powerWire v.1 v.2 (e i)
              emitGate pw.1 (.mul state.2 pw.2)) (pw.1 ++ [.mul a pw.2], pw.1.length) := by
        simp only [result, List.foldl_cons, if_neg hi, emitGate, hpw]
      rw [hr]
      refine ⟨ps', ⟨(hpre.trans (List.prefix_append _ _)).trans hpre', hpv',
        fun h0 => hok' (ok_snoc P (hok2 (ok_snoc P h0 trivial)) trivial)⟩, ?_⟩
      refine hres.trans (congrArg some ?_)
      rw [List.map_cons, List.prod_cons, mul_assoc]

noncomputable def termPoly (t : SparseTerm n) : MvPolynomial (Fin n) P.Field :=
  C (P.scalar t.coefficient) * ∏ i : Fin n, X i ^ t.exponent i

lemma term_spec (t : SparseTerm n) (ht : P.ValidScalar t.coefficient)
    (gs : List (ArithmeticGate n)) (ps : List (MvPolynomial (Fin n) P.Field)) (h : PV P gs ps) :
    ∃ ps', Ext P gs ps (termCircuit gs t).1 ps' ∧
      ps'[(termCircuit gs t).2]? = some (termPoly P t) := by
  have h1 := PV_const P h t.coefficient
  have hlen := PV_length P h
  obtain ⟨ps', ⟨hpre, hpv, hok⟩, hres⟩ := term_fold P t.exponent (List.finRange n)
    (gs ++ [.constant t.coefficient]) gs.length
    (ps ++ [C (P.scalar t.coefficient)]) (C (P.scalar t.coefficient)) h1 (get_last _ _ hlen.symm)
  refine ⟨ps', ⟨(List.prefix_append _ _).trans hpre, hpv,
    fun h0 => hok (ok_snoc P h0 ht)⟩, ?_⟩
  refine hres.trans (congrArg some ?_)
  unfold termPoly
  rw [Fin.prod_univ_def]

lemma sum_fold (terms : List (SparseTerm n)) (ht : ∀ t ∈ terms, P.ValidScalar t.coefficient)
    (gs : List (ArithmeticGate n)) (a : ℕ) (ps : List (MvPolynomial (Fin n) P.Field))
    (A : MvPolynomial (Fin n) P.Field) (h : PV P gs ps) (hA : ps[a]? = some A) :
    let result := terms.foldl (fun (state : List (ArithmeticGate n) × ℕ) term =>
      let value := termCircuit state.1 term
      emitGate value.1 (.add state.2 value.2)) (gs, a)
    ∃ ps', Ext P gs ps result.1 ps' ∧
      ps'[result.2]? = some (terms.foldl (fun f term => f + termPoly P term) A) := by
  induction terms generalizing gs a ps A with
  | nil => exact ⟨ps, ⟨List.prefix_refl _, h, id⟩, by simpa using hA⟩
  | cons t terms ih =>
    intro result
    obtain ⟨ps2, ⟨hpre2, hpv2, hok2⟩, hres2⟩ := term_spec P t (ht t List.mem_cons_self) gs ps h
    generalize hv : termCircuit gs t = value at hpv2 hok2 hres2
    have h3 := PV_add P hpv2 (get_mono hpre2 hA) hres2
    have hlen2 := PV_length P hpv2
    obtain ⟨ps', ⟨hpre', hpv', hok'⟩, hres⟩ := ih (fun s hs => ht s (List.mem_cons_of_mem _ hs))
      (value.1 ++ [.add a value.2]) value.1.length
      (ps2 ++ [A + termPoly P t]) (A + termPoly P t) h3 (get_last _ _ hlen2.symm)
    have hr : result = terms.foldl (fun (state : List (ArithmeticGate n) × ℕ) term =>
        let value := termCircuit state.1 term
        emitGate value.1 (.add state.2 value.2))
        (value.1 ++ [.add a value.2], value.1.length) := by
      simp only [result, List.foldl_cons, emitGate, hv]
    rw [hr]
    exact ⟨ps', ⟨(hpre2.trans (List.prefix_append _ _)).trans hpre', hpv',
      fun h0 => hok' (ok_snoc P (hok2 h0) trivial)⟩, hres⟩

noncomputable def outputPoly (terms : List (SparseTerm n)) : MvPolynomial (Fin n) P.Field :=
  terms.foldl (fun f term => f + termPoly P term) 0

lemma sparse_fold (S : SparseSystem n) (hS : validSparse P S) (C₀ : ArithmeticCircuit n)
    (done : List (MvPolynomial (Fin n) P.Field)) (ps : List (MvPolynomial (Fin n) P.Field))
    (h : PV P C₀.gates ps) (hok : ∀ g ∈ C₀.gates, ConstOK P g)
    (hd : List.Forall₂ (fun o f => ps[o]? = some f) C₀.outputs done) :
    let result := S.foldl (fun (D : ArithmeticCircuit n) terms =>
      let sum := terms.foldl (fun (state : List (ArithmeticGate n) × ℕ) term =>
        let value := termCircuit state.1 term
        emitGate value.1 (.add state.2 value.2))
        (emitGate D.gates (.constant [0]))
      { gates := sum.1, outputs := D.outputs ++ [sum.2] }) C₀
    ∃ ps', PV P result.gates ps' ∧ (∀ g ∈ result.gates, ConstOK P g) ∧
      List.Forall₂ (fun o f => ps'[o]? = some f) result.outputs (done ++ S.map (outputPoly P)) := by
  induction S generalizing C₀ done ps with
  | nil => exact ⟨ps, h, hok, by simpa using hd⟩
  | cons terms S ih =>
    intro result
    have h1 := PV_const P h [0]
    have hlen := PV_length P h
    obtain ⟨ps2, ⟨hpre2, hpv2, hok2⟩, hres2⟩ := sum_fold P terms
      (fun t ht => hS terms List.mem_cons_self t ht) (C₀.gates ++ [.constant [0]]) C₀.gates.length
      (ps ++ [C (P.scalar [0])]) (C (P.scalar [0])) h1 (get_last _ _ hlen.symm)
    generalize hv : terms.foldl (fun (state : List (ArithmeticGate n) × ℕ) term =>
        let value := termCircuit state.1 term
        emitGate value.1 (.add state.2 value.2))
        (C₀.gates ++ [.constant [0]], C₀.gates.length) = sum at hpv2 hok2 hres2
    have hpre : ps <+: ps2 := (List.prefix_append _ _).trans hpre2
    have hd' : List.Forall₂ (fun o f => ps2[o]? = some f) (C₀.outputs ++ [sum.2])
        (done ++ [outputPoly P terms]) := by
      refine List.rel_append (hd.imp (fun _ _ ho => get_mono hpre ho)) (.cons ?_ .nil)
      refine hres2.trans (congrArg some ?_)
      unfold outputPoly
      rw [scalar_zero, map_zero]
    obtain ⟨ps', hpv', hok', hd''⟩ := ih (fun o ho => hS o (List.mem_cons_of_mem _ ho))
      { gates := sum.1, outputs := C₀.outputs ++ [sum.2] } (done ++ [outputPoly P terms]) ps2 hpv2
      (hok2 (ok_snoc P hok (valid_zero P))) hd'
    have hr : result = S.foldl (fun (D : ArithmeticCircuit n) terms =>
        let sum := terms.foldl (fun (state : List (ArithmeticGate n) × ℕ) term =>
          let value := termCircuit state.1 term
          emitGate value.1 (.add state.2 value.2))
          (emitGate D.gates (.constant [0]))
        { gates := sum.1, outputs := D.outputs ++ [sum.2] })
        { gates := sum.1, outputs := C₀.outputs ++ [sum.2] } := by
      subst hv
      rfl
    rw [hr]
    refine ⟨ps', hpv', hok', ?_⟩
    rw [List.map_cons]
    rwa [List.append_assoc, List.singleton_append] at hd''

lemma sparse_computes (S : SparseSystem n) (hS : validSparse P S) :
    Computes P (sparseCircuit S) (S.map (outputPoly P)) := by
  obtain ⟨ps, hpv, hok, hd⟩ := sparse_fold P S hS ⟨[], []⟩ [] [] (by exact V_nil P)
    (by intro g hg; exact absurd hg List.not_mem_nil) .nil
  refine ⟨hok, _, hpv, ?_⟩
  refine hd.imp (fun o f ho => ?_)
  rw [List.getElem?_map, ho]
  rfl

end APSCounting893.Main.Supplement.Dev.Circ
end

section
set_option autoImplicit false

namespace APSCounting893.Main.Supplement.Dev.Circ

open MvPolynomial APSCounting893.Main APSCounting893.Main.Supplement

variable (P : CoefficientPresentation) {n : ℕ}

/-! ### the extended function field -/

lemma ext_comp_inj : Function.Injective
    ((ι P (n := n+1)).comp (rename Fin.castSucc : MvPolynomial (Fin n) P.Field →ₐ[P.Field]
      MvPolynomial (Fin (n+1)) P.Field).toRingHom) :=
  (ι_inj P).comp (rename_injective _ (Fin.castSucc_injective n))

noncomputable def φ : CircuitFunctionField P n →+* CircuitFunctionField P (n+1) :=
  IsFractionRing.lift (ext_comp_inj P (n := n))

lemma φ_ι (p : MvPolynomial (Fin n) P.Field) :
    φ P (ι P p) = ι P (rename Fin.castSucc p) :=
  IsFractionRing.lift_algebraMap (ext_comp_inj P (n := n)) p

lemma gateValue_extend (pr : List (CircuitFunctionField P n)) (g : ArithmeticGate n) :
    gateValue P (pr.map (φ P)) (extendGate g) = (gateValue P pr g).map (φ P) := by
  cases g with
  | «variable» i =>
    show some _ = some _
    rw [φ_ι, rename_X]
  | constant cs =>
    show some _ = some _
    rw [φ_ι, rename_C]
  | add a b =>
    simp only [extendGate, gateValue, List.getElem?_map]
    cases pr[a]? <;> cases pr[b]? <;> simp
  | sub a b =>
    simp only [extendGate, gateValue, List.getElem?_map]
    cases pr[a]? <;> cases pr[b]? <;> simp
  | mul a b =>
    simp only [extendGate, gateValue, List.getElem?_map]
    cases pr[a]? <;> cases pr[b]? <;> simp
  | div a b =>
    simp only [extendGate, gateValue, List.getElem?_map]
    cases ha : pr[a]? with
    | none => simp
    | some x =>
      cases hb : pr[b]? with
      | none => simp
      | some y =>
        by_cases hy : y = 0
        · simp [hy]
        · have : φ P y ≠ 0 := fun h => hy ((map_eq_zero _).1 h)
          simp [hy]

lemma V_extend (gs : List (ArithmeticGate n)) (vs : List (CircuitFunctionField P n))
    (h : V P gs = some vs) : V P (gs.map extendGate) = some (vs.map (φ P)) := by
  induction gs using List.reverseRecOn generalizing vs with
  | nil => rw [V_nil] at h; cases h; rfl
  | append_singleton gs g ih =>
    rw [V_snoc] at h
    obtain ⟨pr, hpr, h'⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h'
    rw [List.map_append, List.map_singleton, List.map_append, List.map_singleton]
    apply V_step P (ih pr hpr)
    rw [gateValue_extend, hv]
    rfl

lemma ok_extend {gs : List (ArithmeticGate n)} (h : ∀ g ∈ gs, ConstOK P g) :
    ∀ g ∈ gs.map extendGate, ConstOK P g := by
  intro g hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  have := h g0 hg0
  cases g0 <;> exact this

/-- Appending a variable and extending: the base of every gadget on the new variable. -/
lemma V_fresh_base (C : ArithmeticCircuit n) (vs : List (CircuitFunctionField P n))
    (h : V P C.gates = some vs) :
    V P (C.gates.map extendGate ++ [.variable (Fin.last n)]) =
      some (vs.map (φ P) ++ [ι P (X (Fin.last n))]) :=
  V_step P (V_extend P _ _ h) _ _ rfl

lemma V_mul {gs : List (ArithmeticGate n)} {vs : List (CircuitFunctionField P n)}
    (h : V P gs = some vs) {a b : ℕ} {x y : CircuitFunctionField P n}
    (ha : vs[a]? = some x) (hb : vs[b]? = some y) :
    V P (gs ++ [.mul a b]) = some (vs ++ [x * y]) := by
  apply V_step P h
  simp [gateValue, ha, hb]

/-- multiply the wire at `z` by each listed output -/
lemma V_muls {gs : List (ArithmeticGate n)} {vs : List (CircuitFunctionField P n)}
    (h : V P gs = some vs) (z : ℕ) (x : CircuitFunctionField P n) (hz : vs[z]? = some x)
    (os : List ℕ) (ys : List (CircuitFunctionField P n))
    (hos : List.Forall₂ (fun o y => vs[o]? = some y) os ys) :
    V P (gs ++ os.map (fun i => ArithmeticGate.mul z i)) = some (vs ++ ys.map (x * ·)) := by
  induction os generalizing gs vs ys with
  | nil => cases hos; simpa using h
  | cons o os ih =>
    cases hos with
    | @cons _ y _ ys ho hrest =>
      have h1 := V_mul P h hz ho
      have := ih h1 (get_mono (List.prefix_append _ _) hz) ys
        (hrest.imp (fun _ _ ha => get_mono (List.prefix_append _ _) ha))
      simpa [List.append_assoc] using this

lemma forall₂_range (B : ℕ) {α β : Type} (pre : List α) (l : List α) (m : List β)
    (hB : B = pre.length) (hlen : m.length = l.length) :
    List.Forall₂ (fun o y => (pre ++ l)[o]? = some y)
      ((List.range m.length).map (fun i => B + i)) l := by
  subst hB
  rw [List.forall₂_iff_get]
  refine ⟨by simp [hlen], fun i h1 h2 => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  exact List.getElem?_eq_getElem h2

lemma fresh_computes (C : ArithmeticCircuit n) (fs : List (MvPolynomial (Fin n) P.Field))
    (h : Computes P C fs) :
    Computes P (freshCircuit C)
      (X (Fin.last n) :: fs.map (fun f => X (Fin.last n) * rename Fin.castSucc f)) := by
  obtain ⟨hok, vs, hvs, h2⟩ := h
  have hlen : vs.length = C.gates.length := V_length P _ _ hvs
  have hb := V_fresh_base P C vs hvs
  have hz : (vs.map (φ P) ++ [ι P (X (Fin.last n))])[C.gates.length]? =
      some (ι P (X (Fin.last n))) := get_last _ _ (by simp [hlen])
  have hos : List.Forall₂ (fun o y => (vs.map (φ P) ++ [ι P (X (Fin.last n))])[o]? = some y)
      C.outputs (fs.map (fun f => ι P (rename Fin.castSucc f))) := by
    rw [List.forall₂_map_right_iff]
    refine h2.imp (fun o f ho => get_mono (List.prefix_append _ _) ?_)
    rw [List.getElem?_map, ho, Option.map_some, φ_ι]
  have hm := V_muls P hb _ _ hz _ _ hos
  refine ⟨?_, _, hm, ?_⟩
  · intro g hg
    simp only [freshCircuit, List.mem_append, List.mem_singleton, List.mem_map] at hg
    rcases hg with (hg | rfl) | ⟨i, _, rfl⟩
    · exact ok_extend P hok g (List.mem_map.2 hg)
    · trivial
    · trivial
  · refine .cons (get_mono (List.prefix_append _ _) hz) ?_
    have hl : C.outputs.length = fs.length := h2.length_eq
    have := forall₂_range (C.gates.length + 1) (vs.map (φ P) ++ [ι P (X (Fin.last n))])
      (List.map (fun x => ι P (X (Fin.last n)) * x) (fs.map (fun f => ι P (rename Fin.castSucc f))))
      C.outputs (by simp [hlen]) (by simp [hl])
    rw [List.forall₂_map_right_iff]
    rw [List.map_map, List.forall₂_map_right_iff] at this
    refine this.imp (fun o f ho => ?_)
    rw [List.map_map]
    refine ho.trans (congrArg some ?_)
    simp [map_mul]

/-! ### the algebraic equivalence of Lemma 7.11 -/

section Algebra

variable {K : Type} [Field K] {m : ℕ}

open Dev.Powered

lemma aeval_scaled_homog (F : PolynomialMap K n m) (H : MvPolynomial (Fin m) K) (j : ℕ)
    (hH : H.IsHomogeneous j) :
    aeval (scaledGenerators F) H =
      freshVariable n ^ j * extendPolynomial (aeval F H) := by
  have : ∀ s ∈ H.support, aeval (scaledGenerators F) (monomial s (coeff s H)) =
      freshVariable n ^ j * extendPolynomial (aeval F (monomial s (coeff s H))) := by
    intro s hs
    have hd : s.sum (fun _ e => e) = j := by
      have := hH (mem_support_iff.1 hs)
      rw [Finsupp.weight_apply] at this
      simpa using this
    rw [aeval_monomial, aeval_monomial]
    unfold scaledGenerators extendPolynomial
    rw [map_mul, map_finsuppProd]
    have hz : freshVariable n ^ j = s.prod (fun _ e => (freshVariable n : Polynomials K (n+1)) ^ e) := by
      rw [← hd, Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
    rw [hz]
    have hC : (rename Fin.castSucc) (algebraMap K (Polynomials K n) (coeff s H)) =
        algebraMap K (Polynomials K (n+1)) (coeff s H) := AlgHom.commutes _ _
    rw [hC]
    simp only [mul_pow, map_pow]
    rw [Finsupp.prod_mul]
    ring
  conv_lhs => rw [H.as_sum, map_sum]
  conv_rhs => rw [H.as_sum, map_sum]
  unfold extendPolynomial
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl this

noncomputable def psi : Polynomials K (n+1) →ₐ[K] Polynomial (Polynomials K n) :=
  aeval (Fin.snoc (fun i => Polynomial.C (X i)) Polynomial.X)

lemma psi_z : psi (K := K) (n := n) (freshVariable n) = Polynomial.X := by
  simp [psi, freshVariable, Fin.snoc_last]

lemma psi_ext (g : Polynomials K n) : psi (extendPolynomial g) = Polynomial.C g := by
  have : (psi (K := K) (n := n)).comp (rename Fin.castSucc) =
      (Polynomial.CAlgHom : Polynomials K n →ₐ[K] Polynomial (Polynomials K n)) := by
    apply algHom_ext
    intro i
    simp [psi, Polynomial.CAlgHom]
  exact DFunLike.congr_fun this g

lemma aps_not_integral [Infinite K] (F : PolynomialMap K n m) (haps : AlgebraicAPS F)
    (hint : IntegralOverGenerators (scaledGenerators F) (freshVariable n)) : False := by
  rw [aps_iff] at haps
  unfold IntegralOverGenerators at hint
  obtain ⟨A, hA⟩ : ∃ A, generatedAlgebra (scaledGenerators F) = A := ⟨_, rfl⟩
  rw [hA] at hint
  obtain ⟨p, hp, hpz⟩ := hint
  obtain ⟨d, hd⟩ : ∃ d, p.natDegree = d := ⟨_, rfl⟩
  have hQ : ∀ k, ∃ Q : MvPolynomial (Fin m) K, aeval (scaledGenerators F) Q = (p.coeff k).1 := by
    intro k
    have : (p.coeff k).1 ∈ (aeval (scaledGenerators F) :
        MvPolynomial (Fin m) K →ₐ[K] _).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      change _ ∈ generatedAlgebra (scaledGenerators F)
      rw [hA]
      exact (p.coeff k).2
    exact this
  choose Q hQ using hQ
  have hmonic : freshVariable n ^ d +
      ∑ k ∈ Finset.range d, aeval (scaledGenerators F) (Q k) * freshVariable n ^ k = 0 := by
    have h1 : Polynomial.eval₂ (algebraMap A (Polynomials K (n+1))) (freshVariable n) p = 0 := hpz
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, hd, map_one,
      one_mul] at h1
    simp only [hQ]
    exact (add_comm _ _).trans h1
  set H : MvPolynomial (Fin m) K :=
    1 + ∑ k ∈ Finset.range d, homogeneousComponent (d - k) (Q k) with hH
  have h0 : eval 0 H = 1 := by
    rw [hH, map_add, map_one, map_sum, Finset.sum_eq_zero, add_zero]
    intro k hk
    have hkd : d - k ≠ 0 := by rw [Finset.mem_range] at hk; omega
    rw [eval_zero, constantCoeff_eq, coeff_homogeneousComponent, if_neg]
    simpa using hkd.symm
  have hann : aeval F H = 0 := by
    have key := congrArg (fun q => (psi q).coeff d) hmonic
    simp only [map_add, map_pow, map_sum, map_mul, psi_z, map_zero, Polynomial.coeff_add,
      Polynomial.coeff_X_pow_self, Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at key
    have hterm : ∀ k ∈ Finset.range d,
        (psi (aeval (scaledGenerators F) (Q k)) * Polynomial.X ^ k).coeff d =
          aeval F (homogeneousComponent (d - k) (Q k)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [Polynomial.coeff_mul_X_pow', if_pos hk.le]
      conv_lhs => rw [← sum_homogeneousComponent (Q k)]
      rw [map_sum, map_sum, Polynomial.finsetSum_coeff]
      have : ∀ j, (psi (aeval (scaledGenerators F) (homogeneousComponent j (Q k)))).coeff (d - k) =
          if d - k = j then aeval F (homogeneousComponent j (Q k)) else 0 := by
        intro j
        rw [aeval_scaled_homog F _ j (homogeneousComponent_isHomogeneous _ _), map_mul, map_pow,
          psi_z, psi_ext, Polynomial.coeff_X_pow_mul']
        by_cases hj : d - k = j
        · subst hj; simp
        · rw [if_neg hj]
          split_ifs with h
          · rw [Polynomial.coeff_C, if_neg (by omega)]
          · rfl
      simp only [this]
      rw [Finset.sum_ite_eq]
      split_ifs with h
      · rfl
      · rw [homogeneousComponent_eq_zero, map_zero]
        rw [Finset.mem_range] at h
        omega
    rw [Finset.sum_congr rfl hterm] at key
    rw [hH, map_add, map_one, map_sum]
    exact key
  have := haps H hann
  rw [h0] at this
  exact one_ne_zero this

lemma integral_of_not_aps [Infinite K] (F : PolynomialMap K n m) (haps : ¬ AlgebraicAPS F) :
    IntegralOverGenerators (scaledGenerators F) (freshVariable n) := by
  rw [aps_iff] at haps
  push Not at haps
  obtain ⟨H, hann, h0⟩ := haps
  rw [eval_zero, constantCoeff_eq] at h0
  set c := coeff 0 H with hc
  set H' := C c⁻¹ * H with hH'
  have hann' : aeval F H' = 0 := by rw [hH', map_mul, hann, mul_zero]
  have h0' : homogeneousComponent 0 H' = 1 := by
    rw [homogeneousComponent_zero, hH', coeff_C_mul, ← hc, inv_mul_cancel₀ h0, C_1]
  set D := H'.totalDegree
  set A := generatedAlgebra (scaledGenerators F) with hA
  have hmem : ∀ G : MvPolynomial (Fin m) K, aeval (scaledGenerators F) G ∈ A := by
    intro G
    rw [hA, generatedAlgebra, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨G, rfl⟩
  let c' : ℕ → A := fun j => ⟨_, hmem (homogeneousComponent j H')⟩
  have heq : freshVariable n ^ D +
      ∑ j ∈ Finset.range D, (c' (j+1)).1 * freshVariable n ^ (D - (j+1)) = 0 := by
    have hzero : freshVariable n ^ D * extendPolynomial (aeval F H') = 0 := by
      rw [hann']; simp [extendPolynomial]
    conv at hzero => lhs; rw [← sum_homogeneousComponent H']
    unfold extendPolynomial at hzero
    rw [map_sum, map_sum, Finset.mul_sum] at hzero
    have : ∀ j ∈ Finset.range (D+1),
        freshVariable n ^ D * rename Fin.castSucc (aeval F (homogeneousComponent j H')) =
          (c' j).1 * freshVariable n ^ (D - j) := by
      intro j hj
      rw [Finset.mem_range] at hj
      change _ = aeval (scaledGenerators F) (homogeneousComponent j H') * _
      rw [aeval_scaled_homog F _ j (homogeneousComponent_isHomogeneous _ _), extendPolynomial,
        mul_right_comm, ← pow_add]
      congr 2
      omega
    rw [Finset.sum_congr rfl this, Finset.sum_range_succ'] at hzero
    have hc0 : (c' 0).1 = 1 := by
      change aeval (scaledGenerators F) (homogeneousComponent 0 H') = 1
      rw [h0', map_one]
    have e0 : (c' 0).1 * freshVariable n ^ (D - 0) = freshVariable n ^ D := by
      rw [Nat.sub_zero]
      exact (congrArg (· * freshVariable n ^ D) hc0).trans (one_mul _)
    exact (add_comm _ _).trans ((congrArg _ e0.symm).trans hzero)
  refine ⟨Polynomial.X ^ D + ∑ j ∈ Finset.range D, Polynomial.C (c' (j+1)) * Polynomial.X ^ (D - (j+1)),
    ?_, ?_⟩
  · apply Polynomial.monic_X_pow_add
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe D)).2 fun j hj => ?_
    rw [Finset.mem_range] at hj
    refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
    exact WithBot.coe_lt_coe.2 (show D - (j+1) < D by omega)
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finset_sum,
      Polynomial.eval₂_mul, Polynomial.eval₂_C]
    exact heq

lemma aps_iff_not_integral [Infinite K] (F : PolynomialMap K n m) :
    AlgebraicAPS F ↔ ¬ IntegralOverGenerators (scaledGenerators F) (freshVariable n) :=
  ⟨fun h h' => aps_not_integral F h h', fun h => by
    by_contra h'
    exact h (integral_of_not_aps F h')⟩

end Algebra

/-! ### change of the coefficient field -/

section Transfer

variable {k K : Type} [Field k] [Field K] [Algebra k K] {m : ℕ}

lemma certSubst_map (F : PolynomialMap k n m) (f : Polynomials k n) (Q : Certificate k m) :
    certificateSubstitute (fun i => map (algebraMap k K) (F i)) (map (algebraMap k K) f)
      (map (algebraMap k K) Q) = map (algebraMap k K) (certificateSubstitute F f Q) := by
  have : (certificateSubstitute (fun i => map (algebraMap k K) (F i))
      (map (algebraMap k K) f)).comp (map (algebraMap k K)) =
      (map (algebraMap k K)).comp (certificateSubstitute F f) := by
    apply ringHom_ext
    · intro a
      simp [certificateSubstitute]
    · intro i
      rcases i with i | j
      · simp [certificateSubstitute, extendPolynomial, map_rename]
      · by_cases hj : j = 0 <;>
          simp [certificateSubstitute, extendPolynomial, map_rename, freshVariable, hj]
  exact DFunLike.congr_fun this Q

lemma integral_map_iff (F : PolynomialMap k n m) (f : Polynomials k n) :
    IntegralOverGenerators (fun i => map (algebraMap k K) (F i)) (map (algebraMap k K) f) ↔
      IntegralOverGenerators F f := by
  constructor
  · intro h
    obtain ⟨Q, hQ⟩ := Dev.Cert.cert_of_integral _ _ h
    obtain ⟨Qk, hQk, _⟩ := Dev.Bound.descend F f Q hQ
    exact Dev.Cert.integral_of_cert _ _ Qk hQk
  · intro h
    obtain ⟨Q, hQ1, hQ2⟩ := Dev.Cert.cert_of_integral _ _ h
    refine Dev.Cert.integral_of_cert _ _ (map (algebraMap k K) Q) ⟨?_, ?_⟩
    · rw [certSubst_map, hQ1, map_zero]
    · have : (certificateSlice (K := K) (m := m)).comp (map (algebraMap k K)) =
          (map (algebraMap k K)).comp certificateSlice := by
        apply ringHom_ext
        · intro a
          simp [certificateSlice]
        · intro i
          rcases i with i | j <;> simp [certificateSlice]
      rw [show certificateSlice (map (algebraMap k K) Q) = map (algebraMap k K) (certificateSlice Q)
        from DFunLike.congr_fun this Q, hQ2, map_one]

end Transfer

end APSCounting893.Main.Supplement.Dev.Circ
end

section
set_option autoImplicit false

namespace APSCounting893.Main.Supplement.Dev.Circ

open MvPolynomial APSCounting893.Main APSCounting893.Main.Supplement Dev.Powered

variable (P : CoefficientPresentation) {n : ℕ}

/-! ### the powering circuit -/

def chain (o B k : ℕ) : List (ArithmeticGate (n+1)) :=
  (List.range k).map (fun t =>
    ArithmeticGate.mul (if t = 0 then o else B + t - 1) (if t = 0 then o else B + t - 1))

def block (z o B k : ℕ) : List (ArithmeticGate (n+1)) :=
  chain o B k ++ [ArithmeticGate.mul z (B + k - 1)]

def blocks (z k : ℕ) : ℕ → List ℕ → List (ArithmeticGate (n+1))
  | _, [] => []
  | B, o :: os => block z o B k ++ blocks z k (B + (k+1)) os

def blockOuts (k B len : ℕ) : List ℕ := (List.range len).map (fun j => B + j * (k+1) + k)

def powCircuit (C : ArithmeticCircuit n) (k : ℕ) : ArithmeticCircuit (n+1) :=
  { gates := C.gates.map extendGate ++ [.variable (Fin.last n)] ++ [.constant [1]] ++
      blocks C.gates.length k (C.gates.length + 2) C.outputs.tail ++
      [.mul C.gates.length (C.outputs.headD 0),
       .sub (C.gates.length + 1) (C.gates.length + 2 + C.outputs.tail.length * (k+1))]
    outputs := blockOuts k (C.gates.length + 2) C.outputs.tail.length ++
      [C.gates.length, C.gates.length + 2 + C.outputs.tail.length * (k+1) + 1] }

lemma chain_values {gs : List (ArithmeticGate (n+1))} {vs : List (CircuitFunctionField P (n+1))}
    (h : V P gs = some vs) (o : ℕ) (y : CircuitFunctionField P (n+1)) (ho : vs[o]? = some y)
    (k : ℕ) :
    V P (gs ++ chain o vs.length k) =
      some (vs ++ (List.range k).map (fun t => y ^ 2 ^ (t+1))) := by
  induction k with
  | zero => simpa [chain] using h
  | succ k ih =>
    have hw : (vs ++ (List.range k).map (fun t => y ^ 2 ^ (t+1)))[
        if k = 0 then o else vs.length + k - 1]? = some (y ^ 2 ^ k) := by
      by_cases hk : k = 0
      · subst hk; simpa using ho
      · rw [if_neg hk, List.getElem?_append_right (by omega)]
        have : vs.length + k - 1 - vs.length = k - 1 := by omega
        rw [this, List.getElem?_map, List.getElem?_range (by omega), Option.map_some]
        congr 3
        omega
    have := V_mul P ih hw hw
    unfold chain at this ⊢
    rw [List.range_succ, List.map_append, List.map_append, List.map_singleton, List.map_singleton,
      ← List.append_assoc, ← List.append_assoc]
    refine this.trans ?_
    rw [← pow_add, ← two_mul, ← pow_succ']

lemma block_values {gs : List (ArithmeticGate (n+1))} {vs : List (CircuitFunctionField P (n+1))}
    (h : V P gs = some vs) (z o : ℕ) (x y : CircuitFunctionField P (n+1))
    (hz : vs[z]? = some x) (ho : vs[o]? = some y) (k : ℕ) (hk : 0 < k) :
    V P (gs ++ block z o vs.length k) =
      some (vs ++ ((List.range k).map (fun t => y ^ 2 ^ (t+1)) ++ [x * y ^ 2 ^ k])) := by
  have h1 := chain_values P h o y ho k
  have hlast : (vs ++ (List.range k).map (fun t => y ^ 2 ^ (t+1)))[vs.length + k - 1]? =
      some (y ^ 2 ^ k) := by
    rw [List.getElem?_append_right (by omega)]
    have : vs.length + k - 1 - vs.length = k - 1 := by omega
    rw [this, List.getElem?_map, List.getElem?_range (by omega), Option.map_some]
    congr 3
    omega
  have h2 := V_mul P h1 (get_mono (List.prefix_append _ _) hz) hlast
  unfold block
  rw [← List.append_assoc, ← List.append_assoc]
  exact h2

lemma blockOuts_succ (k B len : ℕ) :
    blockOuts k B (len+1) = (B + k) :: blockOuts k (B + (k+1)) len := by
  unfold blockOuts
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · omega
  · apply List.map_congr_left
    intro j _
    simp only [Function.comp, Nat.succ_eq_add_one]
    ring

lemma blocks_values {gs : List (ArithmeticGate (n+1))} {vs : List (CircuitFunctionField P (n+1))}
    (h : V P gs = some vs) (z : ℕ) (x : CircuitFunctionField P (n+1)) (hz : vs[z]? = some x)
    (k : ℕ) (hk : 0 < k) (os : List ℕ) (ys : List (CircuitFunctionField P (n+1)))
    (hos : List.Forall₂ (fun o y => vs[o]? = some y) os ys) :
    ∃ ws, V P (gs ++ blocks z k vs.length os) = some ws ∧ vs <+: ws ∧
      ws.length = vs.length + os.length * (k+1) ∧
      List.Forall₂ (fun o y => ws[o]? = some y) (blockOuts k vs.length os.length)
        (ys.map (fun y => x * y ^ 2 ^ k)) := by
  induction os generalizing gs vs ys with
  | nil =>
    cases hos
    exact ⟨vs, by simpa [blocks] using h, List.prefix_refl _, by simp, by simp [blockOuts]⟩
  | cons o os ih =>
    cases hos with
    | @cons _ y _ ys ho hrest =>
      have h1 := block_values P h z o x y hz ho k hk
      set vs1 := vs ++ ((List.range k).map (fun t => y ^ 2 ^ (t+1)) ++ [x * y ^ 2 ^ k]) with hvs1
      have hlen : vs1.length = vs.length + (k+1) := by simp [hvs1]
      have hpre : vs <+: vs1 := List.prefix_append _ _
      obtain ⟨ws, hw, hwpre, hwlen, hw2⟩ := ih h1 (get_mono hpre hz) ys
        (hrest.imp (fun _ _ ha => get_mono hpre ha))
      rw [hlen] at hw hwlen hw2
      refine ⟨ws, ?_, hpre.trans hwpre, ?_, ?_⟩
      · rw [blocks, ← List.append_assoc]; exact hw
      · rw [hwlen, List.length_cons]; ring
      · rw [List.length_cons, blockOuts_succ, List.map_cons]
        refine .cons (get_mono hwpre ?_) hw2
        rw [hvs1, ← List.append_assoc]
        apply get_last
        simp

lemma ok_blocks (z k B : ℕ) (os : List ℕ) :
    ∀ g ∈ blocks (n := n) z k B os, ConstOK P g := by
  induction os generalizing B with
  | nil => intro g hg; exact absurd hg List.not_mem_nil
  | cons o os ih =>
    intro g hg
    rw [blocks, List.mem_append] at hg
    rcases hg with hg | hg
    · rw [block, List.mem_append] at hg
      rcases hg with hg | hg
      · obtain ⟨t, _, rfl⟩ := List.mem_map.1 hg
        trivial
      · rw [List.mem_singleton] at hg; subst hg; trivial
    · exact ih _ g hg

lemma pow_computes (C : ArithmeticCircuit n) (f : MvPolynomial (Fin n) P.Field)
    (fs : List (MvPolynomial (Fin n) P.Field)) (h : Computes P C (f :: fs)) (k : ℕ) (hk : 0 < k) :
    Computes P (powCircuit C k)
      (fs.map (fun g => X (Fin.last n) * rename Fin.castSucc g ^ 2 ^ k) ++
        [X (Fin.last n), 1 - X (Fin.last n) * rename Fin.castSucc f]) := by
  obtain ⟨hok, vs, hvs, h2⟩ := h
  have hlen : vs.length = C.gates.length := V_length P _ _ hvs
  have hC : ∃ o os, C.outputs = o :: os := by
    cases hc : C.outputs with
    | nil => rw [hc] at h2; cases h2
    | cons o os => exact ⟨o, os, rfl⟩
  obtain ⟨o0, os, hC⟩ := hC
  rw [hC] at h2
  obtain ⟨ho0, hrest⟩ := List.forall₂_cons.1 h2
  have hosl : os.length = fs.length := hrest.length_eq
  set z := C.gates.length with hz
  set base := vs.map (φ P) ++ [ι P (X (Fin.last n))] ++ [(1 : CircuitFunctionField P (n+1))]
    with hbase
  have hb : V P (C.gates.map extendGate ++ [.variable (Fin.last n)] ++ [.constant [1]]) =
      some base := by
    refine V_step P (V_fresh_base P C vs hvs) _ _ ?_
    show some _ = some _
    rw [scalar_one, map_one, map_one]
  have hblen : base.length = z + 2 := by simp [hbase, hlen]
  have hbz : base[z]? = some (ι P (X (Fin.last n))) := by
    rw [hbase]
    exact get_mono (List.prefix_append _ _) (get_last _ _ (by simp [hlen]))
  have hbone : base[z+1]? = some 1 := by
    rw [hbase]
    exact get_last _ _ (by simp [hlen])
  have hold : ∀ (o : ℕ) (g : MvPolynomial (Fin n) P.Field), vs[o]? = some (ι P g) → base[o]? = some (ι P (rename Fin.castSucc g)) := by
    intro o g ho
    rw [hbase, List.append_assoc]
    refine get_mono (List.prefix_append _ _) ?_
    rw [List.getElem?_map, ho, Option.map_some, φ_ι]
  have hos : List.Forall₂ (fun o y => base[o]? = some y) os
      (fs.map (fun g => ι P (rename Fin.castSucc g))) := by
    rw [List.forall₂_map_right_iff]
    exact hrest.imp (fun o g ho => hold o g ho)
  obtain ⟨ws, hw, hwpre, hwlen, hw2⟩ := blocks_values P hb z _ hbz k hk os _ hos
  rw [hblen] at hw hwlen hw2
  have h5 := V_mul P hw (get_mono hwpre hbz) (get_mono hwpre (hold _ _ ho0))
  set ws1 := ws ++ [ι P (X (Fin.last n)) * ι P (rename Fin.castSucc f)] with hws1
  have hE : ws1[z + 2 + os.length * (k+1)]? =
      some (ι P (X (Fin.last n)) * ι P (rename Fin.castSucc f)) := by
    rw [hws1]
    exact get_last _ _ (by omega)
  have hone : ws1[z+1]? = some 1 := get_mono (hwpre.trans (List.prefix_append _ _)) hbone
  have h6 : V P (C.gates.map extendGate ++ [.variable (Fin.last n)] ++ [.constant [1]] ++
      blocks z k (z + 2) os ++ [.mul z o0] ++ [.sub (z+1) (z + 2 + os.length * (k+1))]) =
      some (ws1 ++ [1 - ι P (X (Fin.last n)) * ι P (rename Fin.castSucc f)]) := by
    apply V_step P h5
    simp only [gateValue, hone, hE]
    rfl
  refine ⟨?_, ws1 ++ [1 - ι P (X (Fin.last n)) * ι P (rename Fin.castSucc f)], ?_, ?_⟩
  · intro g hg
    simp only [powCircuit, hC, List.tail_cons, List.headD_cons, ← hz, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (((hg | rfl) | rfl) | hg) | (rfl | rfl)
    · exact ok_extend P hok g hg
    · trivial
    · exact valid_one P
    · exact ok_blocks P _ _ _ _ g hg
    · trivial
    · trivial
  · simp only [powCircuit, hC, List.tail_cons, List.headD_cons, ← hz]
    rw [show ∀ (a : List (ArithmeticGate (n+1))) (g h : ArithmeticGate (n+1)),
      a ++ [g, h] = a ++ [g] ++ [h] from fun a g h => by simp]
    exact h6
  · simp only [powCircuit, hC, List.tail_cons, ← hz]
    refine List.rel_append ?_ (.cons ?_ (.cons ?_ .nil))
    · rw [List.forall₂_map_right_iff]
      rw [List.map_map, List.forall₂_map_right_iff] at hw2
      refine hw2.imp (fun o g ho => ?_)
      refine (get_mono (List.prefix_append _ _) (get_mono (List.prefix_append _ _) ho)).trans
        (congrArg some ?_)
      simp [map_mul, map_pow]
    · exact get_mono ((hwpre.trans (List.prefix_append _ _)).trans (List.prefix_append _ _)) hbz
    · refine (get_last _ _ (by simp [hws1]; omega)).trans (congrArg some ?_)
      simp [map_sub, map_mul, map_one]

/-! ### degrees of circuit wires -/

lemma degree_wires (gs : List (ArithmeticGate n)) (vs : List (CircuitFunctionField P n))
    (h : V P gs = some vs) :
    ∀ i v, vs[i]? = some v → ∃ p q : MvPolynomial (Fin n) P.Field, q ≠ 0 ∧ v * ι P q = ι P p ∧
      p.totalDegree ≤ 2^i ∧ q.totalDegree ≤ 2^i := by
  induction gs using List.reverseRecOn generalizing vs with
  | nil => rw [V_nil] at h; cases h; intro i v hv; simp at hv
  | append_singleton gs g ih =>
    rw [V_snoc] at h
    obtain ⟨pr, hpr, h'⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h'
    have IH := ih pr hpr
    intro i v hv
    rcases lt_trichotomy i pr.length with hi | hi | hi
    · rw [List.getElem?_append_left hi] at hv
      exact IH i v hv
    swap
    · rw [List.getElem?_eq_none (by simp; omega)] at hv
      cases hv
    rw [get_last _ _ hi] at hv
    cases hv
    have h1 : 1 ≤ 2^i := Nat.one_le_two_pow
    have two : ∀ (a b : ℕ) (x y : CircuitFunctionField P n), pr[a]? = some x → pr[b]? = some y →
        ∃ p q p' q' : MvPolynomial (Fin n) P.Field, q ≠ 0 ∧ q' ≠ 0 ∧ x * ι P q = ι P p ∧
          y * ι P q' = ι P p' ∧ p.totalDegree + q'.totalDegree ≤ 2^i ∧
          p'.totalDegree + q.totalDegree ≤ 2^i ∧ q.totalDegree + q'.totalDegree ≤ 2^i ∧
          p.totalDegree + p'.totalDegree ≤ 2^i := by
      intro a b x y ha hb
      have hai : a < i := hi ▸ (List.getElem?_eq_some_iff.1 ha).1
      have hbi : b < i := hi ▸ (List.getElem?_eq_some_iff.1 hb).1
      obtain ⟨p, q, hq, hx, hp, hqd⟩ := IH a x ha
      obtain ⟨p', q', hq', hy, hp', hqd'⟩ := IH b y hb
      have key : ∀ c, c < i → 2 * 2^c ≤ 2^i := fun c hc => by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by norm_num) hc
      have := key a hai
      have := key b hbi
      exact ⟨p, q, p', q', hq, hq', hx, hy, by omega, by omega, by omega, by omega⟩
    cases g with
    | «variable» j =>
      refine ⟨X j, 1, one_ne_zero, ?_, by rw [totalDegree_X]; exact h1, by simp⟩
      cases hw
      simp
    | constant cs =>
      refine ⟨C (P.scalar cs), 1, one_ne_zero, ?_, by simp, by simp⟩
      cases hw
      simp
    | add a b =>
      simp only [gateValue] at hw
      obtain ⟨x, hx, hw⟩ := Option.bind_eq_some_iff.1 hw
      obtain ⟨y, hy, hw⟩ := Option.bind_eq_some_iff.1 hw
      cases hw
      obtain ⟨p, q, p', q', hq, hq', ex, ey, d1, d2, d3, _⟩ := two a b x y hx hy
      refine ⟨p * q' + p' * q, q * q', mul_ne_zero hq hq', ?_,
        (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans d1)
          ((totalDegree_mul _ _).trans d2)), (totalDegree_mul _ _).trans d3⟩
      rw [map_add, map_mul, map_mul, map_mul, ← ex, ← ey]
      ring
    | sub a b =>
      simp only [gateValue] at hw
      obtain ⟨x, hx, hw⟩ := Option.bind_eq_some_iff.1 hw
      obtain ⟨y, hy, hw⟩ := Option.bind_eq_some_iff.1 hw
      cases hw
      obtain ⟨p, q, p', q', hq, hq', ex, ey, d1, d2, d3, _⟩ := two a b x y hx hy
      refine ⟨p * q' - p' * q, q * q', mul_ne_zero hq hq', ?_,
        (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans d1)
          ((totalDegree_mul _ _).trans d2)), (totalDegree_mul _ _).trans d3⟩
      rw [map_sub, map_mul, map_mul, map_mul, ← ex, ← ey]
      ring
    | mul a b =>
      simp only [gateValue] at hw
      obtain ⟨x, hx, hw⟩ := Option.bind_eq_some_iff.1 hw
      obtain ⟨y, hy, hw⟩ := Option.bind_eq_some_iff.1 hw
      cases hw
      obtain ⟨p, q, p', q', hq, hq', ex, ey, _, _, d3, d4⟩ := two a b x y hx hy
      refine ⟨p * p', q * q', mul_ne_zero hq hq', ?_, (totalDegree_mul _ _).trans d4,
        (totalDegree_mul _ _).trans d3⟩
      rw [map_mul, map_mul, ← ex, ← ey]
      ring
    | div a b =>
      simp only [gateValue] at hw
      obtain ⟨x, hx, hw⟩ := Option.bind_eq_some_iff.1 hw
      obtain ⟨y, hy, hw⟩ := Option.bind_eq_some_iff.1 hw
      split_ifs at hw with hy0
      cases hw
      obtain ⟨p, q, p', q', hq, hq', ex, ey, d1, d2, _, _⟩ := two a b x y hx hy
      have hp' : p' ≠ 0 := by
        intro h0
        rw [h0, map_zero] at ey
        rcases mul_eq_zero.1 ey with h | h
        · exact hy0 h
        · exact hq' (ι_inj P (h.trans (map_zero _).symm))
      refine ⟨p * q', p' * q, mul_ne_zero hp' hq, ?_, (totalDegree_mul _ _).trans d1,
        (totalDegree_mul _ _).trans d2⟩
      rw [map_mul, map_mul, ← ex, ← ey]
      field_simp

lemma computes_degree {C : ArithmeticCircuit n} {fs : List (MvPolynomial (Fin n) P.Field)}
    (h : Computes P C fs) : ∀ f ∈ fs, f.totalDegree ≤ 2 ^ C.gates.length := by
  obtain ⟨_, vs, hvs, h2⟩ := h
  have hlen : vs.length = C.gates.length := V_length P _ _ hvs
  intro f hf
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
  have hj' : j < C.outputs.length := h2.length_eq ▸ hj
  have hg := h2.get hj' hj
  simp only [List.get_eq_getElem] at hg
  have hi : C.outputs[j] < C.gates.length := hlen ▸ (List.getElem?_eq_some_iff.1 hg).1
  obtain ⟨p, q, hq, he, hp, _⟩ := degree_wires P _ _ hvs _ _ hg
  rw [← map_mul] at he
  have he' := ι_inj P he
  by_cases hf0 : fs[j] = 0
  · rw [hf0, totalDegree_zero]; exact Nat.zero_le _
  have := totalDegree_mul_of_isDomain hf0 hq
  rw [he'] at this
  have : 2 ^ C.outputs[j] ≤ 2 ^ C.gates.length := Nat.pow_le_pow_right (by norm_num) hi.le
  omega

/-! ### system inputs -/

def toCirc (I : SystemInput) : ArithmeticCircuit I.nvars :=
  match I.representation with
  | .circuit C => C
  | .sparse S => sparseCircuit S

def circInput (P : CoefficientPresentation) {n : ℕ} (C : ArithmeticCircuit n) : SystemInput :=
  ⟨P, n, .circuit C⟩

lemma freshInput_eq (I : SystemInput) :
    freshInput I = circInput I.presentation (freshCircuit (toCirc I)) := by
  obtain ⟨P, n, r⟩ := I
  cases r <;> rfl

def powK {n : ℕ} (C : ArithmeticCircuit n) : ℕ := (C.gates.length + 2) * (C.outputs.length + 1)

def powInput (I : SystemInput) : SystemInput :=
  circInput I.presentation (powCircuit (toCirc I) (powK (toCirc I)))

/-- `I` has exactly the listed polynomials. -/
def Has (I : SystemInput) (fs : List (MvPolynomial (Fin I.nvars) I.presentation.Field)) : Prop :=
  ∃ h : I.outputCount = fs.length, ∀ j : Fin I.outputCount, I.polynomials j = fs[j.val]'(h ▸ j.isLt)

lemma circ_has {C : ArithmeticCircuit n} {fs : List (MvPolynomial (Fin n) P.Field)}
    (h : Computes P C fs) : (circInput P C).Valid ∧ Has (circInput P C) fs := by
  obtain ⟨hv, hl, hp⟩ := computes_spec P h
  exact ⟨hv, hl, fun j => hp j (by have := j.isLt; change j.val < C.outputs.length at this; omega)⟩

lemma valid_computes (I : SystemInput) (h : I.Valid) :
    ∃ fs, Computes I.presentation (toCirc I) fs ∧ Has I fs := by
  obtain ⟨P, n, r⟩ := I
  cases r with
  | circuit C =>
    obtain ⟨fs, hfs⟩ := computes_of_valid P h
    exact ⟨fs, hfs, (circ_has P hfs).2⟩
  | sparse S =>
    refine ⟨_, sparse_computes P S h, ?_, ?_⟩
    · exact (List.length_map _).symm
    · intro j
      refine Eq.trans ?_ (List.getElem_map (outputPoly P)).symm
      rfl

lemma aps_has (I : SystemInput) (fs : List (MvPolynomial (Fin I.nvars) I.presentation.Field))
    (h : Has I fs) (m : ℕ) (hm : fs.length = m)
    (F : PolynomialMap (AlgebraicClosure I.presentation.Field) I.nvars m)
    (hF : ∀ j : Fin m, F j = map (algebraMap _ _) (fs[j.val]'(hm ▸ j.isLt))) :
    I.APS ↔ AlgebraicAPS F := by
  obtain ⟨hl, hp⟩ := h
  have e : I.outputCount = m := hl.trans hm
  subst e
  have : F = fun j => map (algebraMap _ _) (I.polynomials j) := by
    funext j
    rw [hF j, hp j]
  rw [this]
  unfold SystemInput.APS PolynomialAPS AlgebraicAPS imageClosure
  have hr : (fun x : Fin I.nvars → AlgebraicClosure I.presentation.Field =>
      fun i => eval₂ (algebraMap _ _) x (I.polynomials i)) =
      evaluate (fun j => map (algebraMap _ (AlgebraicClosure I.presentation.Field))
        (I.polynomials j)) := by
    funext x i
    exact (eval_map _ _ _).symm
  rw [hr]

lemma integral_has (I : SystemInput) (f : MvPolynomial (Fin I.nvars) I.presentation.Field)
    (gs : List (MvPolynomial (Fin I.nvars) I.presentation.Field)) (h : Has I (f :: gs))
    (m : ℕ) (hm : gs.length = m) (G : PolynomialMap I.presentation.Field I.nvars m)
    (hG : ∀ j : Fin m, G j = gs[j.val]'(hm ▸ j.isLt)) :
    I.Integral ↔ IntegralOverGenerators G f := by
  obtain ⟨hl, hp⟩ := h
  have hpos : 0 < I.outputCount := by rw [hl]; exact Nat.succ_pos _
  have e : I.outputCount - 1 = m := by rw [hl, List.length_cons]; omega
  subst e
  have ht : I.target hpos = f := by
    unfold SystemInput.target
    rw [hp]
    rfl
  have hgen : I.generators hpos = G := by
    funext j
    unfold SystemInput.generators
    rw [hp, hG j]
    rfl
  unfold SystemInput.Integral
  rw [← ht, ← hgen]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hpos, h⟩⟩

/-! ### Lemma 7.11 on inputs -/

lemma fresh_correct (I : SystemInput) (h : I.Valid) :
    (freshInput I).ValidIntegral ∧ (I.APS ↔ ¬ (freshInput I).Integral) := by
  obtain ⟨fs, hc, hhas⟩ := valid_computes I h
  have hf := fresh_computes I.presentation _ _ hc
  have hJ := circ_has I.presentation hf
  rw [freshInput_eq]
  have hl : (circInput I.presentation (freshCircuit (toCirc I))).outputCount = _ := hJ.2.1
  refine ⟨⟨hJ.1, by rw [hl]; exact Nat.succ_pos _⟩, ?_⟩
  rw [aps_has I fs hhas fs.length rfl
    (fun j => map (algebraMap _ (AlgebraicClosure I.presentation.Field)) (fs[j.val])) (fun j => rfl),
    aps_iff_not_integral]
  refine not_congr (Iff.trans ?_ (integral_has (circInput I.presentation (freshCircuit (toCirc I)))
    _ _ hJ.2 fs.length (List.length_map _)
    (scaledGenerators (K := I.presentation.Field) (n := I.nvars) (fun j : Fin fs.length => fs[j.val]))
    (fun j => by
      refine Eq.trans ?_ (List.getElem_map _).symm
      rfl)).symm)
  change _ ↔ IntegralOverGenerators (K := I.presentation.Field)
    (scaledGenerators (fun j : Fin fs.length => fs[j.val])) (freshVariable I.nvars)
  refine Iff.trans (iff_of_eq ?_) (integral_map_iff (k := I.presentation.Field)
    (K := AlgebraicClosure I.presentation.Field) _ _)
  have e1 : (scaledGenerators fun j : Fin fs.length =>
        map (algebraMap I.presentation.Field (AlgebraicClosure I.presentation.Field)) (fs[j.val])) =
      fun j => map (algebraMap _ _)
        (scaledGenerators (K := I.presentation.Field) (fun j : Fin fs.length => fs[j.val]) j) := by
    funext j
    simp [scaledGenerators, freshVariable, extendPolynomial, map_rename]
  have e2 : (freshVariable I.nvars : Polynomials (AlgebraicClosure I.presentation.Field) _) =
      map (algebraMap I.presentation.Field _) (freshVariable I.nvars) := by
    simp [freshVariable]
  rw [e1, e2]

/-! ### the powering reduction on inputs -/

lemma powered_list {k K : Type} [Field k] [Field K] (a : k →+* K) {n : ℕ}
    (f : MvPolynomial (Fin n) k) (fs : List (MvPolynomial (Fin n) k)) (e : ℕ)
    (j : Fin (fs.length + 2)) :
    poweredSystem (fun i : Fin fs.length => map a (fs[i.val])) (map a f) e j =
      map a ((fs.map (fun g => (X (Fin.last n) : MvPolynomial (Fin (n+1)) k) *
          rename Fin.castSucc g ^ e) ++
        [X (Fin.last n), 1 - X (Fin.last n) * rename Fin.castSucc f])[j.val]'(by simp)) := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [ps_castAdd]
    have hi : (i.castAdd 2).val < (fs.map (fun g => (X (Fin.last n) : MvPolynomial (Fin (n+1)) k) *
        rename Fin.castSucc g ^ e)).length := by simp
    rw [List.getElem_append_left hi, List.getElem_map]
    simp [freshVariable, extendPolynomial, map_rename]
  · have hi : (fs.map (fun g => (X (Fin.last n) : MvPolynomial (Fin (n+1)) k) *
        rename Fin.castSucc g ^ e)).length ≤ (i.natAdd fs.length).val := by simp
    rw [List.getElem_append_right hi]
    have hv : (i.natAdd fs.length).val - (fs.map (fun g => (X (Fin.last n) :
        MvPolynomial (Fin (n+1)) k) * rename Fin.castSucc g ^ e)).length = i.val := by simp
    simp only [hv]
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · rw [ps_U]
      simp [freshVariable]
    · rw [ps_V]
      simp [freshVariable, extendPolynomial, map_rename]

lemma pow_aps (P : CoefficientPresentation) {n : ℕ} (C' : ArithmeticCircuit (n+1))
    (f : MvPolynomial (Fin n) P.Field) (fs : List (MvPolynomial (Fin n) P.Field)) (e : ℕ)
    (h : Has (circInput P C') (fs.map (fun g => (X (Fin.last n) : MvPolynomial (Fin (n+1)) P.Field) *
        rename Fin.castSucc g ^ e) ++ [X (Fin.last n), 1 - X (Fin.last n) * rename Fin.castSucc f])) :
    (circInput P C').APS ↔ AlgebraicAPS (poweredSystem
      (fun i : Fin fs.length => map (algebraMap P.Field (AlgebraicClosure P.Field)) (fs[i.val]))
      (map (algebraMap P.Field (AlgebraicClosure P.Field)) f) e) :=
  aps_has (circInput P C') _ h (fs.length + 2)
    (List.length_append.trans (congrArg (· + 2) (List.length_map _))) _ (powered_list (algebraMap P.Field (AlgebraicClosure P.Field)) f fs e)

lemma degree_arith (r m G Δ : ℕ) (hr : r ≤ m) (hΔ : Δ ≤ 2^(G+1)) (hΔ0 : 0 < Δ) :
    (r+2) * Δ^(r+1) < 2 ^ ((G+2) * (m+1+1)) := by
  have h1 : (r+2) * Δ^(r+1) ≤ (m+2) * (2^(G+1))^(m+1) := by
    refine Nat.mul_le_mul (by omega) ?_
    exact (Nat.pow_le_pow_right hΔ0 (by omega)).trans (Nat.pow_le_pow_left hΔ _)
  have h2 : (m+2) * (2^(G+1))^(m+1) < 2^(m+2) * (2^(G+1))^(m+1) :=
    Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
  refine lt_of_le_of_lt h1 (lt_of_lt_of_le h2 ?_)
  rw [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by norm_num)
  nlinarith

lemma pow_correct (I : SystemInput) (h : I.ValidIntegral) :
    (powInput I).Valid ∧ (I.Integral ↔ ¬ (powInput I).APS) := by
  obtain ⟨fs0, hc, hhas⟩ := valid_computes I h.1
  have hne : 0 < fs0.length := hhas.1 ▸ h.2
  obtain ⟨f, fs, rfl⟩ : ∃ f fs, fs0 = f :: fs := by
    cases fs0 with
    | nil => exact absurd hne (Nat.lt_irrefl 0)
    | cons f fs => exact ⟨f, fs, rfl⟩
  set k := powK (toCirc I) with hk
  have hk0 : 0 < k := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hp := pow_computes I.presentation _ _ _ hc k hk0
  have hJ := circ_has I.presentation hp
  refine ⟨hJ.1, ?_⟩
  set K := AlgebraicClosure I.presentation.Field
  set a := algebraMap I.presentation.Field K
  set F : PolynomialMap K I.nvars fs.length := fun j => map a (fs[j.val]) with hF
  have hint : I.Integral ↔ IntegralOverGenerators F (map a f) := by
    rw [integral_has I f fs hhas fs.length rfl (fun j => fs[j.val]) (fun j => rfl),
      ← integral_map_iff (K := K)]
  have haps : (powInput I).APS ↔ AlgebraicAPS (poweredSystem F (map a f) (2^k)) := by
    exact pow_aps I.presentation (powCircuit (toCirc I) k) f fs (2^k) hJ.2
  rw [hint, haps]
  constructor
  · intro hi haps'
    obtain ⟨r, hr, _, Q, hQ, hdeg⟩ := Dev.Bound.bounded_cert_infinite F (map a f) hi
    have hdegf : ∀ g ∈ f :: fs, (map a g).totalDegree ≤ 2 ^ (toCirc I).gates.length := by
      intro g hg
      refine le_trans ?_ (computes_degree I.presentation hc g hg)
      exact Finset.sup_mono (support_map_subset _ _)
    have hΔ : certificateDelta F (map a f) ≤ 2 ^ ((toCirc I).gates.length + 1) := by
      have h1 : 1 ≤ 2 ^ (toCirc I).gates.length := Nat.one_le_two_pow
      rw [pow_succ]
      refine max_le (Finset.sup_le fun j _ => ?_) ?_
      · exact (hdegf _ (List.mem_cons_of_mem _ (List.getElem_mem _))).trans (by omega)
      · have := hdegf f List.mem_cons_self
        omega
    have hΔ0 : 0 < certificateDelta F (map a f) :=
      lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)
    have hlt : Q.totalDegree < 2^k := by
      have hlen : (toCirc I).outputs.length = fs.length + 1 := by
        obtain ⟨_, _, _, h2⟩ := hc
        exact h2.length_eq
      have := degree_arith r fs.length (toCirc I).gates.length _ hr hΔ hΔ0
      rw [← hlen] at this
      exact lt_of_le_of_lt hdeg this
    obtain ⟨H, hH, h0⟩ := annihilator_of_cert F (map a f) (2^k) Q hQ hlt
    exact h0 ((aps_iff _).1 haps' H hH)
  · intro hn
    rw [aps_iff] at hn
    push Not at hn
    obtain ⟨H, hH, h0⟩ := hn
    exact integral_of_annihilator F (map a f) _ H hH h0

end APSCounting893.Main.Supplement.Dev.Circ
end

section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

def fastUnaryPrefix (w : Word) : Option (ℕ × Word):=
  let n:=w.idxOf false
  if n<w.length then some (n,w.drop (n+1)) else none

lemma fastUnaryPrefix_eq_readUnary (w : Word) : fastUnaryPrefix w=readUnary w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false => simp [fastUnaryPrefix,readUnary]
    | true =>
      unfold fastUnaryPrefix at ih ⊢
      simp only [List.idxOf_cons_ne w (show (true:Bool)≠false by decide),List.length_cons]
      rw [readUnary,←ih]
      by_cases h : w.idxOf false<w.length
      · simp [h,List.drop_succ_cons]
      · simp [h,List.drop_succ_cons]

lemma native_fastUnaryPrefix :
    Turing.MultiTapeTM.ComputableTidilyInPolyTime fastUnaryPrefix Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encOption (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)) := by
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hlist := bitsToList
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hidx : ComputableTidilyInPolyTime (fun w : Word=>w.idxOf false) encBits encUnary :=
    (idxOf encBool).comp (hlist.prod (const false))
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hlen : ComputableTidilyInPolyTime (fun w : Word=>w.length) encBits encUnary:=length_bits
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hnext := unary_add.comp (hidx.prod (const 1))
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hrest := bitsDropWithInput (id' (encIn:=encBits)) hnext
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hguard := binary_lt' (unary_to_binary.comp hidx) (unary_to_binary.comp hlen)
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hsome := (optionSome (encPair encUnary encBits)).comp (hidx.prod hrest)
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  exact hguard.ite_decide hsome (const none)

end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma apsCanonicalBits_append_singleton (w : Word) (b : Bool) : canonicalBits (w++[b])=b := by
  induction w with
  | nil => rfl
  | cons a w ih => cases w with
    | nil => rfl
    | cons c w => exact ih

lemma apsCanonicalBits_reverse_getD (w : Word) : canonicalBits w=w.reverse.getD 0 true := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih => simp [apsCanonicalBits_append_singleton]

lemma native_apsCanonicalBits : ComputableTidilyInPolyTime canonicalBits encBits encBool := by
  have hh:=bitsGetDWithInput bitsReverse (const 0) true
  apply hh.of_enc_eq
  intro w
  rw [apsCanonicalBits_reverse_getD]


def fastBinaryPayload (p : ℕ × Word) : Option (ℕ × Word):=
  if p.1≤p.2.length then
    if canonicalBits (p.2.take p.1) then some (ofBits (p.2.take p.1),p.2.drop p.1) else none
  else none

lemma native_fastBinaryPayload : ComputableTidilyInPolyTime fastBinaryPayload
    (encPair encUnary encBits) (encOption (encPair encNat encBits)) := by
  have hn:=fst encUnary encBits
  have hw:=snd encUnary encBits
  have hlength:=length_bits.comp hw
  have hguard:=binary_le' (unary_to_binary.comp hn) (unary_to_binary.comp hlength)
  have htake:=bitsTakeWithInput hw hn
  have hdrop:=bitsDropWithInput hw hn
  have hvalue:=bitsToNat.comp htake
  have hcanon:=native_apsCanonicalBits.comp htake
  have hsome:=(optionSome (encPair encNat encBits)).comp (hvalue.prod hdrop)
  have hinner:=hcanon.cond hsome (const none)
  exact hguard.ite_decide hinner (const none)

lemma fastBinaryPayload_eq (p : ℕ × Word) : fastBinaryPayload p=
    if p.1≤p.2.length then
      if canonicalBits (p.2.take p.1) then some (bitsValue (p.2.take p.1),p.2.drop p.1) else none
    else none := rfl

end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decodeNat : ComputableTidilyInPolyTime decodeNat encBits
    (encOption (encPair encNat encBits)) := by
  have hbody:=native_fastBinaryPayload.comp (snd encBits (encPair encUnary encBits))
  have hh:=optionElimWithInput (body:=fun (_ : Word) (p : ℕ × Word)=>fastBinaryPayload p)
    native_fastUnaryPrefix (const (none : Option (ℕ × Word))) hbody
  apply hh.of_enc_eq
  intro w
  rw [fastUnaryPrefix_eq_readUnary]
  unfold decodeNat
  cases hp : readUnary w with
  | none => rfl
  | some p =>
    simp only [Option.elim_some,fastBinaryPayload_eq]
    rfl

end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 4000000

section CodecPart_0

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma nat_bits_fold (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih => simp only [Nat.bits_append_bit n b hn, List.foldr_cons, ih]

end APSCounting893.Main
end CodecPart_0

section CodecPart_1

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace APSCounting893.Main

lemma canonicalBits_nat_bits (n : ℕ) : canonicalBits n.bits = true := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
      rw [Nat.bits_append_bit n b hn]
      by_cases hz : n = 0
      · subst n
        exact hn rfl
      · have hnil : n.bits ≠ [] := by
          intro heq
          have hv := nat_bits_fold n
          rw [heq] at hv
          exact hz hv.symm
        cases hw : n.bits with
        | nil => exact (hnil hw).elim
        | cons c w => simpa [canonicalBits, hw] using ih

end APSCounting893.Main
end CodecPart_1

section CodecPart_2

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace APSCounting893.Main

lemma readUnary_code (k : ℕ) (rest : Word) :
    readUnary (List.replicate k true ++ false :: rest) = some (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, readUnary, ih, Option.map_some]

lemma decodeNat_code (n : ℕ) (rest : Word) : decodeNat (encodeNat n ++ rest) = some (n, rest) := by
  have hw : encodeNat n ++ rest = List.replicate n.bits.length true ++ false :: (n.bits ++ rest) := by
    simp [encodeNat, List.append_assoc]
  rw [hw]
  simp [decodeNat, readUnary_code, List.take_left, canonicalBits_nat_bits, bitsValue, nat_bits_fold]

end APSCounting893.Main
end CodecPart_2
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decodeSignedNat : ComputableTidilyInPolyTime decodeSignedNat encBits
    (encOption (encPair (encPair encBool encNat) encBits)) := by
  have htail:=bitsDropWithInput (id' (encIn:=encBits)) (const 1)
  have hvalue:=native_decodeNat.comp htail
  have hword:=fst encBits (encPair encNat encBits)
  have hparsed:=snd encBits (encPair encNat encBits)
  have hsign:=bitsGetDWithInput hword (const 0) false
  have hnumber:=(fst encNat encBits).comp hparsed
  have hrest:=(snd encNat encBits).comp hparsed
  have hbody:=(optionSome (encPair (encPair encBool encNat) encBits)).comp ((hsign.prod hnumber).prod hrest)
  have hh:=optionElimWithInput (body:=fun (w : Word) (p : ℕ × Word)=>some ((w.getD 0 false,p.1),p.2))
    hvalue (const (none : Option ((Bool × ℕ) × Word))) hbody
  apply hh.of_enc_eq
  intro w
  unfold decodeSignedNat
  dsimp only [Function.comp_apply]
  cases decodeNat (w.drop 1) <;> rfl

lemma decodeSignedNat_encodeInt (z : ℤ) (rest : Word) :
    decodeSignedNat (encodeInt z++rest)=some ((decide (z<0),z.natAbs),rest) := by
  simp [decodeSignedNat,encodeInt,decodeNat_code]

end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decoderBind {α β : Type} (encA : α ↪ Word) (encB : β ↪ Word)
    (da : Word → Option (α × Word)) (db : α → Word → Option (β × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits)))
    (hb : ComputableTidilyInPolyTime (fun p : α × Word=>db p.1 p.2)
      (encPair encA encBits) (encOption (encPair encB encBits))) :
    ComputableTidilyInPolyTime (decoderBind da db) encBits (encOption (encPair encB encBits)) := by
  have hbody:=hb.comp (snd encBits (encPair encA encBits))
  exact optionElimWithInput (body:=fun (_ : Word) (p : α × Word)=>db p.1 p.2)
    ha (const (none : Option (β × Word))) hbody


lemma native_decoderPair {α β : Type} (encA : α ↪ Word) (encB : β ↪ Word)
    (da : Word → Option (α × Word)) (db : Word → Option (β × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits)))
    (hb : ComputableTidilyInPolyTime db encBits (encOption (encPair encB encBits))) :
    ComputableTidilyInPolyTime (decoderPair da db) encBits (encOption (encPair (encPair encA encB) encBits)) := by
  have hvalue:=hb.comp (snd encA encBits)
  have hsaved:=fst (encPair encA encBits) (encPair encB encBits)
  have hparsed:=snd (encPair encA encBits) (encPair encB encBits)
  have hleft:=(fst encA encBits).comp hsaved
  have hright:=(fst encB encBits).comp hparsed
  have hrest:=(snd encB encBits).comp hparsed
  have hsome:=(optionSome (encPair (encPair encA encB) encBits)).comp ((hleft.prod hright).prod hrest)
  have hinner:=optionElimWithInput
    (body:=fun (saved : α × Word) (p : β × Word)=>some ((saved.1,p.1),p.2))
    hvalue (const (none : Option ((α × β) × Word))) hsome
  exact native_decoderBind encA (encPair encA encB) da _ ha hinner

lemma decoderPair_success {α β : Type} (da : Word → Option (α × Word))
    (db : Word → Option (β × Word)) (w rest rest' : Word) (a : α) (b : β)
    (ha : da w=some (a,rest)) (hb : db rest=some (b,rest')) :
    decoderPair da db w=some ((a,b),rest') := by
  simp [decoderPair,decoderBind,ha,hb]

end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decodeRawRational : ComputableTidilyInPolyTime decodeRawRational encBits
    (encOption (encPair (encPair (encPair encBool encNat) encNat) encBits)) :=
  native_decoderPair (encPair encBool encNat) encNat decodeSignedNat decodeNat native_decodeSignedNat native_decodeNat

lemma decodeRawRational_encodeRat (q : ℚ) (rest : Word) :
    decodeRawRational (encodeRat q++rest)=some (((decide (q.num<0),q.num.natAbs),q.den),rest) := by
  apply decoderPair_success decodeSignedNat decodeNat _ (encodeNat q.den++rest) rest _ _
  · simpa [encodeRat,List.append_assoc] using decodeSignedNat_encodeInt q.num (encodeNat q.den++rest)
  · exact decodeNat_code q.den rest

end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decoderManyStep {α : Type} (encA : α ↪ Word)
    (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits))) :
    ComputableTidilyInPolyTime
      (fun p : (ℕ × Word) × ManyState α => decoderManyStep da p.1 p.2)
      (encPair (encPair encNat encBits) (encOption (encPair (encList encA) encBits)))
      (encOption (encPair (encList encA) encBits)) := by
  let encI := encPair encNat encBits
  let encS := encPair (encList encA) encBits
  have hi := (fst (encPair encI (encOption encS)) encS).fst'
  have hs := snd (encPair encI (encOption encS)) encS
  have hacc := hs.fst'
  have hcursor := hs.snd'
  have hcount := hi.fst'
  have hlimit := length_bits.comp hi.snd'
  have hparse := ha.comp (bitsTakeWithInput hcursor hlimit)
  have hsaved := fst (encPair (encPair encI (encOption encS)) encS) (encPair encA encBits)
  have hparsed := snd (encPair (encPair encI (encOption encS)) encS) (encPair encA encBits)
  have hnewacc := cons' hparsed.fst' (hacc.comp hsaved)
  have hnew := (optionSome encS).comp (hnewacc.prod hparsed.snd')
  have hbody := optionElimWithInput
    (body := fun (saved : ((ℕ × Word) × ManyState α) × (List α × Word))
      (p : α × Word) => some (p.1 :: saved.2.1,p.2))
    hparse (const (none : ManyState α)) hnew
  have hguard := decide_eq' (unary_to_binary.comp ((length_list encA).comp hacc)) hcount
  have hkeep := (optionSome encS).comp hs
  have hinner := hguard.ite_decide hkeep hbody
  exact optionElimWithInput
    (body := fun (p : (ℕ × Word) × ManyState α) (s : List α × Word) =>
      if s.1.length = p.1.1 then some s
      else (da (s.2.take p.1.2.length)).elim none fun q => some (q.1 :: s.1,q.2))
    (snd encI (encOption encS)) (const (none : ManyState α)) hinner

end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma decoderManyStep_growth {α : Type} (encA : α ↪ Word)
    (da : Word → Option (α × Word)) (c d : ℕ)
    (hsize : ∀ w, (encOption (encPair encA encBits) (da w)).length ≤ c*(w.length+1)^d)
    (input : ℕ × Word) (state : ManyState α) :
    (encOption (encPair (encList encA) encBits) (decoderManyStep da input state)).length ≤
      (encOption (encPair (encList encA) encBits) state).length +
        2*c*(input.2.length+1)^d := by
  cases state with
  | none => simp [decoderManyStep]
  | some s =>
    unfold decoderManyStep
    simp only [Option.elim_some]
    split
    · omega
    · have h := hsize (s.2.take input.2.length)
      have hlen : (s.2.take input.2.length).length+1 ≤ input.2.length+1 := by
        simp only [List.length_take]; omega
      have hp : c*((s.2.take input.2.length).length+1)^d ≤ c*(input.2.length+1)^d :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen d)
      cases hd : da (s.2.take input.2.length) with
      | none => simp
      | some p =>
        rw [hd] at h
        simp only [Option.elim_some,encOption_some,List.length_cons,length_encPair,
          encList_cons,List.length_append,length_frame,encBits_apply] at h ⊢
        simp only [Nat.mul_assoc] at *
        omega

lemma native_decoderManyLoop {α : Type} (encA : α ↪ Word)
    (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits))) :
    ComputableTidilyInPolyTime (decoderManyLoop da) (encPair encNat encBits)
      (encOption (encPair (encList encA) encBits)) := by
  obtain ⟨c,d,hsize⟩ := ha.polyBounded_length.exists_le
  let encI := encPair encNat encBits
  let encS := encPair (encList encA) encBits
  have hcount := length_bits.comp (snd encNat encBits)
  have hinit := (optionSome encS).comp ((const ([] : List α)).prod (snd encNat encBits))
  apply iterateWithInput_of_bounded_growth hcount hinit (native_decoderManyStep encA da ha)
  refine ⟨PolyBounded.of_forall_le (2*c) d ?_,decoderManyStep_growth encA da c d ?_⟩
  · intro input
    have hlen := length_le_encPair_right encNat encBits input
    simp only [encBits_apply] at hlen
    exact Nat.mul_le_mul_left (2*c) (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) d)
  · simpa only [encBits_apply] using hsize

end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decoderMany {α : Type} (encA : α ↪ Word)
    (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits))) :
    ComputableTidilyInPolyTime (decoderMany da) (encPair encNat encBits)
      (encOption (encPair (encList encA) encBits)) := by
  let encI := encPair encNat encBits
  let encS := encPair (encList encA) encBits
  have hi := fst encI encS
  have hs := snd encI encS
  have hguard := decide_eq' (unary_to_binary.comp ((length_list encA).comp hs.fst')) hi.fst'
  have hreverse := (listReverse encA).comp hs.fst'
  have hsome := (optionSome encS).comp (hreverse.prod hs.snd')
  have hbody := hguard.ite_decide hsome (const (none : ManyState α))
  exact optionElimWithInput
    (body := fun (p : ℕ × Word) (s : List α × Word) =>
      if s.1.length = p.1 then some (s.1.reverse,s.2) else none)
    (native_decoderManyLoop encA da ha) (const (none : ManyState α)) hbody

lemma native_decoderMap {α β : Type} (encA : α ↪ Word) (encB : β ↪ Word)
    (f : α → β) (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits)))
    (hf : ComputableTidilyInPolyTime f encA encB) :
    ComputableTidilyInPolyTime (decoderMap f da) encBits (encOption (encPair encB encBits)) := by
  have hp := snd encBits (encPair encA encBits)
  have hbody := (optionSome (encPair encB encBits)).comp ((hf.comp hp.fst').prod hp.snd')
  have hh := optionElimWithInput
    (body := fun (_ : Word) (p : α × Word) => some (f p.1,p.2))
    ha (const (none : Option (β × Word))) hbody
  apply hh.of_enc_eq
  intro w
  unfold decoderMap
  cases da w <;> rfl

end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decoderWith {α β γ : Type} (encA : α ↪ Word) (encB : β ↪ Word)
    (encC : γ ↪ Word) (da : Word → Option (β × Word)) (f : α → β → γ)
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encB encBits)))
    (hf : ComputableTidilyInPolyTime (fun p : α × β => f p.1 p.2) (encPair encA encB) encC) :
    ComputableTidilyInPolyTime (decoderWith da f) (encPair encA encBits)
      (encOption (encPair encC encBits)) := by
  have hparse := ha.comp (snd encA encBits)
  have hs := fst (encPair encA encBits) (encPair encB encBits)
  have hp := snd (encPair encA encBits) (encPair encB encBits)
  have hv := hf.comp (hs.fst'.prod hp.fst')
  have hsome := (optionSome (encPair encC encBits)).comp (hv.prod hp.snd')
  have hh := optionElimWithInput
    (body := fun (saved : α × Word) (q : β × Word) => some (f saved.1 q.1,q.2))
    hparse (const (none : Option (γ × Word))) hsome
  apply hh.of_enc_eq
  intro p
  unfold decoderWith
  dsimp only [Function.comp_apply]
  cases da p.2 <;> rfl

lemma native_decoderList {α : Type} (encA : α ↪ Word) (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits))) :
    ComputableTidilyInPolyTime (decoderList da) encBits
      (encOption (encPair (encList encA) encBits)) :=
  native_decoderBind encNat (encList encA) decodeNat _ native_decodeNat (native_decoderMany encA da ha)

end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace APSCounting893.Main

lemma decoderManyStep_idle {α : Type} (da : Word → Option (α × Word)) (input : ℕ × Word)
    (acc : List α) (rest : Word) (h : acc.length = input.1) :
    decoderManyStep da input (some (acc,rest)) = some (acc,rest) := by
  simp [decoderManyStep,h]

end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace APSCounting893.Main

lemma arithmeticGate_encode_pos {n : ℕ} (g : ArithmeticGate n) : 0 < g.encode.length := by
  have h (k : ℕ) : 0 < (encodeNat k).length := by
    simp [encodeNat]
  cases g <;> simp only [ArithmeticGate.encode,List.length_append] <;> have := h 0 <;>
    simp only [encodeNat,List.length_append,List.length_replicate,List.length_cons,List.length_nil] <;> omega

end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace APSCounting893.Main

lemma decoderManyStep_mapped_steps {α β : Type} (da : Word → Option (α × Word))
    (encode : β → Word) (value : β → α)
    (xs : List β)
    (hparse : ∀ a ∈ xs, ∀ rest, da (encode a ++ rest) = some (value a,rest))
    (hpos : ∀ a ∈ xs, 0 < (encode a).length) (acc : List α) (rest : Word) (limit : Word)
    (hlen : (xs.flatMap encode ++ rest).length ≤ limit.length) :
    (decoderManyStep da (acc.length+xs.length,limit))^[xs.length]
      (some (acc,xs.flatMap encode ++ rest)) = some (xs.reverse.map value ++ acc,rest) := by
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    have hne : acc.length ≠ acc.length+(a::xs).length := by simp
    have htake : ((a::xs).flatMap encode ++ rest).take limit.length =
        (a::xs).flatMap encode ++ rest := List.take_of_length_le hlen
    have hstep : decoderManyStep da (acc.length+(a::xs).length,limit)
        (some (acc,(a::xs).flatMap encode ++ rest)) =
        some (value a::acc,xs.flatMap encode ++ rest) := by
      simp only [decoderManyStep,Option.elim_some,if_neg hne]
      rw [htake]
      simp [List.flatMap_cons,List.append_assoc,hparse a (by simp)]
    have hstep' := hstep
    simp only [List.length_cons] at hstep'
    rw [hstep']
    have hlen' : (xs.flatMap encode ++ rest).length ≤ limit.length := by
      simp only [List.flatMap_cons,List.length_append] at hlen ⊢
      omega
    have heq : acc.length+(xs.length+1)=(value a::acc).length+xs.length := by simp; omega
    simp only [heq]
    rw [ih (fun b hb => hparse b (by simp [hb])) (fun b hb => hpos b (by simp [hb])) (value a::acc) hlen']
    simp [List.reverse_cons,List.append_assoc]


lemma decoderMany_mapped_code {α β : Type} (da : Word → Option (α × Word))
    (encode : β → Word) (value : β → α) (xs : List β)
    (hparse : ∀ a ∈ xs, ∀ rest, da (encode a ++ rest) = some (value a,rest))
    (hpos : ∀ a ∈ xs, 0 < (encode a).length) (rest : Word) :
    decoderMany da (xs.length,xs.flatMap encode ++ rest) = some (xs.map value,rest) := by
  let w := xs.flatMap encode ++ rest
  have hh : ∀ (ys : List β), (∀ a ∈ ys, 0 < (encode a).length) →
      ys.length ≤ (ys.flatMap encode).length := by
    intro ys hy
    induction ys with
    | nil => simp
    | cons a ys ih =>
      have ha := hy a (by simp)
      have hi := ih (fun b hb => hy b (by simp [hb]))
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      omega
  have hxlen : xs.length ≤ w.length := by
    have := hh xs hpos
    simp only [w,List.length_append]
    omega
  have hsteps := decoderManyStep_mapped_steps da encode value xs hparse hpos [] rest w le_rfl
  simp only [List.length_nil,Nat.zero_add,List.append_nil] at hsteps
  have hidle := decoderManyStep_idle da (xs.length,w) (xs.reverse.map value) rest (by simp)
  have hloop : decoderManyLoop da (xs.length,w)=some (xs.reverse.map value,rest) := by
    unfold decoderManyLoop
    rw [show w.length=(w.length-xs.length)+xs.length by omega,Function.iterate_add_apply,hsteps]
    exact Function.iterate_fixed hidle _
  simp [decoderMany,w,hloop,List.map_reverse]

lemma decoderList_mapped_code {α β : Type} (da : Word → Option (α × Word))
    (encode : β → Word) (value : β → α) (xs : List β)
    (hparse : ∀ a ∈ xs, ∀ rest, da (encode a ++ rest) = some (value a,rest))
    (hpos : ∀ a ∈ xs, 0 < (encode a).length) (rest : Word) :
    decoderList da (encodeList encode xs ++ rest) = some (xs.map value,rest) := by
  simp only [decoderList,decoderBind,encodeList,List.append_assoc,decodeNat_code,Option.elim_some]
  exact decoderMany_mapped_code da encode value xs hparse hpos rest

end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace APSCounting893.Main

end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_encodeNat : ComputableTidilyInPolyTime encodeNat encNat encBits := by
  have hbits := natBits
  have hprefix := (bitsReplicate true).comp (length_bits.comp hbits)
  have hh := bitsAppend hprefix (bitsAppend (const [false]) hbits)
  apply hh.of_enc_eq
  intro n
  simp [encodeNat,Function.comp_def,List.append_assoc]

lemma native_encodeList {α : Type} (encA : α ↪ Word) (f : α → Word)
    (hf : ComputableTidilyInPolyTime f encA encBits) :
    ComputableTidilyInPolyTime (encodeList f) (encList encA) encBits := by
  have hcount := native_encodeNat.comp (unary_to_binary.comp (length_list encA))
  have hwords := map hf
  have hflat := bitsFlatten hwords
  have hh := bitsAppend hcount hflat
  apply hh.of_enc_eq
  intro xs
  simp only [encodeList,Function.comp_def,List.flatMap_def]

def encodeRawSigned (z : Bool × ℕ) : Word := z.1::encodeNat z.2

lemma native_encodeRawSigned : ComputableTidilyInPolyTime encodeRawSigned
    (encPair encBool encNat) encBits := by
  have hi := id' (encIn:=encPair encBool encNat)
  exact bitsCons hi.fst' (native_encodeNat.comp hi.snd')

end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
end APSCounting893.Main
end Component_18

section Component_19
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
abbrev FullRawGate:=ℕ × (ℕ × (ℕ × List RawRational))
def encFullRawRational : RawRational ↪ Word:=encPair (encPair encBool encNat) encNat
def encFullRawGate : FullRawGate ↪ Word:=
  encPair encNat (encPair encNat (encPair encNat (encList encFullRawRational)))
def fullRawVariable (i : ℕ) : FullRawGate:=(0,(i,(0,[])))
def fullRawConstant (cs : List RawRational) : FullRawGate:=(1,(0,(0,cs)))
def fullRawOperation (tag : ℕ) (ab : ℕ × ℕ) : FullRawGate:=(tag,(ab.1,(ab.2,[])))
def fullRawRationalWord (r : RawRational) : Word:=encodeRawSigned r.1++encodeNat r.2
def fullRawGateWord (g : FullRawGate) : Word:=
  encodeNat g.1++if g.1=0 then encodeNat g.2.1 else
    if g.1=1 then encodeList fullRawRationalWord g.2.2.2 else encodeNat g.2.1++encodeNat g.2.2.1
abbrev FullRawCircuit:=ℕ × (List FullRawGate × List ℕ)
def encFullRawCircuit : FullRawCircuit ↪ Word:=
  encPair encNat (encPair (encList encFullRawGate) (encList encNat))
def fullRawCircuitWord (C : FullRawCircuit) : Word:=
  encodeNat C.1++encodeList fullRawGateWord C.2.1++encodeList encodeNat C.2.2
end APSCounting893.Main
end Component_19

section Component_20
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_full_raw_rational_word :
    ComputableTidilyInPolyTime fullRawRationalWord encFullRawRational encBits:=by
  have hi:=id' (encIn:=encFullRawRational)
  exact bitsAppend (native_encodeRawSigned.comp hi.fst') (native_encodeNat.comp hi.snd')
lemma native_full_raw_gate_word :
    ComputableTidilyInPolyTime fullRawGateWord encFullRawGate encBits:=by
  have hi:=id' (encIn:=encFullRawGate)
  have hTag:=hi.fst'
  have hA:=native_encodeNat.comp hi.snd'.fst'
  have hB:=native_encodeNat.comp hi.snd'.snd'.fst'
  have hCS:=(native_encodeList encFullRawRational fullRawRationalWord native_full_raw_rational_word).comp hi.snd'.snd'.snd'
  exact bitsAppend (native_encodeNat.comp hTag)
    (ite_decide (decide_eq' hTag (const 0)) hA
      (ite_decide (decide_eq' hTag (const 1)) hCS (bitsAppend hA hB)))
lemma native_full_raw_circuit_word :
    ComputableTidilyInPolyTime fullRawCircuitWord encFullRawCircuit encBits:=by
  have hi:=id' (encIn:=encFullRawCircuit)
  exact bitsAppend (bitsAppend (native_encodeNat.comp hi.fst')
    ((native_encodeList encFullRawGate fullRawGateWord native_full_raw_gate_word).comp hi.snd'.fst'))
    ((native_encodeList encNat encodeNat native_encodeNat).comp hi.snd'.snd')
lemma native_full_raw_variable :
    ComputableTidilyInPolyTime fullRawVariable encNat encFullRawGate:=
  (const 0).prod ((id' (encIn:=encNat)).prod ((const 0).prod (const ([] : List RawRational))))
lemma native_full_raw_constant :
    ComputableTidilyInPolyTime fullRawConstant (encList encFullRawRational) encFullRawGate:=
  (const 1).prod ((const 0).prod ((const 0).prod (id' (encIn:=encList encFullRawRational))))
lemma native_full_raw_operation :
    ComputableTidilyInPolyTime (fun p : ℕ × (ℕ × ℕ)=>fullRawOperation p.1 p.2)
      (encPair encNat (encPair encNat encNat)) encFullRawGate:=by
  have hi:=id' (encIn:=encPair encNat (encPair encNat encNat))
  exact hi.fst'.prod (hi.snd'.fst'.prod (hi.snd'.snd'.prod (const ([] : List RawRational))))
end APSCounting893.Main
end Component_20

section Component_21
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def coefficientPresentationRest (w : Word) : Word :=
  if w.headD false then
    let characteristic := (decodeNat (w.drop 1)).getD (0,[])
    ((decoderList decodeNat characteristic.2).getD ([],[])).2
  else if (w.drop 1).headD false then
    ((decoderList decodeRawRational (w.drop 2)).getD ([],[])).2
  else w.drop 2
lemma native_coefficient_presentation_rest :
    ComputableTidilyInPolyTime coefficientPresentationRest encBits encBits := by
  have hi := id' (encIn:=encBits)
  have hDrop1 := bitsDropWithInput hi (const (1 : ℕ))
  have hDrop2 := bitsDropWithInput hi (const (2 : ℕ))
  have hHead := headD (encA:=encBool) (encL:=encBits) false
  have hCharacteristic := optionGetDWithInput (native_decodeNat.comp hDrop1) (const (0,[]))
  have hNatList := native_decoderList encNat decodeNat native_decodeNat
  have hFinite := (optionGetDWithInput (hNatList.comp hCharacteristic.snd') (const ([],[]))).snd'
  have hRatList := native_decoderList encFullRawRational decodeRawRational native_decodeRawRational
  have hNumber := (optionGetDWithInput (hRatList.comp hDrop2) (const ([],[]))).snd'
  have h := hHead.cond hFinite ((hHead.comp hDrop1).cond hNumber hDrop2)
  exact h
end APSCounting893.Main
end Component_21

section Component_22
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
abbrev RawSparseTerm := List RawRational × List ℕ
abbrev RawSparseSystem := List (List RawSparseTerm)
def encRawSparseTerm : RawSparseTerm ↪ Word :=
  encPair (encList encFullRawRational) (encList encNat)
def encRawSparseSystem : RawSparseSystem ↪ Word := encList (encList encRawSparseTerm)
def decodeRawSparseTerm : Word → Option (RawSparseTerm × Word) :=
  decoderPair (decoderList decodeRawRational) (decoderList decodeNat)
def decodeRawSparseSystem : Word → Option ((ℕ × RawSparseSystem) × Word) :=
  decoderPair decodeNat (decoderList (decoderList decodeRawSparseTerm))
lemma native_decode_raw_sparse_term :
    ComputableTidilyInPolyTime decodeRawSparseTerm encBits
      (encOption (encPair encRawSparseTerm encBits)) :=
  native_decoderPair (encList encFullRawRational) (encList encNat) _ _
    (native_decoderList encFullRawRational decodeRawRational native_decodeRawRational)
    (native_decoderList encNat decodeNat native_decodeNat)
lemma native_decode_raw_sparse_system :
    ComputableTidilyInPolyTime decodeRawSparseSystem encBits
      (encOption (encPair (encPair encNat encRawSparseSystem) encBits)) :=
  native_decoderPair encNat encRawSparseSystem _ _ native_decodeNat
    (native_decoderList (encList encRawSparseTerm) _
      (native_decoderList encRawSparseTerm decodeRawSparseTerm native_decode_raw_sparse_term))
end APSCounting893.Main
end Component_22

section Component_23
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
abbrev RawSparseInstruction := ℕ × (ℕ × (List RawRational × Bool))
def encRawSparseInstruction : RawSparseInstruction ↪ Word :=
  encPair encNat (encPair encNat (encPair (encList encFullRawRational) encBool))
def rawSparseBeginOutput : RawSparseInstruction := (0,(0,([],false)))
def rawSparseBeginTerm (cs : List RawRational) : RawSparseInstruction := (1,(0,(cs,false)))
def rawSparseBeginVariable (i : ℕ) : RawSparseInstruction := (2,(i,([],false)))
def rawSparseExponentBit (b : Bool) : RawSparseInstruction := (3,(0,([],b)))
def rawSparseFinishTerm : RawSparseInstruction := (4,(0,([],false)))
def rawSparseFinishOutput : RawSparseInstruction := (5,(0,([],false)))
end APSCounting893.Main
end Component_23

section Component_24
set_option autoImplicit false
namespace APSCounting893.Main
end APSCounting893.Main
end Component_24

section Component_25
set_option autoImplicit false
namespace APSCounting893.Main
def rationalEncodingData (q : ℚ) : RawRational:=((decide (q.num < 0),q.num.natAbs),q.den)
def ArithmeticGate.fullRaw {n : ℕ} : ArithmeticGate n → FullRawGate
  | .variable i=>fullRawVariable i.val
  | .constant cs=>fullRawConstant (cs.map rationalEncodingData)
  | .add a b=>fullRawOperation 2 (a,b)
  | .sub a b=>fullRawOperation 3 (a,b)
  | .mul a b=>fullRawOperation 4 (a,b)
  | .div a b=>fullRawOperation 5 (a,b)
def ArithmeticCircuit.fullRaw {n : ℕ} (C : ArithmeticCircuit n) : FullRawCircuit:=
  (n,(C.gates.map ArithmeticGate.fullRaw,C.outputs))
lemma full_raw_gate_word_typed {n : ℕ} (g : ArithmeticGate n) :
    fullRawGateWord g.fullRaw=g.encode := by
  cases g <;> simp [ArithmeticGate.fullRaw,fullRawGateWord,fullRawVariable,fullRawConstant,
    fullRawOperation,ArithmeticGate.encode,encodeList,List.flatMap_map,Function.comp_def,
    fullRawRationalWord,rationalEncodingData,encodeRawSigned,encodeRat,encodeInt]
  rename_i cs
  apply congrArg (fun f : ℚ → Word=>cs.flatMap f)
  funext q
  simp [encodeRat,encodeInt]
lemma full_raw_circuit_word_typed {n : ℕ} (C : ArithmeticCircuit n) :
    fullRawCircuitWord C.fullRaw=C.encode := by
  have hFunction : (fun g : ArithmeticGate n=>fullRawGateWord g.fullRaw)=ArithmeticGate.encode:=
    funext full_raw_gate_word_typed
  simp only [fullRawCircuitWord,ArithmeticCircuit.fullRaw,ArithmeticCircuit.encode,encodeList,
    List.length_map,List.flatMap_map,hFunction]
end APSCounting893.Main
end Component_25

section Component_26
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
end APSCounting893.Main
end Component_26

section Component_27
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
end APSCounting893.Main
end Component_27

section Component_28
set_option autoImplicit false
namespace APSCounting893.Main
end APSCounting893.Main
end Component_28

section Component_29
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma decode_nat_list_code (xs : List ℕ) (rest : Word) :
    decoderList decodeNat (encodeList encodeNat xs++rest)=some (xs,rest) := by
  have h := decoderList_mapped_code decodeNat encodeNat id xs
    (fun a _ tail => decodeNat_code a tail) (fun a _ => by simp [encodeNat]) rest
  simpa only [List.map_id] using h
lemma decode_full_rational_list_code (xs : List ℚ) (rest : Word) :
    decoderList decodeRawRational (encodeList encodeRat xs++rest)=
      some (xs.map rationalEncodingData,rest) := by
  apply decoderList_mapped_code decodeRawRational encodeRat rationalEncodingData xs
  · intro q _ tail
    exact decodeRawRational_encodeRat q tail
  · intro q _
    have hn : 0 < (encodeNat q.den).length := by simp [encodeNat]
    simp only [encodeRat,List.length_append]
    omega
lemma coefficient_presentation_rest_code (P : CoefficientPresentation) (rest : Word) :
    coefficientPresentationRest (P.encode++rest)=rest := by
  cases P with
  | rational =>
    simp [CoefficientPresentation.encode,coefficientPresentationRest]
  | number f hf =>
    simp only [CoefficientPresentation.encode,coefficientPresentationRest,List.cons_append,
      List.nil_append,List.headD_cons,Bool.false_eq_true,if_false,List.drop_succ_cons,
      List.drop_zero,if_true,List.append_assoc]
    rw [decode_full_rational_list_code]
    rfl
  | finite p hp f hf =>
    simp only [CoefficientPresentation.encode,coefficientPresentationRest,List.cons_append,
      List.nil_append,List.headD_cons,if_true,List.drop_succ_cons,List.drop_zero,List.append_assoc]
    rw [decodeNat_code,Option.getD_some,decode_nat_list_code]
    rfl
end APSCounting893.Main
end Component_29

section Component_30
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
def sparseTermWord {n : ℕ} (t : SparseTerm n) : Word :=
  encodeList encodeRat t.coefficient++encodeList encodeNat (List.ofFn t.exponent)
def rawSparseTermOfTyped {n : ℕ} (t : SparseTerm n) : RawSparseTerm :=
  (t.coefficient.map rationalEncodingData,List.ofFn t.exponent)
def rawSparseSystemOfTyped {n : ℕ} (S : SparseSystem n) : RawSparseSystem :=
  S.map (List.map rawSparseTermOfTyped)
lemma encode_list_length_pos {α : Type} (f : α → Word) (xs : List α) :
    0 < (encodeList f xs).length := by
  have h : 0 < (encodeNat xs.length).length := by simp [encodeNat]
  simp only [encodeList,List.length_append]
  omega
lemma decode_raw_sparse_term_code {n : ℕ} (t : SparseTerm n) (rest : Word) :
    decodeRawSparseTerm (sparseTermWord t++rest)=some (rawSparseTermOfTyped t,rest) := by
  simp only [decodeRawSparseTerm,sparseTermWord,decoderPair,decoderBind,List.append_assoc,
    decode_full_rational_list_code,Option.elim_some,decode_nat_list_code]
  rfl
lemma decode_raw_sparse_output_code {n : ℕ} (terms : List (SparseTerm n)) (rest : Word) :
    decoderList decodeRawSparseTerm (encodeList sparseTermWord terms++rest)=
      some (terms.map rawSparseTermOfTyped,rest) := by
  apply decoderList_mapped_code decodeRawSparseTerm sparseTermWord rawSparseTermOfTyped terms
  · intro t _ tail
    exact decode_raw_sparse_term_code t tail
  · intro t _
    have h := encode_list_length_pos encodeRat t.coefficient
    simp only [sparseTermWord,List.length_append]
    omega
lemma decode_raw_sparse_system_code {n : ℕ} (S : SparseSystem n) (rest : Word) :
    decodeRawSparseSystem (encodeSparse S++rest)=some ((n,rawSparseSystemOfTyped S),rest) := by
  have hAll : decoderList (decoderList decodeRawSparseTerm)
      (encodeList (encodeList sparseTermWord) S++rest)=some (rawSparseSystemOfTyped S,rest) := by
    apply decoderList_mapped_code _ (encodeList sparseTermWord) (List.map rawSparseTermOfTyped) S
    · intro terms _ tail
      exact decode_raw_sparse_output_code terms tail
    · intro terms _
      exact encode_list_length_pos _ _
  change decoderPair decodeNat (decoderList (decoderList decodeRawSparseTerm))
    ((encodeNat n++encodeList (encodeList sparseTermWord) S)++rest)=_
  simp only [decoderPair,decoderBind,List.append_assoc,decodeNat_code,Option.elim_some]
  rw [hAll]
  rfl
end APSCounting893.Main
end Component_30

section Component_31
set_option autoImplicit false
namespace APSCounting893.Main
lemma sparse_exponent_zip_idx {n : ℕ} (exponent : Fin n → ℕ) :
    (List.ofFn exponent).zipIdx=
      (List.ofFn (id : Fin n → Fin n)).map (fun i => (exponent i,i.val)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hIn : i < n := by simpa using hi
    simp [hIn]
end APSCounting893.Main
end Component_31

section Component_32
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
end APSCounting893.Main
end Component_32

section Component_33
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
end APSCounting893.Main
end Component_33

section Component_34
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def coefficientPresentationPrefix (w : Word) : Word :=
  w.take (w.length-(coefficientPresentationRest w).length)
lemma native_coefficient_presentation_prefix :
    ComputableTidilyInPolyTime coefficientPresentationPrefix encBits encBits := by
  have hi := id' (encIn:=encBits)
  have hLen := unary_to_binary.comp length_bits
  have hRestLen := unary_to_binary.comp (length_bits.comp native_coefficient_presentation_rest)
  have hCount := binary_sub' hLen hRestLen
  have hUnary := binary_to_unary_bounded hCount length_bits
    (fun w => Nat.sub_le w.length (coefficientPresentationRest w).length)
  exact bitsTakeWithInput hi hUnary
lemma coefficient_presentation_prefix_code (P : CoefficientPresentation) (rest : Word) :
    coefficientPresentationPrefix (P.encode++rest)=P.encode := by
  rw [coefficientPresentationPrefix,coefficient_presentation_rest_code]
  simp only [List.length_append,Nat.add_sub_cancel_right,List.take_left]
end APSCounting893.Main
end Component_34

section Component_35
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
end APSCounting893.Main
end Component_35

section Component_36
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_raw_sparse_begin_term :
    ComputableTidilyInPolyTime rawSparseBeginTerm (encList encFullRawRational) encRawSparseInstruction :=
  (const 1).prod ((const 0).prod ((id' (encIn:=encList encFullRawRational)).prod (const false)))
lemma native_raw_sparse_begin_variable :
    ComputableTidilyInPolyTime rawSparseBeginVariable encNat encRawSparseInstruction :=
  (const 2).prod ((id' (encIn:=encNat)).prod ((const ([] : List RawRational)).prod (const false)))
lemma native_raw_sparse_exponent_bit :
    ComputableTidilyInPolyTime rawSparseExponentBit encBool encRawSparseInstruction :=
  (const 3).prod ((const 0).prod ((const ([] : List RawRational)).prod (id' (encIn:=encBool))))
end APSCounting893.Main
end Component_36

section Component_37
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
end APSCounting893.Main
end Component_37

section Component_38
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma raw_sparse_bits_length_le_self (n : ℕ) : n.bits.length ≤ n := by
  simpa only [Nat.size_eq_bits_len] using Nat.size_le.mpr (Nat.lt_two_pow_self (n:=n))
lemma full_raw_gate_encoded_length (g : FullRawGate) :
    (encFullRawGate g).length=
      2*g.1.bits.length+1+(2*g.2.1.bits.length+1+
        (2*g.2.2.1.bits.length+1+(encList encFullRawRational g.2.2.2).length)) := by
  simp only [encFullRawGate,encPair_apply,List.length_append,length_frame,encNat_apply]
lemma raw_sparse_instruction_payload_bounds (i : RawSparseInstruction) (N : ℕ)
    (h : (encRawSparseInstruction i).length ≤ N) :
    i.2.1.bits.length ≤ N ∧ (encList encFullRawRational i.2.2.1).length ≤ N := by
  simp only [encRawSparseInstruction,encPair_apply,List.length_append,length_frame,
    encNat_apply,encBool_apply,List.length_singleton] at h
  constructor <;> omega
lemma full_raw_constant_frame_bound (cs : List RawRational) (N : ℕ)
    (h : (encList encFullRawRational cs).length ≤ N) :
    (frame (encFullRawGate (fullRawConstant cs))).length ≤ 32*(N+1) := by
  simp only [length_frame,full_raw_gate_encoded_length,fullRawConstant,encList_nil]
  have h0 : (0 : ℕ).bits.length=0 := by decide
  have h1 : (1 : ℕ).bits.length=1 := by decide
  simp only [h0,h1]
  omega
lemma full_raw_variable_frame_bound (i N : ℕ) (h : i.bits.length ≤ N) :
    (frame (encFullRawGate (fullRawVariable i))).length ≤ 32*(N+1) := by
  simp only [length_frame,full_raw_gate_encoded_length,fullRawVariable,encList_nil,List.length_nil]
  have h0 : (0 : ℕ).bits.length=0 := by decide
  simp only [h0]
  omega
lemma full_raw_operation_frame_bound (tag a b N : ℕ) (ht : tag ≤ 4)
    (ha : a ≤ 2*N) (hb : b ≤ 2*N) :
    (frame (encFullRawGate (fullRawOperation tag (a,b)))).length ≤ 32*(N+1) := by
  have haBits := (raw_sparse_bits_length_le_self a).trans ha
  have hbBits := (raw_sparse_bits_length_le_self b).trans hb
  have htBits : tag.bits.length ≤ 3 := by
    have hh : tag < 2^3 := by omega
    simpa only [Nat.size_eq_bits_len] using Nat.size_le.mpr hh
  simp only [length_frame,full_raw_gate_encoded_length,fullRawOperation,encList_nil,List.length_nil]
  omega
lemma member_encoded_length_le {α : Type} (enc : α ↪ Word) (xs : List α) (a : α)
    (ha : a∈xs) : (enc a).length ≤ (encList enc xs).length := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · simp only [encList_cons,List.length_append,length_frame]
      omega
    · have h := ih ha
      simp only [encList_cons,List.length_append,length_frame]
      omega
end APSCounting893.Main
end Component_38

section Component_39
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM
end APSCounting893.Main
end Component_39

section Component_40
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM
end APSCounting893.Main
end Component_40

section Component_41
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
end APSCounting893.Main
end Component_41

section Component_42
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
end APSCounting893.Main
end Component_42

section Component_43
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
end APSCounting893.Main
end Component_43

section Component_44
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
end APSCounting893.Main
end Component_44
end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false

namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
open APSCounting893.Main.Supplement APSCounting893.Main.Supplement.Dev.Circ

/-! ### decoding circuits, division included -/

def qGateBody (p : ℕ × Word) : Option (FullRawGate × Word) :=
  if p.1=0 then decoderMap fullRawVariable decodeNat p.2 else
    if p.1=1 then decoderMap fullRawConstant (decoderList decodeRawRational) p.2 else
      if p.1≤5 then decoderWith (decoderPair decodeNat decodeNat) fullRawOperation p else none
def qGate : Word → Option (FullRawGate × Word) :=
  decoderBind decodeNat (fun tag w => qGateBody (tag,w))
def qCircuit : Word → Option (FullRawCircuit × Word) :=
  decoderPair decodeNat (decoderPair (decoderList qGate) (decoderList decodeNat))

lemma native_qGateBody : ComputableTidilyInPolyTime qGateBody (encPair encNat encBits)
    (encOption (encPair encFullRawGate encBits)) := by
  have hTag:=fst encNat encBits
  have hw:=snd encNat encBits
  have hVariable:=(native_decoderMap encNat encFullRawGate fullRawVariable decodeNat
    native_decodeNat native_full_raw_variable).comp hw
  have hConstant:=(native_decoderMap (encList encFullRawRational) encFullRawGate fullRawConstant
    (decoderList decodeRawRational)
    (native_decoderList encFullRawRational decodeRawRational native_decodeRawRational)
    native_full_raw_constant).comp hw
  have hOperation:=native_decoderWith encNat (encPair encNat encNat) encFullRawGate
    (decoderPair decodeNat decodeNat) fullRawOperation
    (native_decoderPair encNat encNat decodeNat decodeNat native_decodeNat native_decodeNat)
    native_full_raw_operation
  have hBound:=binary_le' hTag (const 5)
  have h := ite_decide (decide_eq' hTag (const 0)) hVariable
    (ite_decide (decide_eq' hTag (const 1)) hConstant
      (ite_decide hBound hOperation (const none)))
  apply h.of_enc_eq
  intro p
  rfl

lemma native_qGate : ComputableTidilyInPolyTime qGate encBits
    (encOption (encPair encFullRawGate encBits)) :=
  native_decoderBind encNat encFullRawGate decodeNat _ native_decodeNat native_qGateBody

lemma native_qCircuit : ComputableTidilyInPolyTime qCircuit encBits
    (encOption (encPair encFullRawCircuit encBits)) :=
  native_decoderPair encNat _ decodeNat _ native_decodeNat
    (native_decoderPair (encList encFullRawGate) (encList encNat) _ _
      (native_decoderList encFullRawGate qGate native_qGate)
      (native_decoderList encNat decodeNat native_decodeNat))

lemma qGate_code {n : ℕ} (g : ArithmeticGate n) (rest : Word) :
    qGate (g.encode++rest)=some (g.fullRaw,rest) := by
  have key : ∀ (tag a b : ℕ), 2 ≤ tag → tag ≤ 5 →
      qGate (encodeNat tag++encodeNat a++encodeNat b++rest)=
        some (fullRawOperation tag (a,b),rest) := by
    intro tag a b h2 h5
    have h0 : tag ≠ 0 := by omega
    have h1 : tag ≠ 1 := by omega
    simp [qGate,decoderBind,List.append_assoc,decodeNat_code,qGateBody,h0,h1,h5,decoderWith,
      decoderPair,decoderMap]
  cases g with
  | «variable» i =>
    simp [ArithmeticGate.encode,ArithmeticGate.fullRaw,qGate,decoderBind,
      List.append_assoc,decodeNat_code,qGateBody,decoderMap]
  | constant cs =>
    have hParsed : decoderList decodeRawRational (encodeList encodeRat cs++rest)=
        some (cs.map rationalEncodingData,rest) := by
      apply decoderList_mapped_code decodeRawRational encodeRat rationalEncodingData cs
      · intro q hq tail
        exact decodeRawRational_encodeRat q tail
      · intro q hq
        simp only [encodeRat,encodeInt,List.length_append,List.length_cons]
        omega
    simp [ArithmeticGate.encode,ArithmeticGate.fullRaw,qGate,decoderBind,
      List.append_assoc,decodeNat_code,qGateBody,decoderMap,hParsed]
  | add a b => exact key 2 a b (by omega) (by omega)
  | sub a b => exact key 3 a b (by omega) (by omega)
  | mul a b => exact key 4 a b (by omega) (by omega)
  | div a b => exact key 5 a b (by omega) (by omega)

lemma qCircuit_code {n : ℕ} (C : ArithmeticCircuit n) (rest : Word) :
    qCircuit (C.encode++rest)=some (C.fullRaw,rest) := by
  have hGates : ∀ tail,decoderList qGate (encodeList ArithmeticGate.encode C.gates++tail)=
      some (C.gates.map ArithmeticGate.fullRaw,tail):=by
    intro tail
    exact decoderList_mapped_code qGate ArithmeticGate.encode ArithmeticGate.fullRaw C.gates
      (fun g _ tail=>qGate_code g tail)
      (fun g _=>arithmeticGate_encode_pos g) tail
  have hOutputs : ∀ tail,decoderList decodeNat (encodeList encodeNat C.outputs++tail)=
      some (C.outputs,tail):=by
    intro tail
    simpa using decoderList_mapped_code decodeNat encodeNat id C.outputs
      (fun a _ tail=>decodeNat_code a tail) (fun a _=>by simp [encodeNat]) tail
  unfold qCircuit ArithmeticCircuit.encode ArithmeticCircuit.fullRaw
  apply decoderPair_success decodeNat _ _
    (encodeList ArithmeticGate.encode C.gates++encodeList encodeNat C.outputs++rest) rest n
    (C.gates.map ArithmeticGate.fullRaw,C.outputs)
  · simp [List.append_assoc,decodeNat_code]
  · apply decoderPair_success (decoderList qGate) (decoderList decodeNat) _
      (encodeList encodeNat C.outputs++rest) rest (C.gates.map ArithmeticGate.fullRaw) C.outputs
    · rw [List.append_assoc]
      exact hGates _
    · exact hOutputs _

/-! ### compiling a sparse system into the supplement's circuit -/

abbrev QState := List FullRawGate × (ℕ × (ℕ × (ℕ × (ℕ × List ℕ))))
def encQState : QState ↪ Word :=
  encPair (encList encFullRawGate) (encPair encNat (encPair encNat (encPair encNat
    (encPair encNat (encList encNat)))))
def qZero : RawRational := rationalEncodingData 0
def qOne : RawRational := rationalEncodingData 1

def qVarInstr (p : ℕ × ℕ) : List RawSparseInstruction :=
  if p.1 = 0 then [] else
    rawSparseBeginVariable p.2 :: (p.1.bits.map rawSparseExponentBit ++ [rawSparseFinishOutput])
def qTermInstr (t : RawSparseTerm) : List RawSparseInstruction :=
  rawSparseBeginTerm t.1 :: ((t.2.zipIdx.flatMap qVarInstr)++[rawSparseFinishTerm])
def qOutputInstr (terms : List RawSparseTerm) : List RawSparseInstruction :=
  rawSparseBeginOutput::((terms.flatMap qTermInstr)++[(6,(0,([],false)))])
def qSystemInstr (S : RawSparseSystem) : List RawSparseInstruction := S.flatMap qOutputInstr

/-- tags: 0 begin output, 1 begin term, 2 begin variable, 3 exponent bit, 4 finish term,
5 finish variable, 6 finish output -/
def qStep (st : QState) (i : RawSparseInstruction) : QState :=
  let gs := st.1
  let s := st.2.1
  let a := st.2.2.1
  let b := st.2.2.2.1
  let c := st.2.2.2.2.1
  let out := st.2.2.2.2.2
  let k := gs.length
  if i.1=0 then (gs++[fullRawConstant [qZero]],(k,(a,(b,(c,out))))) else
  if i.1=1 then (gs++[fullRawConstant i.2.2.1],(s,(k,(b,(c,out))))) else
  if i.1=2 then (gs++[fullRawVariable i.2.1]++[fullRawConstant [qOne]],(s,(a,(k,(k+1,out))))) else
  if i.1=3 then
    let next := if i.2.2.2 then gs++[fullRawOperation 4 (c,b)] else gs
    let c' := if i.2.2.2 then k else c
    (next++[fullRawOperation 4 (b,b)],(s,(a,(next.length,(c',out))))) else
  if i.1=4 then (gs++[fullRawOperation 2 (s,a)],(k,(a,(b,(c,out))))) else
  if i.1=5 then (gs++[fullRawOperation 4 (a,c)],(s,(k,(b,(c,out))))) else
  if i.1=6 then (gs,(s,(a,(b,(c,out++[s]))))) else st

def qInit : QState := ([],(0,(0,(0,(0,[])))))
def qRun (is : List RawSparseInstruction) : QState := is.foldl qStep qInit

/-! #### correctness of the compiled program -/

lemma q_bits {n : ℕ} (bits : List Bool) (gs : List (ArithmeticGate n)) (s a b c : ℕ)
    (out : List ℕ) :
    ∃ b' : ℕ, (bits.map rawSparseExponentBit).foldl qStep
        (gs.map ArithmeticGate.fullRaw,(s,(a,(b,(c,out))))) =
      let r := bits.foldl
        (fun (state : List (ArithmeticGate n) × ℕ × ℕ) (bit : Bool) =>
          let product := if bit then emitGate state.1 (.mul state.2.1 state.2.2)
            else (state.1, state.2.1)
          let square := emitGate product.1 (.mul state.2.2 state.2.2)
          (square.1, (product.2, square.2))) (gs, (c, b))
      (r.1.map ArithmeticGate.fullRaw,(s,(a,(b',(r.2.1,out))))) := by
  induction bits generalizing gs b c with
  | nil => exact ⟨b,rfl⟩
  | cons bit bits ih =>
    cases bit with
    | false =>
      have hstep : qStep (gs.map ArithmeticGate.fullRaw,(s,(a,(b,(c,out)))))
          (rawSparseExponentBit false) =
          ((gs++[ArithmeticGate.mul b b]).map ArithmeticGate.fullRaw,
            (s,(a,(gs.length,(c,out))))) := by
        simp [qStep,rawSparseExponentBit,ArithmeticGate.fullRaw]
      obtain ⟨b',h1⟩ := ih (gs++[ArithmeticGate.mul b b]) gs.length c
      refine ⟨b',?_⟩
      rw [List.map_cons,List.foldl_cons,hstep]
      exact h1
    | true =>
      have hstep : qStep (gs.map ArithmeticGate.fullRaw,(s,(a,(b,(c,out)))))
          (rawSparseExponentBit true) =
          ((gs++[ArithmeticGate.mul c b]++[ArithmeticGate.mul b b]).map ArithmeticGate.fullRaw,
            (s,(a,((gs++[ArithmeticGate.mul c b]).length,(gs.length,out))))) := by
        simp [qStep,rawSparseExponentBit,ArithmeticGate.fullRaw]
      obtain ⟨b',h1⟩ := ih (gs++[ArithmeticGate.mul c b]++[ArithmeticGate.mul b b])
        (gs++[ArithmeticGate.mul c b]).length gs.length
      refine ⟨b',?_⟩
      rw [List.map_cons,List.foldl_cons,hstep]
      exact h1

lemma q_var {n : ℕ} (e : Fin n → ℕ) (i : Fin n) (gs : List (ArithmeticGate n)) (s a b c : ℕ)
    (out : List ℕ) :
    ∃ b' c' : ℕ, (qVarInstr (e i, i.val)).foldl qStep
        (gs.map ArithmeticGate.fullRaw,(s,(a,(b,(c,out))))) =
      let r := if e i = 0 then (gs, a) else
        let v := emitGate gs (.variable i)
        let pw := powerWire v.1 v.2 (e i)
        emitGate pw.1 (.mul a pw.2)
      (r.1.map ArithmeticGate.fullRaw,(s,(r.2,(b',(c',out))))) := by
  by_cases h : e i = 0
  · exact ⟨b,c,by simp [qVarInstr,h]⟩
  have hstep : qStep (gs.map ArithmeticGate.fullRaw,(s,(a,(b,(c,out)))))
      (rawSparseBeginVariable i.val) =
      ((gs++[ArithmeticGate.variable i]++[ArithmeticGate.constant [1]]).map ArithmeticGate.fullRaw,
        (s,(a,(gs.length,(gs.length+1,out))))) := by
    simp [qStep,rawSparseBeginVariable,ArithmeticGate.fullRaw,qOne]
  obtain ⟨b',h1⟩ := q_bits (e i).bits (gs++[ArithmeticGate.variable i]++[ArithmeticGate.constant [1]])
    s a gs.length (gs.length+1) out
  have hl : (gs++[ArithmeticGate.variable i]).length = gs.length+1 := by simp
  refine ⟨b',((e i).bits.foldl
      (fun (state : List (ArithmeticGate n) × ℕ × ℕ) (bit : Bool) =>
        let product := if bit then emitGate state.1 (.mul state.2.1 state.2.2)
          else (state.1, state.2.1)
        let square := emitGate product.1 (.mul state.2.2 state.2.2)
        (square.1, (product.2, square.2)))
      (gs++[ArithmeticGate.variable i]++[ArithmeticGate.constant [1]],
        (gs.length+1,gs.length))).2.1,?_⟩
  simp only [qVarInstr,if_neg h,List.foldl_cons,List.foldl_append,List.foldl_nil]
  rw [hstep,h1]
  simp only [powerWire,emitGate,hl]
  generalize (e i).bits.foldl _ _ = r
  simp [qStep,rawSparseFinishOutput,ArithmeticGate.fullRaw]

lemma q_vars {n : ℕ} (e : Fin n → ℕ) (l : List (Fin n)) (gs : List (ArithmeticGate n))
    (s a b c : ℕ) (out : List ℕ) :
    ∃ b' c' : ℕ, (l.flatMap (fun i => qVarInstr (e i, i.val))).foldl qStep
        (gs.map ArithmeticGate.fullRaw,(s,(a,(b,(c,out))))) =
      let r := l.foldl
        (fun (state : List (ArithmeticGate n) × ℕ) (i : Fin n) =>
          if e i = 0 then state else
            let v := emitGate state.1 (.variable i)
            let pw := powerWire v.1 v.2 (e i)
            emitGate pw.1 (.mul state.2 pw.2)) (gs, a)
      (r.1.map ArithmeticGate.fullRaw,(s,(r.2,(b',(c',out))))) := by
  induction l generalizing gs a b c with
  | nil => exact ⟨b,c,rfl⟩
  | cons i l ih =>
    obtain ⟨b1,c1,h1⟩ := q_var e i gs s a b c out
    rw [List.flatMap_cons,List.foldl_append,h1,List.foldl_cons]
    exact ih _ _ _ _

lemma q_term {n : ℕ} (t : SparseTerm n) (gs : List (ArithmeticGate n)) (s a b c : ℕ)
    (out : List ℕ) :
    ∃ a' b' c' : ℕ, (qTermInstr (rawSparseTermOfTyped t)).foldl qStep
        (gs.map ArithmeticGate.fullRaw,(s,(a,(b,(c,out))))) =
      let r := termCircuit gs t
      ((r.1++[ArithmeticGate.add s r.2]).map ArithmeticGate.fullRaw,
        (r.1.length,(a',(b',(c',out))))) := by
  have hstep : qStep (gs.map ArithmeticGate.fullRaw,(s,(a,(b,(c,out)))))
      (rawSparseBeginTerm (rawSparseTermOfTyped t).1) =
      ((gs++[ArithmeticGate.constant t.coefficient]).map ArithmeticGate.fullRaw,
        (s,(gs.length,(b,(c,out))))) := by
    simp [qStep,rawSparseBeginTerm,ArithmeticGate.fullRaw,rawSparseTermOfTyped,rationalEncodingData]
  have hvars : (rawSparseTermOfTyped t).2.zipIdx.flatMap qVarInstr =
      (List.finRange n).flatMap (fun i => qVarInstr (t.exponent i, i.val)) := by
    change (List.ofFn t.exponent).zipIdx.flatMap qVarInstr = _
    rw [sparse_exponent_zip_idx,List.flatMap_map,List.ofFn_id]
  obtain ⟨b1,c1,h1⟩ := q_vars t.exponent (List.finRange n)
    (gs++[ArithmeticGate.constant t.coefficient]) s gs.length b c out
  refine ⟨(termCircuit gs t).2,b1,c1,?_⟩
  simp only [qTermInstr,List.foldl_cons,List.foldl_append,List.foldl_nil]
  rw [hstep,hvars,h1]
  unfold termCircuit
  simp only [emitGate]
  generalize (List.finRange n).foldl _ _ = r
  simp [qStep,rawSparseFinishTerm,ArithmeticGate.fullRaw]

lemma q_terms {n : ℕ} (terms : List (SparseTerm n)) (gs : List (ArithmeticGate n))
    (s a b c : ℕ) (out : List ℕ) :
    ∃ a' b' c' : ℕ, ((terms.map rawSparseTermOfTyped).flatMap qTermInstr).foldl qStep
        (gs.map ArithmeticGate.fullRaw,(s,(a,(b,(c,out))))) =
      let r := terms.foldl (fun (state : List (ArithmeticGate n) × ℕ) term =>
        let value := termCircuit state.1 term
        emitGate value.1 (.add state.2 value.2)) (gs, s)
      (r.1.map ArithmeticGate.fullRaw,(r.2,(a',(b',(c',out))))) := by
  induction terms generalizing gs s a b c with
  | nil => exact ⟨a,b,c,rfl⟩
  | cons t terms ih =>
    obtain ⟨a1,b1,c1,h1⟩ := q_term t gs s a b c out
    rw [List.map_cons,List.flatMap_cons,List.foldl_append,h1,List.foldl_cons]
    exact ih _ _ _ _ _

lemma q_system {n : ℕ} (S : SparseSystem n) (C₀ : ArithmeticCircuit n) (s a b c : ℕ) :
    ∃ s' a' b' c' : ℕ, (qSystemInstr (rawSparseSystemOfTyped S)).foldl qStep
        (C₀.gates.map ArithmeticGate.fullRaw,(s,(a,(b,(c,C₀.outputs))))) =
      let r := S.foldl (fun (D : ArithmeticCircuit n) terms =>
        let sum := terms.foldl (fun (state : List (ArithmeticGate n) × ℕ) term =>
          let value := termCircuit state.1 term
          emitGate value.1 (.add state.2 value.2))
          (emitGate D.gates (.constant [0]))
        { gates := sum.1, outputs := D.outputs ++ [sum.2] }) C₀
      (r.gates.map ArithmeticGate.fullRaw,(s',(a',(b',(c',r.outputs))))) := by
  induction S generalizing C₀ s a b c with
  | nil => exact ⟨s,a,b,c,rfl⟩
  | cons terms S ih =>
    have hstep : qStep (C₀.gates.map ArithmeticGate.fullRaw,(s,(a,(b,(c,C₀.outputs)))))
        rawSparseBeginOutput =
        ((C₀.gates++[ArithmeticGate.constant [0]]).map ArithmeticGate.fullRaw,
          (C₀.gates.length,(a,(b,(c,C₀.outputs))))) := by
      simp [qStep,rawSparseBeginOutput,ArithmeticGate.fullRaw,qZero]
    obtain ⟨a1,b1,c1,h1⟩ := q_terms terms (C₀.gates++[ArithmeticGate.constant [0]])
      C₀.gates.length a b c C₀.outputs
    set sum := terms.foldl (fun (state : List (ArithmeticGate n) × ℕ) term =>
        let value := termCircuit state.1 term
        emitGate value.1 (.add state.2 value.2))
        (C₀.gates++[ArithmeticGate.constant [0]], C₀.gates.length) with hsum
    obtain ⟨s2,a2,b2,c2,h2⟩ := ih ⟨sum.1, C₀.outputs++[sum.2]⟩ sum.2 a1 b1 c1
    refine ⟨s2,a2,b2,c2,?_⟩
    have hs : rawSparseSystemOfTyped (terms::S) =
        (terms.map rawSparseTermOfTyped)::rawSparseSystemOfTyped S := rfl
    rw [hs]
    unfold qSystemInstr
    rw [List.flatMap_cons,List.foldl_append]
    unfold qOutputInstr
    rw [List.foldl_cons,List.foldl_append,hstep,h1]
    have hfin : qStep (sum.1.map ArithmeticGate.fullRaw,(sum.2,(a1,(b1,(c1,C₀.outputs)))))
        (6,(0,([],false))) =
        (sum.1.map ArithmeticGate.fullRaw,(sum.2,(a1,(b1,(c1,C₀.outputs++[sum.2]))))) := by
      simp [qStep]
    rw [List.foldl_cons,List.foldl_nil,hfin]
    exact h2

def qCompiled (D : ℕ × RawSparseSystem) : FullRawCircuit :=
  let st := qRun (qSystemInstr D.2)
  (D.1,(st.1,st.2.2.2.2.2))

lemma qCompiled_typed {n : ℕ} (S : SparseSystem n) :
    qCompiled (n,rawSparseSystemOfTyped S) = (Supplement.sparseCircuit S).fullRaw := by
  obtain ⟨s,a,b,c,h⟩ := q_system S ⟨[],[]⟩ 0 0 0 0
  simp only [List.map_nil] at h
  have hr : qRun (qSystemInstr (rawSparseSystemOfTyped S)) =
      ((Supplement.sparseCircuit S).gates.map ArithmeticGate.fullRaw,
        (s,(a,(b,(c,(Supplement.sparseCircuit S).outputs))))) := h
  unfold qCompiled ArithmeticCircuit.fullRaw
  simp only [hr]

/-! #### running time -/

lemma q_gate_count (s : QState) (i : RawSparseInstruction) :
    (qStep s i).1.length ≤ s.1.length+2 := by
  unfold qStep
  split_ifs <;> simp_all only [List.length_append,List.length_singleton] <;> omega
def qWire (s : QState) : Prop :=
  s.2.1 ≤ s.1.length ∧ s.2.2.1 ≤ s.1.length ∧ s.2.2.2.1 ≤ s.1.length ∧ s.2.2.2.2.1 ≤ s.1.length
lemma q_wire (s : QState) (i : RawSparseInstruction) (h : qWire s) : qWire (qStep s i) := by
  rcases h with ⟨h1,h2,h3,h4⟩
  unfold qWire qStep
  split_ifs <;> simp_all only [List.length_append,List.length_singleton]
  all_goals refine ⟨?_,?_,?_,?_⟩
  all_goals first | trivial | omega

def qPad : ℕ := (encList encFullRawRational [qZero]).length + (encList encFullRawRational [qOne]).length

lemma q_gate_growth (s : QState) (i : RawSparseInstruction) (N : ℕ) (hW : qWire s)
    (hC : s.1.length ≤ 2*N) (hI : (encRawSparseInstruction i).length ≤ N) (hP : qPad ≤ N) :
    (encList encFullRawGate (qStep s i).1).length ≤
      (encList encFullRawGate s.1).length+64*(N+1) := by
  rcases hW with ⟨hs,ha,hb,hc⟩
  have hPayload := raw_sparse_instruction_payload_bounds i N hI
  unfold qPad at hP
  have hZero := full_raw_constant_frame_bound [qZero] N (by omega)
  have hOne := full_raw_constant_frame_bound [qOne] N (by omega)
  have hCs := full_raw_constant_frame_bound i.2.2.1 N hPayload.2
  have hV := full_raw_variable_frame_bound i.2.1 N hPayload.1
  have hM1 := full_raw_operation_frame_bound 4 s.2.2.2.2.1 s.2.2.2.1 N (by decide)
    (hc.trans hC) (hb.trans hC)
  have hSq := full_raw_operation_frame_bound 4 s.2.2.2.1 s.2.2.2.1 N (by decide)
    (hb.trans hC) (hb.trans hC)
  have hAdd := full_raw_operation_frame_bound 2 s.2.1 s.2.2.1 N (by decide)
    (hs.trans hC) (ha.trans hC)
  have hM2 := full_raw_operation_frame_bound 4 s.2.2.1 s.2.2.2.2.1 N (by decide)
    (ha.trans hC) (hc.trans hC)
  unfold qStep
  split_ifs <;> simp_all only [encList_append,encList_cons,encList_nil,List.length_append,
    List.length_nil] <;> omega
lemma q_output_growth (s : QState) (i : RawSparseInstruction) (N : ℕ) (hW : qWire s)
    (hC : s.1.length ≤ 2*N) :
    (encList encNat (qStep s i).2.2.2.2.2).length ≤
      (encList encNat s.2.2.2.2.2).length+64*(N+1) := by
  have hb := (raw_sparse_bits_length_le_self s.2.1).trans (hW.1.trans hC)
  unfold qStep
  split_ifs <;> simp_all only [encList_append,encList_cons,encList_nil,List.length_append,
    List.length_nil,length_frame,encNat_apply] <;> omega
lemma q_state_length (s : QState) :
    (encQState s).length=
      2*(encList encFullRawGate s.1).length+1+
      (2*s.2.1.bits.length+1+(2*s.2.2.1.bits.length+1+
        (2*s.2.2.2.1.bits.length+1+(2*s.2.2.2.2.1.bits.length+1+
          (encList encNat s.2.2.2.2.2).length)))) := by
  simp only [encQState,encPair_apply,List.length_append,length_frame,encNat_apply]

def qN (input : List RawSparseInstruction) : ℕ :=
  (encList encRawSparseInstruction input).length + qPad
def qInv (input consumed : List RawSparseInstruction) (s : QState) : Prop :=
  s.1.length ≤ 2*consumed.length ∧ qWire s ∧
    (encList encFullRawGate s.1).length ≤ 64*consumed.length*(qN input+1) ∧
    (encList encNat s.2.2.2.2.2).length ≤ 64*consumed.length*(qN input+1)
lemma q_inv_init (input : List RawSparseInstruction) : qInv input [] qInit := by
  simp [qInv,qInit,qWire,encList_nil]
lemma q_inv_step (input consumed : List RawSparseInstruction)
    (s : QState) (i : RawSparseInstruction)
    (hP : consumed++[i] <+: input) (hI : qInv input consumed s) :
    qInv input (consumed++[i]) (qStep s i) := by
  rcases hI with ⟨hCount,hW,hGs,hOut⟩
  have hInput := length_le_length_encList encRawSparseInstruction input
  have hPl := hP.length_le
  simp only [List.length_append,List.length_singleton] at hPl
  have hCons : consumed.length ≤ qN input := by unfold qN; omega
  have hCN : s.1.length ≤ 2*qN input := hCount.trans (Nat.mul_le_mul_left 2 hCons)
  have hMem : i∈input := hP.subset (by simp)
  have hInstr : (encRawSparseInstruction i).length ≤ qN input :=
    (member_encoded_length_le encRawSparseInstruction input i hMem).trans (Nat.le_add_right _ _)
  have hg := q_gate_growth s i (qN input) hW hCN hInstr (Nat.le_add_left _ _)
  have ho := q_output_growth s i (qN input) hW hCN
  refine ⟨?_,q_wire s i hW,?_,?_⟩
  · have h := q_gate_count s i
    simp only [List.length_append,List.length_singleton]
    omega
  · simp only [List.length_append,List.length_singleton]
    calc
      _ ≤ (encList encFullRawGate s.1).length+64*(qN input+1) := hg
      _ ≤ 64*consumed.length*(qN input+1)+64*(qN input+1) := Nat.add_le_add_right hGs _
      _ = 64*(consumed.length+1)*(qN input+1) := by ring
  · simp only [List.length_append,List.length_singleton]
    calc
      _ ≤ (encList encNat s.2.2.2.2.2).length+64*(qN input+1) := ho
      _ ≤ 64*consumed.length*(qN input+1)+64*(qN input+1) := Nat.add_le_add_right hOut _
      _ = 64*(consumed.length+1)*(qN input+1) := by ring
lemma q_inv_bound (input consumed : List RawSparseInstruction)
    (s : QState) (hP : consumed <+: input) (hI : qInv input consumed s) :
    (encQState s).length ≤
      1024*(qPad+1)^2*((encList encRawSparseInstruction input).length+1)^2 := by
  rcases hI with ⟨hCount,hW,hGs,hOut⟩
  have hc : consumed.length ≤ qN input :=
    (hP.length_le.trans (length_le_length_encList encRawSparseInstruction input)).trans
      (Nat.le_add_right _ _)
  have hCN : s.1.length ≤ 2*qN input := hCount.trans (Nat.mul_le_mul_left 2 hc)
  have b1 := (raw_sparse_bits_length_le_self s.2.1).trans (hW.1.trans hCN)
  have b2 := (raw_sparse_bits_length_le_self s.2.2.1).trans (hW.2.1.trans hCN)
  have b3 := (raw_sparse_bits_length_le_self s.2.2.2.1).trans (hW.2.2.1.trans hCN)
  have b4 := (raw_sparse_bits_length_le_self s.2.2.2.2.1).trans (hW.2.2.2.trans hCN)
  have hScale : 64*consumed.length*(qN input+1) ≤ 64*qN input*(qN input+1) :=
    Nat.mul_le_mul_right (qN input+1) (Nat.mul_le_mul_left 64 hc)
  have g' := hGs.trans hScale
  have o' := hOut.trans hScale
  have hN : qN input+1 ≤ (qPad+1)*((encList encRawSparseInstruction input).length+1) := by
    unfold qN
    nlinarith [Nat.zero_le (qPad*(encList encRawSparseInstruction input).length)]
  have : (encQState s).length ≤ 1024*(qN input+1)^2 := by
    rw [q_state_length]
    nlinarith
  refine this.trans ?_
  rw [mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN 2)

lemma native_qStep : ComputableTidilyInPolyTime (fun q : QState × RawSparseInstruction =>
    qStep q.1 q.2) (encPair encQState encRawSparseInstruction) encQState := by
  have hs := fst encQState encRawSparseInstruction
  have hi := snd encQState encRawSparseInstruction
  have hGs := hs.fst'
  have hS := hs.snd'.fst'
  have hA := hs.snd'.snd'.fst'
  have hB := hs.snd'.snd'.snd'.fst'
  have hC := hs.snd'.snd'.snd'.snd'.fst'
  have hO := hs.snd'.snd'.snd'.snd'.snd'
  have hK := unary_to_binary.comp ((length_list encFullRawGate).comp hGs)
  have hTag := hi.fst'
  have h0 := (listAppend' hGs (const [fullRawConstant [qZero]])).prod
    (hK.prod (hA.prod (hB.prod (hC.prod hO))))
  have h1 := (listAppend' hGs
    (cons' (native_full_raw_constant.comp hi.snd'.snd'.fst') (const []))).prod
    (hS.prod (hK.prod (hB.prod (hC.prod hO))))
  have h2 := (listAppend' (listAppend' hGs
    (cons' (native_full_raw_variable.comp hi.snd'.fst') (const [])))
    (const [fullRawConstant [qOne]])).prod
    (hS.prod (hA.prod (hK.prod ((binary_add' hK (const 1)).prod hO))))
  have hMul := native_full_raw_operation.comp ((const 4).prod (hC.prod hB))
  have hSq := native_full_raw_operation.comp ((const 4).prod (hB.prod hB))
  have hBit := hi.snd'.snd'.snd'
  have hNext := hBit.cond (listAppend' hGs (cons' hMul (const []))) hGs
  have hNextC := hBit.cond hK hC
  have hNextB := unary_to_binary.comp ((length_list encFullRawGate).comp hNext)
  have h3 := (listAppend' hNext (cons' hSq (const []))).prod
    (hS.prod (hA.prod (hNextB.prod (hNextC.prod hO))))
  have hAdd := native_full_raw_operation.comp ((const 2).prod (hS.prod hA))
  have h4 := (listAppend' hGs (cons' hAdd (const []))).prod
    (hK.prod (hA.prod (hB.prod (hC.prod hO))))
  have hM2 := native_full_raw_operation.comp ((const 4).prod (hA.prod hC))
  have h5 := (listAppend' hGs (cons' hM2 (const []))).prod
    (hS.prod (hK.prod (hB.prod (hC.prod hO))))
  have h6 := hGs.prod (hS.prod (hA.prod (hB.prod (hC.prod
    (listAppend' hO (cons' hS (const [])))))))
  have h := ite_decide (decide_eq' hTag (const 0)) h0
    (ite_decide (decide_eq' hTag (const 1)) h1
      (ite_decide (decide_eq' hTag (const 2)) h2
        (ite_decide (decide_eq' hTag (const 3)) h3
          (ite_decide (decide_eq' hTag (const 4)) h4
            (ite_decide (decide_eq' hTag (const 5)) h5
              (ite_decide (decide_eq' hTag (const 6)) h6 hs))))))
  apply h.of_enc_eq
  intro q
  rfl

lemma native_qRun : ComputableTidilyInPolyTime qRun (encList encRawSparseInstruction)
    encQState := by
  have h := foldl_spec (list:=id) (init:=fun _ : List RawSparseInstruction => qInit)
    (step:=qStep) (id' (encIn:=encList encRawSparseInstruction))
    (const qInit) native_qStep qInv q_inv_init q_inv_step
    (PolyBounded.of_forall_le (1024*(qPad+1)^2) 2 (fun _ => le_rfl)) q_inv_bound
  exact h.1

lemma native_qVarInstr : ComputableTidilyInPolyTime qVarInstr
    (encPair encNat encUnary) (encList encRawSparseInstruction) := by
  have hi := unary_to_binary.comp (snd encNat encUnary)
  have he := fst encNat encUnary
  have hBits := bitsToList.comp (natBits.comp he)
  have hMapped := (map native_raw_sparse_exponent_bit).comp hBits
  have h := ite_decide (decide_eq' he (const 0)) (const ([] : List RawSparseInstruction))
    (cons' (native_raw_sparse_begin_variable.comp hi)
      (listAppend' hMapped (const [rawSparseFinishOutput])))
  apply h.of_enc_eq
  intro p
  rfl
lemma native_qTermInstr : ComputableTidilyInPolyTime qTermInstr encRawSparseTerm
    (encList encRawSparseInstruction) := by
  have hi := id' (encIn:=encRawSparseTerm)
  have hVars := (zipIdx encNat).comp hi.snd'
  have hBlocks := (map native_qVarInstr).comp hVars
  have hFlat := (flatten encRawSparseInstruction).comp hBlocks
  have h := cons' (native_raw_sparse_begin_term.comp hi.fst')
    (listAppend' hFlat (const [rawSparseFinishTerm]))
  apply h.of_enc_eq
  intro t
  simp only [qTermInstr,Function.comp_apply,List.flatMap_def]
lemma native_qOutputInstr : ComputableTidilyInPolyTime qOutputInstr (encList encRawSparseTerm)
    (encList encRawSparseInstruction) := by
  have hBlocks := map native_qTermInstr
  have hFlat := (flatten encRawSparseInstruction).comp hBlocks
  have h := cons' (const rawSparseBeginOutput)
    (listAppend' hFlat (const [((6,(0,([],false))) : RawSparseInstruction)]))
  apply h.of_enc_eq
  intro terms
  simp only [qOutputInstr,Function.comp_apply,List.flatMap_def]
lemma native_qSystemInstr : ComputableTidilyInPolyTime qSystemInstr encRawSparseSystem
    (encList encRawSparseInstruction) := by
  have h := (flatten encRawSparseInstruction).comp (map native_qOutputInstr)
  apply h.of_enc_eq
  intro S
  simp only [qSystemInstr,Function.comp_apply,List.flatMap_def]
lemma native_qCompiled : ComputableTidilyInPolyTime qCompiled
    (encPair encNat encRawSparseSystem) encFullRawCircuit := by
  have hArity := fst encNat encRawSparseSystem
  have hState := native_qRun.comp (native_qSystemInstr.comp (snd encNat encRawSparseSystem))
  exact hArity.prod (hState.fst'.prod hState.snd'.snd'.snd'.snd'.snd')

/-! ### parsing any system input -/

def qData (w : Word) : FullRawCircuit :=
  let rest := coefficientPresentationRest (w.drop 1)
  if w.headD false then qCompiled ((decodeRawSparseSystem rest).getD ((0,[]),[])).1
  else ((qCircuit rest).getD ((0,([],[])),[])).1

lemma native_qData : ComputableTidilyInPolyTime qData encBits encFullRawCircuit := by
  have hi := id' (encIn:=encBits)
  have hWord := bitsDropWithInput hi (const (1 : ℕ))
  have hRest := native_coefficient_presentation_rest.comp hWord
  have hSparse := native_qCompiled.comp
    (optionGetDWithInput (native_decode_raw_sparse_system.comp hRest)
      (const (((0,[]),[]) : (ℕ × RawSparseSystem) × Word))).fst'
  have hCircuit := (optionGetDWithInput (native_qCircuit.comp hRest)
    (const (((0,([],[])),[]) : FullRawCircuit × Word))).fst'
  have hHead := (headD (encA:=encBool) (encL:=encBits) false)
  exact hHead.cond hSparse hCircuit

def qPrefix (w : Word) : Word := coefficientPresentationPrefix (w.drop 1)

lemma native_qPrefix : ComputableTidilyInPolyTime qPrefix encBits encBits :=
  native_coefficient_presentation_prefix.comp
    (bitsDropWithInput (id' (encIn:=encBits)) (const (1 : ℕ)))

lemma qData_prefix (I : SystemInput) :
    qData I.encode = (toCirc I).fullRaw ∧ qPrefix I.encode = I.presentation.encode := by
  obtain ⟨P,n,r⟩ := I
  cases r with
  | circuit C =>
    have h1 : (SystemInput.encode ⟨P,n,.circuit C⟩).drop 1 = P.encode++C.encode := rfl
    have h2 : (SystemInput.encode ⟨P,n,.circuit C⟩).headD false = false := rfl
    refine ⟨?_,?_⟩
    · unfold qData
      rw [h1,h2,coefficient_presentation_rest_code]
      have := qCircuit_code C []
      rw [List.append_nil] at this
      simp only [Bool.false_eq_true,if_false,this]
      rfl
    · unfold qPrefix
      rw [h1,coefficient_presentation_prefix_code]
  | sparse S =>
    have h1 : (SystemInput.encode ⟨P,n,.sparse S⟩).drop 1 = P.encode++encodeSparse S := rfl
    have h2 : (SystemInput.encode ⟨P,n,.sparse S⟩).headD false = true := rfl
    refine ⟨?_,?_⟩
    · unfold qData
      rw [h1,h2,coefficient_presentation_rest_code]
      have := decode_raw_sparse_system_code S []
      rw [List.append_nil] at this
      simp only [if_true,this]
      exact qCompiled_typed S
    · unfold qPrefix
      rw [h1,coefficient_presentation_prefix_code]

/-! ### the two transformations -/

def qFreshData (D : FullRawCircuit) : FullRawCircuit :=
  (D.1+1, (D.2.1 ++ [fullRawVariable D.1] ++
      D.2.2.map (fun i => fullRawOperation 4 (D.2.1.length,i)),
    D.2.1.length :: (List.range D.2.2.length).map (fun i => D.2.1.length+1+i)))

lemma fullRaw_extend {n : ℕ} (g : ArithmeticGate n) :
    (extendGate g).fullRaw = g.fullRaw := by cases g <;> rfl

lemma qFreshData_typed {n : ℕ} (C : ArithmeticCircuit n) :
    qFreshData C.fullRaw = (freshCircuit C).fullRaw := by
  simp only [qFreshData,ArithmeticCircuit.fullRaw,freshCircuit,List.map_append,List.map_map,
    List.length_map,List.map_cons,List.map_nil]
  have : (ArithmeticGate.fullRaw ∘ extendGate : ArithmeticGate n → FullRawGate) =
      ArithmeticGate.fullRaw := funext fullRaw_extend
  rw [this]
  rfl

def qWords (w : Word) (D : FullRawCircuit) : Word := [false]++qPrefix w++fullRawCircuitWord D

lemma native_qWords {T : Word → FullRawCircuit}
    (hT : ComputableTidilyInPolyTime T encBits encFullRawCircuit) :
    ComputableTidilyInPolyTime (fun w => qWords w (T w)) encBits encBits :=
  bitsAppend (bitsAppend (const [false]) native_qPrefix) (native_full_raw_circuit_word.comp hT)

lemma qWords_typed (I : SystemInput) {m : ℕ} (C : ArithmeticCircuit m) :
    qWords I.encode C.fullRaw = (circInput I.presentation C).encode := by
  unfold qWords
  rw [(qData_prefix I).2,full_raw_circuit_word_typed]
  rfl

lemma native_qFreshData : ComputableTidilyInPolyTime qFreshData encFullRawCircuit
    encFullRawCircuit := by
  have hi := id' (encIn:=encFullRawCircuit)
  have hn := hi.fst'
  have hgs := hi.snd'.fst'
  have hout := hi.snd'.snd'
  have hGu := (length_list encFullRawGate).comp hgs
  have hG := unary_to_binary.comp hGu
  have hVar := native_full_raw_variable.comp hn
  have hMul : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => fullRawOperation 4 (p.1,p.2))
      (encPair encNat encNat) encFullRawGate :=
    native_full_raw_operation.comp ((const 4).prod
      ((fst encNat encNat).prod (snd encNat encNat)))
  have hMuls := mapWith hMul hG hout
  have hIdx : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => p.1+1+p.2)
      (encPair encNat encUnary) encNat :=
    binary_add' (binary_add' (fst encNat encUnary) (const 1))
      (unary_to_binary.comp (snd encNat encUnary))
  have hRange := range.comp ((length_list encNat).comp hout)
  have hOuts := mapWith hIdx hG hRange
  have h := (binary_add' hn (const 1)).prod
    ((listAppend' (listAppend' hgs (cons' hVar (const []))) hMuls).prod (cons' hG hOuts))
  apply h.of_enc_eq
  intro D
  rfl

def qFreshWord (w : Word) : Word := qWords w (qFreshData (qData w))

lemma native_qFreshWord : ComputableTidilyInPolyTime qFreshWord encBits encBits :=
  native_qWords (native_qFreshData.comp native_qData)

lemma qFreshWord_correct (I : SystemInput) : qFreshWord I.encode = (freshInput I).encode := by
  unfold qFreshWord
  rw [(qData_prefix I).1,qFreshData_typed,qWords_typed,freshInput_eq]

/-! #### the powering circuit -/

def qChainGate (p : (ℕ × ℕ) × ℕ) : FullRawGate :=
  fullRawOperation 4 (if p.2 = 0 then p.1.1 else p.1.2+p.2-1,
    if p.2 = 0 then p.1.1 else p.1.2+p.2-1)

/-- `p = ((z, (B, ticks)), (o, j))` -/
def qBlock (p : (ℕ × (ℕ × List ℕ)) × (ℕ × ℕ)) : List FullRawGate :=
  let z := p.1.1
  let k := p.1.2.2.length
  let B := p.1.2.1 + p.2.2 * (k+1)
  (List.range k).map (fun t => qChainGate ((p.2.1,B),t)) ++ [fullRawOperation 4 (z,B+k-1)]

def qTicks (D : FullRawCircuit) : List ℕ :=
  ((List.range (D.2.2.length+1)).map (fun _ => List.range (D.2.1.length+2))).flatten

def qPowData (D : FullRawCircuit) : FullRawCircuit :=
  let G := D.2.1.length
  let o0 := D.2.2.headD 0
  let os := D.2.2.tail
  let ticks := qTicks D
  let k := ticks.length
  let E := G+2+os.length*(k+1)
  (D.1+1, (D.2.1 ++ [fullRawVariable D.1] ++ [fullRawConstant [qOne]] ++
      (os.zipIdx.map (fun q => qBlock ((G,(G+2,ticks)),q))).flatten ++
      [fullRawOperation 4 (G,o0), fullRawOperation 3 (G+1,E)],
    (List.range os.length).map (fun j => G+2+j*(k+1)+k) ++ [G, E+1]))

lemma qTicks_length {n : ℕ} (C : ArithmeticCircuit n) :
    (qTicks C.fullRaw).length = powK C := by
  simp only [qTicks,ArithmeticCircuit.fullRaw,List.length_flatten,List.map_const',
    List.map_replicate,List.sum_replicate,List.length_range,smul_eq_mul,List.length_map,powK]
  ring

lemma qChain_typed {n : ℕ} (o B k : ℕ) :
    (chain (n:=n) o B k).map ArithmeticGate.fullRaw =
      (List.range k).map (fun t => qChainGate ((o,B),t)) := by
  unfold chain
  rw [List.map_map]
  rfl

lemma qBlocks_typed {n : ℕ} (z B : ℕ) (ticks os : List ℕ) (s : ℕ) :
    (blocks (n:=n) z ticks.length (B + s*(ticks.length+1)) os).map ArithmeticGate.fullRaw =
      ((os.zipIdx s).map (fun q => qBlock ((z,(B,ticks)),q))).flatten := by
  induction os generalizing s with
  | nil => rfl
  | cons o os ih =>
    rw [blocks,List.map_append,List.zipIdx_cons,List.map_cons,List.flatten_cons]
    congr 1
    · unfold block
      rw [List.map_append,qChain_typed]
      rfl
    · have : B + s*(ticks.length+1) + (ticks.length+1) = B + (s+1)*(ticks.length+1) := by ring
      rw [this]
      exact ih (s+1)

lemma qPowData_typed {n : ℕ} (C : ArithmeticCircuit n) :
    qPowData C.fullRaw = (powCircuit C (powK C)).fullRaw := by
  have hk := qTicks_length C
  have hb := qBlocks_typed (n:=n) C.gates.length (C.gates.length+2) (qTicks C.fullRaw)
    C.outputs.tail 0
  simp only [zero_mul,add_zero,hk] at hb
  have hE : C.fullRaw.2.2 = C.outputs := rfl
  have hG : C.fullRaw.2.1.length = C.gates.length := by simp [ArithmeticCircuit.fullRaw]
  have hgs : C.fullRaw.2.1 = C.gates.map ArithmeticGate.fullRaw := rfl
  have hn : C.fullRaw.1 = n := rfl
  have hfun : (ArithmeticGate.fullRaw ∘ extendGate : ArithmeticGate n → FullRawGate) =
      ArithmeticGate.fullRaw := funext fullRaw_extend
  unfold qPowData
  simp only [hE,hG,hk,hn,← hb]
  rw [hgs]
  unfold ArithmeticCircuit.fullRaw powCircuit blockOuts
  simp only [List.map_append,List.map_map,hfun,List.map_cons,List.map_nil]
  rfl

def qPowWord (w : Word) : Word := qWords w (qPowData (qData w))

lemma native_qChainGate : ComputableTidilyInPolyTime qChainGate
    (encPair (encPair encNat encNat) encUnary) encFullRawGate := by
  have hp := fst (encPair encNat encNat) encUnary
  have ht := unary_to_binary.comp (snd (encPair encNat encNat) encUnary)
  have hw := ite_decide (decide_eq' ht (const 0)) hp.fst'
    (binary_sub' (binary_add' hp.snd' ht) (const 1))
  have h := native_full_raw_operation.comp ((const 4).prod (hw.prod hw))
  apply h.of_enc_eq
  intro p
  rfl

lemma native_qBlock : ComputableTidilyInPolyTime qBlock
    (encPair (encPair encNat (encPair encNat (encList encNat))) (encPair encNat encUnary))
    (encList encFullRawGate) := by
  have hp := fst (encPair encNat (encPair encNat (encList encNat))) (encPair encNat encUnary)
  have hq := snd (encPair encNat (encPair encNat (encList encNat))) (encPair encNat encUnary)
  have hz := hp.fst'
  have hku := (length_list encNat).comp hp.snd'.snd'
  have hk := unary_to_binary.comp hku
  have hB := binary_add' hp.snd'.fst'
    (binary_mul' (unary_to_binary.comp hq.snd') (binary_add' hk (const 1)))
  have hRange := range.comp hku
  have hChain := mapWith native_qChainGate (hq.fst'.prod hB) hRange
  have hLast := native_full_raw_operation.comp ((const 4).prod
    (hz.prod (binary_sub' (binary_add' hB hk) (const 1))))
  have h := listAppend' hChain (cons' hLast (const []))
  apply h.of_enc_eq
  intro p
  rfl

lemma native_qTicks : ComputableTidilyInPolyTime qTicks encFullRawCircuit (encList encNat) := by
  have hi := id' (encIn:=encFullRawCircuit)
  have hG := (length_list encFullRawGate).comp hi.snd'.fst'
  have hO := (length_list encNat).comp hi.snd'.snd'
  have hInner : ComputableTidilyInPolyTime (fun D : FullRawCircuit => List.range (D.2.1.length+2))
      encFullRawCircuit (encList encNat) := by
    have h2 := unary_add.comp (hG.prod (const 2))
    exact (map unary_to_binary).comp (range.comp h2) |>.of_enc_eq (fun D => by
      simp [Function.comp_def])
  have hOuter := range.comp (unary_add.comp (hO.prod (const 1)))
  have hMapped := mapWith (hInner.comp (fst encFullRawCircuit encUnary)) hi hOuter
  have h := (flatten encNat).comp hMapped
  apply h.of_enc_eq
  intro D
  rfl

lemma native_qPowData : ComputableTidilyInPolyTime qPowData encFullRawCircuit
    encFullRawCircuit := by
  have hi := id' (encIn:=encFullRawCircuit)
  have hn := hi.fst'
  have hgs := hi.snd'.fst'
  have hout := hi.snd'.snd'
  have hG := unary_to_binary.comp ((length_list encFullRawGate).comp hgs)
  have ho0 := headD (encA:=encNat) (encL:=encList encNat) 0 |>.comp hout
  have hos := (tail (encA:=encNat) (encL:=encList encNat)).comp hout
  have hticks := native_qTicks
  have hk := unary_to_binary.comp ((length_list encNat).comp hticks)
  have hosl := (length_list encNat).comp hos
  have hG2 := binary_add' hG (const 2)
  have hE := binary_add' hG2 (binary_mul' (unary_to_binary.comp hosl) (binary_add' hk (const 1)))
  have hBlocks := (flatten encFullRawGate).comp
    (mapWith native_qBlock (hG.prod (hG2.prod hticks)) ((zipIdx encNat).comp hos))
  have hVar := native_full_raw_variable.comp hn
  have hLast1 := native_full_raw_operation.comp ((const 4).prod (hG.prod ho0))
  have hLast2 := native_full_raw_operation.comp ((const 3).prod
    ((binary_add' hG (const 1)).prod hE))
  have hGates := listAppend' (listAppend' (listAppend' (listAppend' hgs (cons' hVar (const [])))
    (const [fullRawConstant [qOne]])) hBlocks) (cons' hLast1 (cons' hLast2 (const [])))
  have hOutFn : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1+p.2*(p.1.2+1)+p.1.2)
      (encPair (encPair encNat encNat) encUnary) encNat := by
    have hp := fst (encPair encNat encNat) encUnary
    have hj := unary_to_binary.comp (snd (encPair encNat encNat) encUnary)
    exact binary_add' (binary_add' hp.fst' (binary_mul' hj (binary_add' hp.snd' (const 1)))) hp.snd'
  have hOuts := mapWith hOutFn (hG2.prod hk) (range.comp hosl)
  have hAll := listAppend' hOuts (cons' hG (cons' (binary_add' hE (const 1)) (const [])))
  have h := (binary_add' hn (const 1)).prod (hGates.prod hAll)
  apply h.of_enc_eq
  intro D
  rfl

lemma native_qPowWord : ComputableTidilyInPolyTime qPowWord encBits encBits :=
  native_qWords (native_qPowData.comp native_qData)

lemma qPowWord_correct (I : SystemInput) : qPowWord I.encode = (powInput I).encode := by
  unfold qPowWord powInput
  rw [(qData_prefix I).1,qPowData_typed,qWords_typed]

end APSCounting893.Main
end

section
set_option autoImplicit false

namespace APSCounting893.Main.Supplement

open APSCounting893.Main APSCounting893.Main.Supplement.Dev.Circ

theorem chk_nonaps_equivalent_integrality :
    PolynomialManyOne SystemInput.Valid (fun I => ¬ I.APS)
      SystemInput.ValidIntegral SystemInput.Integral ∧
    PolynomialManyOne SystemInput.ValidIntegral SystemInput.Integral
      SystemInput.Valid (fun I => ¬ I.APS) ∧
    PoweredAlgebraicReduction ∧
    (∀ (K : Type) [Field K] [IsAlgClosed K] (n m : ℕ)
      (F : PolynomialMap K n m),
      (¬ AlgebraicAPS F) ↔ IntegralOverGenerators (scaledGenerators F) (freshVariable n)) := by
  refine ⟨⟨qFreshWord, APSCounting893.Main.native_polynomial_simulation.1 _
      native_qFreshWord.computableInPolyTime _, ?_⟩,
    ⟨qPowWord, APSCounting893.Main.native_polynomial_simulation.1 _
      native_qPowWord.computableInPolyTime _, ?_⟩, ?_, ?_⟩
  · intro I hI
    obtain ⟨hv, h⟩ := fresh_correct I hI
    refine ⟨freshInput I, hv, rfl, qFreshWord_correct I, ?_⟩
    change ¬ I.APS ↔ _
    rw [h, not_not]
  · intro I hI
    obtain ⟨hv, h⟩ := pow_correct I hI
    exact ⟨powInput I, hv, rfl, qPowWord_correct I, h⟩
  · intro K _ _ n m F f
    by_cases hi : IntegralOverGenerators F f
    · obtain ⟨Q, hQ⟩ := Dev.Cert.cert_of_integral F f hi
      refine ⟨Q.totalDegree + 1, Nat.succ_pos _, fun M hM => iff_of_true hi fun haps => ?_⟩
      obtain ⟨H, hH, h0⟩ := Dev.Powered.annihilator_of_cert F f M Q hQ (by omega)
      exact h0 ((Dev.Powered.aps_iff _).1 haps H hH)
    · refine ⟨1, Nat.one_pos, fun M _ => ⟨fun h => absurd h hi, fun h => ?_⟩⟩
      rw [Dev.Powered.aps_iff] at h
      push Not at h
      obtain ⟨H, hH, h0⟩ := h
      exact Dev.Powered.integral_of_annihilator F f M H hH h0
  · intro K _ _ n m F
    rw [aps_iff_not_integral, not_not]

end APSCounting893.Main.Supplement
end

theorem solution : type_of% @APSCounting893.Main.Supplement.chk_nonaps_equivalent_integrality := @APSCounting893.Main.Supplement.chk_nonaps_equivalent_integrality
