-- Prove2me | solution 1 for APSCounting893.Main.Supplement.integral_iff_global_certificate
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T09:35:10.540348+00:00
-- url     : https://prove2.me/submissions/d771bc62-9aaa-4eba-85cf-c708cef7a0c4

import Definitions.hex_cc.hex_01.Def_APSCounting893_Main_Supplement_Certificates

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

theorem integral_iff_cert (F : PolynomialMap K n m) (f : Polynomials K n) :
    IntegralOverGenerators F f ↔ ∃ Q : Certificate K m, GlobalCertificate F f Q :=
  ⟨cert_of_integral F f, fun ⟨Q, hQ⟩ => integral_of_cert F f Q hQ⟩

end APSCounting893.Main.Supplement.Dev.Cert

namespace APSCounting893.Main.Supplement

theorem chk_integral_iff_global_certificate (n m : ℕ) (F : PolynomialMap ℂ n m)
    (f : Polynomials ℂ n) :
    IntegralOverGenerators F f ↔ ∃ Q : Certificate ℂ m, GlobalCertificate F f Q :=
  Dev.Cert.integral_iff_cert F f

end APSCounting893.Main.Supplement
end

theorem solution : type_of% @APSCounting893.Main.Supplement.chk_integral_iff_global_certificate := @APSCounting893.Main.Supplement.chk_integral_iff_global_certificate
