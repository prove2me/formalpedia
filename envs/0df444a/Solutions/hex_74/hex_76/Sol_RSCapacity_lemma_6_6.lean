-- Prove2me | solution 1 for RSCapacity.lemma_6_6
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:32:25.224163+00:00
-- url     : https://prove2.me/submissions/5e82cdcf-02fe-4086-aad0-2396e7f45068

import Mathlib
import Definitions.hex_3d.hex_8a.Def_RSCapacity_JetCoefficients

set_option autoImplicit false

open MvPolynomial

namespace RSCapSol

/-- Taylor expansion to first order along a square-zero element. -/
lemma taylor_sq_zero {F : Type*} [Field F] {σ : Type*} [DecidableEq σ] {S : Type*} [CommRing S]
    [Algebra F S] (g : σ → S) (s : σ) (ε : S) (hε : ε * ε = 0) (Q : MvPolynomial σ F) :
    aeval (Function.update g s (g s + ε)) Q = aeval g Q + ε * aeval g (pderiv s Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]; ring
  | mul_X p n hp =>
    by_cases hn : n = s
    · subst hn
      simp only [map_mul, aeval_X, hp, Function.update_self, Derivation.leibniz, pderiv_X_self,
        smul_eq_mul, map_add, map_one]
      linear_combination (aeval g (pderiv n p)) * hε
    · have h1 : pderiv s (X n : MvPolynomial σ F) = 0 := by
        rw [pderiv_X]; simp [hn]
      simp only [map_mul, aeval_X, hp, Function.update_of_ne hn, Derivation.leibniz, h1,
        smul_eq_mul, map_add, mul_zero, map_zero, zero_add]
      ring

lemma pderiv_mem_supported {F : Type*} [Field F] {σ : Type*} [DecidableEq σ] (T : Set σ) (i : σ)
    (Q : MvPolynomial σ F) (hQ : Q ∈ supported F T) : pderiv i Q ∈ supported F T := by
  rw [supported_eq_range_rename] at hQ
  obtain ⟨Q0, rfl⟩ := hQ
  induction Q0 using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact add_mem hp hq
  | mul_X p n hp =>
    have hpm : (rename ((↑) : T → σ)) p ∈ supported F T := by
      rw [supported_eq_range_rename]; exact ⟨p, rfl⟩
    have hX : (X (n : σ) : MvPolynomial σ F) ∈ supported F T := X_mem_supported.2 n.2
    have hdX : pderiv i (X (n : σ) : MvPolynomial σ F) ∈ supported F T := by
      rw [pderiv_X]
      by_cases h : (n : σ) = i
      · simp [h]
      · simp [h]
    have : (rename ((↑) : T → σ)) (p * X n) = (rename ((↑) : T → σ)) p * X (n : σ) := by
      simp
    change pderiv i ((rename ((↑) : T → σ)) (p * X n)) ∈ supported F T
    rw [this, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hpm hdX) (mul_mem hX hp)

lemma aeval_congr_vars {F : Type*} [Field F] {σ : Type*} {S : Type*} [CommRing S]
    [Algebra F S] (f g : σ → S) (Q : MvPolynomial σ F) (h : ∀ i ∈ Q.vars, f i = g i) :
    aeval f Q = aeval g Q := by
  have := eval₂Hom_congr' (f₁ := algebraMap F S) (f₂ := algebraMap F S) (g₁ := f) (g₂ := g)
    (p₁ := Q) (p₂ := Q) rfl (fun i hi _ => h i hi) rfl
  exact this

lemma aeval_mem_subalg {F : Type*} [Field F] {σ : Type*} {B : Type*} [CommRing B]
    [Algebra F B] (S : Subalgebra F B) (f : σ → B) (hf : ∀ i, f i ∈ S) (p : MvPolynomial σ F) :
    aeval f p ∈ S := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using S.algebraMap_mem a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p n hp => simpa using mul_mem hp (hf n)

/-- Polynomials in `U` all of whose coefficients lie in a subalgebra. -/
def coeffSub {F : Type*} [Field F] {R : Type*} [CommRing R] [Algebra F R] (A : Subalgebra F R) :
    Subalgebra F (Polynomial R) where
  carrier := {p | ∀ n, p.coeff n ∈ A}
  mul_mem' := by
    intro a b ha hb n
    rw [Polynomial.coeff_mul]
    exact Subalgebra.sum_mem _ (fun x _ => mul_mem (ha _) (hb _))
  add_mem' := by
    intro a b ha hb n
    rw [Polynomial.coeff_add]
    exact add_mem (ha _) (hb _)
  algebraMap_mem' := by
    intro r n
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C]
    split_ifs
    · exact A.algebraMap_mem r
    · exact zero_mem _

lemma mem_coeffSub {F : Type*} [Field F] {R : Type*} [CommRing R] [Algebra F R]
    (A : Subalgebra F R) (p : Polynomial R) : p ∈ coeffSub A ↔ ∀ n, p.coeff n ∈ A := Iff.rfl

/-- The truncated substitution: only `c_l` with `l < n0` are kept. -/
noncomputable def baseMap {F : Type*} [Field F] (r d : ℕ) (α : F) (n0 : ℕ) :
    Fin (r + 3) → Polynomial (MvPolynomial (Fin (d + 2)) F) :=
  fun i =>
    if (i : ℕ) = 0 then Polynomial.C (X 0)
    else if (i : ℕ) = 1 then Polynomial.C (C α) + Polynomial.X
    else ∑ l ∈ Finset.range (d + 1),
      if l < n0 then
        (if (i : ℕ) - 2 ≤ l then
          Polynomial.C (C ((l.choose ((i : ℕ) - 2) : ℕ) : F) * RSCapacity.cVar d l) *
            Polynomial.X ^ (l - ((i : ℕ) - 2))
        else 0)
      else 0

end RSCapSol

open RSCapSol RSCapacity

theorem solution {F : Type*} [Field F] [IsAlgClosed F] (r d : ℕ) (hd : d < ringChar F)
    (Q : MvPolynomial (Fin (r + 3)) F) (s : Fin (r + 1)) (hs : 0 < Q.degreeOf (yVar3 s))
    (hs' : ∀ j : Fin (r + 1), s < j → Q.degreeOf (yVar3 j) = 0) (α : F) (t : ℕ) (ht : 1 ≤ t)
    (htd : (s : ℕ) + t ≤ d) :
    (∃ G : MvPolynomial (Fin (d + 2)) F, (∀ v ∈ G.vars, (v : ℕ) ≤ (s : ℕ) + t) ∧
      jetCoeff r d α Q t =
        C ((((s : ℕ) + t).choose s : ℕ) : F) * Halpha r d α s Q * cVar d ((s : ℕ) + t) + G) ∧
    ((((s : ℕ) + t).choose s : ℕ) : F) ≠ 0 := by
  classical
  refine ⟨?_, ?_⟩
  swap
  · -- the binomial coefficient is nonzero
    have hp0 : ringChar F ≠ 0 := by omega
    haveI : CharP F (ringChar F) := ringChar.charP F
    have hpr : (ringChar F).Prime := by
      rcases CharP.char_is_prime_or_zero F (ringChar F) with h | h
      · exact h
      · exact absurd h hp0
    rw [Ne, CharP.cast_eq_zero_iff F (ringChar F)]
    intro hdvd
    have h2 : ringChar F ∣ ((s : ℕ) + t).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (s : ℕ) t)
      rw [← this]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hdvd _) _
    have := (Nat.Prime.dvd_factorial hpr).1 h2
    omega
  set n0 : ℕ := (s : ℕ) + t with hn0
  set R := MvPolynomial (Fin (d + 2)) F with hR
  set κ : F := ((n0.choose s : ℕ) : F) with hκ
  -- variables of Q
  have hvars : ∀ i ∈ Q.vars, (i : ℕ) ≤ (s : ℕ) + 2 := by
    intro i hi
    by_contra hcon
    push_neg at hcon
    have hi3 : (i : ℕ) < r + 3 := i.2
    have := hs' ⟨(i : ℕ) - 2, by omega⟩ (by rw [Fin.lt_def]; simp; omega)
    rw [mem_vars_iff_degreeOf_ne_zero] at hi
    apply hi
    convert this using 2
    ext
    simp [yVar3]
    omega
  have hQsup : Q ∈ supported F {i : Fin (r + 3) | (i : ℕ) ≤ (s : ℕ) + 2} := by
    rw [mem_supported]; intro i hi; exact hvars i (by simpa using hi)
  have hdvars : ∀ i ∈ (pderiv (yVar3 s) Q).vars, (i : ℕ) ≤ (s : ℕ) + 2 := by
    have := pderiv_mem_supported _ (yVar3 s) Q hQsup
    rw [mem_supported] at this
    intro i hi; exact this (by simpa using hi)
  -- the quotient ring
  let I : Ideal (Polynomial R) := Ideal.span {(Polynomial.X : Polynomial R) ^ (t + 1)}
  let mk : Polynomial R →ₐ[F] (Polynomial R ⧸ I) := Ideal.Quotient.mkₐ F I
  let E : Polynomial R := Polynomial.C (C κ * cVar d n0) * Polynomial.X ^ t
  have hEE : mk E * mk E = 0 := by
    rw [← map_mul]
    show Ideal.Quotient.mk I (E * E) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    refine ⟨Polynomial.C (C κ * cVar d n0) * Polynomial.C (C κ * cVar d n0) *
      Polynomial.X ^ (t - 1), ?_⟩
    have : t + t = (t + 1) + (t - 1) := by omega
    show Polynomial.C (C κ * cVar d n0) * Polynomial.X ^ t *
      (Polynomial.C (C κ * cVar d n0) * Polynomial.X ^ t) = _
    have h2 : (Polynomial.X : Polynomial R) ^ t * Polynomial.X ^ t =
        Polynomial.X ^ (t + 1) * Polynomial.X ^ (t - 1) := by
      rw [← pow_add, ← pow_add, this]
    linear_combination (Polynomial.C (C κ * cVar d n0) * Polynomial.C (C κ * cVar d n0)) * h2
  -- congruence of the substitutions
  have hcong : ∀ i : Fin (r + 3), (i : ℕ) ≤ (s : ℕ) + 2 →
      mk (jetSubstMap r d α i) =
        Function.update (fun j => mk (baseMap r d α n0 j)) (yVar3 s)
          (mk (baseMap r d α n0 (yVar3 s)) + mk E) i := by
    intro i hi
    by_cases h0 : (i : ℕ) = 0
    · have hne : i ≠ yVar3 s := by
        intro h; rw [h] at h0; simp [yVar3] at h0
      rw [Function.update_of_ne hne]
      simp [jetSubstMap, baseMap, h0]
    by_cases h1 : (i : ℕ) = 1
    · have hne : i ≠ yVar3 s := by
        intro h; rw [h] at h1; simp [yVar3] at h1
      rw [Function.update_of_ne hne]
      simp [jetSubstMap, baseMap, h1]
    -- general decomposition
    have hdec : jetSubstMap r d α i - baseMap r d α n0 i -
        (if (i : ℕ) = (s : ℕ) + 2 then E else 0) ∈ I := by
      have e1 : jetSubstMap r d α i = jetHasse d ((i : ℕ) - 2) := by
        simp [jetSubstMap, h0, h1]
      have e2 : baseMap r d α n0 i = ∑ l ∈ Finset.range (d + 1),
          if l < n0 then
            (if (i : ℕ) - 2 ≤ l then
              Polynomial.C (C ((l.choose ((i : ℕ) - 2) : ℕ) : F) * RSCapacity.cVar d l) *
                Polynomial.X ^ (l - ((i : ℕ) - 2))
            else 0)
          else 0 := by
        simp [baseMap, h0, h1]
      have e3 : (if (i : ℕ) = (s : ℕ) + 2 then E else 0) = ∑ l ∈ Finset.range (d + 1),
          if l = n0 then (if (i : ℕ) = (s : ℕ) + 2 then E else 0) else 0 := by
        rw [Finset.sum_ite_eq' (Finset.range (d + 1)) n0]
        simp [Nat.lt_succ_of_le htd]
      rw [e1, e2, e3, jetHasse, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Ideal.sum_mem _ (fun l _ => ?_)
      have hmemI : ∀ (a : R) (k : ℕ), t + 1 ≤ k →
          Polynomial.C a * (Polynomial.X : Polynomial R) ^ k ∈ I := by
        intro a k hk
        refine Ideal.mul_mem_left _ _ ?_
        rw [Ideal.mem_span_singleton]
        exact pow_dvd_pow _ hk
      rcases lt_trichotomy l n0 with hl | hl | hl
      · have hne : l ≠ n0 := by omega
        simp [hl, hne]
      · subst hl
        by_cases hi2 : (i : ℕ) = (s : ℕ) + 2
        · have hsub : (i : ℕ) - 2 = (s : ℕ) := by omega
          have hle : (s : ℕ) ≤ n0 := by omega
          have ht' : n0 - (s : ℕ) = t := by omega
          simp [hi2, hle, ht', E, hκ]
        · have hle : (i : ℕ) - 2 ≤ n0 := by omega
          simp only [hle, if_true, lt_irrefl, if_false, hi2, sub_zero]
          exact hmemI _ _ (by omega)
      · have hnl : ¬ l < n0 := by omega
        have hne : l ≠ n0 := by omega
        have hle : (i : ℕ) - 2 ≤ l := by omega
        simp only [hle, if_true, hnl, if_false, hne, sub_zero]
        exact hmemI _ _ (by omega)
    have hq : mk (jetSubstMap r d α i) = mk (baseMap r d α n0 i) +
        mk (if (i : ℕ) = (s : ℕ) + 2 then E else 0) := by
      rw [← map_add]
      show Ideal.Quotient.mk I _ = Ideal.Quotient.mk I _
      rw [Ideal.Quotient.eq]
      convert hdec using 1
      ring
    rw [hq]
    by_cases hi2 : (i : ℕ) = (s : ℕ) + 2
    · have : i = yVar3 s := by ext; simp [yVar3, hi2]
      subst this
      simp [hi2]
    · have hne : i ≠ yVar3 s := by
        intro h; apply hi2; rw [h]; simp [yVar3]
      rw [Function.update_of_ne hne]
      simp [hi2]
  -- Taylor expansion in the quotient
  have hT : mk (aeval (jetSubstMap r d α) Q) =
      mk (aeval (baseMap r d α n0) Q) +
        mk E * mk (aeval (baseMap r d α n0) (pderiv (yVar3 s) Q)) := by
    have c1 : mk (aeval (jetSubstMap r d α) Q) = aeval (fun i => mk (jetSubstMap r d α i)) Q := by
      rw [← comp_aeval]; rfl
    have c2 : ∀ P : MvPolynomial (Fin (r + 3)) F,
        mk (aeval (baseMap r d α n0) P) = aeval (fun i => mk (baseMap r d α n0 i)) P := by
      intro P; rw [← comp_aeval]; rfl
    rw [c1, c2, c2, aeval_congr_vars _ _ Q (fun i hi => hcong i (hvars i hi))]
    exact taylor_sq_zero _ _ _ hEE Q
  have hmemI : aeval (jetSubstMap r d α) Q - (aeval (baseMap r d α n0) Q +
      E * aeval (baseMap r d α n0) (pderiv (yVar3 s) Q)) ∈ I := by
    rw [← Ideal.Quotient.eq]
    have : mk (aeval (jetSubstMap r d α) Q) = mk (aeval (baseMap r d α n0) Q +
      E * aeval (baseMap r d α n0) (pderiv (yVar3 s) Q)) := by
      rw [map_add, map_mul, hT]
    exact this
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 hmemI
  have hcoef : jetCoeff r d α Q t = (aeval (baseMap r d α n0) Q).coeff t +
      (C κ * cVar d n0) * (aeval (baseMap r d α n0) (pderiv (yVar3 s) Q)).coeff 0 := by
    have h1 : aeval (jetSubstMap r d α) Q = aeval (baseMap r d α n0) Q +
      E * aeval (baseMap r d α n0) (pderiv (yVar3 s) Q) + Polynomial.X ^ (t + 1) * w := by
      rw [← hw]; ring
    unfold jetCoeff
    rw [h1, Polynomial.coeff_add, Polynomial.coeff_add]
    have h2 : (Polynomial.X ^ (t + 1) * w : Polynomial R).coeff t = 0 := by
      rw [Polynomial.coeff_X_pow_mul']; simp
    have h3 : (E * aeval (baseMap r d α n0) (pderiv (yVar3 s) Q)).coeff t =
        (C κ * cVar d n0) * (aeval (baseMap r d α n0) (pderiv (yVar3 s) Q)).coeff 0 := by
      show (Polynomial.C (C κ * cVar d n0) * Polynomial.X ^ t *
        aeval (baseMap r d α n0) (pderiv (yVar3 s) Q)).coeff t = _
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      simp
    rw [h2, h3, add_zero]
  -- constant coefficient equals Halpha
  have hH : (aeval (baseMap r d α n0) (pderiv (yVar3 s) Q)).coeff 0 = Halpha r d α s Q := by
    let ev : Polynomial R →ₐ[F] R := (Polynomial.aeval (0 : R)).restrictScalars F
    have hev : ∀ p : Polynomial R, ev p = p.coeff 0 := by
      intro p
      show Polynomial.aeval (0 : R) p = _
      rw [Polynomial.coeff_zero_eq_aeval_zero]
    rw [← hev]
    have c1 : ev (aeval (baseMap r d α n0) (pderiv (yVar3 s) Q)) =
        aeval (fun i => ev (baseMap r d α n0 i)) (pderiv (yVar3 s) Q) := by
      rw [← comp_aeval]; rfl
    rw [c1]
    unfold Halpha
    apply aeval_congr_vars
    intro i hi
    have hi' := hdvars i hi
    rw [hev]
    by_cases h0 : (i : ℕ) = 0
    · simp [baseMap, h0]
    by_cases h1 : (i : ℕ) = 1
    · simp [baseMap, h0, h1]
    simp only [baseMap, h0, h1, if_false]
    rw [Polynomial.finsetSum_coeff]
    have hid : (i : ℕ) - 2 ≤ d := by omega
    rw [Finset.sum_eq_single ((i : ℕ) - 2)]
    · have : (i : ℕ) - 2 < n0 := by omega
      simp [this]
    · intro l _ hl
      by_cases hl1 : l < n0
      · by_cases hl2 : (i : ℕ) - 2 ≤ l
        · have : l - ((i : ℕ) - 2) ≠ 0 := by omega
          simp [hl1, hl2, Polynomial.coeff_X_pow, this.symm]
        · simp [hl1, hl2]
      · simp [hl1]
    · intro h; exfalso; apply h; simp; omega
  refine ⟨(aeval (baseMap r d α n0) Q).coeff t, ?_, ?_⟩
  · -- variables of G
    let A : Subalgebra F R := supported F {v : Fin (d + 2) | (v : ℕ) ≤ n0}
    have hmem : aeval (baseMap r d α n0) Q ∈ coeffSub A := by
      apply aeval_mem_subalg
      intro i
      rw [mem_coeffSub]
      intro n
      by_cases h0 : (i : ℕ) = 0
      · simp only [baseMap, h0, if_true, Polynomial.coeff_C]
        split_ifs
        · exact X_mem_supported.2 (by simp)
        · exact zero_mem _
      by_cases h1 : (i : ℕ) = 1
      · have e : baseMap r d α n0 i = Polynomial.C (C α) + Polynomial.X := by
          simp [baseMap, h1]
        rw [e, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X]
        refine add_mem ?_ ?_
        · split_ifs
          · exact A.algebraMap_mem α
          · exact zero_mem _
        · split_ifs
          · exact one_mem _
          · exact zero_mem _
      simp only [baseMap, h0, h1, if_false]
      rw [Polynomial.finsetSum_coeff]
      refine Subalgebra.sum_mem _ (fun l hl => ?_)
      have hld : l ≤ d := by have := Finset.mem_range.1 hl; omega
      by_cases hl1 : l < n0
      · by_cases hl2 : (i : ℕ) - 2 ≤ l
        · simp only [hl1, hl2, if_true, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          refine mul_mem (mul_mem (A.algebraMap_mem _) ?_) ?_
          · unfold cVar
            rw [dif_pos hld]
            exact X_mem_supported.2 (by simp; omega)
          · split_ifs
            · exact one_mem _
            · exact zero_mem _
        · simp only [hl1, hl2, if_true, if_false, Polynomial.coeff_zero]
          exact zero_mem _
      · simp only [hl1, if_false, Polynomial.coeff_zero]
        exact zero_mem _
    have := hmem t
    intro v hv
    have h2 := mem_supported.1 this
    exact h2 (by simpa using hv)
  · rw [hcoef, hH]
    ring
