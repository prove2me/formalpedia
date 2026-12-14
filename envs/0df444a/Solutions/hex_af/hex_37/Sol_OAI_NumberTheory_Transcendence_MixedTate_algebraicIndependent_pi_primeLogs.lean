-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_pi_primeLogs
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-14T17:37:50.224893+00:00
-- url     : https://prove2.me/submissions/a21ef582-662b-4331-ad32-95bae019a14e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_88.hex_f7.Thm_OAI_NumberTheory_Transcendence_MixedTate_algebraicIndependent_logarithms
import Mathlib.Algebra.CharP.IntermediateField
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.LinearIndependent.Defs

open IntermediateField Set

namespace Q829

attribute [-instance] instCommCStarAlgebraComplex

open MvPolynomial in
theorem smul_unit {K A ι : Type*} [Field K] [CommRing A] [Algebra K A] {x : ι → A}
    (hx : AlgebraicIndependent K x) (c : ι → K) (hc : ∀ i, c i ≠ 0) :
    AlgebraicIndependent K (fun i => c i • x i) := by
  rw [algebraicIndependent_iff_injective_aeval] at hx ⊢
  let φ : MvPolynomial ι K →ₐ[K] MvPolynomial ι K := aeval (fun i => C (c i) * X i)
  let ψ : MvPolynomial ι K →ₐ[K] MvPolynomial ι K := aeval (fun i => C (c i)⁻¹ * X i)
  have h1 : (aeval (fun i => c i • x i) : MvPolynomial ι K →ₐ[K] A) = (aeval x).comp φ := by
    apply MvPolynomial.algHom_ext; intro i
    simp [φ, Algebra.smul_def]
  have h2 : ψ.comp φ = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext; intro i
    simp [φ, ψ]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (hc i), map_one, one_mul]
  have hφ : Function.Injective φ := Function.LeftInverse.injective (g := ψ) (fun p => by
    simpa using congrArg (fun f => f p) h2)
  rw [h1]
  exact hx.comp hφ

theorem factorization_prod_primes (s : Finset Nat.Primes) (k : Nat.Primes → ℕ) (q : Nat.Primes)
    (hq : q ∈ s) : (∏ p ∈ s, (p.val ^ k p)).factorization q.val = k q := by
  rw [Nat.factorization_prod (fun p _ => pow_ne_zero _ p.2.ne_zero)]
  simp only [Finsupp.coe_finset_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single q]
  · simp [Nat.Prime.factorization_pow q.2]
  · intro p _ hpq
    have : p.val ≠ q.val := fun h => hpq (Subtype.ext h)
    simp [Nat.Prime.factorization_pow p.2, Finsupp.single_apply, this]
  · intro h; exact absurd hq h

theorem log_primes_indep (s : Finset Nat.Primes) (n : Nat.Primes → ℤ)
    (h : ∑ p ∈ s, (n p : ℝ) * Real.log (p.val : ℝ) = 0) : ∀ p ∈ s, n p = 0 := by
  classical
  set A : ℕ := ∏ p ∈ s, (p.val ^ (n p).toNat) with hA
  set B : ℕ := ∏ p ∈ s, (p.val ^ (-n p).toNat) with hB
  have hApos : (0 : ℝ) < A := by
    rw [hA]; push_cast; exact Finset.prod_pos fun p _ => pow_pos (by exact_mod_cast p.2.pos) _
  have hBpos : (0 : ℝ) < B := by
    rw [hB]; push_cast; exact Finset.prod_pos fun p _ => pow_pos (by exact_mod_cast p.2.pos) _
  have hlogA : Real.log A = ∑ p ∈ s, ((n p).toNat : ℝ) * Real.log p.val := by
    rw [hA]; push_cast
    rw [Real.log_prod (fun p _ => (pow_pos (by exact_mod_cast p.2.pos) _).ne')]
    simp [Real.log_pow]
  have hlogB : Real.log B = ∑ p ∈ s, ((-n p).toNat : ℝ) * Real.log p.val := by
    rw [hB]; push_cast
    rw [Real.log_prod (fun p _ => (pow_pos (by exact_mod_cast p.2.pos) _).ne')]
    simp [Real.log_pow]
  have hAB : A = B := by
    have : Real.log A = Real.log B := by
      rw [hlogA, hlogB, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← h]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← sub_mul]
      congr 1
      have : ((n p).toNat : ℝ) - ((-n p).toNat : ℝ) = (n p : ℝ) := by
        have := Int.toNat_sub_toNat_neg (n p)
        exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) this
      exact this
    exact_mod_cast Real.log_injOn_pos (Set.mem_Ioi.2 hApos) (Set.mem_Ioi.2 hBpos) this
  intro q hq
  have h1 := factorization_prod_primes s (fun p => (n p).toNat) q hq
  have h2 := factorization_prod_primes s (fun p => (-n q).toNat * 0 + (-n p).toNat) q hq
  have : (n q).toNat = (-n q).toNat := by
    rw [← h1]; simp only [← hA] ; rw [hAB, hB]; simpa using h2
  omega

theorem log_primes_indep_rat (s : Finset Nat.Primes) (g : Nat.Primes → ℚ)
    (h : ∑ p ∈ s, (g p : ℝ) * Real.log (p.val : ℝ) = 0) : ∀ p ∈ s, g p = 0 := by
  classical
  set D : ℕ := ∏ p ∈ s, (g p).den with hD
  have hDpos : 0 < D := Finset.prod_pos fun p _ => (g p).den_pos
  have hdvd : ∀ p ∈ s, (g p).den ∣ D := fun p hp => Finset.dvd_prod_of_mem _ hp
  let n : Nat.Primes → ℤ := fun p => (g p).num * ((D / (g p).den : ℕ) : ℤ)
  have hn : ∀ p ∈ s, (n p : ℝ) = (g p : ℝ) * D := by
    intro p hp
    obtain ⟨m, hm⟩ := hdvd p hp
    have hden : ((g p).den : ℝ) ≠ 0 := by exact_mod_cast (g p).den_ne_zero
    have : (D / (g p).den : ℕ) = m := by
      rw [hm]; exact Nat.mul_div_cancel_left m (g p).den_pos
    simp only [n, this]
    have h1 : (g p : ℝ) * (g p).den = (g p).num := by exact_mod_cast Rat.mul_den_eq_num (g p)
    rw [hm]; push_cast
    rw [← h1]; ring
  have hsum : ∑ p ∈ s, (n p : ℝ) * Real.log (p.val : ℝ) = 0 := by
    rw [Finset.sum_congr rfl (fun p hp => by rw [hn p hp])]
    have : ∑ p ∈ s, (g p : ℝ) * D * Real.log (p.val : ℝ) = D * ∑ p ∈ s, (g p : ℝ) * Real.log (p.val : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    rw [this, h, mul_zero]
  intro p hp
  have h0 := log_primes_indep s n hsum p hp
  have := hn p hp
  rw [h0] at this
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hDpos.ne'
  have : (g p : ℝ) = 0 := by
    have := this.symm; simp at this
    rcases this with h | h
    · exact_mod_cast h
    · exact absurd h hDpos.ne'
  exact_mod_cast this

noncomputable def ellP : Option Nat.Primes → ℂ := fun i => Option.elim i (Complex.I * Real.pi) (fun p => (Real.log (p.val : ℝ) : ℂ))

theorem ellP_lin_indep : LinearIndependent ℚ ellP := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hre_e : ∀ x, (ellP x).re = Option.elim' 0 (fun p : Nat.Primes => Real.log (p.val : ℝ)) x := by
    intro x; cases x
    · simp [ellP]
    · exact Complex.ofReal_re _
  have him_e : ∀ x, (ellP x).im = if x = none then Real.pi else 0 := by
    intro x; cases x
    · simp [ellP]
    · exact Complex.ofReal_im _
  have him := congrArg Complex.im hg
  have hre := congrArg Complex.re hg
  simp only [Complex.im_sum, Complex.re_sum, Rat.smul_def, Complex.zero_im, Complex.zero_re,
    Complex.mul_im, Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im, zero_mul, sub_zero,
    add_zero, hre_e, him_e] at him hre
  have hnone : none ∈ s → g none = 0 := by
    intro hn
    have : ∑ x ∈ s, (g x : ℝ) * (if x = none then Real.pi else 0) = (g none : ℝ) * Real.pi := by
      simp [hn]
    rw [this] at him
    have := (mul_eq_zero.1 him).resolve_right Real.pi_ne_zero
    exact_mod_cast this
  have hsome : ∀ p : Nat.Primes, some p ∈ s → g (some p) = 0 := by
    intro p hp
    have h1 : ∑ x ∈ s, (g x : ℝ) * Option.elim' 0 (fun p : Nat.Primes => Real.log (p.val : ℝ)) x =
        ∑ p ∈ Finset.eraseNone s, (g (some p) : ℝ) * Real.log (p.val : ℝ) := by
      rw [Finset.sum_eraseNone (fun p : Nat.Primes => (g (some p) : ℝ) * Real.log (p.val : ℝ)) s]
      refine Finset.sum_congr rfl fun x _ => ?_
      cases x <;> simp [Option.elim']
    rw [h1] at hre
    exact log_primes_indep_rat _ (fun p => g (some p)) hre p (Finset.mem_eraseNone.2 hp)
  cases i with
  | none => exact hnone hi
  | some p => exact hsome p hi

theorem pi_primeLogs_dev : AlgebraicIndependent (algebraicClosure ℚ ℂ)
    (fun i : Option Nat.Primes => Option.elim i (Real.pi : ℂ) (fun p => ↑(Real.log (p.val : ℝ)))) := by
  have hlog := OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_logarithms
    (Option Nat.Primes) ellP (by
      intro i; rcases i with _ | p
      · have : Complex.exp (ellP none) = -1 := by
          simp only [ellP, Option.elim]; rw [mul_comm]; exact Complex.exp_pi_mul_I
        rw [this]; exact neg_mem (one_mem _)
      · have : Complex.exp (ellP (some p)) = ((p.val : ℕ) : ℂ) := by
          simp only [ellP, Option.elim]
          rw [← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast p.2.pos)]
          simp
        rw [this]; exact _root_.natCast_mem _ _) ellP_lin_indep
  have hI : (Complex.I : ℂ) ∈ algebraicClosure ℚ ℂ :=
    mem_algebraicClosure_iff.2 Complex.isIntegral_rat_I.isAlgebraic
  let c : Option Nat.Primes → algebraicClosure ℚ ℂ := fun i => Option.elim i (-⟨Complex.I, hI⟩) (fun _ => 1)
  have hc : ∀ i, c i ≠ 0 := by
    intro i; cases i
    · simp [c]; intro h; exact Complex.I_ne_zero (congrArg Subtype.val h)
    · simp [c]
  have h3 := smul_unit hlog c hc
  convert h3 using 1
  funext i; cases i
  · simp [c, ellP, Algebra.smul_def]
    rw [← mul_assoc, Complex.I_mul_I]; ring
  · simp [c, ellP]

end Q829

attribute [-instance] instCommCStarAlgebraComplex

theorem solution :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun i : Option Nat.Primes =>
      Option.elim i (Real.pi : ℂ) (fun p => ↑(Real.log (p.val : ℝ)))) :=
  Q829.pi_primeLogs_dev
