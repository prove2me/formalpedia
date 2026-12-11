-- Prove2me | solution 1 for HodgeComputer.strict_of_defect_certificate
-- status  : ACCEPTED   (prove)
-- author  : @karlmpac
-- created : 2026-12-11T13:47:57.67326+00:00
-- url     : https://prove2.me/submissions/739a5544-b9e5-46c7-9ca8-6ff6ab06befe

import Definitions.hex_ad.hex_bd.Def_DiamondCertificate
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 2000000

noncomputable section

open HodgeComputer MvPolynomial
open scoped BigOperators

/-- The Euler normalization scalar `1 / (n+1)` as a constant polynomial. -/
private noncomputable def aux_k (n : ℕ) : AmbientPoly n :=
  MvPolynomial.C (σ := Fin (n + 1)) ((1 : ℂ) / ((n + 1 : ℕ) : ℂ))

private lemma natCast_eq_C {σ : Type*} (c : ℕ) :
    (c : MvPolynomial σ ℂ) = MvPolynomial.C (σ := σ) ((c : ℂ)) := by
  induction c with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, Nat.cast_succ, MvPolynomial.C_add, MvPolynomial.C_1, ih]

private lemma directional_sub {n : ℕ} (P : AmbientPoly n)
    (N Q : Fin (n + 1) → AmbientPoly n) :
    directional P (fun i => N i - Q i) = directional P N - directional P Q := by
  unfold directional
  simp only [mul_sub, Finset.sum_sub_distrib]

private lemma directional_mulFun {n : ℕ} (P S : AmbientPoly n)
    (N : Fin (n + 1) → AmbientPoly n) :
    directional P (fun i => S * N i) = S * directional P N := by
  unfold directional
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma directional_smul_X {n : ℕ} (P S : AmbientPoly n) :
    directional P (fun i => S * X i) = S * directional P (fun i => X i) := by
  unfold directional
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma divergence_of_smul_X {n : ℕ} (S : AmbientPoly n) :
    divergence (fun i => S * X i)
      = directional S (fun i => X i) + ((n + 1 : ℕ) : AmbientPoly n) * S := by
  unfold divergence directional
  simp only [pderiv_mul, pderiv_X_self, mul_one]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma divergenceNumerator_sub {n : ℕ} (D : AmbientPoly n)
    (N Q : Fin (n + 1) → AmbientPoly n) :
    divergenceNumerator D (fun i => N i - Q i)
      = divergenceNumerator D N - divergenceNumerator D Q := by
  unfold divergenceNumerator directional divergence
  simp only [map_sub, mul_sub, Finset.sum_sub_distrib]
  ring

private lemma divergenceNumerator_scale {n : ℕ} (c D : AmbientPoly n)
    (N : Fin (n + 1) → AmbientPoly n) :
    divergenceNumerator (c * D) (fun i => c * N i) = c ^ 2 * divergenceNumerator D N := by
  simp only [divergenceNumerator, divergence, directional, pderiv_mul]
  conv_lhs =>
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  conv_rhs =>
    rw [mul_sub, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem solution {n : ℕ} (F A Δ : AmbientPoly n) (M : Fin (n + 1) → AmbientPoly n) (e : ℕ)
    (hF0 : F ≠ 0) (hF : F.IsHomogeneous (n + 1)) (hΔ0 : Δ ≠ 0)
    (hΔ : Δ.IsHomogeneous e) (hΔrp : IsRelPrime F Δ)
    (hM : ∀ i, (M i).IsHomogeneous (e + 1))
    (hdef : defect F A Δ 1 M = 0) :
    ∃ (Δ' : AmbientPoly n) (M' : Fin (n + 1) → AmbientPoly n),
      Δ' ≠ 0 ∧ Δ'.IsHomogeneous Δ'.totalDegree ∧ IsRelPrime F Δ' ∧
      (∀ i, (M' i).IsHomogeneous (Δ'.totalDegree + 1)) ∧
      directional F M' = A * Δ' ∧
      divergenceNumerator Δ' M' = 0 := by
  classical
  -- ## Scalar bookkeeping: the normalization constant inverts `n + 1`
  have hnne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hkk : ((1 : ℂ) / ((n + 1 : ℕ) : ℂ)) * ((n + 1 : ℕ) : ℂ) = 1 := by
    field_simp
  have hk1 : aux_k n * ((n + 1 : ℕ) : AmbientPoly n) = 1 := by
    unfold aux_k
    rw [natCast_eq_C (n + 1), ← MvPolynomial.C_mul, hkk, MvPolynomial.C_1]
  -- ## The defect equation, solved for the directional term
  have h2 : Δ * directional F M = A * Δ ^ 2 + F * divergenceNumerator Δ M := by
    unfold defect at hdef
    linear_combination -hdef
  -- ## Grading of the cleared divergence defect `divergenceNumerator Δ M`
  have hdivM : (divergence M).IsHomogeneous e := by
    unfold divergence
    exact IsHomogeneous.sum Finset.univ (fun i => pderiv i (M i)) e fun i _ => (hM i).pderiv
  have hdirΔM : (directional Δ M).IsHomogeneous (e + e) := by
    unfold directional
    have hs : ∀ i : Fin (n + 1), (pderiv i Δ * M i).IsHomogeneous (e + e) := by
      intro i
      rcases Nat.eq_zero_or_pos e with he0 | he1
      · subst he0
        have h0 : Δ = MvPolynomial.C (σ := Fin (n + 1)) (MvPolynomial.coeff 0 Δ) := by
          rw [← totalDegree_eq_zero_iff_eq_C, totalDegree_zero_iff_isHomogeneous]
          exact hΔ
        rw [h0, pderiv_C, zero_mul]
        exact isHomogeneous_zero (σ := Fin (n + 1)) (R := ℂ) (0 + 0)
      · have h := (IsHomogeneous.pderiv (i := i) hΔ).mul (hM i)
        rw [show e - 1 + (e + 1) = e + e from by omega] at h
        exact h
    exact IsHomogeneous.sum Finset.univ (fun i => pderiv i Δ * M i) (e + e) fun i _ => hs i
  have hc : (divergenceNumerator Δ M).IsHomogeneous (e + e) :=
    (hΔ.mul hdivM).sub hdirΔM
  -- ## Euler identities in directional form
  have hEul : ∀ (P : AmbientPoly n) (d : ℕ), P.IsHomogeneous d →
      directional P (fun i => X i) = d • P := by
    intro P d hd
    unfold directional
    rw [← hd.sum_X_mul_pderiv]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]
  have hEulF : directional F (fun i => X i) = (n + 1) • F := hEul F (n + 1) hF
  have hΔ2h : (Δ ^ 2).IsHomogeneous (e + e) := by
    have h := hΔ.pow 2
    rw [show e * 2 = e + e from by omega] at h
    exact h
  have hEulΔ2 : directional (Δ ^ 2) (fun i => X i) = (e + e) • Δ ^ 2 :=
    hEul (Δ ^ 2) (e + e) hΔ2h
  have hS : (aux_k n * divergenceNumerator Δ M).IsHomogeneous (e + e) := by
    unfold aux_k
    have h := (isHomogeneous_C (σ := Fin (n + 1)) (R := ℂ) ((1 : ℂ) / ((n + 1 : ℕ) : ℂ))).mul hc
    rw [Nat.zero_add] at h
    exact h
  have hEulS : directional (aux_k n * divergenceNumerator Δ M) (fun i => X i)
      = (e + e) • (aux_k n * divergenceNumerator Δ M) := hEul _ _ hS
  -- ## Part A: the scaled field
  have hA := divergenceNumerator_scale Δ Δ M
  rw [← pow_two] at hA
  -- ## Part B: the Euler correction field
  have hdivcorr : divergence (fun i => aux_k n * divergenceNumerator Δ M * X i)
      = ((e + e : ℕ) : AmbientPoly n) * (aux_k n * divergenceNumerator Δ M)
        + ((n + 1 : ℕ) : AmbientPoly n) * (aux_k n * divergenceNumerator Δ M) := by
    rw [divergence_of_smul_X, hEulS, nsmul_eq_mul]
  have hdir2 : directional F (fun i => aux_k n * divergenceNumerator Δ M * X i)
      = divergenceNumerator Δ M * F := by
    rw [directional_smul_X, hEulF, nsmul_eq_mul]
    linear_combination hk1 * (divergenceNumerator Δ M * F)
  have hB : divergenceNumerator (Δ ^ 2) (fun i => aux_k n * divergenceNumerator Δ M * X i)
      = Δ ^ 2 * divergenceNumerator Δ M := by
    have hL : divergenceNumerator (Δ ^ 2) (fun i => aux_k n * divergenceNumerator Δ M * X i)
        = Δ ^ 2 * divergence (fun i => aux_k n * divergenceNumerator Δ M * X i)
          - directional (Δ ^ 2) (fun i => aux_k n * divergenceNumerator Δ M * X i) := rfl
    rw [hL, hdivcorr, directional_smul_X, hEulΔ2, nsmul_eq_mul]
    linear_combination hk1 * (divergenceNumerator Δ M * Δ ^ 2)
  -- ## Coprimeness survives squaring
  have hcop : IsRelPrime F (Δ ^ 2) := by
    rw [UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hF0] at hΔrp ⊢
    intro d hdF hdD hprime
    rw [pow_two] at hdD
    rcases hprime.dvd_or_dvd hdD with hd | hd
    · exact hΔrp hdF hd hprime
    · exact hΔrp hdF hd hprime
  -- ## Assembling the strict certificate
  have hΔ2ne : Δ ^ 2 ≠ 0 := pow_ne_zero 2 hΔ0
  have htot : (Δ ^ 2).totalDegree = e + e := hΔ2h.totalDegree hΔ2ne
  refine ⟨Δ ^ 2,
    fun i => Δ * M i - aux_k n * divergenceNumerator Δ M * X i,
    hΔ2ne, ?_, hcop, ?_, ?_, ?_⟩
  · rw [htot]
    exact hΔ2h
  · intro i
    rw [htot]
    have h1 : (Δ * M i).IsHomogeneous (e + e + 1) := by
      have h := hΔ.mul (hM i)
      rw [show e + (e + 1) = e + e + 1 from by omega] at h
      exact h
    have hcorr : (aux_k n * divergenceNumerator Δ M * X i).IsHomogeneous (e + e + 1) := by
      unfold aux_k
      have h := ((isHomogeneous_C (σ := Fin (n + 1)) (R := ℂ)
          ((1 : ℂ) / ((n + 1 : ℕ) : ℂ))).mul hc).mul
        (isHomogeneous_X (σ := Fin (n + 1)) (R := ℂ) i)
      rw [Nat.zero_add] at h
      exact h
    exact h1.sub hcorr
  · rw [directional_sub, directional_mulFun, hdir2, h2]
    ring
  · rw [divergenceNumerator_sub, hA, hB]
    ring
end
