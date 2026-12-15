-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P08.symplecticDual_generator
-- status  : ACCEPTED   (prove)
-- author  : @entmoot
-- created : 2026-12-15T00:56:01.151036+00:00
-- url     : https://prove2.me/submissions/7d7cfec4-888d-4f99-80c5-02bc50dfefbd

import Definitions.hex_2c.hex_75.Def_QAlgorithms_Papers_Independent_Intakenext100_P08

open QAlgorithms
open QAlgorithms.Papers
open QAlgorithms.Papers.Independent
open QAlgorithms.Papers.Independent.Intakenext100
open QAlgorithms.Papers.Independent.Intakenext100.P08

open MeasureTheory ProbabilityTheory Matrix

open scoped BigOperators ENNReal

-- Accepted grouped index and source-sign matrix; no paper-local copies.

open QAlgorithms.Papers.Independent.Dependency50.P10 (Phase sigma)
-- The accepted predicate uses column bases and -sigma: apply it to S.transpose.

open QAlgorithms.Papers.Independent.Frontier30.P02 (IsSymplectic)
-- The accepted pairing has the opposite sign: exchange its two arguments below.

open QAlgorithms.Papers.Independent.Frontier30.P10 (symplecticPair)

/-- PDF p.4, (31)–(33): computed symplectic-dual generator and both pairing identities.
All matrix inverses are protected by determinant hypotheses; no ideal quantum states occur. -/
theorem solution (N : ℕ) (hN : 1 ≤ N) (M : Generator N)
    (hM : M.det ≠ 0) (hA : (alternatingGram M).det ≠ 0)
    (hIntegral : SymplecticallyIntegral M) :
    (rowLattice (dualGenerator M) : Set (EuclideanSpace ℝ (Phase N))) = symplecticDual M ∧
    dualGenerator M * sigma N * M.transpose = 1 ∧
    alternatingGram (dualGenerator M) = ((alternatingGram M)⁻¹).transpose := by
  have hAunit : IsUnit (alternatingGram M).det := isUnit_iff_ne_zero.mpr hA
  have hAinv : alternatingGram M * (alternatingGram M)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hAunit
  have hAinv' : (alternatingGram M)⁻¹ * alternatingGram M = 1 := Matrix.nonsing_inv_mul _ hAunit
  have hS : (sigma N)ᵀ = -sigma N := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> by_cases h : i = j <;> simp [sigma, Matrix.fromBlocks, h, eq_comm]
  have hAT : (alternatingGram M)ᵀ = -alternatingGram M := by
    simp only [alternatingGram, Matrix.transpose_mul, Matrix.transpose_transpose, hS,
      Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
  have h2 : (alternatingGram M) * ((alternatingGram M)⁻¹)ᵀ = -1 := by
    have h1 : (alternatingGram M)ᵀ * ((alternatingGram M)⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hAinv', Matrix.transpose_one]
    rw [hAT] at h1
    simpa [neg_mul] using congrArg Neg.neg h1
  have hP : M * sigma N * (dualGenerator M)ᵀ = -1 := by
    have h3 : M * sigma N * (dualGenerator M)ᵀ
        = alternatingGram M * ((alternatingGram M)⁻¹)ᵀ := by
      simp only [dualGenerator, alternatingGram, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [h3, h2]
  have hright : dualGenerator M * sigma N * M.transpose = 1 := by
    have : dualGenerator M * sigma N * M.transpose
        = (alternatingGram M)⁻¹ * (M * sigma N * M.transpose) := by
      simp only [dualGenerator, Matrix.mul_assoc]
    rw [this]
    exact hAinv'
  have hgram : alternatingGram (dualGenerator M) = ((alternatingGram M)⁻¹).transpose := by
    have : alternatingGram (dualGenerator M)
        = (alternatingGram M)⁻¹ * (M * sigma N * M.transpose) * ((alternatingGram M)⁻¹)ᵀ := by
      simp only [alternatingGram, dualGenerator, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [this]
    change (alternatingGram M)⁻¹ * alternatingGram M * ((alternatingGram M)⁻¹)ᵀ = _
    rw [hAinv', Matrix.one_mul]
  refine ⟨?_, hright, hgram⟩
  have hBanti : ∀ a b, sigma N b a = -sigma N a b := by
    intro a b
    have := congrFun (congrFun hS a) b
    simpa using this
  have hpair : ∀ w z : Phase N → ℝ,
      symplecticPair w z = -(∑ a, ∑ b, w a * sigma N a b * z b) := by
    intro w z
    simp only [symplecticPair, Fintype.sum_sum_type]
    simp [sigma, Matrix.fromBlocks, Matrix.one_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, sub_eq_add_neg, neg_mul, mul_neg]
  have hgenpair : ∀ j k : Phase N, ∃ z : ℤ,
      symplecticPair (fun a => M j a) (fun b => (dualGenerator M) k b) = (z : ℝ) := by
    intro j k
    have h4 : (∑ a, ∑ b, M j a * sigma N a b * (dualGenerator M) k b)
        = (M * sigma N * (dualGenerator M)ᵀ) j k := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    refine ⟨if j = k then 1 else 0, ?_⟩
    rw [hpair, h4, hP]
    by_cases h : j = k <;> simp [Matrix.one_apply, h]
  have hzsmul : ∀ (c : ℤ) (v : EuclideanSpace ℝ (Phase N)) (b : Phase N),
      WithLp.ofLp (c • v) b = (c : ℝ) * WithLp.ofLp v b := by
    intro c v b
    simp
  have hlinR : ∀ (w : Phase N → ℝ) (x1 x2 : EuclideanSpace ℝ (Phase N)),
      symplecticPair w (WithLp.ofLp (x1 + x2))
        = symplecticPair w (WithLp.ofLp x1) + symplecticPair w (WithLp.ofLp x2) := by
    intro w x1 x2
    rw [hpair, hpair, hpair]
    simp only [WithLp.ofLp_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  have hlinR_z : ∀ (w : Phase N → ℝ) (c : ℤ) (x1 : EuclideanSpace ℝ (Phase N)),
      symplecticPair w (WithLp.ofLp (c • x1)) = (c : ℝ) * symplecticPair w (WithLp.ofLp x1) := by
    intro w c x1
    rw [hpair, hpair]
    simp only [hzsmul, Finset.mul_sum, mul_neg]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hlinL : ∀ (u1 u2 : EuclideanSpace ℝ (Phase N)) (z : Phase N → ℝ),
      symplecticPair (WithLp.ofLp (u1 + u2)) z
        = symplecticPair (WithLp.ofLp u1) z + symplecticPair (WithLp.ofLp u2) z := by
    intro u1 u2 z
    rw [hpair, hpair, hpair]
    simp only [WithLp.ofLp_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  have hlinL_z : ∀ (c : ℤ) (u : EuclideanSpace ℝ (Phase N)) (z : Phase N → ℝ),
      symplecticPair (WithLp.ofLp (c • u)) z = (c : ℝ) * symplecticPair (WithLp.ofLp u) z := by
    intro c u z
    rw [hpair, hpair]
    simp only [hzsmul, Finset.mul_sum, mul_neg]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  apply Set.ext
  intro x
  constructor
  · intro hx
    have hx' : x ∈ rowLattice (dualGenerator M) := hx
    simp only [symplecticDual, Set.mem_ofPred_eq]
    unfold rowLattice at hx'
    have key : ∀ y' ∈ Submodule.span ℤ (Set.range fun i => WithLp.toLp 2 (M i)),
        ∀ k : Phase N, ∃ z : ℤ,
          symplecticPair (WithLp.ofLp y') (fun b => (dualGenerator M) k b) = (z : ℝ) := by
      intro y' hy'
      induction hy' using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨j, rfl⟩ := hv
        intro k
        obtain ⟨z, hz⟩ := hgenpair j k
        exact ⟨z, by simpa using hz⟩
      | zero => intro k; exact ⟨0, by simp [hpair]⟩
      | add a b _ _ ha hb =>
        intro k
        obtain ⟨z1, h1⟩ := ha k
        obtain ⟨z2, h2⟩ := hb k
        exact ⟨z1 + z2, by rw [hlinL, h1, h2]; push_cast; ring⟩
      | smul c v _ hv =>
        intro k
        obtain ⟨z, h⟩ := hv k
        exact ⟨c * z, by rw [hlinL_z, h]; push_cast; ring⟩
    have hall : ∀ x' ∈ Submodule.span ℤ (Set.range fun i => WithLp.toLp 2 (dualGenerator M i)),
        ∀ y' ∈ Submodule.span ℤ (Set.range fun i => WithLp.toLp 2 (M i)),
          ∃ z : ℤ, symplecticPair (WithLp.ofLp y') (WithLp.ofLp x') = (z : ℝ) := by
      intro x' hx''
      induction hx'' using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨k, rfl⟩ := hv
        intro y' hy'
        obtain ⟨z, hz⟩ := key y' hy' k
        exact ⟨z, by simpa using hz⟩
      | zero => intro y' _; exact ⟨0, by simp [hpair]⟩
      | add a b _ _ ha hb =>
        intro y' hy'
        obtain ⟨z1, h1⟩ := ha y' hy'
        obtain ⟨z2, h2⟩ := hb y' hy'
        exact ⟨z1 + z2, by rw [hlinR, h1, h2]; push_cast; ring⟩
      | smul c v _ hv =>
        intro y' hy'
        obtain ⟨z, h⟩ := hv y' hy'
        exact ⟨c * z, by rw [hlinR_z, h]; push_cast; ring⟩
    intro y hy
    exact hall x hx' y hy
  · intro hx
    show x ∈ rowLattice (dualGenerator M)
    unfold rowLattice
    simp only [symplecticDual, Set.mem_ofPred_eq] at hx
    choose z hz using fun k : Phase N =>
      hx (WithLp.toLp 2 (M k)) (Submodule.subset_span (Set.mem_range_self k))
    have hz' : ∀ k, symplecticPair (fun a => M k a) (WithLp.ofLp x) = (z k : ℝ) := fun k => by
      simpa using hz k
    have hcoef : ∀ k, (z k : ℝ) = ∑ a, WithLp.ofLp x a * (sigma N * M.transpose) a k := by
      intro k
      rw [← hz' k, hpair]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
      have e2 : (∑ a, ∑ b, WithLp.ofLp x a * (sigma N a b * M k b))
          = ∑ a, ∑ b, M k a * (sigma N b a * WithLp.ofLp x b) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      have e3 : (∑ a, ∑ b, M k a * (sigma N b a * WithLp.ofLp x b))
          = -∑ a, ∑ b, M k a * sigma N a b * WithLp.ofLp x b := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hBanti]
        ring
      rw [e2, e3]
    have hQD : (sigma N * M.transpose) * dualGenerator M = 1 :=
      mul_eq_one_comm.mpr (by rw [← Matrix.mul_assoc]; exact hright)
    have hxv : WithLp.ofLp x ᵥ* (sigma N * M.transpose) ᵥ* dualGenerator M
        = WithLp.ofLp x := by
      rw [Matrix.vecMul_vecMul, hQD, Matrix.vecMul_one]
    have hvec : ∀ b, WithLp.ofLp x b = ∑ k, (z k : ℝ) * (dualGenerator M) k b := by
      intro b
      rw [← congrFun hxv b]
      simp only [Matrix.vecMul, dotProduct]
      exact Finset.sum_congr rfl fun k _ => by rw [hcoef k]
    have hxeq : x = ∑ k, (z k) • WithLp.toLp 2 (dualGenerator M k) := by
      apply WithLp.ofLp_injective
      funext b
      rw [hvec b, WithLp.ofLp_sum]
      simp [hzsmul]
    rw [hxeq]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))
