-- Prove2me | solution 1 for AgainstProb.lemma_B_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:03:55.45236+00:00
-- url     : https://prove2.me/submissions/ecc776eb-c46b-4828-9aa7-ccb9380b1a00

import Mathlib
import Definitions.hex_2a.hex_00.Def_QAlgorithms_Papers_Independent_Next46_P02

open QAlgorithms.Papers.Independent.Next46.P02 Filter Topology
open scoped ENNReal InnerProductSpace

namespace LemmaB9Aux

open ContinuousLinearMap InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The chosen positive square root of `A` is any positive `B` with `B ∘ B = A`. -/
lemma hilbertPositiveSqrt_eq (A B : H →L[ℂ] H) (hB : B.IsPositive) (hBB : B.comp B = A) :
    hilbertPositiveSqrt A = B := by
  unfold hilbertPositiveSqrt
  have h2 : CFC.sqrt A = B :=
    CFC.sqrt_unique (by rw [mul_def, hBB]) ((nonneg_iff_isPositive B).2 hB)
  by_cases hA : A = 0
  · rw [if_pos hA]
    rw [hA, CFC.sqrt_zero] at h2
    exact h2
  · rw [if_neg hA]
    have hex : ∃ B : H →L[ℂ] H, B.IsPositive ∧ B.comp B = A := ⟨B, hB, hBB⟩
    rw [dif_pos hex]
    have hc := Classical.choose_spec hex
    have h1 : CFC.sqrt A = Classical.choose hex :=
      CFC.sqrt_unique (by rw [mul_def, hc.2]) ((nonneg_iff_isPositive _).2 hc.1)
    rw [← h1, h2]

/-- `Σ_i ⟨b_i, |u⟩⟨v| b_i⟩ = ⟨v, u⟩` over a Hilbert basis. -/
lemma hasSum_rankOne {ι : Type*} (b : HilbertBasis ι ℂ H) (u v : H) :
    HasSum (fun i => ⟪b i, rankOne ℂ u v (b i)⟫_ℂ) ⟪v, u⟫_ℂ := by
  have h := b.hasSum_inner_mul_inner v u
  have e : (fun i => ⟪b i, rankOne ℂ u v (b i)⟫_ℂ) = (fun i => ⟪v, b i⟫_ℂ * ⟪b i, u⟫_ℂ) := by
    funext i
    rw [rankOne_apply, inner_smul_right, mul_comm]
  rw [e]; exact h

end LemmaB9Aux

open LemmaB9Aux ContinuousLinearMap InnerProductSpace

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ϕ ψ : H) (hϕ : ‖ϕ‖ = 1) (hψ : ‖ψ‖ = 1) :
    IsModulusTraceClass (InnerProductSpace.rankOne ℂ ϕ ϕ - InnerProductSpace.rankOne ℂ ψ ψ) ∧
      modulusTraceNorm (InnerProductSpace.rankOne ℂ ϕ ϕ - InnerProductSpace.rankOne ℂ ψ ψ) ≤
        2 * ‖ϕ - ψ‖ := by
  set T := InnerProductSpace.rankOne ℂ ϕ ϕ - InnerProductSpace.rankOne ℂ ψ ψ with hT
  set a : ℂ := ⟪ϕ, ψ⟫_ℂ with ha
  have hϕϕ : ⟪ϕ, ϕ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hϕ]; simp
  have hψψ : ⟪ψ, ψ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ]; simp
  have hψϕ : ⟪ψ, ϕ⟫_ℂ = (starRingEnd ℂ) a := by rw [ha, inner_conj_symm]
  -- `T` is self-adjoint and `T*T = X`
  have hTadj : adjoint T = T := by
    rw [hT, map_sub, adjoint_rankOne, adjoint_rankOne]
  set X : H →L[ℂ] H := rankOne ℂ ϕ ϕ - a • rankOne ℂ ϕ ψ - (starRingEnd ℂ) a • rankOne ℂ ψ ϕ +
    rankOne ℂ ψ ψ with hX
  have hTT : (adjoint T).comp T = X := by
    rw [hTadj, hT, hX]
    simp only [sub_comp, comp_sub, rankOne_comp_rankOne, hϕϕ, hψψ, hψϕ, ← ha, one_smul]
    module
  -- the real number `s² = 1 - |a|²`
  set s2 : ℝ := 1 - ‖a‖ ^ 2 with hs2
  have ha1 : ‖a‖ ≤ 1 := by
    have := norm_inner_le_norm (𝕜 := ℂ) ϕ ψ
    rw [hϕ, hψ, mul_one] at this
    exact this
  have hs2nn : 0 ≤ s2 := by
    have : ‖a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a]
    linarith
  have hnormsq : ((‖a‖ : ℝ) : ℂ) ^ 2 = a * (starRingEnd ℂ) a := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have hXX : X.comp X = (s2 : ℂ) • X := by
    rw [hX]
    simp only [sub_comp, comp_sub, add_comp, comp_add, smul_comp, comp_smul, rankOne_comp_rankOne,
      hϕϕ, hψψ, hψϕ, ← ha, one_smul, smul_smul]
    rw [hs2]
    push_cast
    rw [hnormsq]
    module
  have hXpos : X.IsPositive := by
    rw [← hTT]; exact isPositive_adjoint_comp_self T
  -- the trace of `X` over a Hilbert basis
  have hsumX : HasSum (fun i => ⟪(referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) i,
      X ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) i)⟫_ℂ) ((2 * s2 : ℝ) : ℂ) := by
    have h1 := hasSum_rankOne (referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) ϕ ϕ
    have h2 := hasSum_rankOne (referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) ϕ ψ
    have h3 := hasSum_rankOne (referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) ψ ϕ
    have h4 := hasSum_rankOne (referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) ψ ψ
    have h := ((h1.sub (h2.mul_left a)).sub (h3.mul_left ((starRingEnd ℂ) a))).add h4
    have ef : (fun i => ⟪(referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) i,
        X ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) i)⟫_ℂ) =
        fun i => ⟪(referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) i,
            rankOne ℂ ϕ ϕ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) i)⟫_ℂ -
          a * ⟪(referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) i,
            rankOne ℂ ϕ ψ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) i)⟫_ℂ -
          (starRingEnd ℂ) a * ⟪(referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) i,
            rankOne ℂ ψ ϕ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) i)⟫_ℂ +
          ⟪(referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) i,
            rankOne ℂ ψ ψ ((referenceBasis : HilbertBasis (basisIndex ℂ H) ℂ H) i)⟫_ℂ := by
      funext i
      simp only [hX, add_apply, sub_apply, smul_apply, inner_add_right, inner_sub_right,
        inner_smul_right]
    have ev : ((2 * s2 : ℝ) : ℂ) =
        ⟪ϕ, ϕ⟫_ℂ - a * ⟪ψ, ϕ⟫_ℂ - (starRingEnd ℂ) a * ⟪ϕ, ψ⟫_ℂ + ⟪ψ, ψ⟫_ℂ := by
      rw [hϕϕ, hψψ, hψϕ, ← ha, hs2]
      push_cast
      rw [hnormsq]
      ring
    rw [ef, ev]
    exact h
  by_cases hs : s2 = 0
  · -- degenerate case: `X = 0`, so `|T| = 0`
    have hX0 : X = 0 := by
      have hXX0 : X.comp X = 0 := by rw [hXX, hs]; simp
      ext z
      have hsa : IsSelfAdjoint X := hXpos.isSelfAdjoint
      have h1 : ‖X z‖ ^ 2 = 0 := by
        have : ⟪X z, X z⟫_ℂ = ⟪z, X.comp X z⟫_ℂ := by
          rw [comp_apply, ← adjoint_inner_right, hsa.adjoint_eq]
        rw [hXX0, zero_apply, inner_zero_right, inner_self_eq_norm_sq_to_K] at this
        exact Complex.ofReal_eq_zero.1 (by push_cast; exact this)
      simpa using h1
    have hmod : hilbertOperatorModulus T = 0 := by
      unfold hilbertOperatorModulus
      rw [hTT, hX0]
      unfold hilbertPositiveSqrt
      simp
    refine ⟨?_, ?_⟩
    · unfold IsModulusTraceClass
      simp only [hmod, basisDiagonal, zero_apply, inner_zero_right, map_zero]
      exact summable_zero
    · unfold modulusTraceNorm
      simp only [hmod, basisDiagonal, zero_apply, inner_zero_right, map_zero, tsum_zero]
      positivity
  · -- nondegenerate case: `|T| = X / s`
    have hspos : 0 < s2 := lt_of_le_of_ne hs2nn (Ne.symm hs)
    set s : ℝ := Real.sqrt s2 with hsdef
    have hs0 : 0 < s := Real.sqrt_pos.2 hspos
    have hss : s * s = s2 := Real.mul_self_sqrt hs2nn
    set B : H →L[ℂ] H := ((s⁻¹ : ℝ) : ℂ) • X with hB
    have hBpos : B.IsPositive := by
      rw [hB]
      refine hXpos.smul_of_nonneg ?_
      exact_mod_cast (inv_pos.2 hs0).le
    have hBB : B.comp B = (adjoint T).comp T := by
      rw [hTT, hB, smul_comp, comp_smul, hXX, smul_smul, smul_smul]
      have : ((s⁻¹ : ℝ) : ℂ) * ((s⁻¹ : ℝ) : ℂ) * (s2 : ℂ) = 1 := by
        have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
        rw [← hss]; push_cast; field_simp
      rw [this, one_smul]
    have hmod : hilbertOperatorModulus T = B := by
      unfold hilbertOperatorModulus
      exact hilbertPositiveSqrt_eq _ B hBpos hBB
    have hsumB : HasSum (fun i => RCLike.re (basisDiagonal referenceBasis
        (hilbertOperatorModulus T) i)) (2 * s) := by
      have h := (hsumX.mul_left ((s⁻¹ : ℝ) : ℂ)).mapL Complex.reCLM
      convert h using 1
      · funext i
        simp only [hmod, hB, basisDiagonal, smul_apply, inner_smul_right, Complex.reCLM_apply,
          RCLike.re_to_complex]
      · simp only [Complex.reCLM_apply]
        rw [← Complex.ofReal_mul, Complex.ofReal_re, ← hss]
        field_simp
    refine ⟨hsumB.summable, ?_⟩
    unfold modulusTraceNorm
    rw [hsumB.tsum_eq]
    -- `s² = 1 - |a|² ≤ ‖ϕ - ψ‖²`
    have hdist : s2 ≤ ‖ϕ - ψ‖ ^ 2 := by
      rw [@norm_sub_sq ℂ, hϕ, hψ, hs2]
      have hre : RCLike.re ⟪ϕ, ψ⟫_ℂ = a.re := rfl
      rw [hre]
      have hn : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hn]
      nlinarith [sq_nonneg (a.re - 1), sq_nonneg a.im]
    have hs_le : s ≤ ‖ϕ - ψ‖ := by
      rw [hsdef]
      calc Real.sqrt s2 ≤ Real.sqrt (‖ϕ - ψ‖ ^ 2) := Real.sqrt_le_sqrt hdist
        _ = ‖ϕ - ψ‖ := Real.sqrt_sq (norm_nonneg _)
    linarith
