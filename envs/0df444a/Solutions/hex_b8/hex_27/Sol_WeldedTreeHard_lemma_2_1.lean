-- Prove2me | solution 1 for WeldedTreeHard.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T16:51:54.476102+00:00
-- url     : https://prove2.me/submissions/bf53b9b3-16d6-4e27-a90b-4b09cd5e54b7

import Mathlib

set_option autoImplicit false
theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (V : ι → Submodule ℂ E)
    (hV : OrthogonalFamily ℂ (fun i => V i) fun i => (V i).subtypeₗᵢ)
    (hint : DirectSum.IsInternal V) (O : E →L[ℂ] E) (hO : ∀ i, ∀ x ∈ V i, O x ∈ V i) :
    ‖O‖ = Finset.univ.sup' Finset.univ_nonempty
      (fun i => ‖LinearMap.toContinuousLinearMap
        (LinearMap.restrict (O : E →ₗ[ℂ] E) (hO i))‖) := by
  set M := Finset.univ.sup' Finset.univ_nonempty
      (fun i => ‖LinearMap.toContinuousLinearMap
        (LinearMap.restrict (O : E →ₗ[ℂ] E) (hO i))‖) with hM
  have hle : ∀ i, ‖LinearMap.toContinuousLinearMap
        (LinearMap.restrict (O : E →ₗ[ℂ] E) (hO i))‖ ≤ M :=
    fun i => Finset.le_sup' (fun i => ‖LinearMap.toContinuousLinearMap
        (LinearMap.restrict (O : E →ₗ[ℂ] E) (hO i))‖) (Finset.mem_univ i)
  have hM0 : 0 ≤ M := le_trans (ContinuousLinearMap.opNorm_nonneg _) (hle (Classical.arbitrary ι))
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ hM0
    intro x
    obtain ⟨f, hf⟩ := hint.2 x
    have hx : x = ∑ i, (f i : E) := by
      rw [← hf]
      classical
      rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum_eq_sum_fintype _ (by simp)]
      rfl
    have hOx : O x = ∑ i, ((V i).subtypeₗᵢ (⟨O (f i), hO i _ (f i).2⟩ : V i)) := by
      conv_lhs => rw [hx]
      simp [map_sum]
    have h1 : ‖O x‖ ^ 2 = ∑ i, ‖O (f i : E)‖ ^ 2 := by
      rw [hOx]
      have := hV.norm_sum (fun i => (⟨O (f i), hO i _ (f i).2⟩ : V i)) Finset.univ
      simpa using this
    have h2 : ‖x‖ ^ 2 = ∑ i, ‖(f i : E)‖ ^ 2 := by
      have := hV.norm_sum (fun i => f i) Finset.univ
      rw [hx]; simpa using this
    have h3 : ∀ i, ‖O (f i : E)‖ ≤ M * ‖(f i : E)‖ := by
      intro i
      have := (LinearMap.toContinuousLinearMap
        (LinearMap.restrict (O : E →ₗ[ℂ] E) (hO i))).le_opNorm (f i)
      have e : ‖(LinearMap.toContinuousLinearMap
        (LinearMap.restrict (O : E →ₗ[ℂ] E) (hO i))) (f i)‖ = ‖O (f i : E)‖ := rfl
      rw [e] at this
      have h4 : ‖(f i : E)‖ = ‖f i‖ := rfl
      rw [h4]
      exact this.trans (mul_le_mul_of_nonneg_right (hle i) (norm_nonneg _))
    have h5 : ‖O x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
      rw [h1, mul_pow, h2, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h3 i) 2
    exact le_of_sq_le_sq h5 (mul_nonneg hM0 (norm_nonneg _)) |> fun h => by
      simpa using h
  · apply Finset.sup'_le
    intro i _
    apply ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _)
    intro x
    have := O.le_opNorm (x : E)
    exact this
