-- Prove2me | solution 1 for FoundationsML.MultiClass.isc_uniform_calibration_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:09:41.287138+00:00
-- url     : https://prove2.me/submissions/22de54ff-4883-471b-833f-f30b9f310c79

import Mathlib
import Theorems.hex_9f.hex_dd.Thm_FoundationsML_MultiClass_optimal_conditional_surrogate_risk_continuous

open Finset

theorem solution {K : ℕ} (Ψ : Fin K → (Fin K → ℝ) → ℝ) (Ω : Set (Fin K → ℝ)) (hΩ : Ω.Nonempty)
    (B : ℝ) (hB : ∀ c, ∀ f ∈ Ω, B ≤ Ψ c f) (a : Fin K → ℝ)
    (hISC : ∀ q : Fin K → ℝ, (∀ c, 0 ≤ q c) → ∑ c, q c = 1 → ∀ c, (∃ k, a c * q c < a k * q k) →
      sInf ((fun f => ∑ k, q k * Ψ k f) '' Ω) <
        sInf ((fun f => ∑ k, q k * Ψ k f) '' {f | f ∈ Ω ∧ ∀ k, f k ≤ f c})) :
    ∀ ε > 0, ∃ δ > 0, ∀ q : Fin K → ℝ, (∀ c, 0 ≤ q c) → ∑ c, q c = 1 →
      ∀ c, (∃ k, a c * q c + ε ≤ a k * q k) → ∀ f ∈ Ω, (∀ k, f k ≤ f c) →
        sInf ((fun f => ∑ k, q k * Ψ k f) '' Ω) + δ ≤ ∑ k, q k * Ψ k f := by
  intro ε hε
  set Λ : Set (Fin K → ℝ) := {q | (∀ c, 0 ≤ q c) ∧ ∑ c, q c = 1}
  set Wf : (Fin K → ℝ) → (Fin K → ℝ) → ℝ := fun q f => ∑ k, q k * Ψ k f
  have hΛc : IsCompact Λ := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have h1 : IsClosed {q : Fin K → ℝ | ∀ c, 0 ≤ q c} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun c => isClosed_le continuous_const (continuous_apply c)
      have h2 : IsClosed {q : Fin K → ℝ | ∑ c, q c = 1} :=
        isClosed_eq (continuous_finsetSum _ fun c _ => continuous_apply c) continuous_const
      exact h1.inter h2
    · refine (Metric.isBounded_closedBall (x := (0 : Fin K → ℝ)) (r := 1)).subset ?_
      intro q hq
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro c
      rw [Real.norm_eq_abs, abs_le]
      have := single_le_sum (f := q) (fun k _ => hq.1 k) (mem_univ c)
      constructor <;> linarith [hq.1 c, hq.2]
  have hWsC := FoundationsML.MultiClass.optimal_conditional_surrogate_risk_continuous Ψ Ω hΩ B hB
  -- per-label gap
  have hper : ∀ c, ∃ δ > 0, ∀ q ∈ Λ, (∃ k, a c * q c + ε ≤ a k * q k) →
      ∀ f ∈ Ω, (∀ k, f k ≤ f c) → sInf (Wf q '' Ω) + δ ≤ Wf q f := by
    intro c
    set Ωc : Set (Fin K → ℝ) := {f | f ∈ Ω ∧ ∀ k, f k ≤ f c}
    rcases Ωc.eq_empty_or_nonempty with hemp | hΩc
    · refine ⟨1, one_pos, fun q _ _ f hf hfc => ?_⟩
      have : f ∈ Ωc := ⟨hf, hfc⟩
      rw [hemp] at this; exact absurd this (Set.notMem_empty f)
    have hHC := FoundationsML.MultiClass.optimal_conditional_surrogate_risk_continuous Ψ Ωc hΩc B
      (fun k f hf => hB k f hf.1)
    set S : Set (Fin K → ℝ) := Λ ∩ {q | ∃ k, a c * q c + ε ≤ a k * q k}
    have hSc : IsCompact S := by
      apply hΛc.inter_right
      have : {q : Fin K → ℝ | ∃ k, a c * q c + ε ≤ a k * q k} =
          ⋃ k, {q : Fin K → ℝ | a c * q c + ε ≤ a k * q k} := by ext q; simp
      rw [this]
      exact isClosed_iUnion_of_finite fun k =>
        isClosed_le ((continuous_const.mul (continuous_apply c)).add continuous_const)
          (continuous_const.mul (continuous_apply k))
    set G : (Fin K → ℝ) → ℝ := fun q => sInf (Wf q '' Ωc) - sInf (Wf q '' Ω)
    have hGc : ContinuousOn G S := (hHC.mono Set.inter_subset_left).sub (hWsC.mono Set.inter_subset_left)
    rcases S.eq_empty_or_nonempty with hSe | hSne
    · refine ⟨1, one_pos, fun q hq hk f _ _ => ?_⟩
      have : q ∈ S := ⟨hq, hk⟩
      rw [hSe] at this; exact absurd this (Set.notMem_empty q)
    obtain ⟨x, hxS, hxmin⟩ := hSc.exists_isMinOn hSne hGc
    have hGx : 0 < G x := by
      obtain ⟨k, hk⟩ := hxS.2
      have := hISC x hxS.1.1 hxS.1.2 c ⟨k, by linarith⟩
      simp only [G]; linarith
    refine ⟨G x, hGx, fun q hq hk f hf hfc => ?_⟩
    have hGq : G x ≤ G q := hxmin ⟨hq, hk⟩
    have hbdd : BddBelow (Wf q '' Ωc) := ⟨B, by
      rintro _ ⟨g, hg, rfl⟩
      have h1 : ∑ k, q k * B ≤ ∑ k, q k * Ψ k g :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hB k g hg.1) (hq.1 k)
      rw [← sum_mul, hq.2, one_mul] at h1; exact h1⟩
    have hH : sInf (Wf q '' Ωc) ≤ Wf q f := csInf_le hbdd ⟨f, ⟨hf, hfc⟩, rfl⟩
    simp only [G] at hGq
    linarith
  choose δf hδpos hδ using hper
  set T : Finset ℝ := insert 1 (univ.image δf)
  have hTne : T.Nonempty := insert_nonempty _ _
  refine ⟨T.min' hTne, ?_, fun q hq0 hq1 c hk f hf hfc => ?_⟩
  · obtain ⟨y, hy, hymin⟩ := T.exists_min_image id hTne
    have : T.min' hTne = y := le_antisymm (min'_le _ _ hy) (le_min' _ _ _ fun z hz => hymin z hz)
    rw [this]
    rcases mem_insert.1 hy with h | h
    · rw [h]; exact one_pos
    · obtain ⟨c', _, rfl⟩ := mem_image.1 h; exact hδpos c'
  · have hle : T.min' hTne ≤ δf c := min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ c)))
    have := hδ c q ⟨hq0, hq1⟩ hk f hf hfc
    show sInf (Wf q '' Ω) + T.min' hTne ≤ Wf q f
    linarith
