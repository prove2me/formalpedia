-- Prove2me | solution 1 for CompositeLB.DetSmooth.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T23:00:15.655297+00:00
-- url     : https://prove2.me/submissions/c8e79785-d3c1-4db2-a9a4-dc91abac0c65

import Mathlib
import Definitions.hex_c4.hex_40.Def_CompositeLB_DetSmooth_Construction

open CompositeLB.DetSmooth

theorem solution {d k : ℕ} (a : ℝ) (v : ℕ → CompositeLB.DetLip.E d) (δ : ℕ → ℝ)
    (t : ℕ) (x : CompositeLB.DetLip.E d) (ht : 1 ≤ t) (htk : t ≤ k)
    (hv : Orthonormal ℝ (fun r : Fin (k + 1) => v (r : ℕ)))
    (hδ : ∀ r, δ r = 0 ∨ δ r = 1) (hδt : δ t = 0)
    (hx : ∀ r : ℕ, t ≤ r → r ≤ k → inner ℝ x (v r) = 0) :
    ∀ β : ℝ, 0 < β → ∀ u : CompositeLB.DetLip.E d,
      BoydADMM.Prox.IsProx (Metric.closedBall (0 : CompositeLB.DetLip.E d) 1) (CompositeLB.DetSmooth.hardFt a k v δ t) β x u ↔
        BoydADMM.Prox.IsProx (Metric.closedBall (0 : CompositeLB.DetLip.E d) 1) (CompositeLB.DetSmooth.hardF a k v δ) β x u := by
  intro β hβ u
  set K : Submodule ℝ (CompositeLB.DetLip.E d) := Submodule.span ℝ (v '' Set.Icc t k) with hK
  have hperp : ∀ y : CompositeLB.DetLip.E d, (∀ r, t ≤ r → r ≤ k → inner ℝ y (v r) = 0) → y ∈ Kᗮ := by
    intro y hy
    rw [Submodule.mem_orthogonal']
    intro w hw
    have hle : K ≤ (ℝ ∙ y)ᗮ := by
      rw [hK, Submodule.span_le]
      rintro _ ⟨r, ⟨h1, h2⟩, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hy r h1 h2)
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle hw)
  have hvperp : ∀ s, s < t → v s ∈ Kᗮ := by
    intro s hs
    apply hperp
    intro r h1 h2
    have := hv.2 (i := (⟨s, by omega⟩ : Fin (k + 1))) (j := ⟨r, by omega⟩)
      (by intro h; simp [Fin.ext_iff] at h; omega)
    simpa using this
  have hvK : ∀ r, t ≤ r → r ≤ k → v r ∈ K :=
    fun r h1 h2 => Submodule.subset_span ⟨r, ⟨h1, h2⟩, rfl⟩
  have hxK : x ∈ Kᗮ := hperp x hx
  -- `w - K.starProjection w` is the projection onto span{v_t, …, v_k}ᗮ
  have hQK : ∀ w : CompositeLB.DetLip.E d, K.starProjection w ∈ K := fun w => K.starProjection_apply_mem w
  have hPperp : ∀ w : CompositeLB.DetLip.E d, w - K.starProjection w ∈ Kᗮ :=
    fun w => Submodule.sub_starProjection_mem_orthogonal w
  have hPlow : ∀ w : CompositeLB.DetLip.E d, ∀ s, s < t →
      inner ℝ (w - K.starProjection w) (v s) = inner ℝ w (v s) := by
    intro w s hs
    rw [inner_sub_left, Submodule.inner_right_of_mem_orthogonal (hQK w) (hvperp s hs), sub_zero]
  have hPhigh : ∀ w : CompositeLB.DetLip.E d, ∀ r, t ≤ r → r ≤ k →
      inner ℝ (w - K.starProjection w) (v r) = 0 :=
    fun w r h1 h2 => Submodule.inner_left_of_mem_orthogonal (hvK r h1 h2) (hPperp w)
  have hnorm : ∀ w : CompositeLB.DetLip.E d, ‖w‖ ^ 2 = ‖w - K.starProjection w‖ ^ 2 + ‖K.starProjection w‖ ^ 2 := by
    intro w
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_real
      (Submodule.inner_left_of_mem_orthogonal (hQK w) (hPperp w))
    rw [sub_add_cancel] at h
    simpa only [sq] using h
  have hdist : ∀ w : CompositeLB.DetLip.E d,
      ‖x - w‖ ^ 2 = ‖x - (w - K.starProjection w)‖ ^ 2 + ‖K.starProjection w‖ ^ 2 := by
    intro w
    have hin : inner ℝ (x - (w - K.starProjection w)) (K.starProjection w) = 0 :=
      Submodule.inner_left_of_mem_orthogonal (hQK w) (Submodule.sub_mem _ hxK (hPperp w))
    have h := norm_sub_sq_eq_norm_sq_add_norm_sq_real hin
    rw [show x - (w - K.starProjection w) - K.starProjection w = x - w by abel] at h
    simpa only [sq] using h
  have hdist' : ∀ w : CompositeLB.DetLip.E d,
      ‖w - x‖ ^ 2 = ‖w - K.starProjection w - x‖ ^ 2 + ‖K.starProjection w‖ ^ 2 := by
    intro w
    rw [norm_sub_rev w x, norm_sub_rev (w - K.starProjection w) x]
    exact hdist w
  have hball : ∀ w : CompositeLB.DetLip.E d, w ∈ Metric.closedBall (0 : CompositeLB.DetLip.E d) 1 →
      w - K.starProjection w ∈ Metric.closedBall (0 : CompositeLB.DetLip.E d) 1 := by
    intro w hw
    rw [mem_closedBall_zero_iff] at hw ⊢
    have h := hnorm w
    nlinarith [norm_nonneg (w - K.starProjection w), norm_nonneg w,
      sq_nonneg ‖K.starProjection w‖]
  have hsplit : ∀ w : CompositeLB.DetLip.E d, hardF a k v δ w = hardFt a k v δ t w +
      1 / 8 * ((∑ r ∈ Finset.Ico t (k + 1),
        δ r * (inner ℝ w (v (r - 1)) - inner ℝ w (v r)) ^ 2) + δ k * (inner ℝ w (v k)) ^ 2) := by
    intro w
    unfold hardF hardFt
    rw [show Finset.Icc 1 k = Finset.Ico 1 (k + 1) by ext; simp,
      ← Finset.sum_Ico_consecutive _ ht (by omega : t ≤ k + 1)]
    ring
  have hFt_le : ∀ w : CompositeLB.DetLip.E d, hardFt a k v δ t w ≤ hardF a k v δ w := by
    intro w
    rw [hsplit w]
    have : 0 ≤ ∑ r ∈ Finset.Ico t (k + 1), δ r * (inner ℝ w (v (r - 1)) - inner ℝ w (v r)) ^ 2 := by
      apply Finset.sum_nonneg
      intro r _
      rcases hδ r with h | h <;> rw [h] <;> positivity
    have : 0 ≤ δ k * (inner ℝ w (v k)) ^ 2 := by
      rcases hδ k with h | h <;> rw [h] <;> positivity
    linarith
  have hF_P : ∀ w : CompositeLB.DetLip.E d, hardF a k v δ (w - K.starProjection w) =
      hardFt a k v δ t (w - K.starProjection w) := by
    intro w
    rw [hsplit, Finset.sum_eq_zero, hPhigh w k htk le_rfl]
    · simp
    intro r hr
    rw [Finset.mem_Ico] at hr
    rcases Nat.eq_or_lt_of_le hr.1 with h | h
    · subst h; rw [hδt, zero_mul]
    · rw [hPhigh w (r - 1) (by omega) (by omega), hPhigh w r (by omega) (by omega)]
      simp
  have hFt_P : ∀ w : CompositeLB.DetLip.E d, hardFt a k v δ t (w - K.starProjection w) = hardFt a k v δ t w := by
    intro w
    unfold hardFt
    rw [hPlow w 0 (by omega)]
    congr 2
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_Ico] at hr
    rw [hPlow w (r - 1) (by omega), hPlow w r (by omega)]
  constructor
  · rintro ⟨hu, hmin⟩
    have hQ0 : K.starProjection u = 0 := by
      have h := hmin _ (hball u hu)
      rw [hFt_P, hdist' u] at h
      have : β / 2 * ‖K.starProjection u‖ ^ 2 ≤ 0 := by linarith
      have h2 : ‖K.starProjection u‖ ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg ‖K.starProjection u‖]
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (K.starProjection u)])
    have hFu : hardF a k v δ u = hardFt a k v δ t u := by
      have := hF_P u; rw [hQ0, sub_zero] at this; exact this
    refine ⟨hu, fun w hw => ?_⟩
    rw [hFu]
    linarith [hmin w hw, hFt_le w]
  · rintro ⟨hu, hmin⟩
    refine ⟨hu, fun w hw => ?_⟩
    have h1 := hmin _ (hball w hw)
    rw [hF_P, hFt_P] at h1
    have h2 := hdist' w
    have h3 : β / 2 * ‖w - K.starProjection w - x‖ ^ 2 ≤ β / 2 * ‖w - x‖ ^ 2 := by
      have : 0 ≤ β / 2 := by positivity
      nlinarith [sq_nonneg ‖K.starProjection w‖]
    linarith [hFt_le u]
