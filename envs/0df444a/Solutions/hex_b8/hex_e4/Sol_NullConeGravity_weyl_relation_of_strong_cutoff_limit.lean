-- Prove2me | solution 1 for NullConeGravity.weyl_relation_of_strong_cutoff_limit
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T00:52:31.958051+00:00
-- url     : https://prove2.me/submissions/686d1757-0bd8-460a-8abf-f4509245422b

import Mathlib

open Filter
open scoped Topology InnerProductSpace

section
variable {I H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

private theorem strong_apply₂ {f : Filter I}
    (A B : I → H →L[ℂ] H) (A₀ B₀ : H →L[ℂ] H) (C : ℝ)
    (bounded : ∀ i, ‖A i‖ ≤ C)
    (hA : ∀ x, Tendsto (fun i => A i x) f (𝓝 (A₀ x)))
    (hB : ∀ x, Tendsto (fun i => B i x) f (𝓝 (B₀ x))) (x : H) :
    Tendsto (fun i => A i (B i x)) f (𝓝 (A₀ (B₀ x))) := by
  have hnorm : Tendsto (fun i => ‖B i x - B₀ x‖) f (𝓝 (0 : ℝ)) := by
    simpa using ((hB x).sub (tendsto_const_nhds (x := B₀ x))).norm
  let err := fun i => A i (B i x) - A i (B₀ x)
  have herr : Tendsto err f (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    simp only [sub_zero]
    refine squeeze_zero (g := fun i => C * ‖B i x - B₀ x‖)
      (fun _ => norm_nonneg _) (fun i => ?_) ?_
    · change ‖A i (B i x) - A i (B₀ x)‖ ≤ C * ‖B i x - B₀ x‖
      rw [← map_sub]
      exact ((A i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (bounded i) (norm_nonneg _))
    · simpa using hnorm.const_mul C
  have hs := herr.add (hA (B₀ x))
  simpa [err] using hs

end

theorem solution {I H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {f : Filter I} [f.NeBot]
    (A B : I → H →L[ℂ] H) (A₀ B₀ : H →L[ℂ] H) (phase : ℂ)
    (boundA : ∀ i, ‖A i‖ ≤ 1) (boundB : ∀ i, ‖B i‖ ≤ 1)
    (hA : ∀ x, Tendsto (fun i => A i x) f (𝓝 (A₀ x)))
    (hB : ∀ x, Tendsto (fun i => B i x) f (𝓝 (B₀ x)))
    (defect : ∀ x, Tendsto (fun i => A i (B i x) - phase • B i (A i x)) f (𝓝 0)) :
    ∀ x, A₀ (B₀ x) = phase • B₀ (A₀ x) := by
  intro x
  have left := strong_apply₂ A B A₀ B₀ 1 boundA hA hB x
  have right := strong_apply₂ B A B₀ A₀ 1 boundB hB hA x
  have both := left.sub (right.const_smul phase)
  exact sub_eq_zero.mp (tendsto_nhds_unique both (defect x))

