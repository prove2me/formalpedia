-- Prove2me | solution 1 for FoundationsML.MultiClass.proj1_kernel_class_eq_ball
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:44:40.081833+00:00
-- url     : https://prove2.me/submissions/afd9d58a-3109-4708-a16e-cf58db5b3e7b

import Mathlib
import Definitions.hex_21.hex_dc.Def_FoundationsML_MultiClass_Proj1
import Definitions.hex_16.hex_68.Def_FoundationsML_MultiClass_KernelHypothesisClass

open FoundationsML.MultiClass

theorem solution {X Hb : Type*} [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb]
    (Φ : X → Hb) (k : ℕ) (hk : 0 < k) (p Λ : ℝ) (hp : 1 ≤ p) :
    Proj1 (KernelHypothesisClass Φ k p Λ) =
      {g : X → ℝ | ∃ w : Hb, ‖w‖ ≤ Λ ∧ g = fun x => (inner (𝕜 := ℝ) w (Φ x) : ℝ)} := by
  classical
  have hp0 : 0 < p := by linarith
  ext g
  constructor
  · rintro ⟨h, ⟨W, hW, rfl⟩, y, rfl⟩
    refine ⟨W y, ?_, rfl⟩
    refine le_trans ?_ hW
    unfold GroupNormLp
    have h1 : ‖W y‖ = (‖W y‖ ^ p) ^ (1 / p) := by
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
    rw [h1]
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    exact Finset.single_le_sum (f := fun l => ‖W l‖ ^ p) (fun l _ => by positivity)
      (Finset.mem_univ y)
  · rintro ⟨w, hw, rfl⟩
    set y : Fin k := ⟨0, hk⟩
    refine ⟨_, ⟨fun l => if l = y then w else 0, ?_, rfl⟩, y, ?_⟩
    · unfold GroupNormLp
      have hs : ∑ l, ‖(if l = y then w else 0)‖ ^ p = ‖w‖ ^ p := by
        rw [Finset.sum_eq_single y]
        · simp
        · intro l _ hl; simp [hl, Real.zero_rpow hp0.ne']
        · intro h; exact absurd (Finset.mem_univ y) h
      rw [hs, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
      exact hw
    · funext x; simp
