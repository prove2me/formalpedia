-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.pushforward_rows
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:21:40.472123+00:00
-- url     : https://prove2.me/submissions/da7c2a56-c47b-4b82-ae63-fd3e6ce997a3

import Mathlib

theorem solution {n r : ℕ} (e : Fin r → Fin n) (W : Set (Fin r → ℝ)) (v : Fin n → ℝ) :
    let push : (Fin r → ℝ) → Fin n → ℝ := fun w j => ∑ s, if e s = j then w s else 0
    sSup ((fun p : Fin n → ℝ => ∑ j, p j * v j) '' (push '' W)) =
        sSup ((fun w : Fin r → ℝ => ∑ s, w s * v (e s)) '' W) ∧
      (W.Nonempty → (push '' W).Nonempty) ∧
      (W ⊆ stdSimplex ℝ (Fin r) → push '' W ⊆ stdSimplex ℝ (Fin n)) ∧
      (IsClosed W → W ⊆ stdSimplex ℝ (Fin r) → IsClosed (push '' W)) := by
  intro push
  have hval : ∀ (v' : Fin n → ℝ) (w : Fin r → ℝ),
      ∑ j, push w j * v' j = ∑ s, w s * v' (e s) := by
    intro v' w
    simp only [push, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]; simp
  have hcont : Continuous push := by
    refine continuous_pi fun j => continuous_finsetSum _ fun s _ => ?_
    exact continuous_if_const _ (fun _ => continuous_apply s) (fun _ => continuous_const)
  refine ⟨?_, fun h => h.image _, ?_, ?_⟩
  · rw [Set.image_image]
    congr 1
    exact Set.image_congr fun w _ => hval v w
  · intro hsub
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨fun j => Finset.sum_nonneg fun s _ => ?_, ?_⟩
    · split_ifs
      · exact (hsub hw).1 s
      · exact le_rfl
    · have := hval (fun _ => 1) w
      simp only [mul_one] at this
      rw [this]; exact (hsub hw).2
  · intro hc hsub
    exact ((isCompact_stdSimplex ℝ (Fin r)).of_isClosed_subset hc hsub).image hcont |>.isClosed
