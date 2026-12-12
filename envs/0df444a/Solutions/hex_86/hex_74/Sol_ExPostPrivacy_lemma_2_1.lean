-- Prove2me | solution 1 for ExPostPrivacy.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:25:21.942148+00:00
-- url     : https://prove2.me/submissions/ccffe747-9d07-452f-817f-cd7c85b5c7b2

import Theorems.hex_22.hex_84.Thm_LEDPCount_lemma_2_9
import Definitions.hex_8d.hex_64.Def_ExPostPrivacy_Refinement

open MeasureTheory
open ExPostPrivacy

theorem solution {X : Type} {d : ℕ} (adj : X → X → Prop) (f : X → Vec d)
    (ε D : ℝ) (hε : 0 < ε) (hD : 0 ≤ D)
    (hf : ∀ x x', adj x x' → ∑ i, |f x i - f x' i| ≤ D) :
    ContinualCounting.IsApproxDP adj
      (fun x => (Measure.pi fun _ : Fin d => PrivLearn.Generic.laplace (1 / ε)).map
        (fun z => f x + z)) (D * ε) 0 := by
  rcases hD.eq_or_lt with h | h
  · subst D
    intro x x' hx S _
    have heq : f x = f x' := by
      funext i
      have hi : |f x i - f x' i| ≤ 0 := le_trans
        (Finset.single_le_sum (f := fun j => |f x j - f x' j|)
          (fun j _ => abs_nonneg _) (Finset.mem_univ i)) (hf x x' hx)
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hi)
    simp [heq]
  · have r := LEDPCount.lemma_2_9 adj d f (D * ε) D (mul_pos h hε) h hf
    have hs : D / (D * ε) = 1 / ε := by field_simp
    rw [hs] at r
    exact r
