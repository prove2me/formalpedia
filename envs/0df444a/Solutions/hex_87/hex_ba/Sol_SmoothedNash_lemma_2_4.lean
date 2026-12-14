-- Prove2me | solution 1 for SmoothedNash.lemma_2_4
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:03.524735+00:00
-- url     : https://prove2.me/submissions/b1a45375-29dc-41ba-9d10-1cc0a4ad4240

import Mathlib
import Definitions.hex_af.hex_70.Def_SmoothedNash_Game
import Definitions.hex_3b.hex_9c.Def_SmoothedNash_IsEpsNash
import Definitions.hex_29.hex_de.Def_SmoothedNash_SupportProfile
import Definitions.hex_cd.hex_de.Def_SmoothedNash_InK
import Definitions.hex_a8.hex_d7.Def_SmoothedNash_rho
import Definitions.hex_6b.hex_1e.Def_SmoothedNash_PassesTest

open SmoothedNash Finset

private lemma average_devPayoff {m n : ℕ} (u : Game m n) (c : Fin m → Fin n → ℝ)
    (i : Fin m) :
    ∑ b, c i b * devPayoff u c i b =
      AGT.expectedPayoff (S := fun _ : Fin m => Fin n) u c i := by
  unfold devPayoff AGT.expectedPayoff
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro s _
  -- For a fixed pure profile s, only the deviation to s i contributes.
  have hprob (b : Fin n) :
      AGT.profileProb (S := fun _ : Fin m => Fin n) (Function.update c i (pureStrat b)) s =
        pureStrat b (s i) * ∏ j ∈ univ.erase i, c j (s j) := by
    unfold AGT.profileProb
    rw [← Finset.mul_prod_erase _ _ (mem_univ i), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl ?_
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [Finset.sum_eq_single_of_mem (s i) (mem_univ _)]
  · rw [hprob, show pureStrat (s i) (s i) = 1 by simp [pureStrat], one_mul, ← mul_assoc]
    unfold AGT.profileProb
    rw [← Finset.mul_prod_erase univ (fun j => c j (s j)) (mem_univ i)]
  · intro b _ hb
    rw [hprob]
    simp [pureStrat, Ne.symm hb]

theorem solution {m n : ℕ} (u : Game m n) (A : SupportProfile m n) (t : ℕ)
    (c : Fin m → Fin n → ℝ) (hc : InK A c) (hpass : PassesTest u A (2 * rho m t) c) :
    IsEpsNash u (2 * rho m t) c := by
  refine ⟨hc.1, ?_⟩
  intro i a
  obtain ⟨α, _, hin, hout⟩ := hpass i
  have upper : devPayoff u c i a ≤ devPayoff u c i α + 2 * rho m t := by
    by_cases ha : a ∈ A.1 i
    · exact (hin a ha).2
    · exact hout a ha
  refine upper.trans (add_le_add_left ?_ _)
  calc
    devPayoff u c i α = ∑ b, c i b * devPayoff u c i α := by
      rw [← Finset.sum_mul, (hc.1 i).2, one_mul]
    _ ≤ ∑ b, c i b * devPayoff u c i b := by
      refine Finset.sum_le_sum ?_
      intro b _
      by_cases hb : b ∈ A.1 i
      · exact mul_le_mul_of_nonneg_left (hin b hb).1 ((hc.1 i).1 b)
      · simp [hc.2 i b hb]
    _ = AGT.expectedPayoff (S := fun _ : Fin m => Fin n) u c i := average_devPayoff u c i
