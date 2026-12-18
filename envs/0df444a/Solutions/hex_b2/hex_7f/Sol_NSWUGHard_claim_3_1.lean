-- Prove2me | solution 1 for NSWUGHard.claim_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:50:11.987154+00:00
-- url     : https://prove2.me/submissions/d2e23628-c6af-411f-a9de-aa6e2fd0353d

import Mathlib
import Definitions.hex_77.hex_d7.Def_NSWUGHard_Eta
import Definitions.hex_f5.hex_24.Def_NSWUGHard_Balanced

noncomputable section
open Classical

namespace NSWUGHard.DT31

open NSWUGHard

def P (w : Fin 4 → Fin 3) : Prop := w 2 = w 0 + w 1 ∧ w 3 = w 0 + 2 * w 1

instance : DecidablePred P := fun w => by unfold P; infer_instance

lemma sum_eta (s : Finset (Fin 4 → Fin 3)) :
    ∑ w ∈ s, eta w = ((s.filter P).card : ℝ) / 9 := by
  unfold eta
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [div_eq_mul_one_div]
  have : s.filter (fun w : Fin 4 → Fin 3 => w 2 = w 0 + w 1 ∧ w 3 = w 0 + 2 * w 1) = s.filter P := by
    ext w; simp [P]
  rw [this]; ring

lemma card_pair : ∀ (i₁ i₂ : Fin 4), i₁ ≠ i₂ → ∀ (j₁ j₂ : Fin 3),
    ((Finset.univ.filter (fun w : Fin 4 → Fin 3 => w i₁ = j₁ ∧ w i₂ = j₂)).filter P).card = 1 := by
  decide

lemma card_single : ∀ (i : Fin 4) (j : Fin 3),
    ((Finset.univ.filter (fun w : Fin 4 → Fin 3 => w i = j)).filter P).card = 3 := by
  decide

lemma card_univ : ((Finset.univ : Finset (Fin 4 → Fin 3)).filter P).card = 9 := by decide

lemma card_zero :
    ((Finset.univ.filter (fun w : Fin 4 → Fin 3 => ∃ t, w t = 0)).filter P).card = 9 := by decide

end NSWUGHard.DT31

open NSWUGHard NSWUGHard.DT31 in
theorem solution :
    IsBalanced (q := 2) (k := 4) eta ∧ IsPairwiseIndependent (q := 2) (k := 4) eta ∧
      ∑ w ∈ Finset.univ.filter (fun w : Fin 4 → Fin 3 => ∃ t, w t = 0), eta w = 1 := by
  have hprob : IsProbDist (q := 2) (k := 4) eta := by
    refine ⟨fun w => ?_, ?_⟩
    · unfold eta; split_ifs <;> norm_num
    · rw [sum_eta, card_univ]; norm_num
  refine ⟨⟨hprob, fun i j => ?_⟩, ⟨hprob, fun i₁ i₂ h j₁ j₂ => ?_⟩, ?_⟩
  · rw [sum_eta, card_single]; norm_num
  · rw [sum_eta, card_pair i₁ i₂ h]; norm_num
  · rw [sum_eta, card_zero]; norm_num

