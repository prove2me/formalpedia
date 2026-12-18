-- Prove2me | solution 1 for NSWUGHard.claim_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:52:11.104204+00:00
-- url     : https://prove2.me/submissions/fa963d1c-282f-4fac-90e8-11cb2de5a027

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



lemma card_pair_all : ∀ (i₁ i₂ : Fin 4), i₁ ≠ i₂ → ∀ (j₁ j₂ : Fin 3),
    (Finset.univ.filter (fun w : Fin 4 → Fin 3 => w i₁ = j₁ ∧ w i₂ = j₂)).card = 9 := by
  decide

lemma card_single_all : ∀ (i : Fin 4) (j : Fin 3),
    (Finset.univ.filter (fun w : Fin 4 → Fin 3 => w i = j)).card = 27 := by
  decide

lemma sum_etaPrime (ε : ℝ) (s : Finset (Fin 4 → Fin 3)) :
    ∑ w ∈ s, etaPrime ε w = (1 - ε) * (((s.filter P).card : ℝ) / 9) + ε * ((s.card : ℝ) / 81) := by
  unfold etaPrime mu4
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_eta]
  simp only [Finset.sum_const, nsmul_eq_mul]; ring

lemma eta_nonneg (w : Fin 4 → Fin 3) : 0 ≤ eta w := by unfold eta; split_ifs <;> norm_num

end NSWUGHard.DT31

open NSWUGHard NSWUGHard.DT31 in
theorem solution (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsBalanced (q := 2) (k := 4) (etaPrime ε) ∧
      IsPairwiseIndependent (q := 2) (k := 4) (etaPrime ε) ∧
      (∀ w : Fin 4 → Fin 3, ε / 81 ≤ etaPrime ε w) ∧
      1 - ε ≤ ∑ w ∈ Finset.univ.filter (fun w : Fin 4 → Fin 3 => ∃ t, w t = 0), etaPrime ε w := by
  have hlow : ∀ w : Fin 4 → Fin 3, ε / 81 ≤ etaPrime ε w := by
    intro w; unfold etaPrime mu4
    have := eta_nonneg w
    nlinarith
  have hprob : IsProbDist (q := 2) (k := 4) (etaPrime ε) := by
    refine ⟨fun w => le_trans (by positivity) (hlow w), ?_⟩
    rw [sum_etaPrime, card_univ]; norm_num
  refine ⟨⟨hprob, fun i j => ?_⟩, ⟨hprob, fun i₁ i₂ h j₁ j₂ => ?_⟩, hlow, ?_⟩
  · rw [sum_etaPrime, card_single, card_single_all]; norm_num; ring
  · rw [sum_etaPrime, card_pair i₁ i₂ h, card_pair_all i₁ i₂ h]; norm_num; ring
  · rw [sum_etaPrime, card_zero]
    have : (0:ℝ) ≤ ε * (((Finset.univ.filter (fun w : Fin 4 → Fin 3 => ∃ t, w t = 0)).card : ℝ) / 81) := by
      positivity
    norm_num; linarith
