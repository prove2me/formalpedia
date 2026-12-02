-- Prove2me | solution 1 for SilverRateLB.lemma_2_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:44:55.178788+00:00
-- url     : https://prove2.me/submissions/76e09e47-7d0b-4617-b999-dc411fdc4361
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_4c.hex_54.Def_SilverRateLB_V
import Definitions.hex_80.hex_09.Def_SilverRateLB_aOf
import Definitions.hex_36.hex_47.Def_SilverRateLB_gapMass
import Definitions.hex_15.hex_d1.Def_SilverRateLB_worstCaseRate
import Theorems.hex_5d.hex_b0.Thm_SilverRateLB_lemma_3_2
import Theorems.hex_79.hex_9f.Thm_SilverRateLB_sec_A_3_chain_properties

section
namespace SilverRateLB.Dev.Common
open SilverRateLB

lemma hAt_nonneg {H : List ℝ} (hH : ∀ h ∈ H, 0 ≤ h) (t : ℕ) : 0 ≤ hAt H t := by
  unfold hAt
  by_cases h : t - 1 < H.length
  · rw [List.getD_eq_getElem _ _ h]; exact hH _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (by omega)]

lemma gapMass_nonneg {H : List ℝ} (hH : ∀ h ∈ H, 0 ≤ h) (T : Finset ℕ) (i : ℕ) :
    0 ≤ gapMass H T i :=
  Finset.sum_nonneg fun t _ => hAt_nonneg hH t

lemma tIdx_mem (H : List ℝ) (T : Finset ℕ) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ T.card) :
    tIdx H T i ∈ T := by
  unfold tIdx
  rw [if_neg (by omega)]
  have : i - 1 < (T.sort (· ≤ ·)).length := by simp [Finset.length_sort]; omega
  rw [List.getD_eq_getElem _ _ this]
  exact (Finset.mem_sort _).mp (List.getElem_mem this)

lemma ckptStep_gt {H : List ℝ} {T : Finset ℕ} (hT : IsAdmissible H T) {i : ℕ} (h1 : 1 ≤ i)
    (h2 : i ≤ T.card) : 2 < ckptStep H T i :=
  (hT _ (tIdx_mem H T h1 h2)).2.2

end SilverRateLB.Dev.Common
end

section
open scoped ENNReal

namespace SilverRateLB.Dev.E24
open SilverRateLB

lemma chainD_eq_prod (a c : ℝ) (H : List ℝ) (T : Finset ℕ) (k : ℕ) :
    chainD a c H T (k + 1) = ∏ i ∈ Finset.Icc 1 k,
      (ckptStep H T i - 2) / (c * (a + gapMass H T i)) := by
  induction k with
  | zero => simp [chainD]
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ← ih]
    simp only [chainD]

lemma gapList_nonneg {H : List ℝ} (hH : ∀ h ∈ H, 0 ≤ h) (T : Finset ℕ) (i : ℕ) :
    ∀ h ∈ gapList H T i, 0 ≤ h := by
  intro h hh
  unfold gapList at hh
  exact hH h (List.mem_of_mem_drop (List.mem_of_mem_take hh))

theorem chk_lemma_2_4 (ε γ : ℝ) (hε : 0 < ε) (hγ : 0 < γ) (H : List ℝ) (hH : ∀ h ∈ H, 0 ≤ h)
    (T : Finset ℕ) (hT : IsAdmissible H T) :
    ENNReal.ofReal (1 / (4 * (1 + gapMass H T (T.card + 1))) *
        ∏ i ∈ Finset.Icc 1 T.card,
          ((ckptStep H T i - 2) / (cOf ε γ * (aOf ε γ + gapMass H T i))) ^ 2)
      ≤ worstCaseRate 1 H := by
  have hex : ∀ i : ℕ, ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (τ : ℝ), i ∈ Finset.Icc 1 T.card →
      IsLocalHard (aOf ε γ) (cOf ε γ) (gapList H T i) (ckptStep H T i) f τ := by
    intro i
    by_cases hi : i ∈ Finset.Icc 1 T.card
    · rw [Finset.mem_Icc] at hi
      obtain ⟨f, τ, h⟩ := lemma_3_2 ε γ hε hγ (gapList H T i) (gapList_nonneg hH T i)
        (ckptStep H T i) (Common.ckptStep_gt hT hi.1 hi.2)
      exact ⟨f, τ, fun _ => h⟩
    · exact ⟨fun _ => 0, 0, fun h => absurd h hi⟩
  choose f τ hf using hex
  obtain ⟨⟨h0, hmin⟩, hsm, hfin⟩ := sec_A_3_chain_properties ε γ hε hγ H hH T hT f τ hf
  set F := chainObjective (aOf ε γ) (cOf ε γ) H T f τ with hF
  set e1 : EuclideanSpace ℝ (Fin (T.card + 1)) := EuclideanSpace.single 0 1 with he1
  have hne : e1 ≠ 0 := by
    intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin (T.card + 1)) => x 0) h
    simp [he1] at this
  have hnorm : ‖e1 - 0‖ ^ 2 = 1 := by simp [he1]
  have hD := chainD_eq_prod (aOf ε γ) (cOf ε γ) H T T.card
  have hle : ENNReal.ofReal ((F (gdRun F H e1) - F 0) / (1 / 2 * ‖e1 - 0‖ ^ 2)) ≤
      worstCaseRate 1 H := by
    unfold worstCaseRate
    refine le_iSup_of_le (T.card + 1) ?_
    refine le_iSup_of_le F ?_
    refine le_iSup_of_le hsm ?_
    refine le_iSup_of_le 0 ?_
    refine le_iSup_of_le hmin ?_
    refine le_iSup_of_le e1 ?_
    refine le_iSup_of_le hne ?_
    exact le_rfl
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hle
  rw [hnorm, h0, Finset.prod_pow, ← hD]
  have hs : 0 ≤ gapMass H T (T.card + 1) := Common.gapMass_nonneg hH _ _
  generalize gapMass H T (T.card + 1) = s at hs hfin ⊢
  generalize chainD (aOf ε γ) (cOf ε γ) H T (T.card + 1) = D at hfin ⊢
  generalize F (gdRun F H e1) = X at hfin ⊢
  have hden : 0 < 4 * (1 + s) := by positivity
  have h1 : 1 / (4 * (1 + s)) * D ^ 2 = D ^ 2 / (4 * (1 + s)) := by ring
  have h2 : (X - 0) / (1 / 2 * 1) = 2 * X := by ring
  have h3 : 0 ≤ D ^ 2 / (4 * (1 + s)) := by positivity
  rw [h1, h2]
  linarith

end SilverRateLB.Dev.E24
end
theorem solution : type_of% @SilverRateLB.Dev.E24.chk_lemma_2_4 := @SilverRateLB.Dev.E24.chk_lemma_2_4
