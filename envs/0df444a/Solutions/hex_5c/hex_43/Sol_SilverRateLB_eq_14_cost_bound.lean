-- Prove2me | solution 1 for SilverRateLB.eq_14_cost_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:42:36.713095+00:00
-- url     : https://prove2.me/submissions/227fd730-1719-4a6b-814f-89fb07e315a2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_4c.hex_54.Def_SilverRateLB_V
import Definitions.hex_80.hex_09.Def_SilverRateLB_aOf
import Definitions.hex_15.hex_d1.Def_SilverRateLB_worstCaseRate
import Theorems.hex_93.hex_e8.Thm_SilverRateLB_lemma_2_4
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

namespace SilverRateLB.Dev.E14
open SilverRateLB

theorem chk_eq_14_cost_bound (ε γ : ℝ) (hε : 0 < ε) (hγ : 0 < γ) (H : List ℝ)
    (hH : ∀ h ∈ H, 0 ≤ h) (T : Finset ℕ) (hT : IsAdmissible H T) (Λ : ℝ) (hΛ : aOf ε γ ≤ Λ) :
    ENNReal.ofReal (cOf ε γ ^ 2 * (Λ - 1) / ckptCost (aOf ε γ) (cOf ε γ) Λ H T ^ 2)
      ≤ worstCaseRate 1 H := by
  have h24 := lemma_2_4 ε γ hε hγ H hH T hT
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h24
  have hc : 0 < cOf ε γ := Real.sqrt_pos.2 (by positivity)
  have ha : 2 ≤ aOf ε γ := le_max_left _ _
  generalize cOf ε γ = c at hc ⊢
  generalize aOf ε γ = a at ha hΛ ⊢
  have hs : 0 ≤ gapMass H T (T.card + 1) := Common.gapMass_nonneg hH _ _
  generalize hsdef : gapMass H T (T.card + 1) = s at hs ⊢
  have hr : ∀ i ∈ Finset.Icc 1 T.card,
      0 < (ckptStep H T i - 2) / (c * (a + gapMass H T i)) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have := Common.ckptStep_gt hT hi.1 hi.2
    have := Common.gapMass_nonneg hH T i
    apply div_pos <;> [linarith; positivity]
  have hPP : 0 < ∏ i ∈ Finset.Icc 1 T.card, (ckptStep H T i - 2) / (c * (a + gapMass H T i)) :=
    Finset.prod_pos hr
  generalize hPPdef : (∏ i ∈ Finset.Icc 1 T.card,
    (ckptStep H T i - 2) / (c * (a + gapMass H T i))) = PP at hPP
  have hQ : ckptCost a c Λ H T = c * (Λ + s) / PP := by
    unfold ckptCost
    rw [hsdef, div_eq_mul_inv, ← hPPdef, ← Finset.prod_inv_distrib]
    congr 1
    exact Finset.prod_congr rfl (fun i _ => (inv_div _ _).symm)
  rw [Finset.prod_pow, hPPdef, hQ]
  have key : 4 * (Λ - 1) * (1 + s) ≤ (Λ + s) ^ 2 := by nlinarith [sq_nonneg (Λ - 1 - (1 + s))]
  have e : 1 / (4 * (1 + s)) * PP ^ 2 * (c * (Λ + s) / PP) ^ 2 =
      c ^ 2 * (Λ + s) ^ 2 / (4 * (1 + s)) := by
    field_simp
  have hpos : 0 < (c * (Λ + s) / PP) ^ 2 := by
    have : 0 < Λ + s := by linarith
    positivity
  rw [div_le_iff₀ hpos]
  have e2 : 1 / (4 * (1 + s)) * PP ^ 2 * (c * (Λ + s) / PP) ^ 2 =
      c ^ 2 * (Λ + s) ^ 2 / (4 * (1 + s)) := e
  rw [e2, le_div_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left key (sq_nonneg c)
  nlinarith [this]

end SilverRateLB.Dev.E14
end
theorem solution : type_of% @SilverRateLB.Dev.E14.chk_eq_14_cost_bound := @SilverRateLB.Dev.E14.chk_eq_14_cost_bound
