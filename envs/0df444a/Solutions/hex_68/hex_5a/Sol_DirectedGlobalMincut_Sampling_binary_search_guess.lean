-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.binary_search_guess
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:28:43.264625+00:00
-- url     : https://prove2.me/submissions/6a346ef0-2e90-43ef-bdb9-cd81034d357b

import Mathlib
import Theorems.hex_21.hex_e0.Thm_DirectedGlobalMincut_Sampling_dominates_iff_cuts

open Classical
open DirectedGlobalMincut.Sampling

namespace BSG

variable {n m : ℕ}

theorem part1 (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (lam : ℝ)
    (hcut : ∀ S, IsRootedCut r S → lam ≤ ∑ e ∈ G.enteringArcs S, w e)
    (hmin : ∃ S, IsRootedCut r S ∧ ∑ e ∈ G.enteringArcs S, w e = lam)
    (L : ℝ) (hL : 0 < L) : Dominates G r (fun e => w e / L) ↔ L ≤ lam := by
  rw [dominates_iff_cuts]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨S, hS, hSeq⟩ := hmin
    have := h S hS
    rw [← Finset.sum_div, hSeq, le_div_iff₀ hL, one_mul] at this
    exact this
  · intro hLl
    refine ⟨fun e => div_nonneg (hw e) hL.le, fun S hS => ?_⟩
    rw [← Finset.sum_div, le_div_iff₀ hL, one_mul]
    exact hLl.trans (hcut S hS)

end BSG

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (lam : ℝ) (hlam : 1 ≤ lam)
    (hcut : ∀ S, IsRootedCut r S → lam ≤ ∑ e ∈ G.enteringArcs S, w e)
    (hmin : ∃ S, IsRootedCut r S ∧ ∑ e ∈ G.enteringArcs S, w e = lam) :
    (∀ L : ℝ, 0 < L → (Dominates G r (fun e => w e / L) ↔ L ≤ lam)) ∧
    ∃ j : ℕ, Dominates G r (fun e => w e / (5 / 4 : ℝ) ^ j) ∧
      ¬ Dominates G r (fun e => w e / (5 / 4 : ℝ) ^ (j + 1)) ∧
      (5 / 4 : ℝ) ^ j ≤ lam ∧ lam < 4 / 3 * (5 / 4 : ℝ) ^ j := by
  have P := BSG.part1 G r w hw lam hcut hmin
  refine ⟨P, ?_⟩
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near hlam (by norm_num : (1 : ℝ) < 5 / 4)
  have hpos : ∀ k : ℕ, (0 : ℝ) < (5 / 4 : ℝ) ^ k := fun k => by positivity
  refine ⟨j, (P _ (hpos j)).2 hj1, fun h => ?_, hj1, ?_⟩
  · have := (P _ (hpos (j + 1))).1 h
    linarith
  · have hj0 := hpos j
    rw [pow_succ] at hj2
    nlinarith
