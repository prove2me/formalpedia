-- Prove2me | solution 1 for AgriChain.LandAlloc.sym_chain_prices
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T16:49:01.561516+00:00
-- url     : https://prove2.me/submissions/a7811001-ed90-41f2-8ad2-f08b12edfb09

import Mathlib
import Definitions.hex_cb.hex_f9.Def_AgriChain_LandAlloc_Model

open AgriChain.LandAlloc

theorem solution (pe po c K : ℝ) (hK : 0 < K) (hpo : 0 ≤ po) (hpoc : po ≤ pe - c)
    (y1 y2 : ℝ) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) :
    wtp1 (symChain pe po c K) y1 y2 = wtp2 (symChain pe po c K) y1 y2 ∧
      finalPrices (symChain pe po c K) y1 y2 = (wtp2 (symChain pe po c K) y1 y2, po) := by
  have hm : min K (max (y1 + y2 - K) 0) ≤ min K (y1 + y2) :=
    min_le_min le_rfl (max_le (by linarith) (by linarith))
  have hset : wtpSet1 (symChain pe po c K) y1 y2 = wtpSet2 (symChain pe po c K) y1 y2 := by
    ext p
    simp only [wtpSet1, wtpSet2, Set.mem_setOf_eq, g1, g2, symChain]
    have hc : 0 ≤ pe - c - po := by linarith
    have hmm := mul_le_mul_of_nonneg_left hm hc
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun p1 hp1 => ?_⟩
      have h3' := h3 (p + 1) (by linarith)
      have hn : ¬ (p + 1 ≤ po) := by linarith
      simp only [h1, hn, ↓reduceIte] at h3'
      by_cases hp : p ≤ po
      · have e : p = po := le_antisymm hp h1
        subst e
        simp only [hp1, le_refl, ↓reduceIte]; linarith
      · simp only [hp, hp1, ↓reduceIte]; linarith
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun p2 hp2 => ?_⟩
      have h3' := h3 po le_rfl
      have hn : ¬ (p2 ≤ po) := by linarith
      simp only [h1, hn, le_refl, ↓reduceIte] at h3' ⊢
      by_cases hp : p ≤ po
      · have e : p = po := le_antisymm hp h1
        subst e; linarith
      · simp only [hp, ↓reduceIte] at h3'; linarith
  have hw : wtp1 (symChain pe po c K) y1 y2 = wtp2 (symChain pe po c K) y1 y2 := by
    unfold wtp1 wtp2; rw [hset]
  refine ⟨hw, ?_⟩
  unfold finalPrices
  rw [if_pos hw.symm.le]
  rfl
