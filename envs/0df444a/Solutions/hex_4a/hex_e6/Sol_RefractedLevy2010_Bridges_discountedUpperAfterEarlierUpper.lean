-- Prove2me | solution 1 for RefractedLevy2010.Bridges.discountedUpperAfterEarlierUpper
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:46:17.131077+00:00
-- url     : https://prove2.me/submissions/14f8e709-7c75-437f-aa12-e924c57addd3

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_2c.hex_12.Thm_RefractedLevy2010_Bridges_shiftedPassagePair

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem solution {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hR : ∀ t, ContinuousWithinAt (fun s => U s ω) (Ici t) t)
    (a b c q : ℝ) (hb : b ≤ a) :
    let H := upper U a ω
    let T := upper U b ω
    let L := lower U c ω
    let V := fun s => U (T.toNNReal+s)
    let hp := upper V a ω
    let lp := lower V c ω
    (if H < L then Real.exp (-q*H.toReal) else 0) =
      (if T < L then Real.exp (-q*T.toReal) * (if hp < lp then Real.exp (-q*hp.toReal) else 0) else 0) := by
  let H := upper U a ω
  let T := upper U b ω
  let L := lower U c ω
  let V := fun s => U (T.toNNReal+s)
  let hp := upper V a ω
  let lp := lower V c ω
  have hTH : T ≤ H := by
    apply le_iInf₂
    intro t ht
    exact (iInf_le _ t).trans (iInf_le _ ⟨ht.1,hb.trans_lt ht.2⟩)
  change (if H < L then Real.exp (-q*H.toReal) else 0) =
    (if T < L then Real.exp (-q*T.toReal) * (if hp < lp then Real.exp (-q*hp.toReal) else 0) else 0)
  by_cases hTL : T < L
  · have ht : T ≠ ⊤ := (hTL.trans_le le_top).ne
    have hTup : (T.toNNReal : ℝ≥0∞) = T := ENNReal.coe_toNNReal ht
    obtain ⟨hH,hL⟩ := Bridges.shiftedPassagePair U ω hR a c T.toNNReal
      (hTup.trans_le hTH) (hTup.trans_le hTL.le)
    change H = (T.toNNReal : ℝ≥0∞)+hp at hH
    change L = (T.toNNReal : ℝ≥0∞)+lp at hL
    rw [hTup] at hH hL
    have hI : H < L ↔ hp < lp := by
      rw [hH,hL]
      exact ENNReal.add_lt_add_iff_left ht
    by_cases hhp : hp < lp
    · have hreal : H.toReal = T.toReal + hp.toReal := by
        rw [hH, ENNReal.toReal_add ht (hhp.trans_le le_top).ne]
      rw [if_pos (hI.mpr hhp),if_pos hTL,if_pos hhp,hreal,← Real.exp_add]
      congr 1
      ring
    · simp [hTL,hI,hhp]
  · have hh : ¬ H < L := fun h => hTL (hTH.trans_lt h)
    rw [if_neg hh,if_neg hTL]
