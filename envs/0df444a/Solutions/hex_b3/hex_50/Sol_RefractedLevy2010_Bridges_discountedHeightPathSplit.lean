-- Prove2me | solution 1 for RefractedLevy2010.Bridges.discountedHeightPathSplit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:10:29.417142+00:00
-- url     : https://prove2.me/submissions/ae688f2f-d70c-422a-8363-1f111f1677c8

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_2c.hex_12.Thm_RefractedLevy2010_Bridges_shiftedPassagePair
import Theorems.hex_bf.hex_43.Thm_RefractedLevy2010_Bridges_distinctPassageNoFiniteTie

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem solution {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hR : ∀ t, ContinuousWithinAt (fun s => U s ω) (Ici t) t)
    (a b c q : ℝ) (hb : b ≤ c) (hca : c < a)
    (hc0 : c ≤ U 0 ω) (ha0 : U 0 ω ≤ a) :
    let H := upper U a ω
    let T := lower U c ω
    let L := lower U b ω
    let V := fun s => U (T.toNNReal+s)
    let hp := upper V a ω
    let lp := lower V b ω
    (if H < L then Real.exp (-q*H.toReal) else 0) =
      (if H < T then Real.exp (-q*H.toReal) else 0) +
      (if T < H then Real.exp (-q*T.toReal) * (if hp < lp then Real.exp (-q*hp.toReal) else 0) else 0) := by
  let H := upper U a ω
  let T := lower U c ω
  let L := lower U b ω
  let V := fun s => U (T.toNNReal+s)
  let hp := upper V a ω
  let lp := lower V b ω
  have hTL : T ≤ L := by
    apply le_iInf₂
    intro t ht
    exact (iInf_le _ t).trans (iInf_le _ ⟨ht.1,ht.2.trans_le hb⟩)
  change (if H < L then Real.exp (-q*H.toReal) else 0) =
      (if H < T then Real.exp (-q*H.toReal) else 0) +
      (if T < H then Real.exp (-q*T.toReal) * (if hp < lp then Real.exp (-q*hp.toReal) else 0) else 0)
  by_cases hHT : H < T
  · simp [hHT,hHT.trans_le hTL,not_lt.mpr hHT.le]
  by_cases hTH : T < H
  · have ht : T ≠ ⊤ := (hTH.trans_le le_top).ne
    have hTup : (T.toNNReal : ℝ≥0∞) = T := ENNReal.coe_toNNReal ht
    obtain ⟨hH,hL⟩ := Bridges.shiftedPassagePair U ω hR a b T.toNNReal
      (hTup.trans_le hTH.le) (hTup.trans_le hTL)
    change H = (T.toNNReal : ℝ≥0∞)+hp at hH
    change L = (T.toNNReal : ℝ≥0∞)+lp at hL
    rw [hTup] at hH hL
    have hI : H < L ↔ hp < lp := by
      rw [hH,hL]
      exact ENNReal.add_lt_add_iff_left ht
    by_cases hhp : hp < lp
    · have hreal : H.toReal = T.toReal + hp.toReal := by
        rw [hH, ENNReal.toReal_add ht (hhp.trans_le le_top).ne]
      simp only [hHT, hTH,hI,hhp,if_pos,if_neg,if_false,zero_add,hreal]
      rw [← Real.exp_add]
      congr 1
      ring
    · simp [hHT,hTH,hI,hhp]
  · have he : T = H := le_antisymm (le_of_not_gt hHT) (le_of_not_gt hTH)
    have htop : H = ⊤ := Bridges.distinctPassageNoFiniteTie U ω hR a c hc0 ha0 hca he
    have htTop : T = ⊤ := he.trans htop
    simp [hHT,hTH,htop,htTop]
