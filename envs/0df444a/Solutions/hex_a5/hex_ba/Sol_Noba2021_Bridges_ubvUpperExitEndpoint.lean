-- Prove2me | solution 1 for Noba2021.Bridges.ubvUpperExitEndpoint
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:57:47.534631+00:00
-- url     : https://prove2.me/submissions/f224115f-74c4-46cc-89b8-2889bcbf42c6

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_a5.hex_1b.Thm_Noba2021_Bridges_ubvStrictPassageZero
import Theorems.hex_f8.hex_df.Thm_Noba2021_Bridges_bandExitClassification
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a : ℝ) (ha : 0 < a) (hBV : ¬ BV M) :
    phiUp M q a a = 1 ∧ phiDown M q a a = 0 := by
  let Y (t : ℝ≥0) (ω : Ω) := a+M.X t ω
  have he (ω : Ω) : firstAbove Y a ω = firstAbove M.X 0 ω := by
    unfold firstAbove
    congr 1
    ext t
    constructor
    · rintro ⟨s,hs,h,rfl⟩
      exact ⟨s,hs,by dsimp [Y] at h; linarith,rfl⟩
    · rintro ⟨s,hs,h,rfl⟩
      exact ⟨s,hs,by dsimp [Y]; linarith,rfl⟩
  have hU := Noba2021.Bridges.ubvStrictPassageZero M hBV
  have H : ∀ᵐ ω ∂P, firstAbove Y a ω = 0 ∧ 0 < firstBelow Y 0 ω := by
    filter_upwards [hU,M.levy.cadlag_ae] with ω ho hc
    have hz : Y 0 ω = a := by simp [Y,M.levy.start_zero]
    obtain ⟨_,_,hd,_⟩ := Noba2021.Bridges.bandExitClassification (fun t => Y t ω) a ha
      (by rw [hz]; exact ⟨ha.le,le_rfl⟩) (fun t => continuousWithinAt_const.add (hc t).1)
    refine ⟨(he ω).trans ho.1,?_⟩
    by_contra! h
    have hzero : firstBelow (fun t (_ : Unit) => Y t ω) 0 () = 0 :=
      le_antisymm h bot_le
    exact ha.not_ge (hz ▸ hd 0 hzero)
  constructor
  · unfold phiUp
    have h : (fun ω => if firstAbove Y a ω < firstBelow Y 0 ω then
        disc q (firstAbove Y a ω) else 0) =ᵐ[P] fun _ => (1:ℝ) := by
      filter_upwards [H] with ω ho
      simp only [ho.1,if_pos ho.2]
      simp [disc]
    rw [show (∫ ω, if firstAbove Y a ω < firstBelow Y 0 ω then
      disc q (firstAbove Y a ω) else 0 ∂P) = 1 from
      (integral_congr_ae h).trans (by simp)]
  · unfold phiDown
    have h : (fun ω => if firstBelow Y 0 ω < firstAbove Y a ω then
      disc q (firstBelow Y 0 ω) else 0) =ᵐ[P] fun _ => (0:ℝ) := by
      filter_upwards [H] with ω ho
      simp only [ho.1,if_neg ho.2.not_gt]
    exact (integral_congr_ae h).trans (by simp)
