-- Prove2me | solution 1 for Mata2024.Bridges.concaveRightSlopes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T15:08:44.70352+00:00
-- url     : https://prove2.me/submissions/88ec6236-b387-45d5-af1b-3071ae8f22c1

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (β : ℝ)
    (hc : ConcaveOn ℝ (Ici 0) f)
    (hb : ∀ x ≥ 0, ∀ y ≥ x, 0 ≤ f y-f x ∧ f y-f x ≤ β*(y-x)) :
    (∀ x ≥ 0, Tendsto (fun h => (f (x+h)-f x)/h) (𝓝[>] (0:ℝ)) (𝓝 (rightSlope f x))) ∧
    (∀ x ≥ 0, rightSlope f x ∈ Icc 0 β) ∧
    (∀ x ≥ 0, ∀ y > x, rightSlope f y ≤ (f y-f x)/(y-x) ∧ (f y-f x)/(y-x) ≤ rightSlope f x) ∧
    ∃ l ∈ Icc (0:ℝ) β, Tendsto (rightSlope f) atTop (𝓝 l) ∧
      ∀ x ≥ 0, l ≤ rightSlope f x := by
  let Q (x h : ℝ) := (f (x+h)-f x)/h
  have hB (x : ℝ) (hx : 0 ≤ x) (h : ℝ) (hh : 0 < h) : Q x h ∈ Icc 0 β := by
    have B := hb x hx (x+h) (le_add_of_nonneg_right hh.le)
    refine ⟨div_nonneg B.1 hh.le, (div_le_iff₀ hh).mpr ?_⟩
    simpa only [add_sub_cancel_left] using B.2
  have hAnti (x : ℝ) (hx : 0 ≤ x) : AntitoneOn (Q x) (Ioi 0) := by
    intro u hu v hv huv
    have hxu : x + u ∈ {y ∈ Ici (0:ℝ) | x < y} :=
      ⟨add_nonneg hx hu.le,lt_add_of_pos_right _ hu⟩
    have hxv : x + v ∈ {y ∈ Ici (0:ℝ) | x < y} :=
      ⟨add_nonneg hx hv.le,lt_add_of_pos_right _ hv⟩
    have H := (hc.antitoneOn_slope_gt hx) hxu hxv (add_le_add_right huv x)
    simpa [Q,slope_def_field] using H
  have hLim (x : ℝ) (hx : 0 ≤ x) : Tendsto (Q x) (𝓝[>] (0:ℝ)) (𝓝 (rightSlope f x)) := by
    have hm : BddAbove (Q x '' Ioi 0) := ⟨β,by
      rintro _ ⟨h,hh,rfl⟩; exact (hB x hx h hh).2⟩
    have h := (hAnti x hx).tendsto_nhdsGT hm
    change Tendsto (Q x) (𝓝[>] (0:ℝ)) (𝓝 (limUnder (𝓝[>] (0:ℝ)) (Q x)))
    rw [h.limUnder_eq]
    exact h
  have hSlopes (x : ℝ) (hx : 0 ≤ x) : rightSlope f x ∈ Icc 0 β := by
    apply isClosed_Icc.mem_of_tendsto (hLim x hx)
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with h hh
    exact hB x hx h hh
  have hChord (x : ℝ) (hx : 0 ≤ x) (y : ℝ) (hxy : x < y) :
      rightSlope f y ≤ (f y-f x)/(y-x) ∧ (f y-f x)/(y-x) ≤ rightSlope f x := by
    have hy := hx.trans hxy.le
    constructor
    · apply le_of_tendsto (hLim y hy)
      filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with h hh
      have hh' : 0 < h := hh
      simpa [Q] using hc.slope_anti_adjacent hx (add_nonneg hy hh'.le) hxy
        (lt_add_of_pos_right y hh')
    · apply ge_of_tendsto (hLim x hx)
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hxy)] with h hh
      simpa [Q, sub_add_cancel] using hAnti x hx (show h ∈ Ioi (0:ℝ) from hh.1)
        (sub_pos.mpr hxy) hh.2.le
  let R (x : ℝ) := rightSlope f (max 0 x)
  have hR : Antitone R := by
    intro x y hxy
    have H := max_le_max_left 0 hxy
    rcases H.eq_or_lt with he | hl
    · exact (congrArg (rightSlope f) he).ge
    · exact (hChord _ (le_max_left 0 x) _ hl).1.trans (hChord _ (le_max_left 0 x) _ hl).2
  have hRange : BddBelow (range R) := ⟨0,by rintro _ ⟨x,rfl⟩; exact (hSlopes _ (le_max_left 0 x)).1⟩
  let l := sInf (range R)
  have hL : Tendsto R atTop (𝓝 l) := tendsto_atTop_ciInf hR hRange
  have hLimit : Tendsto (rightSlope f) atTop (𝓝 l) := by
    refine hL.congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    simp [R,max_eq_right hx]
  refine ⟨hLim,hSlopes,hChord,l,?_,hLimit,?_⟩
  · exact isClosed_Icc.mem_of_tendsto hL (Eventually.of_forall (fun x => hSlopes _ (le_max_left 0 x)))
  · intro x hx
    have H := csInf_le hRange (mem_range_self (f := R) x)
    simpa [R,max_eq_right hx] using H
