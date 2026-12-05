-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.infimumReflectedFiniteUpperContactV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:31:56.501645+00:00
-- url     : https://prove2.me/submissions/bc76da9a-2ce3-4fd5-a38b-a7960d989b96

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_b2.hex_8b.Thm_AvramDividend_Classical_intervalSup_right_continuous_of_right_continuous
import Theorems.hex_4a.hex_da.Thm_Kyprianou_Ch08_StageB_strictUpperClockWeakContactOfRightContinuityV1
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Pointwise
set_option autoImplicit false

theorem solution (f : ℝ≥0 → ℝ) (h0 : f 0 = 0)
    (hRc : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hB : ∀ t : ℝ≥0, BddBelow {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = f s})
    (hLl : ∀ t : ℝ≥0, 0 < t → ∃ l : ℝ, Tendsto f (𝓝[<] t) (𝓝 l))
    (hNoUp : ∀ (t : ℝ≥0) (l : ℝ), 0 < t → Tendsto f (𝓝[<] t) (𝓝 l) → f t ≤ l)
    (x a : ℝ) (hx : 0 ≤ x) (hxa : x < a) :
    let X := fun t (_ : Unit) => f t
    (∀ t, ContinuousWithinAt (fun s => reflectAtInf X x s ()) (Ici t) t) ∧
    ∀ r : ℝ≥0, reflectedInfExit X x a () = (r : WithTop ℝ≥0) →
      reflectAtInf X x r () = a := by
  let X := fun t (_ : Unit) => f t
  let Y (s : ℝ≥0) := reflectAtInf X x s ()
  let m (s : ℝ≥0) := runningInf X s ()
  let N (s : ℝ≥0) := -f s
  have hN (t : ℝ≥0) : BddAbove (N '' Icc 0 t) := by
    obtain ⟨c, hc⟩ := hB t
    refine ⟨-c, ?_⟩
    rintro y ⟨s, hs, rfl⟩
    exact neg_le_neg (hc ⟨s, hs.2, rfl⟩)
  have hEq (t : ℝ≥0) : m t = -sSup (N '' Icc 0 t) := by
    have hSet : {y : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ y = f s} = -(N '' Icc 0 t) := by
      ext y
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨s, ⟨zero_le, hs⟩, rfl⟩
      · intro h
        change -y ∈ N '' Icc 0 t at h
        obtain ⟨s, hs, hs'⟩ := h
        exact ⟨s, hs.2, neg_injective hs'.symm⟩
    change sInf {y : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ y = f s} = _
    rw [hSet, Real.sInf_neg]
  have hm (t : ℝ≥0) : ContinuousWithinAt m (Ici t) t := by
    rw [show m = fun s => -sSup (N '' Icc 0 s) from funext hEq]
    exact (AvramDividend.Classical.intervalSup_right_continuous_of_right_continuous
      N hN (fun s => (hRc s).tendsto.neg) t).neg
  have hY (t : ℝ≥0) : ContinuousWithinAt Y (Ici t) t :=
    (hRc t).sub ((hm t).min continuousWithinAt_const)
  refine ⟨hY, ?_⟩
  let τ := reflectedInfExit X x a ()
  intro r hr
  change τ = (r : WithTop ℝ≥0) at hr
  have hW := strictUpperClockWeakContactOfRightContinuityV1 Y hY a
  have hClock : tauPlus (fun s (_ : Unit) => Y s) a () = τ := by
    rfl
  dsimp only at hW
  rw [hClock] at hW
  have hW0 : a ≤ Y r := hW.2.2 r hr
  have hY0 : Y 0 = x := by
    have hSet : {y : ℝ | ∃ s : ℝ≥0, s ≤ 0 ∧ y = f s} = {0} := by
      ext y
      simp only [le_zero_iff, exists_eq_left, h0, mem_ofPred_eq, mem_singleton_iff]
    change f 0 - min (sInf {y : ℝ | ∃ s : ℝ≥0, s ≤ 0 ∧ y = f s}) (-x) = x
    rw [h0, hSet, csInf_singleton, min_eq_right (neg_nonpos.mpr hx), zero_sub, neg_neg]
  have hrpos : 0 < r := by
    by_contra! hn
    have he : r = 0 := le_antisymm hn zero_le
    rw [he, hY0] at hW0
    exact (not_le_of_gt hxa) hW0
  have hBefore (s : ℝ≥0) (hs : s < r) : Y s ≤ a := by
    rcases eq_or_lt_of_le (zero_le : 0 ≤ s) with rfl | hp
    · rw [hY0]
      exact hxa.le
    · exact hW.2.1 s hp (hr.symm ▸ WithTop.coe_lt_coe.mpr hs)
  have hLower (u s : ℝ≥0) (hus : u ≤ s) : f s - f u ≤ Y s := by
    have hm' : m s ≤ f u := csInf_le (hB s) ⟨u, hus, rfl⟩
    change f s - f u ≤ f s - min (m s) (-x)
    exact sub_le_sub_left ((min_le_left _ _).trans hm') _
  have hBase (s : ℝ≥0) : f s + x ≤ Y s := by
    change f s + x ≤ f s - min (m s) (-x)
    linarith only [min_le_right (m s) (-x)]
  obtain ⟨l, hl⟩ := hLl r hrpos
  haveI : NeBot (𝓝[<] r) := nhdsLT_neBot_of_exists_lt ⟨0, hrpos⟩
  have hLt : ∀ᶠ s in 𝓝[<] r, s < r := self_mem_nhdsWithin
  have hXl : l + x ≤ a :=
    le_of_tendsto (hl.add tendsto_const_nhds) (hLt.mono fun s hs => (hBase s).trans (hBefore s hs))
  have hrX : f r-a ≤ -x := by linarith only [hXl, hNoUp r l hrpos hl]
  have hrMin : f r-a ≤ m r := by
    change f r-a ≤ sInf {y : ℝ | ∃ s : ℝ≥0, s ≤ r ∧ y = f s}
    refine le_csInf ⟨f r, r, le_rfl, rfl⟩ ?_
    rintro y ⟨u, hu, rfl⟩
    rcases eq_or_lt_of_le hu with rfl | hu
    · linarith only [hx, hxa]
    · have hRu : ∀ᶠ s in 𝓝[<] r, u < s :=
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hu)
      have hL : l - f u ≤ a := le_of_tendsto (hl.sub tendsto_const_nhds)
        ((hRu.and hLt).mono fun s ⟨hs, hs'⟩ => (hLower u s hs.le).trans (hBefore s hs'))
      linarith only [hL, hNoUp r l hrpos hl]
  have hrY : Y r ≤ a := by
    change f r - min (m r) (-x) ≤ a
    linarith only [le_min hrMin hrX]
  exact le_antisymm hrY hW0
