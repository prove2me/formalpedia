-- Prove2me | solution 1 for Kyprianou.Ch06.runningMaximumRegenerationFromClock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:20:59.663341+00:00
-- url     : https://prove2.me/submissions/e6263c0c-5797-4cf5-b496-ba27f3cdfe34

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch06
set_option autoImplicit false

/-- Maximum-clock regeneration follows by a measurable transformation of the regenerating triple. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hL : LocalTimeRegeneration P F X L)
    (hpath : ∀ᵐ w ∂P, X 0 w = 0 ∧
      ∀ t, BddAbove ((fun u => X u w) '' Icc 0 t)) :
    LocalTimeRegeneration P F X (fun t w => (runningMaximum X t w).toNNReal) := by
  let M : NNReal → Omega → NNReal := fun t w => (runningMaximum X t w).toNNReal
  let G (f : NNReal → ℝ × ℝ × NNReal) (u : NNReal) :=
    ( (f u).1, (f u).2.1,
      ((f u).1 + (f u).2.1).toNNReal - ((f 0).1 + (f 0).2.1).toNNReal)
  have hG : Measurable G := by
    apply measurable_pi_lambda
    intro u
    exact (measurable_fst.comp (measurable_pi_apply u)).prodMk
      ((measurable_fst.comp (measurable_snd.comp (measurable_pi_apply u))).prodMk
        ((continuous_real_toNNReal.measurable.comp
          ((measurable_fst.comp (measurable_pi_apply u)).add
            (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply u))))).sub
          (continuous_real_toNNReal.measurable.comp
            ((measurable_fst.comp (measurable_pi_apply 0)).add
              (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply 0)))))))
  intro T hT hcontact A hA B hB
  have he := hL T hT hcontact A hA (G ⁻¹' B) (hG hB)
  have hmono (w : Omega) (hb : ∀ t, BddAbove ((fun u => X u w) '' Icc 0 t))
      (s t : NNReal) (hst : s ≤ t) :
      runningMaximum X s w ≤ runningMaximum X t w := by
    have hn : ((fun u => X u w) '' Icc 0 s).Nonempty :=
      ⟨X 0 w,0,⟨le_rfl,zero_le⟩,rfl⟩
    apply csSup_le_csSup (hb t) hn
    exact image_mono (Icc_subset_Icc_right hst)
  have hnonneg (w : Omega) (h0 : X 0 w = 0)
      (hb : ∀ t, BddAbove ((fun u => X u w) '' Icc 0 t)) (t : NNReal) :
      0 ≤ runningMaximum X t w := by
    rw [← h0]
    exact le_csSup (hb t) ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
  have hOrig (w : Omega) :
      G (OriginalLocalTimeTriple X L w) = OriginalLocalTimeTriple X M w := by
    funext u
    dsimp [G,OriginalLocalTimeTriple,drawdown,M]
    congr 2 <;> ring_nf
  have hShift : ∀ᵐ w ∂P,
      G (ShiftedLocalTimeTriple X L T w) = ShiftedLocalTimeTriple X M T w := by
    filter_upwards [hpath] with w hw
    obtain ⟨h0,hb⟩ := hw
    by_cases ht : T w = ⊤
    · simp [ShiftedLocalTimeTriple,ht,G]
    · simp only [ShiftedLocalTimeTriple,ht,if_false]
      let s := (T w).untopD 0
      funext u
      have hx : X s w ≤ runningMaximum X s w :=
        le_csSup (hb s) ⟨s,⟨zero_le,le_rfl⟩,rfl⟩
      have hm := hmono w hb s (s+u) (by exact le_self_add)
      have hs := hnonneg w h0 hb s
      have hu := hnonneg w h0 hb (s+u)
      dsimp only [G,M,drawdown]
      simp only [add_zero,sub_self,zero_add]
      have h1 : X (s+u) w-X s w+(runningMaximum X (s+u) w-X (s+u) w) =
          runningMaximum X (s+u) w-X s w := by ring
      rw [h1]
      congr 2
      apply NNReal.coe_injective
      have hdiff : runningMaximum X s w - X s w ≤
          runningMaximum X (s+u) w-X s w := sub_le_sub_right hm _
      rw [NNReal.coe_sub (Real.toNNReal_le_toNNReal hdiff),
        NNReal.coe_sub (Real.toNNReal_le_toNNReal hm),
        Real.coe_toNNReal _ (sub_nonneg.mpr (hx.trans hm)),
        Real.coe_toNNReal _ (sub_nonneg.mpr hx),
        Real.coe_toNNReal _ hu,Real.coe_toNNReal _ hs]
      ring
  have hset1 : {w | T w ≠ ⊤ ∧ w ∈ A ∧ ShiftedLocalTimeTriple X L T w ∈ G ⁻¹' B}
      =ᵐ[P] {w | T w ≠ ⊤ ∧ w ∈ A ∧ ShiftedLocalTimeTriple X M T w ∈ B} := by
    filter_upwards [hShift] with w hw
    apply propext
    change (T w ≠ ⊤ ∧ w ∈ A ∧ G (ShiftedLocalTimeTriple X L T w) ∈ B) ↔
      (T w ≠ ⊤ ∧ w ∈ A ∧ ShiftedLocalTimeTriple X M T w ∈ B)
    rw [hw]
  have hset2 : {w | OriginalLocalTimeTriple X L w ∈ G ⁻¹' B} =
      {w | OriginalLocalTimeTriple X M w ∈ B} := by
    ext w
    change G (OriginalLocalTimeTriple X L w) ∈ B ↔ OriginalLocalTimeTriple X M w ∈ B
    rw [hOrig]
  rw [measure_congr hset1,hset2] at he
  exact he
