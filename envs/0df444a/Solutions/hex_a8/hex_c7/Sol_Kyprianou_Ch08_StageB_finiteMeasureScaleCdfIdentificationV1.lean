-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.finiteMeasureScaleCdfIdentificationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:40:54.541063+00:00
-- url     : https://prove2.me/submissions/95546dc7-3ba3-4d9c-a957-9e3e36a1fcae

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_fd.hex_bf.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq
import Theorems.hex_2e.hex_77.Thm_AvramDividend_Classical_continuous_measureReal_Iic_of_finite_noAtoms
import Theorems.hex_b6.hex_ce.Thm_AvramDividend_Classical_rightContinuous_cumulative_toReal_of_finite
import Mathlib.Tactic.FunProp

open MeasureTheory Set Filter Topology Kyprianou.Ch08
open scoped ENNReal
set_option autoImplicit false

theorem solution (m : Measure ℝ) [IsFiniteMeasure m]
    (hs : m (Iio 0) = 0) (ha : m.restrict (Ioi 0) ≪ (volume : Measure ℝ))
    (W : ℝ → ℝ) (hWc : ContinuousOn W (Ici 0)) (hW0 : ∀ x, 0 < x → 0 ≤ W x)
    (hLap : ∀ s : ℝ, 0 < s →
      IntegrableOn (fun x => Real.exp (-s*x) * W x) (Ioi 0) volume ∧
      (∫ x in Ioi (0 : ℝ), Real.exp (-s*x) * W x) =
        (∫ x in Ioi (0 : ℝ), Real.exp (-s*x) * (m (Iic x)).toReal) ∧
      IntegrableOn (fun x => Real.exp (-s*x) * (m (Iic x)).toReal) (Ioi 0) volume) :
    IsScaleMeasure W m := by
  let F (x : ℝ) := (m (Iic x)).toReal
  let r := m.restrict (Ioi 0)
  haveI : NullSingletonClass r := ⟨fun x => ha (measure_singleton x)⟩
  have hrC := AvramDividend.Classical.continuous_measureReal_Iic_of_finite_noAtoms
    r (fun x => measure_ne_top r (Iic x))
  have hdecomp (x : ℝ) (hx : 0 ≤ x) :
      m (Iic x) = m (Iic 0) + r (Iic x) := by
    rw [show r (Iic x) = m (Ioc 0 x) by
      rw [Measure.restrict_apply measurableSet_Iic]
      congr 1
      ext y
      show (y ≤ x ∧ 0 < y) ↔ (0 < y ∧ y ≤ x)
      exact and_comm]
    rw [← measure_union]
    · congr 1
      ext y
      show y ≤ x ↔ y ≤ 0 ∨ (0 < y ∧ y ≤ x)
      constructor
      · intro h
        exact (le_or_gt y 0).imp_right (fun h₀ => ⟨h₀, h⟩)
      · rintro (h | ⟨_, h⟩)
        · exact h.trans hx
        · exact h
    · exact Set.disjoint_left.mpr fun y hy hy' => (not_lt_of_ge (show y ≤ 0 from hy)) hy'.1
    · exact measurableSet_Ioc
  have hFcont : ContinuousOn F (Ioi 0) := by
    apply (continuousOn_const.add hrC.continuousOn).congr
    intro x hx
    dsimp [F]
    rw [hdecomp x (show 0 < x from hx).le,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    rfl
  have heq := AvramDividend.Classical.continuousOn_Ioi_eq_of_laplace_eq W F 0
    (hWc.mono Ioi_subset_Ici_self) hFcont hW0
    (fun x _ => ENNReal.toReal_nonneg) (by
      intro s hs'
      exact ⟨(hLap s hs').1, (hLap s hs').2.2, (hLap s hs').2.1⟩)
  have hright := AvramDividend.Classical.rightContinuous_cumulative_toReal_of_finite
    m (fun x => measure_ne_top m (Iic x)) 0
  have hEq0 : W 0 = F 0 := by
    haveI : NeBot (𝓝[>] (0 : ℝ)) :=
      mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ioi]; exact mem_Ici.mpr le_rfl)
    apply tendsto_nhds_unique_of_eventuallyEq
      ((hWc 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self).tendsto
      (hright.mono Ioi_subset_Ici_self).tendsto
    exact Filter.mem_of_superset (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ)) heq
  have hall (x : ℝ) (hx : 0 ≤ x) : m (Iic x) = ENNReal.ofReal (W x) := by
    have h : W x = F x := by
      rcases eq_or_lt_of_le hx with rfl | hp
      · exact hEq0
      · exact heq x hp
    rw [h, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine ⟨hs, ?_, ?_⟩
  · have hu : Iio (0 : ℝ) ∪ {0} = Iic 0 := by
      ext x
      simpa only [mem_union, mem_Iio, mem_singleton_iff, mem_Iic] using
        (show (x < (0 : ℝ) ∨ x = 0) ↔ x ≤ 0 from ⟨fun h => h.elim le_of_lt le_of_eq, lt_or_eq_of_le⟩)
    have hd : Disjoint (Iio (0 : ℝ)) {0} := Set.disjoint_left.mpr (by
      intro x hx hz
      have heq' : x = 0 := hz
      subst x
      exact lt_irrefl (0 : ℝ) hx)
    have hh := hall 0 le_rfl
    rw [← hu, measure_union hd (measurableSet_singleton _), hs, zero_add] at hh
    exact hh
  · intro a b h₀ ha'
    have hdiff : Iic b \ Iic a = Ioc a b := by
      ext x
      simp [and_comm]
    have hWa : 0 ≤ W a := by
      rcases eq_or_lt_of_le h₀ with rfl | hp
      · rw [hEq0]
        exact ENNReal.toReal_nonneg
      · exact hW0 a hp
    rw [← hdiff, measure_diff (Iic_subset_Iic.mpr ha') measurableSet_Iic.nullMeasurableSet
      (measure_ne_top _ _), hall b (h₀.trans ha'), hall a h₀,
      ← ENNReal.ofReal_sub _ hWa]
