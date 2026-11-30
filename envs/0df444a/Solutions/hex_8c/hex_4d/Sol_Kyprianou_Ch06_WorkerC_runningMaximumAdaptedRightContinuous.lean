-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.runningMaximumAdaptedRightContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T17:05:05.638306+00:00
-- url     : https://prove2.me/submissions/900fbef6-1ace-46e5-a493-cc8f872d6711

import Theorems.hex_4c.hex_df.Thm_AvramDividend_Classical_dense_timeSup_with_endpoint
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_f0.hex_c2.Thm_AvramDividend_Classical_runningSup_right_continuous_of_right_continuous
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- The running maximum of an adapted càdlàg Lévy process is adapted
and almost surely right-continuous. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F)
    (hComplete : ∀ t A, P A = 0 → @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t, @Measurable Omega Real (F t) inferInstance (X t)) :
    (∀ t, @Measurable Omega Real (F t) inferInstance (runningMaximum X t)) ∧
    (∀ᵐ w ∂P, ∀ t : NNReal,
      ContinuousWithinAt (fun u => runningMaximum X u w) (Ici t) t) := by
  classical
  have hb : ∀ᵐ w ∂P, ∀ t : NNReal, BddAbove ((fun u => X u w) '' Icc 0 t) := by
    filter_upwards [hX.2.2.2.2] with w hw
    intro t
    obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun t => X t w) (fun t => (hw t).1) (fun t => by
        rcases (hw t).2 with h | h
        · subst t; exact ⟨X 0 w,by simp⟩
        · exact h) t
    exact ⟨b,fun y ⟨u,hu,hy⟩ => hy ▸ hb ⟨⟨u,hu⟩,rfl⟩⟩
  constructor
  · intro t
    obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense NNReal
    let S := insert 0 D
    have hSc : S.Countable := hDc.insert 0
    have hSd : Dense S := hDd.mono (Set.subset_insert _ _)
    have hS0 : (0 : NNReal) ∈ S := Set.mem_insert _ _
    let I := {u : NNReal // u ∈ S ∧ u ≤ t}
    letI : Countable I := (hSc.mono (fun _ h => h.1)).to_subtype
    letI : Nonempty I := ⟨⟨0,hS0,zero_le⟩⟩
    let g : Omega → Real := fun w => max (⨆ u : I, X u.1 w) (X t w)
    have hg : @Measurable Omega Real (F t) inferInstance g :=
      (Measurable.iSup (fun u : I => (hAdapted u.1).mono (hF.1 u.2.2) le_rfl)).max (hAdapted t)
    have he : g =ᵐ[P] runningMaximum X t := by
      filter_upwards [hX.2.2.2.2,hb] with w hw hb
      change max (⨆ u : I, X u.1 w) (X t w) = runningMaximum X t w
      unfold runningMaximum
      rw [Set.image_eq_range]
      exact (AvramDividend.Classical.dense_timeSup_with_endpoint
        (fun u => X u w) (fun u => (hw u).1) S hSd hS0 t (by simpa [Set.image_eq_range] using hb t)).symm
    apply measurable_of_Ioi
    intro x
    let A := (runningMaximum X t) ⁻¹' Ioi x
    let B := g ⁻¹' Ioi x
    have hB : @MeasurableSet Omega (F t) B := hg measurableSet_Ioi
    have hAB : A =ᵐ[P] B := by
      filter_upwards [he] with w hw
      change (runningMaximum X t w ∈ Ioi x) = (g w ∈ Ioi x)
      rw [hw]
    have h1 : P (A \ B) = 0 := by
      rw [← measure_empty (μ := P)]
      apply measure_congr
      filter_upwards [hAB] with w hw
      change (w ∈ A ∧ w ∉ B) = False
      change (w ∈ A) = (w ∈ B) at hw
      simp [hw]
    have h2 : P (B \ A) = 0 := by
      rw [← measure_empty (μ := P)]
      apply measure_congr
      filter_upwards [hAB] with w hw
      change (w ∈ B ∧ w ∉ A) = False
      change (w ∈ A) = (w ∈ B) at hw
      simp [hw]
    have hset : A = (B \ (B \ A)) ∪ (A \ B) := by
      ext w
      simp only [Set.mem_sdiff,mem_union]
      tauto
    change @MeasurableSet Omega (F t) A
    rw [hset]
    exact (hB.diff (hComplete t _ h2)).union (hComplete t _ h1)
  · filter_upwards [hX.2.2.2.2,hb] with w hw hb
    have hM : Monotone (fun t => runningMaximum X t w) := by
      intro a b hab
      unfold runningMaximum
      apply csSup_le
      · exact ⟨X 0 w,0,⟨le_rfl,zero_le⟩,rfl⟩
      · rintro _ ⟨v,hv,rfl⟩
        exact le_csSup (hb b) ⟨v,⟨hv.1,hv.2.trans hab⟩,rfl⟩
    have hdom (u : NNReal) : X u w ≤ runningMaximum X u w :=
      le_csSup (hb u) ⟨u,⟨zero_le,le_rfl⟩,rfl⟩
    have hrepr (t : NNReal) : runningMaximum X t w =
        ⨆ u : Icc (0 : NNReal) t, X u.1 w := by
      unfold runningMaximum
      rw [Set.image_eq_range]
      rfl
    exact AvramDividend.Classical.runningSup_right_continuous_of_right_continuous
      (fun u => X u w) (fun t => runningMaximum X t w) hM hdom hrepr
      (fun t => (hw t).1)
