-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.inverseMeshRunningMaximumMeasurableVersion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:02:36.874931+00:00
-- url     : https://prove2.me/submissions/19bd9515-14db-4a55-878b-47cafea30125

import Mathlib
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_4c.hex_df.Thm_AvramDividend_Classical_dense_timeSup_with_endpoint
import Theorems.hex_f0.hex_c2.Thm_AvramDividend_Classical_runningSup_right_continuous_of_right_continuous
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X) :
    ∃ M : Ω → NNReal → ℝ, Measurable M ∧
      ∀ᵐ w ∂P, M w = (fun t => runningMaximum X t w) ∧
        ∀ t, ContinuousWithinAt (fun s => runningMaximum X s w) (Ici t) t := by
  classical
  obtain ⟨e,he⟩ := TopologicalSpace.exists_dense_seq NNReal
  let S : Set NNReal := insert 0 (range e)
  have hSd : Dense S := Dense.mono (subset_insert _ _) he
  have hSc : S.Countable := (countable_range e).insert 0
  let M (w : Ω) (t : NNReal) :=
    max (⨆ s : {s : NNReal // s ∈ S ∧ s ≤ t}, X s.1 w) (X t w)
  have hM : Measurable M := measurable_pi_lambda _ fun t => by
    let : Countable {s : NNReal // s ∈ S ∧ s ≤ t} :=
      (hSc.mono (show {s : NNReal | s ∈ S ∧ s ≤ t} ⊆ S from fun _ h => h.1)).to_subtype
    exact (Measurable.iSup fun s : {s : NNReal // s ∈ S ∧ s ≤ t} => hX.1 s.1).max (hX.1 t)
  refine ⟨M,hM,?_⟩
  filter_upwards [hX.2.2.2.2] with w hx
  have hB (t : NNReal) : BddAbove ((fun s => X s w) '' Icc 0 t) := by
    obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun s => X s w) (fun s => (hx s).1) (fun s => by
        rcases (hx s).2 with hz | hl
        · subst s
          exact ⟨X 0 w,by simp⟩
        · exact hl) t
    refine ⟨b,?_⟩
    rintro y ⟨s,hs,rfl⟩
    exact hb ⟨⟨s,hs⟩,rfl⟩
  have hset (t : NNReal) : (fun u => X u w) '' Icc 0 t =
      range (fun s : Icc (0 : NNReal) t => X s.1 w) := by
    ext y
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨⟨s,hs⟩,rfl⟩
    · rintro ⟨s,rfl⟩
      exact ⟨s.1,s.2,rfl⟩
  have hrepr (t : NNReal) : runningMaximum X t w = ⨆ s : Icc (0 : NNReal) t, X s.1 w := by
    change sSup _ = sSup _
    rw [hset]
  constructor
  · funext t
    rw [hrepr]
    exact (AvramDividend.Classical.dense_timeSup_with_endpoint _ (fun s => (hx s).1)
      S hSd (mem_insert _ _) t ((hset t) ▸ hB t)).symm
  · apply AvramDividend.Classical.runningSup_right_continuous_of_right_continuous
      (fun s => X s w) (fun s => runningMaximum X s w)
    · intro a b hab
      change sSup ((fun s => X s w) '' Icc 0 a) ≤ sSup ((fun s => X s w) '' Icc 0 b)
      have hne : ((fun s => X s w) '' Icc 0 a).Nonempty :=
        ⟨X 0 w,⟨0,⟨zero_le,zero_le⟩,rfl⟩⟩
      apply csSup_le_csSup (hB b) hne
      rintro _ ⟨u,hu,rfl⟩
      exact ⟨u,⟨hu.1,hu.2.trans hab⟩,rfl⟩
    · intro t
      exact le_csSup (hB t) ⟨t,⟨zero_le,le_rfl⟩,rfl⟩
    · exact hrepr
    · exact fun t => (hx t).1.tendsto