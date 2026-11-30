-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.regularMaximumContactsAccumulateAtZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:08:04.478915+00:00
-- url     : https://prove2.me/submissions/535b9755-5432-4a85-b0bf-0803d6b96311

import Theorems.hex_e6.hex_86.Thm_Kyprianou_Ch06_closedRegularRationalNonnegativeGerm
import Theorems.hex_ac.hex_85.Thm_Kyprianou_Ch06_Bridges_noContactStrictBelowBaselineV2
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06


open Set ProbabilityTheory
open scoped Topology

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hr : IsRegularFor P X 0 (Ici 0)) :
    ∀ᵐ w ∂P, ∀ e : NNReal, 0 < e →
      ∃ t : NNReal, 0 < t ∧ t < e ∧ t ∈ MaximumContactTimes X w := by
  obtain ⟨_,hg⟩ := closedRegularRationalNonnegativeGerm P X hX hr
  filter_upwards [hg,hX.2.1,hX.2.2.2.2] with w hw h0 hc
  intro e he
  obtain ⟨d,hd,hde⟩ := exists_rat_btwn (show (0 : Real) < (e : Real) by exact_mod_cast he)
  have hd' : 0 < d := by exact_mod_cast hd
  obtain ⟨q,hq,hqd,hXq⟩ := hw d hd'
  let r : NNReal := Real.toNNReal (q : Real)
  have hqr : 0 < (q : Real) := by exact_mod_cast hq
  have hrc : (r : Real) = (q : Real) := Real.coe_toNNReal _ hqr.le
  have hr0 : 0 < r := by exact_mod_cast (show (0 : Real) < (r : Real) by rw [hrc]; exact hqr)
  have hre : r < e := by
    exact_mod_cast (show (r : Real) < (e : Real) by
      rw [hrc]
      exact (show (q : Real) < (d : Real) by exact_mod_cast hqd).trans hde)
  have hb (t : NNReal) : BddAbove ((fun u => X u w) '' Icc 0 t) := by
    obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun u => X u w) (fun u => (hc u).1) (fun u => by
        rcases (hc u).2 with h | h
        · subst u; exact ⟨X 0 w,by simp⟩
        · exact h) t
    exact ⟨b,fun y ⟨u,hu,hy⟩ => hy ▸ hb ⟨⟨u,hu⟩,rfl⟩⟩
  by_contra! hn
  have hbelow := Bridges.noContactStrictBelowBaselineV2 X w 0 r hr0
    (fun t => (hc t).1) hb (fun t ht htr => hn t ht (htr.trans_lt hre))
  have hmax : runningMaximum X 0 w = 0 := by
    simp [runningMaximum, Set.Icc_self, h0]
  rw [hmax] at hbelow
  exact (not_lt_of_ge hXq) hbelow
