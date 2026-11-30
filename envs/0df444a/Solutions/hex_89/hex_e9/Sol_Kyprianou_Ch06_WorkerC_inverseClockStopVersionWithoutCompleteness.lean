-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.inverseClockStopVersionWithoutCompleteness
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:02:37.62244+00:00
-- url     : https://prove2.me/submissions/1477d500-25ed-4cf7-9cfa-a0bb274e628a

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- A countable dense-time inverse is a stopping-time version of the strict
inverse even when the right-continuous filtration is not complete. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (F : NNReal → MeasurableSpace Omega) (hF : IsFiltration F)
    (hRC : IsRightContinuousFiltration F)
    (L : NNReal → Omega → NNReal)
    (hL : ∀ t, @Measurable Omega NNReal (F t) inferInstance (L t)) :
    ∃ G : NNReal × Omega → WithTop NNReal, Measurable G ∧
      (∀ r, IsStopTime F (fun w => G (r,w))) ∧
      ∀ w, Monotone (fun t => L t w) → ∀ r, G (r,w) = inverseLocalTime L r w := by
  classical
  obtain ⟨D,hDc,hDd⟩ := TopologicalSpace.exists_countable_dense NNReal
  let S := insert 0 D
  have hSc : S.Countable := hDc.insert 0
  have hSd : Dense S := hDd.mono (Set.subset_insert _ _)
  letI : Countable S := hSc.to_subtype
  letI : Nonempty S := ⟨⟨0,Set.mem_insert _ _⟩⟩
  obtain ⟨d,hd⟩ := exists_surjective_nat S
  let I : NNReal × Omega → WithTop NNReal := fun z =>
    ⨅ n : Nat, if z.1 < L (d n).val z.2 then ((d n).val : WithTop NNReal) else ⊤
  have hI : Measurable I := by
    apply Measurable.iInf
    intro n
    exact Measurable.ite (measurableSet_lt measurable_fst (((hL (d n).val).mono (hF.2 _) le_rfl).comp measurable_snd))
      measurable_const measurable_const
  have hLt (r t : NNReal) :
      @MeasurableSet Omega (F t) {w | I (r,w) < (t : WithTop NNReal)} := by
    have he : {w | I (r,w) < (t : WithTop NNReal)} =
        ⋃ n : Nat, if (d n).val < t then {w | r < L (d n).val w} else ∅ := by
      ext w
      change (⨅ n : Nat, if r < L (d n).val w then ((d n).val : WithTop NNReal) else ⊤) <
        (t : WithTop NNReal) ↔ _
      rw [iInf_lt_iff]
      simp only [mem_iUnion]
      apply exists_congr
      intro n
      by_cases h : (d n).val < t <;> by_cases h' : r < L (d n).val w <;>
        simp [h,h',WithTop.coe_lt_coe,not_lt_of_ge (show (t : WithTop NNReal) ≤ ⊤ from le_top)]
      all_goals first | exact WithTop.coe_lt_coe.mpr h | exact not_lt_of_ge le_top | exact fun hh => h (WithTop.coe_lt_coe.mp hh)
    rw [he]
    letI : MeasurableSpace Omega := F t
    apply MeasurableSet.iUnion
    intro n
    split_ifs with hn
    · exact hF.1 hn.le _ (measurableSet_lt measurable_const (hL (d n).val))
    · exact MeasurableSet.empty
  have hStop (r : NNReal) : IsStopTime F (fun w => I (r,w)) := by
    intro t
    rw [hRC t,MeasurableSpace.measurableSet_iInf]
    intro u
    let a (n : Nat) : NNReal := t + min ((u.1-t)/2) (1/((n : NNReal)+1))
    have ht (n : Nat) : t < a n := by
      exact lt_add_of_pos_right _ (lt_min (div_pos (tsub_pos_of_lt u.2) (by norm_num)) (by positivity))
    have hu (n : Nat) : a n ≤ u.1 := by
      have hle : min ((u.1-t)/2) (1/((n : NNReal)+1)) ≤ u.1-t :=
        (min_le_left _ _).trans (div_le_self zero_le (by norm_num))
      calc
        a n ≤ t + (u.1-t) := by dsimp [a]; gcongr
        _ = u.1 := add_tsub_cancel_of_le u.2.le
    have ha : Tendsto a atTop (nhds t) := by
      have hh : Tendsto (fun n : Nat => 1/((n : NNReal)+1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have he : Tendsto (fun n : Nat => min ((u.1-t)/2) (1/((n : NNReal)+1))) atTop (nhds 0) := by
        simpa using tendsto_const_nhds.min hh
      simpa [a] using tendsto_const_nhds.add he
    have he : {w | I (r,w) ≤ (t : WithTop NNReal)} =
        ⋂ n : Nat, {w | I (r,w) < (a n : WithTop NNReal)} := by
      ext w
      simp only [mem_setOf_eq,mem_iInter]
      constructor
      · intro hw n
        exact hw.trans_lt (WithTop.coe_lt_coe.mpr (ht n))
      · intro hw
        by_contra! hh
        obtain ⟨v,hv,hv'⟩ := exists_between hh
        cases v using WithTop.recTopCoe with
        | top => exact (not_lt_of_ge le_top) hv'
        | coe b =>
          have htb : t < b := WithTop.coe_lt_coe.mp hv
          obtain ⟨n,hn⟩ := (ha.eventually (gt_mem_nhds htb)).exists
          exact (not_lt_of_ge (le_of_lt hv')) ((hw n).trans (WithTop.coe_lt_coe.mpr hn))
    rw [he]
    exact MeasurableSet.iInter fun n => hF.1 (hu n) _ (hLt r (a n))
  refine ⟨I,hI,hStop,?_⟩
  intro w hm r
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨t,ht,rfl⟩
    by_contra! hh
    obtain ⟨b,htb,hb⟩ := exists_between hh
    cases b using WithTop.recTopCoe with
    | top => exact (not_lt_of_ge le_top) hb
    | coe v =>
      have htv := WithTop.coe_lt_coe.mp htb
      obtain ⟨q,hq,hqr⟩ := hSd.exists_mem_open isOpen_Ioo (by
        obtain ⟨z,hzt,hzv⟩ := exists_between htv
        exact ⟨z,hzt,hzv⟩)
      obtain ⟨n,hn⟩ := hd ⟨q,hq⟩
      have heq : (d n).val = q := congrArg Subtype.val hn
      have hpass : r < L (d n).val w := by
        rw [heq]
        exact ht.trans_le (hm hqr.1.le)
      have hi : I (r,w) ≤ ((d n).val : WithTop NNReal) := by
        unfold I
        exact (iInf_le _ n).trans (by rw [if_pos hpass])
      rw [heq] at hi
      exact (not_lt_of_ge hi) ((WithTop.coe_lt_coe.mpr hqr.2).trans hb)
  · apply le_iInf
    intro n
    split_ifs with hn
    · exact sInf_le ⟨(d n).val,hn,rfl⟩
    · exact le_top
