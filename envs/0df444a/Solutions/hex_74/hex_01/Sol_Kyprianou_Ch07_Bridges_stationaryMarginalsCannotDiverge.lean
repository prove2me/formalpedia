-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.stationaryMarginalsCannotDiverge
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:35:47.674299+00:00
-- url     : https://prove2.me/submissions/39d28344-f224-4ea7-a405-f3e7a3afa0b8

import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Order.Filter.IsBounded
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (M : Nat → Omega → Real) (hm : ∀ n, Measurable (M n))
    (hl : ∀ n, P.map (M n)=P.map (M 0)) :
    ¬ (∀ᵐ w ∂P, Tendsto (fun n : Nat => M n w) atTop atTop) := by
  intro h
  let E (k : Nat) : Set Omega := {w | M 0 w≤(k:Real)}
  have hU : (⋃ k : Nat,E k)=univ := by
    ext w
    simp only [mem_iUnion,mem_univ,iff_true]
    exact exists_nat_ge (M 0 w)
  obtain ⟨K,hK⟩ : ∃ K : Nat, 0<P (E K) := by
    by_contra! H
    have hz (k : Nat) : P (E k)=0 := le_antisymm (H k) bot_le
    have he := measure_iUnion_le (μ:=P) E
    rw [hU,measure_univ] at he
    simp_rw [hz,tsum_zero] at he
    norm_num at he
  let A (N : Nat) : Set Omega := {w | ∀ n≥N, (K:Real)<M n w}
  have hA (N : Nat) : MeasurableSet (A N) := by
    rw [show A N=⋂ n : Nat, if N≤n then {w | (K:Real)<M n w} else univ by
      ext w; simp [A]]
    apply MeasurableSet.iInter
    intro n
    split_ifs
    · exact measurableSet_lt measurable_const (hm n)
    · exact MeasurableSet.univ
  have hM : Monotone A := by
    intro n k hnk w hw i hi
    exact hw i (hnk.trans hi)
  have hFull : P (⋃ N : Nat,A N)=1 := by
    have he : (⋃ N : Nat,A N) =ᵐ[P] (univ : Set Omega) := by
      filter_upwards [h] with w hw
      obtain ⟨N,hN⟩ := eventually_atTop.1 (tendsto_atTop.1 hw ((K:Real)+1))
      have hh : w∈⋃ N : Nat,A N :=
        mem_iUnion.2 ⟨N,fun n hn => by linarith [hN n hn]⟩
      exact propext (iff_of_true hh (mem_univ w))
    rw [measure_congr he,measure_univ]
  have hSame (n : Nat) : P {w | M n w≤(K:Real)}=P (E K) := by
    change P (M n ⁻¹' Iic (K:Real))=P (M 0 ⁻¹' Iic (K:Real))
    rw [← Measure.map_apply (hm n) measurableSet_Iic,hl n,
      Measure.map_apply (hm 0) measurableSet_Iic]
  have hBound (N : Nat) : P (A N)≤1-P (E K) := by
    have hs : A N⊆{w | M N w≤(K:Real)}ᶜ := by
      intro w hw
      exact not_le.mpr (hw N le_rfl)
    apply (measure_mono hs).trans
    rw [measure_compl (measurableSet_le (hm N) measurable_const) (measure_ne_top _ _),
      measure_univ,hSame]
  have hlim := tendsto_measure_iUnion_atTop (μ:=P) hM
  rw [hFull] at hlim
  have hh := le_of_tendsto' hlim hBound
  have hle : P (E K)≤1 := by
    calc
      _≤P univ := measure_mono (subset_univ _)
      _=1 := measure_univ
  have hlt : 1-P (E K)<1 := ENNReal.sub_lt_self ENNReal.one_ne_top (by norm_num) hK.ne'
  exact (not_le_of_gt hlt) hh
