-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.dependentBorelCantelliUniformQuadraticBlocks
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:21:06.175675+00:00
-- url     : https://prove2.me/submissions/be0eee02-3463-4502-bd13-be4d6fb0d76c

import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Theorems.hex_46.hex_41.Thm_Kyprianou_Ch07_Bridges_finiteEventCountMoments
import Theorems.hex_60.hex_b5.Thm_Kyprianou_Ch07_Bridges_positiveProbabilityFromSecondMomentBound
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (E : Nat → Set Omega) (hm : ∀ n, MeasurableSet (E n))
    (C : ENNReal) (hC : 0<C) (hCf : C<⊤)
    (hBlock : ∀ N : Nat, ∃ M : Nat, N≤M ∧
      0 < (∑ i ∈ Finset.Icc N M,P (E i)) ∧
      (∑ i ∈ Finset.Icc N M,∑ j ∈ Finset.Icc N M,P (E i∩E j)) ≤
        C*(∑ i ∈ Finset.Icc N M,P (E i))^2) :
    (1/4:ENNReal)/C ≤ P {w | ∀ N : Nat, ∃ n≥N,w∈E n} := by
  classical
  let U (N : Nat) := ⋃ n≥N,E n
  have hU (N : Nat) : MeasurableSet (U N) :=
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hm n
  have hAnti : Antitone U := by
    intro n k hnk w hw
    simp only [U,mem_iUnion,exists_prop] at hw ⊢
    obtain ⟨i,hi,hwi⟩ := hw
    exact ⟨i,hnk.trans hi,hwi⟩
  have hLower (N : Nat) : (1/4:ENNReal)/C≤P (U N) := by
    obtain ⟨M,hNM,hPos,hB⟩ := hBlock N
    let I := Finset.Icc N M
    let Z (w : Omega) := ∑ i ∈ I,(E i).indicator (fun _ => (1:ENNReal)) w
    obtain ⟨hz,hfirst,hsecond⟩ :=
      Kyprianou.Ch07.Bridges.finiteEventCountMoments P E hm I
    have hA (w : Omega) (hw : 0<Z w) : w∈U N := by
      by_contra h
      have hzero : Z w=0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hn : N ≤ i := (Finset.mem_Icc.mp hi).1
        have he : w∉E i := fun he => h (mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨hn,he⟩⟩)
        simp [he]
      rw [hzero] at hw
      exact (lt_irrefl 0) hw
    have hfin : (∑ i ∈ I,P (E i))<⊤ := by
      exact ENNReal.sum_lt_top.mpr fun i _ => measure_lt_top P _
    exact Kyprianou.Ch07.Bridges.positiveProbabilityFromSecondMomentBound P Z hz (U N)
      hA _ hfirst.symm hPos hfin C hC hCf (hsecond ▸ hB)
  have hlim := tendsto_measure_iInter_atTop (μ:=P) (fun n => (hU n).nullMeasurableSet)
    hAnti ⟨0,measure_ne_top _ _⟩
  have hh := ge_of_tendsto' hlim hLower
  have hEq : (⋂ N : Nat,U N) = {w | ∀ N : Nat, ∃ n≥N,w∈E n} := by
    ext w
    simp [U]
  rwa [hEq] at hh
