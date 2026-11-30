-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.independentTailEventsRecur
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:50:00.70813+00:00
-- url     : https://prove2.me/submissions/45dc2493-92c4-4a73-a899-d9b33553c426

import Mathlib.Probability.Independence.ZeroOne
import Mathlib.MeasureTheory.Measure.MeasureSpace
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution {Omega : Type} [m0 : MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (m : Nat → MeasurableSpace Omega) (hm : ∀ n, m n ≤ m0) (hi : iIndep m P)
    (E : Nat → Set Omega)
    (hE : ∀ n, MeasurableSet[⨆ i ≥ n, m i] (E n))
    (c : ENNReal) (hc : 0<c) (hp : ∀ n, c ≤ P (E n)) :
    ∀ᵐ w ∂P, ∀ N : Nat, ∃ n : Nat, N≤n ∧ w∈E n := by
  let U (N : Nat) := ⋃ n ≥ N, E n
  let A := ⋂ N : Nat, U N
  have hU (N : Nat) : MeasurableSet[⨆ i ≥ N, m i] (U N) := by
    apply MeasurableSet.iUnion
    intro n
    apply MeasurableSet.iUnion
    intro hn
    refine (show (⨆ i ≥ n, m i) ≤ (⨆ i ≥ N, m i) from ?_) _ (hE n)
    apply iSup_le
    intro i
    apply iSup_le
    intro hi'
    exact le_iSup_of_le i (le_iSup_of_le (hn.trans hi') le_rfl)
  have hUm (N : Nat) : MeasurableSet (U N) := by
    refine (show (⨆ i ≥ N, m i) ≤ m0 from ?_) _ (hU N)
    exact iSup_le fun i => iSup_le fun _ => hm i
  have hAnti : Antitone U := by
    intro n k hnk
    exact iUnion_mono fun i => iUnion_mono' fun h => ⟨hnk.trans h, subset_rfl⟩
  have hTail : MeasurableSet[limsup m atTop] A := by
    rw [limsup_eq_iInf_iSup_of_nat,MeasurableSpace.measurableSet_iInf]
    intro N
    have hEq : A=⋂ k : Nat, U (max N k) := by
      ext w
      simp only [A,mem_iInter]
      constructor
      · intro h k
        exact h (max N k)
      · intro h k
        exact hAnti (le_max_right N k) (h k)
    rw [hEq]
    apply MeasurableSet.iInter
    intro k
    refine (show (⨆ i ≥ max N k, m i) ≤ (⨆ i ≥ N, m i) from ?_) _ (hU (max N k) )
    exact iSup_le fun i => iSup_le fun h => le_iSup_of_le i
      (le_iSup_of_le ((le_max_left N k).trans h) le_rfl)
  have hPos : c≤P A := by
    have hl := tendsto_measure_iInter_atTop (μ:=P) (fun n => (hUm n).nullMeasurableSet)
      hAnti ⟨0,measure_ne_top _ _⟩
    apply ge_of_tendsto' hl
    intro n
    exact (hp n).trans (measure_mono (subset_iUnion_of_subset n
      (subset_iUnion_of_subset le_rfl subset_rfl)))
  have hOne : P A=1 := by
    rcases measure_zero_or_one_of_measurableSet_limsup_atTop hm hi hTail with h|h
    · exact False.elim (hc.not_ge (h ▸ hPos))
    · exact h
  have hAm : MeasurableSet A := MeasurableSet.iInter hUm
  have hae : ∀ᵐ w ∂P, w∈A := by
    rw [ae_iff]
    change P Aᶜ=0
    rw [measure_compl hAm (measure_ne_top _ _),measure_univ,hOne,tsub_self]
  filter_upwards [hae] with w hw
  simpa only [A,U,mem_iInter,mem_iUnion,exists_prop] using hw
