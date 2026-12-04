-- Prove2me | solution 1 for stoppedReferencePrefixEqualsFiniteMarkRestrictionV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T12:02:20.868958+00:00
-- url     : https://prove2.me/submissions/dd9d4498-1293-4c71-b878-be54cc09d1f0

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {M : Type} [MeasurableSpace M] (N : Measure (NNReal × M))
    (A : Set (NNReal × M))
    (hAtoms : N = Measure.sum (fun a : A => Measure.dirac a.val))
    (I : Set M) (hI : MeasurableSet I)
    (l : WithTop NNReal) (s : NNReal) (hs : (s : WithTop NNReal) < l)
    (hFirst : ∀ a ∈ A, a.2 ∈ I → l ≤ (a.1 : WithTop NNReal)) :
    let E := NNReal × M
    ((N.restrict {a : E | (a.1 : WithTop NNReal) < l}).restrict {a : E | a.1 ≤ s}) =
      ((N.restrict {a : E | a.2 ∉ I}).restrict {a : E | a.1 ≤ s}) := by
  let E := NNReal × M
  let H : Set E := {a | a.1 ≤ s}
  let L : Set E := {a | (a.1 : WithTop NNReal) < l}
  let Fin : Set E := {a | a.2 ∉ I}
  have hH : MeasurableSet H := measurableSet_le measurable_fst measurable_const
  have hFin : MeasurableSet Fin := measurable_snd hI.compl
  have hSub : H ⊆ L := fun a ha => (WithTop.coe_le_coe.mpr ha).trans_lt hs
  have hNull : N (H \ Fin) = 0 := by
    have hm : MeasurableSet (H \ Fin) := hH.diff hFin
    rw [hAtoms,Measure.sum_apply _ hm]
    have he (a : A) : Measure.dirac a.val (H \ Fin) = 0 := by
      rw [Measure.dirac_apply' _ hm,Set.indicator_of_notMem]
      intro ha
      have hI : a.val.2 ∈ I := by simpa only [Fin,Set.mem_ofPred_eq,not_not] using ha.2
      exact (not_lt_of_ge (hFirst a.val a.property hI)) (hSub ha.1)
    simp_rw [he,tsum_zero]
  change (N.restrict L).restrict H = (N.restrict Fin).restrict H
  rw [Measure.restrict_restrict hH,Measure.restrict_restrict hH,Set.inter_eq_left.mpr hSub]
  apply Measure.restrict_congr_set
  apply Filter.EventuallyEq.symm
  have hGood : ∀ᵐ a ∂N, a ∉ H \ Fin := by
    apply ae_iff.mpr
    convert hNull using 1
    congr 1
    ext a
    simp
  filter_upwards [hGood] with a ha
  show (a ∈ H ∧ a ∈ Fin) = (a ∈ H)
  apply propext
  exact ⟨And.left,fun h => ⟨h,by by_contra h'; exact ha ⟨h,h'⟩⟩⟩
