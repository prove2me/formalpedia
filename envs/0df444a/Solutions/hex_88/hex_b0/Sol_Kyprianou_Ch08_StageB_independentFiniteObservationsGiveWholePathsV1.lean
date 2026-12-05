-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.independentFiniteObservationsGiveWholePathsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:46:50.272413+00:00
-- url     : https://prove2.me/submissions/3ca1a622-11c6-4352-be2d-f205ce4c1d86

import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Union

open MeasureTheory ProbabilityTheory Filter Set MeasurableSpace
open scoped BigOperators
set_option autoImplicit false

theorem solution {Ω ι T E : Type} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace E] [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ι → Ω → T → E) (hm : ∀ i t, Measurable (fun w => X i w t))
    (hfin : ∀ (m : ℕ) (ts : Fin m → T),
      iIndepFun (fun (i : ι) (w : Ω) (j : Fin m) => X i w (ts j)) P) :
    iIndepFun X P := by
  classical
  let K : Set (Set (T → E)) := measurableCylinders (fun _ : T => E)
  let π : ι → Set (Set Ω) := fun i => preimage (X i) '' K
  change iIndep (fun i => MeasurableSpace.comap (X i) inferInstance) P
  apply iIndepSets.iIndep (fun i => (measurable_pi_lambda _ (hm i)).comap_le) π
    (fun i => isPiSystem_measurableCylinders.comap (X i))
  · intro i
    change (MeasurableSpace.pi : MeasurableSpace (T → E)).comap (X i) = _
    rw [← generateFrom_measurableCylinders, comap_generateFrom]
  · rw [iIndepSets_iff]
    intro I U hU
    have hUi (i : ι) : ∃ Kᵢ ∈ K, (X i) ⁻¹' Kᵢ = if i ∈ I then U i else univ := by
      by_cases hi : i ∈ I
      · obtain ⟨V, hV, he⟩ := hU i hi
        exact ⟨V, hV, by simpa [hi] using he⟩
      · exact ⟨univ, univ_mem_measurableCylinders _, by simp [hi]⟩
    choose Kᵢ hK heK using hUi
    have hC (i : ι) := (mem_measurableCylinders (Kᵢ i)).mp (hK i)
    choose s A hA hs using hC
    let u := Finset.univ.biUnion s
    let e := Fintype.equivFin {t // t ∈ u}
    let ts : Fin (Fintype.card {t // t ∈ u}) → T := fun j => (e.symm j).1
    have hsu (i : ι) : s i ⊆ u := by
      intro t ht
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ht⟩
    let lift (i : ι) (z : s i) := e ⟨z.1, hsu i z.2⟩
    let restrict (i : ι) (f : Fin (Fintype.card {t // t ∈ u}) → E) :=
      fun z : s i => f (lift i z)
    have hRestrict (i : ι) : Measurable (restrict i) :=
      measurable_pi_lambda _ (fun z => measurable_pi_apply (lift i z))
    let B (i : ι) := (restrict i) ⁻¹' A i
    have hB (i : ι) : MeasurableSet (B i) := hRestrict i (hA i)
    have hEq (i : ι) (hi : i ∈ I) :
        (fun w j => X i w (ts j)) ⁻¹' B i = U i := by
      have he := heK i
      rw [if_pos hi] at he
      rw [← he, hs i]
      ext w
      change (fun z : s i => X i w (ts (lift i z))) ∈ A i ↔
        (fun z : s i => X i w z.1) ∈ A i
      simp [ts, lift]
    have h := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hfin _ ts))
      I (sets := B) (fun i _ => hB i)
    have hl : (⋂ i ∈ I, (fun w j => X i w (ts j)) ⁻¹' B i) = ⋂ i ∈ I, U i := by
      ext w
      simp only [Set.mem_iInter]
      exact forall_congr' fun i => forall_congr' fun hi => Iff.of_eq (congrArg (fun V : Set Ω => w ∈ V) (hEq i hi))
    rw [hl] at h
    rw [h]
    exact Finset.prod_congr rfl fun i hi => congrArg P (hEq i hi)
