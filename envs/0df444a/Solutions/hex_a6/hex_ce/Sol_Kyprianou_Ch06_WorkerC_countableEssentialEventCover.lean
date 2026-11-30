-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.countableEssentialEventCover
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T05:07:03.879602+00:00
-- url     : https://prove2.me/submissions/fbaff5e9-8bac-4476-8697-02bda18dc3e0

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.Set.Countable
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

/-- Any family of measurable events has a countable essential subcover
on a probability space, with indices restricted to the given set. -/
theorem solution {Omega I : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (A : I → Set Omega) (G : Set I) (hA : ∀ i ∈ G, MeasurableSet (A i)) :
    ∃ D : Set I, D.Countable ∧ D ⊆ G ∧
      ∀ i ∈ G, P (A i \ (⋃ j : D, A j.val)) = 0 := by
  classical
  let U (D : Set I) := ⋃ j : D, A j.val
  let R := {r : Real | ∃ D : Set I, D.Countable ∧ D ⊆ G ∧ r = (P (U D)).toReal}
  have hRne : R.Nonempty := ⟨(P (U ∅)).toReal,∅,Set.countable_empty,empty_subset _,rfl⟩
  have hRb : BddAbove R := by
    refine ⟨1,?_⟩
    rintro r ⟨D,_,_,rfl⟩
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using
      (measure_mono (subset_univ (U D)) : P (U D) ≤ P univ))
  have hnear (n : Nat) : ∃ D : Set I, D.Countable ∧ D ⊆ G ∧
      sSup R - 1/((n:Real)+1) < (P (U D)).toReal := by
    obtain ⟨r,hr,hlt⟩ := exists_lt_of_lt_csSup hRne
      (sub_lt_self (sSup R) (show 0 < 1/((n:Real)+1) by positivity))
    obtain ⟨D,hD,hDG,rfl⟩ := hr
    exact ⟨D,hD,hDG,hlt⟩
  choose d hd hdG hnear' using hnear
  let D := ⋃ n : Nat, d n
  have hD : D.Countable := Set.countable_iUnion hd
  have hDG : D ⊆ G := iUnion_subset hdG
  have hUm (J : Set I) (hJ : J.Countable) (hJG : J ⊆ G) : MeasurableSet (U J) := by
    letI : Countable J := hJ.to_subtype
    exact MeasurableSet.iUnion (fun j : J => hA j.val (hJG j.property))
  have hUmono (J K : Set I) (hJK : J ⊆ K) : U J ⊆ U K := by
    intro w hw
    obtain ⟨j,hj⟩ := mem_iUnion.mp hw
    exact mem_iUnion.mpr ⟨⟨j.val,hJK j.property⟩,hj⟩
  have hsup : (P (U D)).toReal = sSup R := by
    apply le_antisymm
    · exact le_csSup hRb ⟨D,hD,hDG,rfl⟩
    · by_contra! h
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
      have hm := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono
        (hUmono (d n) D (subset_iUnion d n)))
      linarith [hnear' n]
  refine ⟨D,hD,hDG,?_⟩
  intro i hi
  let K := insert i D
  have hK := hD.insert i
  have hKG : K ⊆ G := insert_subset_iff.mpr ⟨hi,hDG⟩
  have hle : (P (U K)).toReal ≤ (P (U D)).toReal := by
    rw [hsup]
    exact le_csSup hRb ⟨K,hK,hKG,rfl⟩
  have he : P (U K) = P (U D) := by
    apply le_antisymm
    · exact (ENNReal.toReal_le_toReal (measure_ne_top P _) (measure_ne_top P _)).mp hle
    · exact measure_mono (hUmono D K (subset_insert i D))
  have hnull : P (U K \ U D) = 0 := by
    rw [measure_sdiff (hUmono D K (subset_insert i D))
      (hUm D hD hDG).nullMeasurableSet (measure_ne_top P _),he,tsub_self]
  apply measure_mono_null _ hnull
  intro w hw
  exact ⟨mem_iUnion.mpr ⟨⟨i,mem_insert i D⟩,hw.1⟩,hw.2⟩
