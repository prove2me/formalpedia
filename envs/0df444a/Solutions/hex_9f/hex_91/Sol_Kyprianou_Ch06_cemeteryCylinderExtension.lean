-- Prove2me | solution 1 for Kyprianou.Ch06.cemeteryCylinderExtension
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-11-29T14:53:08.08117+00:00
-- url     : https://prove2.me/submissions/0930b0e5-c5b5-416e-84b5-fae9c59abf70

import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.Data.Finset.Card
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    [MeasurableSingletonClass E] (P : Measure Omega) [IsProbabilityMeasure P]
    (c : E) (m : Nat) (L R : Fin m → Omega → E)
    (hL : ∀ i, Measurable (L i)) (hR : ∀ i, Measurable (R i))
    (h : ∀ A : Fin m → Set E, (∀ i, MeasurableSet (A i)) →
      (∀ i, A i = univ ∨ c ∉ A i) →
      P {w | ∀ i, L i w ∈ A i} = P {w | ∀ i, R i w ∈ A i}) :
    ∀ A : Fin m → Set E, (∀ i, MeasurableSet (A i)) →
      P {w | ∀ i, L i w ∈ A i} = P {w | ∀ i, R i w ∈ A i} := by
  intro A hA
  let C : Set (Set (Fin m → E)) :=
    {s | ∃ B : Fin m → Set E, (∀ i, MeasurableSet (B i)) ∧
      (∀ i, B i = univ ∨ c ∉ B i) ∧ s = Set.pi univ B}
  have hCpi : IsPiSystem C := by
    rintro s ⟨B, hB, hB', rfl⟩ t ⟨D, hD, hD', rfl⟩ _
    refine ⟨fun i => B i ∩ D i, fun i => (hB i).inter (hD i), ?_, ?_⟩
    · intro i
      rcases hB' i with hBi | hBi
      · rcases hD' i with hDi | hDi
        · left
          show B i ∩ D i = univ
          rw [hBi, hDi, Set.univ_inter]
        · right
          show c ∉ B i ∩ D i
          rw [hBi]
          simpa using hDi
      · right
        show c ∉ B i ∩ D i
        exact fun hmem => hBi hmem.1
    · exact Set.pi_inter_distrib.symm
  have hsingle : ∀ (i : Fin m) (s : Set E), MeasurableSet s →
      MeasurableSet[MeasurableSpace.generateFrom C] {x : Fin m → E | x i ∈ s} := by
    intro i s hs
    have hbox1 : MeasurableSet[MeasurableSpace.generateFrom C]
        {x : Fin m → E | x i ∈ s \ {c}} := by
      have hb : {x : Fin m → E | x i ∈ s \ {c}} =
          Set.pi univ (fun j => if j = i then s \ {c} else (univ : Set E)) := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
        constructor
        · intro hx j
          by_cases hji : j = i
          · subst hji; simpa using hx
          · simp [hji]
        · intro hx
          simpa using hx i
      rw [hb]
      apply MeasurableSpace.measurableSet_generateFrom
      refine ⟨fun j => if j = i then s \ {c} else (univ : Set E), ?_, ?_, rfl⟩
      · intro j
        by_cases hji : j = i
        · subst hji; simpa using hs.diff (measurableSet_singleton c)
        · simp [hji]
      · intro j
        by_cases hji : j = i
        · subst hji; right; simp
        · left; simp [hji]
    have hcbox : MeasurableSet[MeasurableSpace.generateFrom C]
        {x : Fin m → E | x i = c} := by
      have hb : {x : Fin m → E | x i = c} =
          (Set.pi univ (fun j => if j = i then univ \ {c} else (univ : Set E)))ᶜ := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ,
          forall_true_left]
        constructor
        · intro hx hmem
          have h1 := hmem i
          simp only [if_pos rfl] at h1
          exact h1.2 hx
        · intro hx
          by_contra hne
          apply hx
          intro j
          by_cases hji : j = i
          · subst hji
            simp only [if_pos rfl, Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff,
              true_and]
            exact ⟨trivial, hne⟩
          · simp only [if_neg hji, Set.mem_univ]
      rw [hb]
      apply MeasurableSet.compl
      apply MeasurableSpace.measurableSet_generateFrom
      refine ⟨fun j => if j = i then univ \ {c} else (univ : Set E), ?_, ?_, rfl⟩
      · intro j
        by_cases hji : j = i
        · subst hji; simpa using MeasurableSet.univ.diff (measurableSet_singleton c)
        · simp [hji]
      · intro j
        by_cases hji : j = i
        · subst hji; right; simp
        · left; simp [hji]
    have hsplit : {x : Fin m → E | x i ∈ s} =
        {x | x i ∈ s \ {c}} ∪ {x | x i ∈ s ∩ {c}} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_diff, Set.mem_inter_iff,
        Set.mem_singleton_iff]
      constructor
      · intro hx
        by_cases hxc : x i = c
        · exact Or.inr ⟨hx, hxc⟩
        · exact Or.inl ⟨hx, hxc⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    rw [hsplit]
    apply MeasurableSet.union hbox1
    by_cases hcs : c ∈ s
    · have hb2 : {x : Fin m → E | x i ∈ s ∩ {c}} = {x | x i = c} := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨-, hx⟩; exact hx
        · intro hx; exact ⟨by rwa [hx], hx⟩
      rw [hb2]; exact hcbox
    · have hb2 : {x : Fin m → E | x i ∈ s ∩ {c}} = ∅ := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro hxs hxc
        exact hcs (hxc ▸ hxs)
      rw [hb2]; exact @MeasurableSet.empty (Fin m → E) (MeasurableSpace.generateFrom C)
  have hgen : MeasurableSpace.generateFrom C = MeasurableSpace.pi := by
    apply le_antisymm
    · refine MeasurableSpace.generateFrom_le ?_
      rintro s ⟨B, hB, -, rfl⟩
      exact MeasurableSet.pi Set.countable_univ (fun i _ => hB i)
    · change (⨆ i, MeasurableSpace.comap (fun x : Fin m → E => x i) inferInstance) ≤
          MeasurableSpace.generateFrom C
      refine iSup_le fun i => ?_
      intro s hs
      rw [MeasurableSpace.measurableSet_comap] at hs
      obtain ⟨t, ht, rfl⟩ := hs
      exact hsingle i t ht
  have hLm : Measurable (fun w : Omega => fun i => L i w) := measurable_pi_iff.mpr hL
  have hRm : Measurable (fun w : Omega => fun i => R i w) := measurable_pi_iff.mpr hR
  set mu : Measure (Fin m → E) := P.map (fun w => fun i => L i w) with hmu
  set nu : Measure (Fin m → E) := P.map (fun w => fun i => R i w) with hnu
  have hmuv : mu = nu := by
    refine Measure.ext_of_generateFrom_of_iUnion C (fun _ => univ) hgen.symm hCpi ?_ ?_ ?_ ?_
    · rw [Set.iUnion_const]
    · intro i
      refine ⟨fun _ => univ, fun _ => MeasurableSet.univ, fun _ => Or.inl rfl, ?_⟩
      ext x; simp
    · intro i
      simp only [hmu]
      rw [Measure.map_apply hLm MeasurableSet.univ, Set.preimage_univ]
      exact measure_ne_top _ _
    · rintro s ⟨B, hB, hB', rfl⟩
      have hmB : MeasurableSet (Set.pi univ B) :=
        MeasurableSet.pi Set.countable_univ (fun i _ => hB i)
      have hLpreB : (fun w : Omega => fun i => L i w) ⁻¹' (Set.pi univ B) =
          {w | ∀ i, L i w ∈ B i} := by
        ext w; simp [Set.mem_pi]
      have hRpreB : (fun w : Omega => fun i => R i w) ⁻¹' (Set.pi univ B) =
          {w | ∀ i, R i w ∈ B i} := by
        ext w; simp [Set.mem_pi]
      rw [hmu, hnu, Measure.map_apply hLm hmB, Measure.map_apply hRm hmB, hLpreB, hRpreB]
      exact h B hB hB'
  have hmA : MeasurableSet (Set.pi univ A) :=
    MeasurableSet.pi Set.countable_univ (fun i _ => hA i)
  have hLpre : (fun w : Omega => fun i => L i w) ⁻¹' (Set.pi univ A) =
      {w | ∀ i, L i w ∈ A i} := by
    ext w; simp [Set.mem_pi]
  have hRpre : (fun w : Omega => fun i => R i w) ⁻¹' (Set.pi univ A) =
      {w | ∀ i, R i w ∈ A i} := by
    ext w; simp [Set.mem_pi]
  have h1 : mu (Set.pi univ A) = P {w | ∀ i, L i w ∈ A i} := by
    rw [hmu, Measure.map_apply hLm hmA, hLpre]
  have h2 : nu (Set.pi univ A) = P {w | ∀ i, R i w ∈ A i} := by
    rw [hnu, Measure.map_apply hRm hmA, hRpre]
  rw [← h1, ← h2, hmuv]
