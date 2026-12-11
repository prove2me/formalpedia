-- Prove2me | solution 1 for Mata2024.Bridges.weakBelowAgreeBeforeCutoff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:53:40.924018+00:00
-- url     : https://prove2.me/submissions/0c6f74a6-bfa3-40aa-86f3-b760252b42d1

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Mata2024
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (Y Z : ℝ≥0 → ℝ) (s : WithTop ℝ≥0) (a : ℝ)
    (h : ∀ t : ℝ≥0, (t:WithTop ℝ≥0) < s → Y t=Z t)
    (hs : Mata2024.weakBelow (fun t (_ : Unit) => Y t) a () < s ∨ s=⊤) :
    Mata2024.weakBelow (fun t (_ : Unit) => Z t) a () =
      Mata2024.weakBelow (fun t (_ : Unit) => Y t) a () := by
  let A (p : ℝ≥0→ℝ) := {u : WithTop ℝ≥0 | ∃ t : ℝ≥0, p t≤a ∧ u=(t:WithTop ℝ≥0)}
  have he : A Y ∩ Iio s = A Z ∩ Iio s := by
    ext u
    constructor
    · rintro ⟨⟨t,ht,rfl⟩,hu⟩
      exact ⟨⟨t,by rwa [← h t hu],rfl⟩,hu⟩
    · rintro ⟨⟨t,ht,rfl⟩,hu⟩
      exact ⟨⟨t,by rwa [h t hu],rfl⟩,hu⟩
  change sInf (A Z) = sInf (A Y)
  have hCut (p : ℝ≥0→ℝ) (hp : (A p ∩ Iio s).Nonempty) :
      sInf (A p ∩ Iio s)=sInf (A p) := by
    refine le_antisymm ?_ (sInf_le_sInf inter_subset_left)
    apply le_sInf
    intro t ht
    by_cases hlt : t<s
    · exact sInf_le ⟨ht,hlt⟩
    · obtain ⟨u,hu⟩ := hp
      exact (sInf_le hu).trans ((mem_Iio.mp hu.2).le.trans (not_lt.mp hlt))
  rcases hs with hs|hs
  · have hs : sInf (A Y) < s := hs
    have hn : (A Y ∩ Iio s).Nonempty := by
      obtain ⟨u,hu,hus⟩ := sInf_lt_iff.mp hs
      exact ⟨u,hu,hus⟩
    rw [← hCut Y hn, he, hCut Z (he ▸ hn)]
  · have hEq : A Y=A Z := by
      ext u
      simp only [A,mem_setOf_eq]
      constructor
      · rintro ⟨t,ht,rfl⟩
        exact ⟨t,by rwa [← h t (hs.symm ▸ WithTop.coe_lt_top t)],rfl⟩
      · rintro ⟨t,ht,rfl⟩
        exact ⟨t,by rwa [h t (hs.symm ▸ WithTop.coe_lt_top t)],rfl⟩
    rw [hEq]
