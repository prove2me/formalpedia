-- Prove2me | solution 1 for FranklKupavskii2022.EMC.emcMax_attained_initial
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:06:42.967245+00:00
-- url     : https://prove2.me/submissions/a01c246d-0a51-435f-badc-95275647346b

import Mathlib
import Definitions.hex_89.hex_78.Def_FranklKupavskii2022_EMC_emcMax
import Definitions.hex_4a.hex_47.Def_FranklKupavskii2022_EMC_IsInitial
import Theorems.hex_3f.hex_4a.Thm_FranklKupavskii2022_EMC_initial_family_exists

open FranklKupavskii2022.EMC

theorem solution (n k s : ℕ) :
    ∃ F : Finset (Finset ℕ), F ⊆ (Finset.Icc 1 n).powersetCard k ∧ IsInitial n k F ∧
      matchingNumber F ≤ s ∧ F.card = emcMax n k s := by
  have hne : (((Finset.Icc 1 n).powersetCard k).powerset.filter
      (fun F => matchingNumber F ≤ s)).Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, ?_⟩⟩
    unfold matchingNumber; simp
  obtain ⟨F, hF, hFeq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hF
  obtain ⟨F', hF', hinit, hcard, hν⟩ := initial_family_exists n k F hF.1
  refine ⟨F', hF', hinit, le_trans hν hF.2, ?_⟩
  unfold emcMax; rw [hFeq, hcard]
