-- Prove2me | solution 1 for mme_stothers_phi125_cyclic_value
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-09-02T23:40:48.795521+00:00
-- url     : https://prove2.me/submissions/4fe23ac9-efe6-4e1f-8a5d-a128ba6b5b56

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Definitions.hex_48.hex_02.Def_mme_stothers_fourth_data
import Theorems.hex_7d.hex_82.Thm_mme_HasTauValueAtLeast_of_cofinal_finite_extractions
import Theorems.hex_bf.hex_2e.Thm_mme_stothers_phi125_cyclic_cofinal_finite_extraction

open MME BigOperators Filter

universe u

set_option autoImplicit false

theorem solution
    {K : Type u} [Field K] (tau : Real)
    (htauLower : 2 ≤ 3 * tau) (htauUpper : 3 * tau ≤ 3) :
    ∀ V : Real, 0 ≤ V →
      V < MME.StothersFourth.classValue 6 tau 6 →
      HasTauValueAtLeast
        (cyclicSymmetrization
          (MME.StothersFourth.cwFourthConstituent K 6 1 2 5)) tau V := by
  intro V hV hVlt
  obtain ⟨s, loss, hs, hloss, hextract⟩ :=
    mme_stothers_phi125_cyclic_cofinal_finite_extraction
      (K := K) tau htauLower htauUpper V hV hVlt
  exact mme_HasTauValueAtLeast_of_cofinal_finite_extractions
    (cyclicSymmetrization
      (MME.StothersFourth.cwFourthConstituent K 6 1 2 5))
    tau V hV s hs loss hloss hextract
