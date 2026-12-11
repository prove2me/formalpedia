-- Prove2me | solution 1 for StableMatching.SMP.StableMatching.restrictStable_injective
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:20:05.601399+00:00
-- url     : https://prove2.me/submissions/860de761-2e3b-4657-84ab-432f5361f323

import Mathlib
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_7f.hex_d7.Def_StableMatching_Basic_LabeledRanks
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_eb.hex_d8.Def_StableMatching_Basic_Submarket

variable {n : ℕ} {smp : StableMatching.SMP n}

open StableMatching

open StableMatching.SMP

open StableMatching.SMP.StableMatching

variable {n : ℕ}

variable {smp : SMP n}

theorem solution (μ : smp.StableMatching) (Y : Finset smp.Man) :
    Function.Injective (μ.restrictStable Y) := by
  intro N1 N2 h
  apply Subtype.ext
  apply StableMatching.ext_partnerOfMan
  intro m
  by_cases hm : m ∈ Y
  · have key : restrictedEquiv μ Y N1 = restrictedEquiv μ Y N2 := by
      ext a
      have h1 := congrArg (fun S => S.matching.partnerOfMan ((submarketRanks μ Y).manEquiv a)) h
      simp only [restrictStable] at h1
      have h2 := (submarketRanks μ Y).womanEquiv.injective h1
      simpa using congrArg Subtype.val h2
    have a1 := submarket_partner μ N1 ⟨m, hm⟩
    have a2 := submarket_partner μ N2 ⟨m, hm⟩
    rw [key] at a1
    exact a1.symm.trans a2
  · have e1 := N1.property (show m ∈ (Y : Set smp.Man)ᶜ from hm)
    have e2 := N2.property (show m ∈ (Y : Set smp.Man)ᶜ from hm)
    exact e1.trans e2.symm
