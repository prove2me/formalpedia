-- Prove2me | solution 1 for StableMatching.SMP.card_stableMatching_mul_le_disjointMarket
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:33:35.671518+00:00
-- url     : https://prove2.me/submissions/e5c5098b-41b0-4c91-8067-1b53745c8570

import Mathlib
import Definitions.hex_ca.hex_08.Def_StableMatching_Basic_DisjointMarket
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_7f.hex_d7.Def_StableMatching_Basic_LabeledRanks
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability

variable {n : ℕ} {smp : StableMatching.SMP n}

open StableMatching

open StableMatching.SMP

variable {k l : ℕ}

theorem solution (I : SMP k) (J : SMP l) :
    Fintype.card I.StableMatching * Fintype.card J.StableMatching ≤
      Fintype.card (I.disjointMarket J).StableMatching := by
  rw [← Fintype.card_prod]
  refine Fintype.card_le_of_injective (fun x => StableMatching.combineStable x.1 x.2) ?_
  rintro ⟨μ, ν⟩ ⟨μ', ν'⟩ h
  have h1 : (StableMatching.combineStable μ ν).matching = (StableMatching.combineStable μ' ν').matching := by
    rw [show StableMatching.combineStable μ ν = StableMatching.combineStable μ' ν' from h]
  have h2 : matchingEquiv μ ν = matchingEquiv μ' ν' := by
    have h3 := congrArg Matching.equiv h1
    change (combinedRanks I J).manEquiv.symm.trans ((matchingEquiv μ ν).trans (combinedRanks I J).womanEquiv) = (combinedRanks I J).manEquiv.symm.trans ((matchingEquiv μ' ν').trans (combinedRanks I J).womanEquiv) at h3
    ext a
    have h4 := Equiv.congr_fun h3 ((combinedRanks I J).manEquiv a)
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at h4
    exact (combinedRanks I J).womanEquiv.injective h4
  have h5 : ∀ a, μ.matching.equiv a = μ'.matching.equiv a := fun a => by
    have := Equiv.congr_fun h2 (Sum.inl a)
    simpa [matchingEquiv] using this
  have h6 : ∀ a, ν.matching.equiv a = ν'.matching.equiv a := fun a => by
    have := Equiv.congr_fun h2 (Sum.inr a)
    simpa [matchingEquiv] using this
  have e1 : μ = μ' := StableMatching.ext_partnerOfMan h5
  have e2 : ν = ν' := StableMatching.ext_partnerOfMan h6
  rw [e1, e2]
