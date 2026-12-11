-- Prove2me | solution 1 for StableMatching.SMP.StableMatching.combineStable_injective
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:21:08.198462+00:00
-- url     : https://prove2.me/submissions/1e58ecf3-f684-43c6-a316-cdf0316471ae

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
    Function.Injective (fun x : I.StableMatching × J.StableMatching =>
      x.1.combineStable x.2) := by
  rintro ⟨μ, ν⟩ ⟨μ', ν'⟩ h
  have h' : μ.combineStable ν = μ'.combineStable ν' := h
  have key : ∀ x : I.Man ⊕ J.Man,
      Sum.map μ.matching.equiv ν.matching.equiv x = Sum.map μ'.matching.equiv ν'.matching.equiv x := by
    intro x
    have h1 := congrArg (fun S => S.matching.partnerOfMan ((combinedRanks I J).manEquiv x)) h'
    simp only [StableMatching.combineStable] at h1
    have h2 := (combinedRanks I J).womanEquiv.injective
      (((LabeledRanks.partnerOfMan_mkMatching (combinedRanks I J) (matchingEquiv μ ν) x).symm.trans h1).trans
        (LabeledRanks.partnerOfMan_mkMatching (combinedRanks I J) (matchingEquiv μ' ν') x))
    simpa [matchingEquiv] using h2
  have e1 : μ = μ' := by
    apply StableMatching.ext_partnerOfMan
    intro m
    have := key (Sum.inl m)
    simp at this
    exact this
  have e2 : ν = ν' := by
    apply StableMatching.ext_partnerOfMan
    intro m
    have := key (Sum.inr m)
    simp at this
    exact this
  rw [e1, e2]
