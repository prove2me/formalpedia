-- Prove2me | solution 1 for SellSuppInfo.fTwo_zero
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:56:13.27661+00:00
-- url     : https://prove2.me/submissions/2b49ba58-1245-42c6-83bc-4392ff77db6d

import Definitions.hex_38.hex_55.Def_SellSuppInfo_TwoType
open SellSuppInfo
open MeasureTheory
variable {Ω A : Type*} [Fintype Ω] [Fintype A] (D : DecisionProblem Ω A)

include D in
private theorem states_nonempty : Nonempty Ω := by
  by_contra! he
  have h := D.μ0_sum
  simp at h

theorem solution (πL πH : Signal Ω) : fTwo D πL πH 0 = 0 := by
  classical
  haveI := states_nonempty D
  let σ : Signal Ω := ⟨{Set.univ}, by
    refine ⟨?_,?_,?_⟩
    · simp only [Finset.mem_singleton, forall_eq]
      exact ⟨Set.univ_nonempty,fun ω => MeasurableSet.univ⟩
    · simp
    · simp⟩
  have zero (π : Signal Ω) : V D σ π = 0 := by simp [σ,V,Ujoin,U]
  apply le_antisymm
  · apply csInf_le
    · exact ⟨0,fun y ⟨s,hs,hle,he⟩ => by linarith⟩
    · exact ⟨σ,zero _,le_of_eq ((zero _).trans (zero _).symm),zero _⟩
  · apply le_csInf
    · exact ⟨0,σ,zero _,le_of_eq ((zero _).trans (zero _).symm),zero _⟩
    · rintro y ⟨s,hs,hle,he⟩
      linarith
