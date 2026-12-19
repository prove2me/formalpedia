-- Prove2me | solution 1 for AxiomaticProportionality.observation_24_univ_axioms
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T13:41:22.864846+00:00
-- url     : https://prove2.me/submissions/9e8ec0fc-930b-4ee3-9d37-8856c0e1835b

import Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms

open AxiomaticProportionality

theorem solution :
    Monotonicity univNotion ∧ RobustnessToFullySatisfied univNotion ∧
      IndependenceOfApprovalSwaps univNotion ∧ IndependenceOfLosers univNotion ∧
      ¬LowerQuota univNotion := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro I W hW A' hA' _
    exact ⟨hW.1, trivial⟩
  · intro I W hW A' hA' _
    exact ⟨hW.1, trivial⟩
  · intro I W hW A' hA' _
    exact ⟨hW.1, trivial⟩
  · intro I W hW c hc hk
    refine ⟨⟨?_, hW.1.2⟩, trivial⟩
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun e => (Finset.mem_sdiff.mp hc).2 (e ▸ hj), hW.1.1 hj⟩
  · intro h
    let I : Instance := ⟨1, by decide, {0,1}, fun _ => {0}, fun _ => by decide, 1, by decide, by decide⟩
    have hp : I.IsPartyList := by
      refine ⟨{{0}, {1}}, ?_, ?_, ?_, ?_⟩
      · simp
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | contradiction | decide
      · decide
      · intro i
        change ({0} : Finset ℕ) ∈ {{0},{1}}
        simp
    have he : ({1} : Finset ℕ) ∈ univNotion I := ⟨⟨by decide, by decide⟩, trivial⟩
    have hh := (h I hp he).2 ⟨0, by decide⟩
    exact (by decide : ¬ min (I.k * (I.partyVoters ⟨0, by decide⟩).card / I.n)
      (I.A ⟨0, by decide⟩).card ≤ (({1} : Finset ℕ) ∩ I.A ⟨0, by decide⟩).card) hh
