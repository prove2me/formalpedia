-- Prove2me | solution 1 for KeychainProblem.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:57:43.440515+00:00
-- url     : https://prove2.me/submissions/d81f49a6-ec8e-4877-97a4-d3ac3a10b68b

import Theorems.hex_8e.hex_d4.Thm_KeychainProblem_scenario_prefix_polytime
import Theorems.hex_d6.hex_86.Thm_KeychainProblem_matching_auction_algorithms
import Theorems.hex_4f.hex_ef.Thm_KeychainProblem_scenario_matching_exact
import Theorems.hex_ec.hex_19.Thm_KeychainProblem_matching_auction_exact
open KeychainProblem

theorem solution :
    (∃ Φ Ψ : List Bool → List Bool, PolyTime Φ ∧ PolyTime Ψ ∧
      ∀ I : ScenInst, I.Valid →
        ∃ J : MWLMInst, J.Valid ∧ Φ I.code.enc = J.code.enc ∧ J.opt = scenOPT I ∧
          ∀ M : Finset (Fin J.a × Fin J.b), J.IsLaminarMatching M →
            ∃ L : List (List (Finset (Fin I.n)) × Option (Fin I.n)),
              Ψ (pairEnc I.code.enc (edgeSetCode M).enc) = (tableCode L).enc ∧
                J.weight M ≤ scenReward I (protocol2 (tablePolicy L))) ∧
    (∃ Φ orc Ψ : List Bool → List Bool, PolyTime Φ ∧ PolyTime orc ∧ PolyTime Ψ ∧
      ∀ J : MWLMInst, J.Valid →
        ∃ I : CAInst, I.Valid ∧ Φ J.code.enc = I.inputCode.enc ∧
          I.ValidOracle (fun q => orc (pairEnc J.code.enc q)) ∧ I.opt = J.opt ∧
          ∀ a : Fin I.m → Option (Fin I.n),
            ∃ M : Finset (Fin J.a × Fin J.b), J.IsLaminarMatching M ∧
              Ψ (pairEnc J.code.enc (allocCode a).enc) = (edgeSetCode M).enc ∧
                I.welfare a ≤ J.weight M)  := by
  constructor
  · obtain ⟨Φ,Ψ,hΦ,hΨ,hcode⟩ := scenario_prefix_polytime
    refine ⟨Φ,Ψ,hΦ,hΨ,?_⟩
    intro I hI
    obtain ⟨hv,ho,hm⟩ := scenario_matching_exact I hI
    exact ⟨ScenarioGraph.graph I,hv,(hcode I).1,ho,fun M hM =>
      ⟨_,(hcode I).2 M,(hm M hM).le⟩⟩
  · obtain ⟨B,Φ,O,Ψ,hΦ,hO,hΨ,hcode⟩ := matching_auction_algorithms
    refine ⟨Φ,O,Ψ,hΦ,hO,hΨ,?_⟩
    intro J hJ
    obtain ⟨hv,ho,_⟩ := matching_auction_exact J hJ (B J)
    obtain ⟨he,hor,hback⟩ := hcode J hJ
    refine ⟨MatchingAuction.auction J (B J),hv,he,hor,ho,?_⟩
    intro a
    obtain ⟨M,hM,hm,hw⟩ := hback a
    exact ⟨M,hM,hm,hw.le⟩
