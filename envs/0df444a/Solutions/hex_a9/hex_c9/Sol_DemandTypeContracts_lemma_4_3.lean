-- Prove2me | solution 1 for DemandTypeContracts.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:16:20.881599+00:00
-- url     : https://prove2.me/submissions/54d298be-f8f1-4dd4-b0ba-4ad470fe200d

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

open DemandTypeContracts in
theorem solution :
    ∀ {n : ℕ} (f : Valuation n) (c : Price n) (alpha1 alpha2 : ℝ) (S1 S2 : Bundle n),
      IsSuccessProbability f → priceNonnegative c → 0 ≤ alpha1 → alpha1 < alpha2 →
      IsAgentBestResponse f c alpha1 S1 → IsAgentBestResponse f c alpha2 S2 →
      bundleCost c S1 ≤ bundleCost c S2 := by
  intro n f c a1 a2 S1 S2 _ _ h1 h12 hS1 hS2
  have e1 := hS1 S2
  have e2 := hS2 S1
  unfold agentUtility at e1 e2
  have hf : f S1 ≤ f S2 := by nlinarith
  nlinarith
