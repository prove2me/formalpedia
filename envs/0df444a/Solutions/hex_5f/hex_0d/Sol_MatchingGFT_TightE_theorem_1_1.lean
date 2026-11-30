-- Prove2me | solution 1 for MatchingGFT.TightE.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:39:50.83005+00:00
-- url     : https://prove2.me/submissions/4a0d4fb6-e46a-4cc1-b2ff-7a453a53a897

import Theorems.hex_b5.hex_78.Thm_MatchingGFT_TightE_theorem_3_1
import Theorems.hex_49.hex_16.Thm_MatchingGFT_TightE_theorem_4_1

open MeasureTheory
namespace MatchingGFT.TightE
end MatchingGFT.TightE
open MatchingGFT.TightE

theorem solution :
    (∀ {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]
      (m : Market B S), m.IsValid → ∀ rank : Finset (B × S) → ℕ, IsTieOrder m rank →
      Integrable (fun t => gft (firstBest m rank t) t) (typeMeasure m) ∧
      Integrable (fun t => gft ((gsom m rank).alloc t) t) (typeMeasure m) ∧
      Integrable (fun t => gft ((gbom m rank).alloc t) t) (typeMeasure m) ∧
      (1 / Real.exp 1) * firstBestValue m rank ≤ groExpectedGFT m rank ∧
      IsDSIC (gro m rank) ∧ IsExPostIR (gro m rank) ∧ IsExAnteWBB m (gro m rank)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ (n k : ℕ) (m : Market (Fin n) (Fin k)), m.IsValid ∧
      (∀ i, IsRegularBuyerLaw (m.buyerLaw i) ∧ IsSupportedOnUnit (m.buyerLaw i)) ∧
      (∀ j, IsRegularSellerLaw (m.sellerLaw j) ∧ IsSupportedOnUnit (m.sellerLaw j)) ∧
      HasDisjointEdges m ∧ IsKnapsackFeasibility m ∧
      ∀ rank : Finset (Fin n × Fin k) → ℕ, IsTieOrder m rank →
        0 < groExpectedGFT m rank ∧
        (Real.exp 1 - ε) * groExpectedGFT m rank ≤ firstBestValue m rank ∧
        0 < (1 / 2) * (profitS m (gsom m rank) + profitB m (gbom m rank)) ∧
        (Real.exp 1 - ε) * ((1 / 2) * (profitS m (gsom m rank) + profitB m (gbom m rank))) ≤
          firstBestValue m rank) :=
  ⟨fun m hm rank hrank => theorem_3_1 m hm rank hrank, theorem_4_1⟩
