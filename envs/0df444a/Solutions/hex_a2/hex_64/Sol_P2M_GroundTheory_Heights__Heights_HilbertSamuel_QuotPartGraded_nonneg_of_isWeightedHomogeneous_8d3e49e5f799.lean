-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_QuotPartGraded_nonneg_of_isWeightedHomogeneous_8d3e49e5f799
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:34:18.737178+00:00
-- url     : https://prove2.me/submissions/754ecdea-6e3a-4999-aa4c-7c3f2dfcb6b2

import Mathlib
import Definitions.hex_67.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsQuotPartGraded
import Definitions.hex_4a.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PQuotPartGraded
import Theorems.hex_d6.hex_92.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_QuotPartGraded_blockWeight_apply_196903a3945e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.QuotPartGraded
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.QuotPartGraded
theorem _root_.solution {p : MRingOver S ι} {c : K → ℤ}
    (hp : IsWeightedHomogeneous (blockWeight ι) p c) (h0 : p ≠ 0) : ∀ k, 0 ≤ c k := by
  obtain ⟨d, hd⟩ := ne_zero_iff.1 h0
  intro k
  rw [← hp hd, blockWeight_apply]
  positivity
end GroundTheory.Heights₂.Heights.HilbertSamuel.QuotPartGraded
