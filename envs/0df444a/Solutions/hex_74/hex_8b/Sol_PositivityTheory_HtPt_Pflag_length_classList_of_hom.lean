-- Prove2me | solution 1 for PositivityTheory.HtPt.Pflag.length_classList_of_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:00:47.813117+00:00
-- url     : https://prove2.me/submissions/a7e0c980-8d7d-4bf3-96e3-a10913925f67

import Mathlib
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_5b.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSymmetricSpanHsymm
import Definitions.hex_b1.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenNumLinear
import Definitions.hex_bf.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycleListPermInvariant
import Definitions.hex_71.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenNumProductExpansion
import Definitions.hex_e2.hex_de.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GenNumLinearSubst
import Definitions.hex_50.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HsymmDualRootsTrivNumZero
import Definitions.hex_46.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HasExpansionOfMemSpan
import Definitions.hex_d4.hex_3b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PflagZ
import Theorems.hex_cb.hex_66.Thm_GroundTheory_Arith_Toric_LowerBound_sum
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Pflag
namespace PositivityTheory.HtPt.Pflag
theorem _root_.solution {K σ : Type} (cls : σ → K → ℤ) {H : MvPolynomial σ ℝ} {m : ℕ}
    (hH : H.IsHomogeneous m) {μ : σ →₀ ℕ} (hμ : μ ∈ H.support) : (classList cls μ).length = m := by
  classical
  have h := hH (mem_support_iff.mp hμ)
  simp only [classList, Multiset.length_toList, Multiset.card_map, Finsupp.card_toMultiset]
  rw [← h]
  simp [Finsupp.weight_apply, Finsupp.sum]
end PositivityTheory.HtPt.Pflag
