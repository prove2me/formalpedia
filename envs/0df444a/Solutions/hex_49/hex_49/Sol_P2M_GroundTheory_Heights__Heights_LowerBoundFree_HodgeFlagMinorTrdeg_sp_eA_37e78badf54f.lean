-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagMinorTrdeg_sp_eA_37e78badf54f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:12:39.354685+00:00
-- url     : https://prove2.me/submissions/3bfa4f45-6e06-4bc1-9d10-9414da627a29

import Mathlib
import Definitions.hex_70.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFlagMinorTrdeg
import Definitions.hex_22.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagRatioTrdeg
import Definitions.hex_dc.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHodgeFlagMinorTrdeg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
variable (F : Type) [Field F] (Ψ : Type) {n j : ℕ} (h : j ≤ n)
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
theorem _root_.solution : sp F Ψ h ∘ eA Ψ h = fun p => φA F Ψ h (FlagRatioTrdeg.specAll F Ψ j p) := by
  funext ⟨τ, a, b⟩
  simp [sp, eA]
end GroundTheory.Heights₂.Heights.LowerBoundFree.HodgeFlagMinorTrdeg
