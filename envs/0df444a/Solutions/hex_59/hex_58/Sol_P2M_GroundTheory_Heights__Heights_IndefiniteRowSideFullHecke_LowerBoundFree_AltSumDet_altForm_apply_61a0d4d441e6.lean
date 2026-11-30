-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_AltSumDet_altForm_apply_61a0d4d441e6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:18:28.540316+00:00
-- url     : https://prove2.me/submissions/69ebcccb-4e5f-49db-8706-7b61a40da5a4

import Mathlib
import Definitions.hex_c4.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFibreSteps
import Definitions.hex_a1.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PAltSumDet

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree.AltSumDet
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree.AltSumDet
theorem _root_.solution (N r : ℕ) (V : (Fin r → Fin N) → ℂ)
    (hV : ∀ q (σ : Equiv.Perm (Fin r)), V (q ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * V q)
    (w : Fin r → Fin N → ℂ) : altForm N r V hV w = ∑ q, (∏ a, w a (q a)) * V q :=
  form_apply N r V w
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree.AltSumDet
