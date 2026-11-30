-- Prove2me | solution 1 for LateralTheory.E.LeafStalkSmoothClosedPf.coheight_le_topDim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:59:22.852424+00:00
-- url     : https://prove2.me/submissions/5afaba5c-dd6d-4698-a0a0-38354f32042d

import Definitions.hex_5e.hex_be.Def_Development_EtaleCohomology_EtaleSheaves_LeafSmoothOfNormalPf
import Definitions.hex_07.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanFinrankMaximalIdealLeNcardOfLeSupSq
import Definitions.hex_83.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_LeafStalkSmoothClosedPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 Order
open LateralTheory LateralTheory.E LateralTheory.E.LeafStalkSmoothClosedPf
namespace LateralTheory.E.LeafStalkSmoothClosedPf
theorem _root_.solution {X : Scheme.{0}} (x : X) :
    (coheight x : WithBot ℕ∞) ≤ topologicalKrullDim X := by
  let := specializationOrder X
  have h := coheight_le_krullDim
    (irreducibleSetEquivPoints.symm x : TopologicalSpace.IrreducibleCloseds X)
  rwa [coheight_orderIso] at h
end LateralTheory.E.LeafStalkSmoothClosedPf
