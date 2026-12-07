-- Prove2me | solution 2 for LateralTheory.E.LeafClosedImmSpreadPf.toR_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:48:15.955964+00:00
-- url     : https://prove2.me/submissions/86c93e7f-3265-4a99-8b2c-43666bdb2955

import Definitions.hex_3c.hex_b7.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSeparatedPf
import Definitions.hex_a2.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsClosedImmersionDescendsToSubring
import Definitions.hex_45.hex_95.Def_Development_EtaleCohomology_EtaleSheaves_LeafClosedImmSpreadPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafSpreadSeparatedPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafClosedImmSpreadPf
theorem solution {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (R : Subalgebra k Ω) :
    (ReciprocityTheory.ChartRestriction.G.Geo.Tor.spMap R.toSubring.subtype : Sp Ω ⟶ Sp R) = toR R := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
