-- Prove2me | solution 1 for LateralTheory.E.BaseIntPf.reduced_of_flat_preimm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:38:50.100071+00:00
-- url     : https://prove2.me/submissions/c2d28798-07b5-459a-be24-20b1f958c42c

import Definitions.hex_ed.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_AlgebraicIntegralClosure
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqClosedPointOfNotMemRange
import Definitions.hex_77.hex_26.Def_Development_EtaleCohomology_EtaleSheaves_BaseIntPf
import Theorems.hex_63.hex_09.Thm_LateralTheory_E_BaseIntPf_bij_of_flat_surj
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Topology
open LateralTheory LateralTheory.E LateralTheory.E.BaseIntPf
namespace LateralTheory.E.BaseIntPf
theorem _root_.solution {X Y : Scheme.{0}} (f : X ⟶ Y) [Flat f] [IsPreimmersion f] [IsReduced Y] :
    IsReduced X := by
  have : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := by
    intro x
    have hb := bij_of_flat_surj (f.stalkMap x) (Flat.stalkMap f x) (f.stalkMap_surjective x)
    exact isReduced_of_injective (RingEquiv.ofBijective _ hb).symm (RingEquiv.injective _)
  exact isReduced_of_isReduced_stalk X
end LateralTheory.E.BaseIntPf
