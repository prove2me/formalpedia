-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreBase_hyps_1535cfabfd3d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:25:47.037125+00:00
-- url     : https://prove2.me/submissions/6c43065e-b9e7-4811-846a-4f7553d8c714

import Mathlib
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_4d.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_BundleObjects
import Definitions.hex_e9.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreJoin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver GeneratesOver)
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace SegreBase
theorem _root_.solution (F : Type) [Field F] : ∀ k, ∃ i, IndefiniteRowSideFullHecke.Kleiman2.pnPt F 1 ⟨k, i⟩ ≠ 0 :=
  fun _ => ⟨0, IndefiniteRowSideFullHecke.Kleiman2.pnPt_ne_zero F 1 _⟩
end SegreBase
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
