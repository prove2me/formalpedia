-- Prove2me | solution 1 for LateralTheory.EWeil.LerayCut.enat_lt_add_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:44:12.137454+00:00
-- url     : https://prove2.me/submissions/e6ac74c9-b012-4f5d-8daf-f667673abace

import Definitions.hex_4a.hex_78.Def_Development_EtaleCohomology_WeilConjectures_ArtinCut
import Definitions.hex_05.hex_b1.Def_Development_EtaleCohomology_WeilConjectures_LerayCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory.E.t_E3Cut (Et IE SHExists IEComp pC)
open LateralTheory.EWeil.ArtinCut
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.LerayCut
universe u v w
namespace LateralTheory.EWeil.LerayCut
theorem _root_.solution (d m : ℕ) (x : ℕ∞) (hm : d < m) : (d : ℕ∞) < (m : ℕ∞) + x :=
  lt_of_lt_of_le (by exact_mod_cast hm) le_self_add
end LateralTheory.EWeil.LerayCut
