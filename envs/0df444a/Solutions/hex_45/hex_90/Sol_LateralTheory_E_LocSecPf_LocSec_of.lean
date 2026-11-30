-- Prove2me | solution 1 for LateralTheory.E.LocSecPf.LocSec_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:41:10.40739+00:00
-- url     : https://prove2.me/submissions/98446fca-08b2-4a0b-b5c7-4f4e8607f7be

import Definitions.hex_5b.hex_5f.Def_Development_EtaleCohomology_EtaleSheaves_LeafLocPf
import Definitions.hex_20.hex_46.Def_Development_EtaleCohomology_EtaleSheaves_LocSecPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LocSecPf
namespace LateralTheory.E.LocSecPf
theorem _root_.solution (hA : LocSecA) (hB : LocSecB) : LateralTheory.E.LeafLocPf.LocSec := by
  intro _ R _ X F n
  obtain ⟨a⟩ := hA R X F n
  obtain ⟨b⟩ := hB R X F n
  exact ⟨a.trans b⟩
end LateralTheory.E.LocSecPf
