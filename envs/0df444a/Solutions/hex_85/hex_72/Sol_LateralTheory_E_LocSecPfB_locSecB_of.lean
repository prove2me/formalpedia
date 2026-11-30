-- Prove2me | solution 1 for LateralTheory.E.LocSecPfB.locSecB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:51:37.401366+00:00
-- url     : https://prove2.me/submissions/0f19a38b-39e2-489b-8c05-5e1f994399a9

import Definitions.hex_db.hex_a5.Def_Development_EtaleCohomology_EtaleSheaves_LocSecPfA
import Definitions.hex_85.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_LocSecPfB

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
open LateralTheory LateralTheory.E LateralTheory.E.LocSecPfB
namespace LateralTheory.E.LocSecPfB
theorem _root_.solution (h1 : HomSec) (h2 : ClassSec) : LateralTheory.E.LocSecPf.LocSecB := by
  intro R _ X F n
  obtain ⟨e, he⟩ := h1 R X
  exact h2 R X e he F n
end LateralTheory.E.LocSecPfB
