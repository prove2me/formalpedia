-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.inr_sig_gM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T07:03:05.448153+00:00
-- url     : https://prove2.me/submissions/089d54f0-1729-48bb-b500-19ac5c81a628

import Definitions.hex_98.hex_c8.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcLevelPf
import Definitions.hex_0c.hex_d1.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcIdentPf
import Definitions.hex_36.hex_b2.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChPushPf
import Definitions.hex_36.hex_3f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcOfEqvPf
import Theorems.hex_16.hex_c2.Thm_LateralTheory_CohomologicalPurity_TubeCut_jj_gM
import Theorems.hex_d1.hex_80.Thm_LateralTheory_CohomologicalPurity_TubeCut_inr_sig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [reassoc] LateralTheory.CohomologicalPurity.TubeCut.jj_gM
attribute [reassoc] LateralTheory.CohomologicalPurity.TubeCut.inr_sig

set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
variable {P' P : Arrow Spc} (φ : P' ⟶ P)
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution : dbl.inr (QQ φ) ≫ sig φ ≫ gM φ = rr φ ≫ dbl.inr P := by
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [inr_sig]
  exact (Category.assoc (rr φ) (jj φ) (gM φ)).trans (congrArg (rr φ ≫ ·) (jj_gM φ))
end LateralTheory.CohomologicalPurity.TubeCut
