-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JT.propLocContBK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T20:37:06.956595+00:00
-- url     : https://prove2.me/submissions/3408bde0-1eb6-41b8-b57d-cf98bd9a142a

import Definitions.hex_a1.hex_76.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_StatPropLocContBK
import Definitions.hex_ac.hex_36.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_MemAnnih
import Definitions.hex_3d.hex_ce.Def_Formalism_WachLatticeTwists_LatticeDualFibres_PropLocContOfLattices
import Definitions.hex_6d.hex_dd.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_PropLocContBK
import Theorems.hex_3c.hex_3c.Thm_Formalism_RepresentationBoundsCohomology_JT_bkbConvO
import Theorems.hex_de.hex_bb.Thm_Formalism_RepresentationBoundsCohomology_LOC_propLocCont


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open Formalism.NG (KO annih)
open ReciprocityTheory.Gal
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JT
open Formalism.RepresentationBoundsCohomology.LOC
namespace Formalism.RepresentationBoundsCohomology.JT
theorem _root_.solution : StatPropLocContBK.{u} := by
  intro O G VT VT' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D HfV HfV' pair ℓ e' ι₁ ι₂ P Q
    hT hperf hfin hc hA hS hP hC hN h1 h2
  exact propLocCont O G VT VT' D HfV HfV' ℓ e' ι₁ ι₂ P Q hT hperf hfin hc
    (bkbConvO O _ _ _ _ D.q D.j' D.pr pair HfV HfV' hA hS hP hC hN) h1 h2
end Formalism.RepresentationBoundsCohomology.JT
