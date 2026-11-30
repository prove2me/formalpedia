-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JS.rowCost
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:49:06.411933+00:00
-- url     : https://prove2.me/submissions/7d197b19-2b2d-439a-9b89-51d1a50721db

import Definitions.hex_00.hex_e4.Def_Formalism_WachLatticeTwists_TorsionKernelSplitting_Statement
import Definitions.hex_5f.hex_33.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_TheoremNFiveTopHolds
import Definitions.hex_93.hex_cc.Def_Formalism_WachLatticeTwists_TorsionLengthCounts_RowCol
import Definitions.hex_8a.hex_84.Def_Formalism_WachLatticeTwists_TorsionLengthCounts_SubmoduleLengthBoundStatement
import Definitions.hex_3b.hex_2b.Def_Formalism_WachLatticeTwists_TorsionLengthCounts_CardFilterAddLeOfNone
import Definitions.hex_53.hex_34.Def_Formalism_WachLatticeTwists_TorsionKernelSplitting_TorsionKernelProofs_TheoremNFiveTopSplit
import Theorems.hex_4b.hex_4f.Thm_Formalism_RepresentationBoundsCohomology_rowColength
import Theorems.hex_fc.hex_ab.Thm_Formalism_RepresentationBoundsCohomology_submoduleLengthBound_statement


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JS
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR
namespace Formalism.RepresentationBoundsCohomology.JS
theorem _root_.solution : StatRowCost := by
  intro O _ _ _ Cs _ _ Fs Im rr _ ℓ e c J hfin hlift hH0 hrk
  have hcol := Formalism.RepresentationBoundsCohomology.rowColength O Fs (Im.comap Fs.subtype) ℓ e
    (fun x => by
      rw [Submodule.mem_comap]
      exact hlift x.1 x.2)
  obtain ⟨H, hHk, hHt⟩ := hH0
  have htor := Formalism.RepresentationBoundsCohomology.submoduleLengthBound_statement O rr H ℓ c hHk
  refine hcol.trans ?_
  have hrk' : (Module.finrank O Fs : ℕ∞) ≤ (J : ℕ∞) := by exact_mod_cast hrk
  gcongr
  exact hHt.trans htor
end Formalism.RepresentationBoundsCohomology.JS
