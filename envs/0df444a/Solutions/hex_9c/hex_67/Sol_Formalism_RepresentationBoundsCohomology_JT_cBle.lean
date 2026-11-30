-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JT.cBle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:14:49.7953+00:00
-- url     : https://prove2.me/submissions/7cb211fd-0bbe-4b0a-aa2b-1e68e22ff8ac

import Definitions.hex_ac.hex_36.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_MemAnnih
import Definitions.hex_fd.hex_3c.Def_Formalism_WachLatticeTwists_HodgeTateChains_CorrectedHypothesisWConsequences
import Definitions.hex_e4.hex_c0.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_FirstSummandActionMem
import Definitions.hex_ab.hex_d7.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_TheoremNFiveDeltaClause
import Definitions.hex_16.hex_f1.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_InChiSplit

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
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JT
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
namespace Formalism.RepresentationBoundsCohomology.JT
theorem _root_.solution : StatCB := by
  intro ℓ t e what₂ s m gK U he w hw
  have h1 : cTB ℓ (s w) (m w) e (gK w) (U w) ≤ cB ℓ (s w) (m w) t (gK w) (U w) :=
    Finset.le_sup (f := fun e => cTB ℓ (s w) (m w) e (gK w) (U w)) (Finset.mem_range.2 he)
  exact h1.trans (Finset.le_sup (f := fun w => cB ℓ (s w) (m w) t (gK w) (U w)) hw)
end Formalism.RepresentationBoundsCohomology.JT
