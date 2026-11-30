-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JL.compColK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:06:24.756644+00:00
-- url     : https://prove2.me/submissions/7049fc53-1667-4fd6-9bab-ddf87fa750a9

import Definitions.hex_72.hex_f7.Def_Formalism_WachLatticeTwists_SplitLocalLifts_StatCompColk
import Definitions.hex_d4.hex_49.Def_Formalism_WachLatticeTwists_SplitLocalLifts_SplitLocalLiftProofs_NatCastPowSmul
import Definitions.hex_3d.hex_86.Def_Formalism_WachLatticeTwists_SplitLocalLifts_SplitLocalLiftProofs_LocLift
import Definitions.hex_3d.hex_ce.Def_Formalism_WachLatticeTwists_LatticeDualFibres_PropLocContOfLattices
import Definitions.hex_65.hex_85.Def_Formalism_WachLatticeTwists_SplitLocalLifts_SplitLocalLiftProofs_CompColk
import Theorems.hex_52.hex_04.Thm_Formalism_RepresentationBoundsCohomology_JL_colK
import Theorems.hex_71.hex_57.Thm_Formalism_RepresentationBoundsCohomology_JL_srcO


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
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JL
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR
namespace Formalism.RepresentationBoundsCohomology.JL
theorem _root_.solution : StatCompColK := by
  intro ℓ _ O _ _ A T' G _ _ _ _ P _ _ _ _ _ _ L _ _ _ _ _ _ r χ Dl inc v₁ ev hev hsurj Hf₁ Hf₂ e' j κ κz
    hκz hκ hS
  obtain ⟨Kc, Kz, h1, h2, h3⟩ := colK O A T' G P L r χ Dl inc v₁ ev hev hsurj Hf₁ Hf₂ ℓ e' j κ κz hκz hκ
    (srcO ℓ O _ _ Hf₁ Hf₂ _ e' hS)
  exact ⟨Kc, ⟨Kz, h1, h2⟩, h3⟩
end Formalism.RepresentationBoundsCohomology.JL
