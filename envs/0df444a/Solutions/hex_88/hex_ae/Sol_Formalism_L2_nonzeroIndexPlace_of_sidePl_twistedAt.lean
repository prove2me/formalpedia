-- Prove2me | solution 1 for Formalism.L2.nonzeroIndexPlace_of_sidePl_twistedAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:54:38.336834+00:00
-- url     : https://prove2.me/submissions/5e2994ad-4939-42f2-9cd9-b4e2142bee60

import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Definitions.hex_5c.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGoodPlacesEveryConjugate
import Definitions.hex_b1.hex_91.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_Choice
import Theorems.hex_06.hex_fd.Thm_Formalism_L2_emb0_mem_maximalIdeal_iff_val_pos_of_sidePl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open Formalism Formalism.L2
variable {D : D7} {C : NChoice D} {I : TwIn D} {Av : TwAv D}
namespace Formalism.L2
theorem _root_.solution (D : D7) (w : D.what₂.places.Pl) (i : D.ntw.Tw) (h : SidePl D w i true)
    (hw : TwistedAt D w) : D.ntw.NonzeroIndexPlace i := ⟨w, hw, fun x => emb0_mem_maximalIdeal_iff_val_pos_of_sidePl D w i h (x : D.LL0)⟩
end Formalism.L2
