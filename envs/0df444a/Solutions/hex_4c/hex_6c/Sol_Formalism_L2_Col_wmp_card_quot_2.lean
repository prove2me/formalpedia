-- Prove2me | solution 2 for Formalism.L2.Col.wmp_card_quot
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:40:04.654676+00:00
-- url     : https://prove2.me/submissions/558b7013-ea98-4dff-9b93-a1ec921d5532

import Definitions.hex_39.hex_39.Def_Formalism_LocalToGlobal_Columns_WmLemmas
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_85.hex_2d.Def_Lemmata_GeneralBFactRightMore_Imports
import Definitions.hex_1b.hex_1e.Def_Formalism_LocalToGlobal_Columns_WmpNatCardQuotEqPowFinrank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
theorem solution (B N : Submodule (𝓞 E) (Sp E n)) :
    Nat.card (N ⧸ B.comap N.subtype) = B.toAddSubgroup.relIndex N.toAddSubgroup := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
