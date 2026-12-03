-- Prove2me | solution 1 for Formalism.L2.Col.wmp_relIndex_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:32:59.60915+00:00
-- url     : https://prove2.me/submissions/0a88a3bc-60fb-4765-81f5-86e1bc178125

import Definitions.hex_39.hex_39.Def_Formalism_LocalToGlobal_Columns_WmLemmas
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_85.hex_2d.Def_Lemmata_GeneralBFactRightMore_Imports
import Definitions.hex_1b.hex_1e.Def_Formalism_LocalToGlobal_Columns_WmpNatCardQuotEqPowFinrank
import Theorems.hex_b5.hex_48.Thm_Formalism_L2_Col_wmp_dual_toAddSubgroup
import Theorems.hex_b8.hex_f2.Thm_Formalism_L2_Col_wmp_hStd_nondeg
import Theorems.hex_d3.hex_ea.Thm_Formalism_HermitianLatticeCounting_Final_S6_dualIndex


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
namespace Formalism.L2.Col
theorem _root_.solution {L M : Submodule (𝓞 E) (Sp E n)} (hLM : L ≤ M) (hM : M.FG)
    (hL : Submodule.span E (L : Set (Sp E n)) = ⊤) :
    (dual (hStd E n) M).toAddSubgroup.relIndex (dual (hStd E n) L).toAddSubgroup =
      L.toAddSubgroup.relIndex M.toAddSubgroup := by
  rw [wmp_dual_toAddSubgroup, wmp_dual_toAddSubgroup]
  exact Formalism.HermitianLatticeCounting.Final.S6.dualIndex E (Sp E n) (hStd E n).flip M L wmp_hStd_nondeg hLM hM hL
end Formalism.L2.Col
