-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.stmtE_of_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:33:16.339589+00:00
-- url     : https://prove2.me/submissions/3fb3f531-e929-45d6-9b8e-87fe779ee8f6

import Definitions.hex_c9.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution
import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport
import Definitions.hex_87.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_WithThModelLet
import Definitions.hex_8e.hex_b7.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_WBound
import Definitions.hex_d7.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RestOneOpOf
import Definitions.hex_f7.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DoubleMonomialApply
import Definitions.hex_20.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_XXgZeroP
import Definitions.hex_ff.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_GeoTouch
import Definitions.hex_04.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RenameMemSupported
import Definitions.hex_36.hex_77.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_CompDEqHomComp
import Definitions.hex_cd.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_ValSCongrSupp
import Definitions.hex_55.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PmatDetMem
import Definitions.hex_cb.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_FortyEightBoundArith
import Definitions.hex_33.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_ProdRangeZmod
import Definitions.hex_8a.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_SupportedOfSupport
import Definitions.hex_57.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_SumFiberMultideg
import Definitions.hex_e4.hex_2c.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_MemTSetIff
import Definitions.hex_2d.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_MultidegSingle
import Definitions.hex_91.hex_2c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialSupport_Lam1SPderivAndXMulLeAddIndicator
import Definitions.hex_c5.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_MonomialSupport_GeZSum
import Definitions.hex_2f.hex_65.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients
import Theorems.hex_84.hex_37.Thm_Formalism_MainNotions_PairMembershipBlocks_stmtE_of_pl
import Theorems.hex_d9.hex_7d.Thm_Formalism_MainNotions_PairMembershipBlocks_restLink
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
private theorem restPl_of_restChain_of_restLink (hC : RestChain) (hL : RestLink) : RestPl := by
  intro p _ n' r K m _ _ _ O _ _ _ _ hk Fr L₁ N₁ hV hE J _ Dt hT hJ A hA l hl ga hg t ht dPl
  exact ⟨hC p n' r K m O hk Fr L₁ N₁ hV hE J Dt hT hJ A hA l hl ga hg t ht dPl,
    hL p n' r K m O hk Fr L₁ N₁ hV hE J Dt hT hJ A hA l hl ga hg t ht dPl⟩
end Formalism.MainNotions.PairMembershipBlocks
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
namespace Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hC : RestChain) : tableLineDegreeFive.ClosedFormOfAdmitted D :=
  stmtE_of_pl D (restPl_of_restChain_of_restLink hC restLink)
end Formalism.MainNotions.PairMembershipBlocks
