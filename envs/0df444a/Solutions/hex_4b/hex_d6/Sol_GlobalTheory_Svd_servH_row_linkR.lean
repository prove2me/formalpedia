-- Prove2me | solution 1 for GlobalTheory.Svd.servH_row_linkR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T03:36:09.139506+00:00
-- url     : https://prove2.me/submissions/057f2750-df2d-4183-97bf-b03f2e3e8b6d

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_f0.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThetaChr
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HasPartAnd
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LinkRStdTie
import Definitions.hex_52.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BuiltCHasPart
import Definitions.hex_fa.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BundleBothPartsOfStandardKernelOfGlobalArtinReciStatement
import Definitions.hex_5b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ReciprocityKernelService
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_3f.hex_44.Thm_GlobalTheory_Mem_Top_Bl_IsBuiltE_isBuilt
import Theorems.hex_51.hex_f8.Thm_GlobalTheory_Mem_Top_Bl_IsGoodE_isBuiltE
import Theorems.hex_99.hex_01.Thm_GlobalTheory_Svd_LinkStd_linkR_stdTie
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_dd.hex_d5.Thm_GlobalTheory_Svd_builtC_hasPart
import Theorems.hex_cf.hex_34.Thm_GlobalTheory_T_bundle_bothParts_of_standardKernel_of_globalArtinReciprocity
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Svd
open GlobalTheory GlobalTheory.Svd
namespace GlobalTheory.Svd
theorem _root_.solution : GlobalTheory.Published.GlobalArtinReciprocity → ∀ {hL : GlobalTheory.Published.LocalLanglandsGL} (p : Prm hL),
    Row (Bd := BdRec) (IsGoodE p.s) (LinkR p) (ServH (Bd := BdRec) fun _ _ _ R => R.T.ker) := by
  intro hA hL p
  exact GlobalTheory.T.bundle_bothParts_of_standardKernel_of_globalArtinReciprocity hA (Bd := BdRec) (IsGoodE p.s) (LinkR p) (fun _ _ _ R => R.T.ker)
    (fun K X f T c h => (GlobalTheory.Svd.builtC_hasPart p.s).2 K X f T c
      (IsBuiltE.isBuilt K X f T c (IsGoodE.isBuiltE K X f T c h)))
    (GlobalTheory.Svd.LinkStd.linkR_stdTie p (IsGoodE p.s))
end GlobalTheory.Svd
