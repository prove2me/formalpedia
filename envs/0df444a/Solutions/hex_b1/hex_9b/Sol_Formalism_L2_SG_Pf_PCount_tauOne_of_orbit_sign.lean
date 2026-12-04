-- Prove2me | solution 1 for Formalism.L2.SG.Pf.PCount.tauOne_of_orbit_sign
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:31:24.395609+00:00
-- url     : https://prove2.me/submissions/fa9eca6b-dc44-4a50-a2f4-37f78c2e7646

import Definitions.hex_38.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountP
import Definitions.hex_3c.hex_69.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PcIntGen
import Definitions.hex_79.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ZzPlusSecondProjection
import Theorems.hex_ff.hex_62.Thm_Formalism_L2_SG_Pf_PCount_tauOne_of_orbit_and_sign
import Theorems.hex_04.hex_e2.Thm_Formalism_L2_SG_Pf_PCount_normRepExists_ctx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) (u u' : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u))
  (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V))
variable {Zd u u' F0 what₂}
namespace Formalism.L2.SG.Pf.PCount
theorem _root_.solution (hZ : CtxP u u' F0 what₂ → ZZOrbT Zd u u' F0 what₂) (hS : ClsSgn Zd) : TauOneReduction Zd u u' F0 what₂ :=
  fun h => tauOne_of_orbit_and_sign (normRepExists_ctx h) h.2.1 (hZ h) hS
end Formalism.L2.SG.Pf.PCount
