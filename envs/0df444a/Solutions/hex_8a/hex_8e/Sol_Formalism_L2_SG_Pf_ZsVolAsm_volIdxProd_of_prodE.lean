-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ZsVolAsm.volIdxProd_of_prodE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T08:13:10.452575+00:00
-- url     : https://prove2.me/submissions/3014b6ae-f05b-4647-9ce9-21ec28a22df4

import Definitions.hex_80.hex_11.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ZsVolAsm
import Definitions.hex_d4.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_OrbitStabilizerIndexHolds
import Theorems.hex_e3.hex_b8.Thm_Formalism_L2_SG_Pf_ZsVolAsm_orbitStabilizerIndex_holds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_95.hex_45.Thm_Formalism_L2_SG_Pf_ZsVolCut_volIdxProd_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ZsVolAsm
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
  Formalism.L2.SG.Pf.ZsVolAct Formalism.L2.SG.Pf.ZsVolCut Matrix
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
  (δ : ∀ p : PlF D, (D.s.atP p).Fp) (u u' : D.what₂.Word)
  (F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)) (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V))
namespace Formalism.L2.SG.Pf.ZsVolAsm
theorem _root_.solution (hP : PrimeHyp D u (Tu D u')) (h : ProdE M δ u u' F0 what₂ (CZ M δ u u')) :
    Formalism.L2.SG.Pf.Coef.VolIdxProd M δ u u' F0 what₂ :=
  volIdxProd_of M δ u u' F0 what₂ hP (CZ M δ u u') (orbitStabilizerIndex_holds M δ u u' F0 what₂) h
end Formalism.L2.SG.Pf.ZsVolAsm
