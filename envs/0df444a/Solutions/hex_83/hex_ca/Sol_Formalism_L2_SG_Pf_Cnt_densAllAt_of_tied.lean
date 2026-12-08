-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.densAllAt_of_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T17:06:29.600202+00:00
-- url     : https://prove2.me/submissions/c8f4978a-8526-43d5-986f-70f024bebce7

import Mathlib
import Definitions.hex_ac.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FormulaCHolds
import Definitions.hex_66.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensFrame
import Definitions.hex_95.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieLG
import Definitions.hex_6b.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataClose
import Definitions.hex_3c.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensAtD
import Theorems.hex_f1.hex_8f.Thm_Formalism_L2_SG_Pf_Cnt_etaLocAt_of_tied
import Theorems.hex_a9.hex_f0.Thm_Formalism_L2_SG_Pf_Cnt_densProdValAt_of
import Theorems.hex_75.hex_7d.Thm_Formalism_L2_SG_Pf_Cnt_densMultIntAt_of
import Theorems.hex_5f.hex_0b.Thm_Formalism_L2_SG_Pf_Cnt_densAllAt_of_steps
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_a7.hex_7a.Thm_Formalism_FourierDecayAlt_P_LEx1_L3
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_2b.hex_f5.Thm_Formalism_FourierDecayAlt_P_LEx2_L3
import Theorems.hex_e0.hex_64.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_frameBasisL_holds
import Theorems.hex_77.hex_24.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_gaPlusDiag_of
import Theorems.hex_49.hex_9a.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_not_integral_density_of_self_dual
import Theorems.hex_23.hex_3b.Thm_Formalism_L2_SG_Pf_Cnt_jordan_decomposition_holds
import Theorems.hex_54.hex_b0.Thm_Formalism_L2_SG_Pf_Cnt_local_self_dual_holds
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt
open Formalism.HermitianLattices.Ext.L3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.Cnt
theorem _root_.solution {D : Formalism.BasicNotions.D7} (hL : Formalism.L2.SG.Pf.LocCP.LocTied D) : Formalism.L2.SG.Pf.DensLoc.DensAllAt D := by
  have h1 : LocSelfDual := local_self_dual_holds
  have hF : DualityBasisChange.FrameBasisL := DualityBasisChange.frameBasisL_holds
  have h2 : GaPlusDiag := DualityBasisChange.gaPlusDiag_of hF jordan_decomposition_holds
  have h5 : DensProdValAt D := densProdValAt_of (etaLocAt_of_tied hL)
  exact densAllAt_of_steps h1 h2 (DualityBasisChange.not_integral_density_of_self_dual h1 hF) h5 (densMultIntAt_of h1 h2 h5)
end Formalism.L2.SG.Pf.Cnt
