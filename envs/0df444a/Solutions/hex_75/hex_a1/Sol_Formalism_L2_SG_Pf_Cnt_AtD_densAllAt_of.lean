-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.AtD.densAllAt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T03:58:12.49089+00:00
-- url     : https://prove2.me/submissions/cd2a08e3-cc8d-41d0-add5-13c724aca82c

import Mathlib
import Definitions.hex_3d.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_Assemble
import Definitions.hex_f4.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LocalFormIntegralOnLattice
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_AbsNormSmallFinite
import Definitions.hex_d3.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensJordanL
import Definitions.hex_d5.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LocGlobInt
import Definitions.hex_b4.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_TotallyPositiveAll
import Definitions.hex_9f.hex_63.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_IsometryFixFlagAnisotropicVectorOfFixFrame
import Definitions.hex_c7.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_JordanDecompositionExists
import Definitions.hex_37.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LocalUnimodularHolds
import Definitions.hex_6a.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GlueExistsHolds
import Definitions.hex_80.hex_4b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GluingMassHolds
import Definitions.hex_6d.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_05.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_PerpendicularDefinitionHolds
import Definitions.hex_43.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FormulaExplicitAtOfEta
import Theorems.hex_30.hex_c5.Thm_Formalism_L2_SG_Pf_Cnt_AtD_densProdValAt_of
import Theorems.hex_13.hex_be.Thm_Formalism_L2_SG_Pf_Cnt_AtD_densValAt_of
import Theorems.hex_67.hex_2f.Thm_Formalism_L2_SG_Pf_Cnt_AtD_densMultIntAt_of
import Theorems.hex_b1.hex_02.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_locGlobIntE
import Theorems.hex_89.hex_c2.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_notIntDens_of_steps
import Theorems.hex_54.hex_b0.Thm_Formalism_L2_SG_Pf_Cnt_local_self_dual_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.AtD
open Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.Cnt.AtD
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hF : DualityBasisChange.FrameBasisL) (hη : EtaLocAt D) : DensAllAt D := by
  intro δ M hA L u u' hT F0 what₂ hR ϖ hϖ Z F' hz hZ hP
  have h5 := densProdValAt_of D hη
  exact ⟨fun hI => ⟨fun p => densValAt_of D hF h5 δ M hA L u u' hT F0 what₂ hR ϖ hϖ Z F' hz hZ hP hI p,
      densMultIntAt_of D hF h5 δ M hA L u u' hT F0 what₂ hR ϖ hϖ Z F' hz hZ hP hI⟩,
    DualityBasisChange.notIntDens_of_steps local_self_dual_holds hF DualityBasisChange.locGlobIntE
      D δ M hA L u u' hT F0 what₂ hR ϖ hϖ Z F' hz hZ hP⟩
end Formalism.L2.SG.Pf.Cnt.AtD
