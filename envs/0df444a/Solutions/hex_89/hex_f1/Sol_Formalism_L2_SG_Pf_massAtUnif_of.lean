-- Prove2me | solution 1 for Formalism.L2.SG.Pf.massAtUnif_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:24:46.308153+00:00
-- url     : https://prove2.me/submissions/69b01e18-6c37-482a-9e32-eff83ed6b48e

import Mathlib
import Definitions.hex_3d.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_Assemble
import Definitions.hex_36.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_Development
import Definitions.hex_d0.hex_fe.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AutLzFinite
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_fc.hex_f9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_AssembleM
import Theorems.hex_1a.hex_5b.Thm_Formalism_L2_SG_Pf_cExpl_pos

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Asm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram]
namespace Formalism.L2.SG.Pf
theorem _root_.solution (h0 : HostDict) (hE : FormulaExplicit) : PI.UnitaryGroupMassFormula.CntFormula.MassAtUnif := by
  intro D δ M hA L u u' hT F0 what₂ hR ϖ hϖ
  refine ⟨cExpl D F0 what₂, cExpl_pos h0 D u F0 what₂ hR, fun Z hP => ?_⟩
  exact hE D δ M hA L u u' hT F0 what₂ hR.2.2.1 ϖ hϖ Z hP
end Formalism.L2.SG.Pf
