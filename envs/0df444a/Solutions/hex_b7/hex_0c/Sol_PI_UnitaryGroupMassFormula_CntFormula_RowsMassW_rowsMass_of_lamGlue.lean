-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.rowsMass_of_lamGlue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:09:09.022511+00:00
-- url     : https://prove2.me/submissions/28b4962e-4c23-4b61-8981-1b2bf4084bc5

import Mathlib
import Definitions.hex_bb.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_StepsR
import Definitions.hex_b8.hex_6c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SiegelMassRatioOfLI
import Definitions.hex_3f.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_MassConstUniqueOne
import Theorems.hex_11.hex_c5.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_massConst_cMass
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal Formalism.L2.SG.Pf.Cnt
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
open Formalism.HermitianLattices.Ext.L3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram]
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
theorem _root_.solution (hH : HostDict) (hG : RowsGenus) (hA : LamGlue) : RowsMass := by
  intro D u u' hcong F0 what₂ hrows
  have hk : 1 ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
  have hT : 0 < (D.mem u).A.T := (D.mem u).A.T_prime.pos
  obtain ⟨V0, _, _, _, _, _, h0, L0, hs, hpd, hr, hlat, hint, hmr, hlam⟩ :=
    hG D u u' hcong F0 what₂ hrows
  obtain ⟨hK, hF, -⟩ := hH D
  have e := massConst_cMass hK hF D.R.k hk V0 h0 L0 hs hpd hr hlat hint
  rw [hmr, e, mul_assoc, hlam, hA _ _ _ _ hk hT]
  ring
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
