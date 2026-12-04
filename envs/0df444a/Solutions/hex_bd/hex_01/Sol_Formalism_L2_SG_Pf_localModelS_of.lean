-- Prove2me | solution 1 for Formalism.L2.SG.Pf.localModelS_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:29:56.378651+00:00
-- url     : https://prove2.me/submissions/b37bb1e5-bd32-44d9-95e4-cb9941513c66

import Mathlib
import Definitions.hex_b1.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataCut
import Definitions.hex_0b.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_DeterminantFormIdentity
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_5e.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralReduction
import Definitions.hex_9d.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelNonzeroModulusDeterminantEq
import Definitions.hex_06.hex_e5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ProdFormulaE
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Definitions.hex_41.hex_c4.Def_Development_AutomorphicArithmetic_BlochKatoExtensions_FundamentalExactSequenceContinuityAllTheories
import Definitions.hex_10.hex_d5.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
import Definitions.hex_cc.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModelKS
import Theorems.hex_0d.hex_31.Thm_Formalism_L2_SG_Pf_LMK_clS_pull
import Theorems.hex_12.hex_8e.Thm_Formalism_L2_SG_Pf_LMK_clS_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt Formalism.L2.SG.DataInst
open Classical ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG.Pf.LMK
namespace Formalism.L2.SG.Pf
theorem _root_.solution {D : Formalism.BasicNotions.D7} (hMN : ModNorm D) : Formalism.L2.SG.DataCut.LocalModelS D := by
  intro Wp Wq _ _ _ _ S δ M hA u u' hC i s hs1 hsi hir Y hY
  have hr : S.G.r = D.R.rS := hC.1
  have hg : S.g = Lat.gS D := by
    show S.G.g1 * S.G.g2 = D.host.g 0 * D.host.g 1
    rw [hC.2.2.1, hC.2.2.2.1]
  have hDr : (dOf S δ M u u').r = D.R.rS := hr
  rw [hDr] at hir ⊢
  by_cases htop : i = D.R.rS + 1 ∧ s = 1
  · obtain ⟨rfl, rfl⟩ := htop
    exact LMK.clS_top hMN hA S u u' hr hg Y hY
  · exact LMK.clS_pull hMN hA S u u' hr hg hs1 hsi hir htop Y hY
end Formalism.L2.SG.Pf
