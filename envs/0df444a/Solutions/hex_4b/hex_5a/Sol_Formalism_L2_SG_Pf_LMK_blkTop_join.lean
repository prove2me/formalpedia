-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LMK.blkTop_join
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:47:30.532575+00:00
-- url     : https://prove2.me/submissions/6cf28c29-1f5c-493e-ae27-0c0465579b62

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
import Theorems.hex_5d.hex_b9.Thm_Formalism_L2_SG_Pf_LMK_blkTop_nonTop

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LMK
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.Pf.LMK
theorem _root_.solution (δ : ∀ p : PlF D, (D.s.atP p).Fp) (T T' : ℕ) (p : PlF D) {m s : ℕ}
    (hnt : ¬ (m + s = D.R.rS + 1 ∧ s = 1)) (t : D.host.E) :
    blkTop δ T T' p (m + 1) s (sgn D (m + s) * t) = uS δ p (m + s) s * (D.s.atP p).ιE t := by
  have h : ¬ (m + 1 + s - 1 = D.R.rS + 1 ∧ s = 1) := by
    intro h; apply hnt; constructor
    · omega
    · exact h.2
  rw [blkTop_nonTop δ T T' p h, uS, map_mul]
  have e : m + s - s + 1 = m + 1 := by omega
  rw [e]
  ring
end Formalism.L2.SG.Pf.LMK
