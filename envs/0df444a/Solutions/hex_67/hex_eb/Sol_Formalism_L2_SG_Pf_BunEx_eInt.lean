-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BunEx.eInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:20:36.502157+00:00
-- url     : https://prove2.me/submissions/a82553c2-35fe-4336-9305-707ccd5e953c

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_aa.hex_c6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrdStronglyMeasurable
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_e1.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionD
import Definitions.hex_82.hex_99.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AdIndexEq
import Definitions.hex_1c.hex_46.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLitG
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Theorems.hex_2a.hex_92.Thm_Formalism_L2_SG_Pf_BunA_eF_supp
import Theorems.hex_63.hex_d4.Thm_Formalism_L2_SG_Pf_BunA_eF_lc
import Theorems.hex_de.hex_99.Thm_Formalism_L2_SG_Pf_BunEx_frameOK
import Theorems.hex_95.hex_51.Thm_Formalism_L2_SG_Pf_BunEx_eOf_eq
import Theorems.hex_15.hex_32.Thm_PI_WAU_maximal_compact_isCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.SplitPrimeNormLemmas
open scoped InnerProductSpace Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BunEx
variable {D : D7}
namespace Formalism.L2.SG.Pf.BunEx
theorem _root_.solution (A : UnitaryGroupInstance D) {L : UnitaryLatticeData D} (P : AdditiveCharacterData A) (Rf : ReferenceFrame A L) (μf : Measure A.I.Gf)
    [μf.IsHaarMeasure] : Integrable (eOf A P Rf μf) μf := by
  rw [eOf_eq]
  have hF := frameOK A P Rf
  have hc : Continuous (BunA.eF A.I (gD D) Rf.e0 Rf.f0 Rf.z0 Rf.bw Rf.bwd μf P.psiEf) :=
    (BunA.eF_lc μf hF).continuous
  have hs : HasCompactSupport (BunA.eF A.I (gD D) Rf.e0 Rf.f0 Rf.z0 Rf.bw Rf.bwd μf P.psiEf) :=
    HasCompactSupport.intro (PI.WAU.maximal_compact_isCompact A.I)
      (fun x hx => by_contra fun h => hx (BunA.eF_supp μf hF x h))
  exact hc.integrable_of_hasCompactSupport hs
end Formalism.L2.SG.Pf.BunEx
