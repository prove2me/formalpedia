-- Prove2me | solution 1 for Formalism.L2.SG.Pf.weightConst_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T12:35:15.681008+00:00
-- url     : https://prove2.me/submissions/ca598b6e-f576-42de-bd7e-8f29c35dc38d

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_61.hex_ff.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeWeylDS
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_74.hex_0d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CdHaarScale
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_d0.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NormalizingConstantEq
import Theorems.hex_0c.hex_8c.Thm_Formalism_L2_SG_Pf_dimPi_nonneg
import Theorems.hex_63.hex_33.Thm_Formalism_MainNotions_BridgeLemma_dimPi_nonneg
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Full
variable {D : D7} {X : HidaSetting D} {Y : Full X} (hF : FinX Y)
namespace Formalism.L2.SG.Pf
theorem _root_.solution (u : D.what₂.Word) : 0 ≤ Formalism.MainNotions.S.c0 (sOf hF) u := by
  unfold Formalism.MainNotions.S.c0
  exact div_nonneg (mul_nonneg (hF.volPos u).1.le (hF.volPos u).2.le) (dimPi_nonneg u)
end Formalism.L2.SG.Pf
