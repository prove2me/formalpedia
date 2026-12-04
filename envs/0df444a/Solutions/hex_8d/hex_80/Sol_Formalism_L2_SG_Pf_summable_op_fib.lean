-- Prove2me | solution 1 for Formalism.L2.SG.Pf.summable_op_fib
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:11:17.646776+00:00
-- url     : https://prove2.me/submissions/e3ec1c3d-f277-4afb-8b74-9001137f3019

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_61.hex_ff.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeWeylDS
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_74.hex_0d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_CdHaarScale
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_d0.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NormalizingConstantEq
import Theorems.hex_99.hex_94.Thm_Formalism_L2_SG_Pf_opNorm_le_hs
import Theorems.hex_b0.hex_74.Thm_Formalism_L2_SG_Pf_norm_tr_le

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
include hF
namespace Formalism.L2.SG.Pf
theorem _root_.solution {u u' : D.what₂.Word} (hA : (Y.tO u u').AbsConv) :
    Summable fun s : TT Y u u' => ‖aT hF u u' s‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun s => ?_)
    (hA.1.mul_left (Module.finrank ℂ (CM (Y.cs u')) : ℝ))
  exact (norm_tr_le _ _ _).trans (opNorm_le_hs _)
end Formalism.L2.SG.Pf
