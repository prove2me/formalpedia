-- Prove2me | solution 1 for Formalism.L2.SG.Pf.volPos_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:24:45.066521+00:00
-- url     : https://prove2.me/submissions/dc32dd56-cfbd-40ab-857c-fca75226cc88

import Mathlib
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_72.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullExists
import Theorems.hex_5f.hex_3a.Thm_Formalism_L2_SG_Pf_muN_pos_of
import Theorems.hex_0c.hex_11.Thm_Formalism_L2_SG_Pf_muN_fin_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hsub : NOSub X u) (hc : NOCount X u) (hC : NOCofinite X u) (hH : HFinite X u)
    (Y : Full X) (hL : X.LevelSubgroupNormalized) : 0 < Y.volN u ∧ 0 < Y.volH u := by
  have hK : 0 < X.volK2 := ENNReal.toReal_pos hL.2.2.1.ne' hL.2.2.2.ne
  refine ⟨?_, ?_⟩
  · unfold Full.volN
    exact mul_pos hK (ENNReal.toReal_pos (muN_pos_of X u hc (Y.FN_fund u)).ne'
      (muN_fin_of X u hsub hc hC (Y.FN_fund u)).ne)
  · unfold Full.volH
    refine ENNReal.toReal_pos ?_ hH.ne
    intro h0
    exact (X.muH_haar u).2.1 (Measure.measure_univ_eq_zero.1 h0)
end Formalism.L2.SG.Pf
