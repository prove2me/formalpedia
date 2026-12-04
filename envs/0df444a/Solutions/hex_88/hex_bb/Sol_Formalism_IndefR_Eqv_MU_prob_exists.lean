-- Prove2me | solution 1 for Formalism.IndefR.Eqv.MU.prob_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:24:33.099688+00:00
-- url     : https://prove2.me/submissions/f3cb9836-045f-4312-bb19-26d987385182

import Definitions.hex_97.hex_7c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_HaarDensityNeZero
import Definitions.hex_e4.hex_44.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarScaling_MapEqSelfOfIterate
import Definitions.hex_7d.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodGA
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_fe.hex_20.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MinfLev
import Definitions.hex_6a.hex_78.Def_Formalism_LocalToGlobal_IndefiniteReal_HaarTransfer_MinfUniqueP
import Definitions.hex_01.hex_cf.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasUpq
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Formalism.BasicNotions
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.MU
namespace Formalism.IndefR.Eqv.MU
theorem _root_.solution {p q : ℕ} [CompactSpace (UpqT p q)] :
    ∃ m : Measure (UpqT p q), m.IsHaarMeasure ∧ IsProbabilityMeasure m := by
  refine ⟨(Measure.haar (G := UpqT p q) Set.univ)⁻¹ • Measure.haar, ?_, ?_⟩
  · have h0 : (Measure.haar (G := UpqT p q) Set.univ) ≠ 0 := (Measure.measure_univ_pos.mpr (NeZero.ne _)).ne'
    have ht : (Measure.haar (G := UpqT p q) Set.univ) ≠ ⊤ := measure_ne_top _ _
    exact Measure.IsHaarMeasure.smul _ (ENNReal.inv_ne_zero.mpr ht) (ENNReal.inv_ne_top.mpr h0)
  · constructor
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel]
    · exact (Measure.measure_univ_pos.mpr (NeZero.ne _)).ne'
    · exact measure_ne_top _ _
end Formalism.IndefR.Eqv.MU
