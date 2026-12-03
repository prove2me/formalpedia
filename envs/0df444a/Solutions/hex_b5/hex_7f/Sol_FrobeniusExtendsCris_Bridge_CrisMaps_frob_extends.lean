-- Prove2me | solution 1 for FrobeniusExtendsCris.Bridge.CrisMaps.frob_extends
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:23:35.453952+00:00
-- url     : https://prove2.me/submissions/5d5b8e62-2af5-4ca6-affa-db821209c54b

import Mathlib
import Definitions.hex_89.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_UniformContinuousConstSMulOfIsIsometricSMul
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_45.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRham
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_f1.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_PadicField
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Definitions.hex_a4.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_TruncLogEqOfPowEqZero
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_9c.hex_f5.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Comparison
import Definitions.hex_1a.hex_ec.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Envelope
import Definitions.hex_02.hex_eb.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_MemAcris0OfFactorialMul
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap



set_option autoImplicit false
open FrobeniusExtendsCris
namespace FrobeniusExtendsCris
namespace Bridge.CrisMaps
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime], Extends (Reformulated.AutPerF.Ainf.frob l ↥(PadicComplexInt l)) (Reformulated.AutPerF.Acris.frob l ↥(PadicComplexInt l)) := by
  intro l _
  exact ⟨fun _ hy => Reformulated.AutPerF.AcrisZero.extend_mem _ Reformulated.AutPerF.AcrisZero.gamma_frob_mem hy,
    fun s => Reformulated.AutPerF.Acris.frob_algebraMap_zero s,
    fun a => Reformulated.AutPerF.Acris.frob_algebraMap a⟩
end Bridge.CrisMaps
end FrobeniusExtendsCris
