-- Prove2me | solution 1 for DeRhamFiltrationNeg.Bridge.mem_FilD_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:23:50.533822+00:00
-- url     : https://prove2.me/submissions/e929d0f4-df57-4504-af68-c215210cab65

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

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DeRhamFiltrationNeg
namespace DeRhamFiltrationNeg
namespace Bridge
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (n : ℕ) (x : (Reformulated.AutPerF.BdR l ↥(PadicComplexInt l))), x ∈ Reformulated.AutPerF.BdR.fil l ↥(PadicComplexInt l) (-(n : ℤ)) ↔ ∀ y ∈ Reformulated.AutPerF.BdRPlus.fil l ↥(PadicComplexInt l) n, ∃ z : (Reformulated.AutPerF.BdRPlus l ↥(PadicComplexInt l)), algebraMap ((Reformulated.AutPerF.BdRPlus l ↥(PadicComplexInt l))) ((Reformulated.AutPerF.BdR l ↥(PadicComplexInt l))) z = x * algebraMap ((Reformulated.AutPerF.BdRPlus l ↥(PadicComplexInt l))) ((Reformulated.AutPerF.BdR l ↥(PadicComplexInt l))) y := by
  intro l _ n x
  have h1 : (-(n : ℤ)).toNat = 0 := by omega
  have h2 : (- -(n : ℤ)).toNat = n := by omega
  rw [Reformulated.AutPerF.BdR.fil, h1, h2, Submodule.mem_div_iff_forall_mul_mem,
    Reformulated.AutPerF.BdR.filNat, Reformulated.AutPerF.BdR.filNat]
  constructor
  · intro h y hy
    obtain ⟨z, -, hz⟩ := Submodule.mem_map.1 (h _ (Submodule.mem_map.2 ⟨y, hy, rfl⟩))
    exact ⟨z, hz⟩
  · intro h y hy
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hy
    obtain ⟨z, hz⟩ := h w hw
    refine Submodule.mem_map.2 ⟨z, ?_, hz⟩
    rw [Reformulated.AutPerF.BdRPlus.fil, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
end Bridge
end DeRhamFiltrationNeg
