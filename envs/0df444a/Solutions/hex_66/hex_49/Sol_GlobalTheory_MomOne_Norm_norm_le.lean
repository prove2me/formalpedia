-- Prove2me | solution 1 for GlobalTheory.MomOne.Norm.norm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:12:18.461053+00:00
-- url     : https://prove2.me/submissions/dd781ca9-a9d0-4cf0-ae8e-71350c8ffbf9

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_8f.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MultiplicativeCoordAddAndComplexMulStatement
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallPointMultiplicativeCoordinateExistsUniqueStatement
import Definitions.hex_0a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesMultiplicativeShiftCompAndSubstStatement
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Definitions.hex_46.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpBinomialPowerSubOneSeriesIntegralityCompositio
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Definitions.hex_07.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormalisedMultiplicativeChart
import Theorems.hex_a1.hex_83.Thm_GlobalTheory_MomOne_MulSeries_norm_zc
import Theorems.hex_e6.hex_c2.Thm_GlobalTheory_MomOne_MulSeries_zc_eq
import Theorems.hex_03.hex_ff.Thm_GlobalTheory_MomOne_OKArith_norm_zc
import Theorems.hex_7c.hex_c8.Thm_GlobalTheory_MomOne_OKArith_zc_eq
import Theorems.hex_6e.hex_05.Thm_GlobalTheory_MomOne_ShiftComp_norm_zc
import Theorems.hex_06.hex_b4.Thm_GlobalTheory_MomOne_okArith


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.Norm
variable {q : ℕ} [hq : Fact q.Prime]
variable {d : ℕ} (hd : d.Prime) (h16 : d % 16 = 7) (hs : Split d q)
include hd h16 hs
namespace GlobalTheory.MomOne.Norm
theorem _root_.solution (ι : ℂ ≃+* ℂ_[q]) {α : ℂ} (h : InOK d α) : ‖ι α‖ ≤ 1 := by
  obtain ⟨⟨a, ha⟩, -⟩ := (okArith d q ι hd h16 hs).2.1 α h
  rw [ha, OKArith.zc_eq, OKArith.norm_zc]
  exact PadicInt.norm_le_one a
end GlobalTheory.MomOne.Norm
