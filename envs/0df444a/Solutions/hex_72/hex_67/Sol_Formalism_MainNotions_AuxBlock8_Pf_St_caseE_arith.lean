-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.St.caseE_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:33:14.106129+00:00
-- url     : https://prove2.me/submissions/f54d029a-79df-45be-823e-d689a87d1762

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf.St
theorem _root_.solution (N n nd lx G w η c Nm S2 B1 E tN1 Pr1 kappaThresholdTwo C31 C bo Cw : ℝ)
    (hN : 1 ≤ N) (hnG : n ≤ N * G) (hnd : nd ≤ N * (C31 * lx)) (hw : 0 ≤ w) (hη : 0 ≤ η) (hc : 0 ≤ c)
    (hNm : 0 ≤ Nm) (hS2 : 0 ≤ S2) (hE : 0 ≤ E) (hPr1 : 0 ≤ Pr1) (hGw : Pr1 * G * w ≤ Cw)
    (htN1 : tN1 ≤ C * lx)
    (hbo : Pr1 * G * (η + c + Nm) + kappaThresholdTwo * B1 + 2 * G * c + 40 * C31 * lx * E + 3 ≤ bo) :
    Pr1 * n * (w + η + c + Nm) + (tN1 * N * S2 + kappaThresholdTwo * N * B1 + 2 * n * c + 1) + (40 * nd * E + 1) + 1 ≤
      N * (Cw + bo + C * lx * S2) := by
  have hN0 : 0 ≤ N := by linarith
  have A1 : Pr1 * n * (w + η + c + Nm) ≤ Pr1 * (N * G) * (w + η + c + Nm) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnG hPr1) (by linarith)
  have A2 : n * c ≤ N * G * c := mul_le_mul_of_nonneg_right hnG hc
  have A3 : nd * E ≤ N * (C31 * lx) * E := mul_le_mul_of_nonneg_right hnd hE
  have A4 := mul_le_mul_of_nonneg_left hbo hN0
  have A5 := mul_le_mul_of_nonneg_left hGw hN0
  have A6 : tN1 * (N * S2) ≤ C * lx * (N * S2) := mul_le_mul_of_nonneg_right htN1 (mul_nonneg hN0 hS2)
  nlinarith [A1, A2, A3, A4, A5, A6]
end Formalism.MainNotions.AuxBlock8.Pf.St
