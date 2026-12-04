-- Prove2me | solution 1 for GlobalTheory.Hk3.CayleyPhase.isIntM_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:29:25.92241+00:00
-- url     : https://prove2.me/submissions/36ca2261-78f3-475d-af63-6c63a9c2891d

import Mathlib
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntMat
import Definitions.hex_c5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MulSelfEqOneIffOfLinearOrderedCommGroupWithZero
import Definitions.hex_74.hex_55.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MatrixLatticeIndexIntegralTranslationInvariance
import Definitions.hex_2a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CayleyTransformTrivialPhaseSkewHermitian

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.CayleyPhase
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.Hk3.CayleyPhase
theorem _root_.solution {a b c : Type} [Fintype b] {A : Matrix a b L} {B : Matrix b c L} (hA : IsIntM A) (hB : IsIntM B) :
    IsIntM (A * B) := fun i j => by
  rw [Matrix.mul_apply]; exact sum_mem fun k _ => mul_mem (hA i k) (hB k j)
end GlobalTheory.Hk3.CayleyPhase
