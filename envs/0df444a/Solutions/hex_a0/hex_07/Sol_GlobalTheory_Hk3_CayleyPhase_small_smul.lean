-- Prove2me | solution 1 for GlobalTheory.Hk3.CayleyPhase.small_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:15:12.383609+00:00
-- url     : https://prove2.me/submissions/5f4e6b5e-da22-43d8-aa96-72e69c8880fc

import Mathlib
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntMat
import Definitions.hex_c5.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MulSelfEqOneIffOfLinearOrderedCommGroupWithZero
import Definitions.hex_74.hex_55.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MatrixLatticeIndexIntegralTranslationInvariance
import Definitions.hex_2a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CayleyTransformTrivialPhaseSkewHermitian
import Theorems.hex_80.hex_67.Thm_GlobalTheory_Hk3_CayleyPhase_lt_one_mul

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
theorem _root_.solution {a b : Type} {c : L} (hc : Valued.v c ≤ 1) {A : Matrix a b L} (hA : IsSmallM A) : IsSmallM (c • A) :=
  fun i j => by rw [Matrix.smul_apply, smul_eq_mul, mul_comm]; exact lt_one_mul (hA i j) hc
end GlobalTheory.Hk3.CayleyPhase
