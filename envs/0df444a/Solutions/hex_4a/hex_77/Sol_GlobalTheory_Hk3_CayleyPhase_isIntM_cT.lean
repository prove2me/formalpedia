-- Prove2me | solution 1 for GlobalTheory.Hk3.CayleyPhase.isIntM_cT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:39:20.434224+00:00
-- url     : https://prove2.me/submissions/f89908ec-b551-45e7-9dd0-dde2b99ebd60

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
theorem _root_.solution {σ : L →+* L} (hσ : ∀ x, Valued.v (σ x) = Valued.v x) {a b : Type} {A : Matrix a b L} (hA : IsIntM A) :
    IsIntM (Formalism.UG.cT σ A) := fun i j => by
  show Valued.v (σ (A j i)) ≤ 1
  rw [hσ]; exact hA j i
end GlobalTheory.Hk3.CayleyPhase
