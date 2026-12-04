-- Prove2me | solution 1 for GlobalTheory.Hk3.Smith.IsUnimod.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:57:44.937547+00:00
-- url     : https://prove2.me/submissions/8e3b9fac-301d-4987-a35e-cbfea44ebd7c

import Mathlib
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntMat
import Definitions.hex_88.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmithNormalFormIntegralMatrix
import Theorems.hex_8d.hex_f3.Thm_GlobalTheory_Hk3_Smith_mul_int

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
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.Smith
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.Hk3.Smith
namespace IsUnimod
theorem _root_.solution {k : ℕ} {P Q : Matrix (Fin k) (Fin k) L} (hP : IsUnimod P) (hQ : IsUnimod Q) :
    IsUnimod (P * Q) := by
  obtain ⟨hP1, P', hP', hPP⟩ := hP
  obtain ⟨hQ1, Q', hQ', hQQ⟩ := hQ
  refine ⟨mul_int hP1 hQ1, Q' * P', mul_int hQ' hP', ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQQ, Matrix.one_mul, hPP]
end IsUnimod
end GlobalTheory.Hk3.Smith
