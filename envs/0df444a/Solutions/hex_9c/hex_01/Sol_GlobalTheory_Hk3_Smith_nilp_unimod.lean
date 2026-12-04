-- Prove2me | solution 1 for GlobalTheory.Hk3.Smith.nilp_unimod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:56:12.419956+00:00
-- url     : https://prove2.me/submissions/8dad1ff3-c428-4f4a-ab88-5f8d353d0b50

import Mathlib
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntMat
import Definitions.hex_88.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmithNormalFormIntegralMatrix
import Theorems.hex_4f.hex_31.Thm_GlobalTheory_Hk3_Smith_one_int
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul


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
theorem _root_.solution {k : ℕ} (A : Matrix (Fin k) (Fin k) L) (hA : ∀ i j, A i j ∈ Formalism.UG.intL L)
    (hAA : A * A = 0) : IsUnimod (1 - A) := by
  refine ⟨fun i j => by rw [Matrix.sub_apply]; exact Subring.sub_mem _ (one_int i j) (hA i j), 1 + A,
    fun i j => by rw [Matrix.add_apply]; exact Subring.add_mem _ (one_int i j) (hA i j), ?_⟩
  rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hAA]
  abel
end GlobalTheory.Hk3.Smith
