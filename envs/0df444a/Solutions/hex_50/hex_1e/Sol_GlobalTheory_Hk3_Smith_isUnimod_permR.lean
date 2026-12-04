-- Prove2me | solution 1 for GlobalTheory.Hk3.Smith.isUnimod_permR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:01:26.201088+00:00
-- url     : https://prove2.me/submissions/e7dd8aff-33fc-44ec-bc8b-e17ccd206621

import Mathlib
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntMat
import Definitions.hex_88.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmithNormalFormIntegralMatrix
import Theorems.hex_4f.hex_31.Thm_GlobalTheory_Hk3_Smith_one_int
import Theorems.hex_c9.hex_6e.Thm_GlobalTheory_Hk3_Smith_perm_mul_right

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
theorem _root_.solution {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    IsUnimod ((1 : Matrix (Fin k) (Fin k) L).submatrix id σ) := by
  refine ⟨fun i j => one_int _ _, (1 : Matrix (Fin k) (Fin k) L).submatrix id σ.symm, fun i j => one_int _ _, ?_⟩
  rw [perm_mul_right]; ext i j
  exact congrArg (fun t => (1 : Matrix (Fin k) (Fin k) L) i t) (σ.apply_symm_apply j)
end GlobalTheory.Hk3.Smith
