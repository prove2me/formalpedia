-- Prove2me | solution 1 for GlobalTheory.FullRankCoinv.continuous_gdet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:38:45.676544+00:00
-- url     : https://prove2.me/submissions/b68811ec-bb7a-49e4-8b2a-8c9024a21750

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_b1.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableFullRankZeta
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitFlip
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.FullRankCoinv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.FullRankCoinv
theorem _root_.solution (n : ℕ) : Continuous (gdet : GL (Fin n) k → kˣ) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · convert (Units.continuous_val (M := Matrix (Fin n) (Fin n) k)).matrix_det using 1
    funext g; exact Matrix.GeneralLinearGroup.val_det_apply g
  · convert (Units.continuous_coe_inv (M := Matrix (Fin n) (Fin n) k)).matrix_det using 1
    funext g
    show (((gdet g)⁻¹ : kˣ) : k) = _
    rw [← map_inv]; exact Matrix.GeneralLinearGroup.val_det_apply _
end GlobalTheory.FullRankCoinv
