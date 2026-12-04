-- Prove2me | solution 1 for GlobalTheory.T.full_rank_normal_form_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:04:40.716223+00:00
-- url     : https://prove2.me/submissions/1230524a-ff69-4ddf-a50e-71b4066b9a8b

import Mathlib
import Definitions.hex_b0.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankNormalFormOrbit
import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_08.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastColsVal
import Definitions.hex_2d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankNormalFormOrbitStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_f6.hex_2b.Thm_GlobalTheory_FullRankCoinv_exists_eq_normal_form_mul_of_rank_eq
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitFlip ValuativeRel
open scoped Matrix
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n d : ℕ), n ≤ d →
    ∀ Y : Matrix (Fin n) (Fin d) k, Y.rank = n → ∃ h : GL (Fin d) k, Y = GlobalTheory.FullRankCoinv.Y0 k n d * h.val := by
  first | exact @GlobalTheory.FullRankCoinv.exists_eq_normal_form_mul_of_rank_eq | exact GlobalTheory.FullRankCoinv.exists_eq_normal_form_mul_of_rank_eq | (intros; apply GlobalTheory.FullRankCoinv.exists_eq_normal_form_mul_of_rank_eq <;> assumption)
end _root_.GlobalTheory.T
