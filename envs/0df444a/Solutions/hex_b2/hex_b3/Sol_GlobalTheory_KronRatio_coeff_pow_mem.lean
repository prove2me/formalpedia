-- Prove2me | solution 1 for GlobalTheory.KronRatio.coeff_pow_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:48:45.372978+00:00
-- url     : https://prove2.me/submissions/0d7e467b-2188-47d1-be48-74412192aaa7

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_2e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesCoeffRingHomMapCoeff
import Definitions.hex_ed.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KroneckerRatioReducesToConstModValuation
import Theorems.hex_dc.hex_c5.Thm_GlobalTheory_KroneckerCongruence_hahnSeriesCoeffRingHomMap_coeff
import Theorems.hex_3a.hex_86.Thm_GlobalTheory_KroneckerCongruence_map_liftV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KronRatio
open GlobalTheory.KroneckerCongruence
variable {Ω : Type} [Field Ω]
namespace GlobalTheory.KronRatio
theorem _root_.solution (V : ValuationSubring Ω) (x : HahnSeries ℚ Ω) (hx : ∀ r, x.coeff r ∈ V) (n : ℕ)
    (r : ℚ) : (x ^ n).coeff r ∈ V := by
  have he : x ^ n = hahnSeriesCoeffRingHomMap V.subtype (liftV V x hx ^ n) := by
    rw [map_pow, map_liftV]
  rw [he, hahnSeriesCoeffRingHomMap_coeff]; exact (_ : V).2
end GlobalTheory.KronRatio
