-- Prove2me | solution 1 for GlobalTheory.PsCo.PcdConjLow.C3.rM_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:29:53.157014+00:00
-- url     : https://prove2.me/submissions/008b17d7-e0e5-436c-b038-f52ebe5e62ba

import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjTransposeSignFormDiagEqSignedSumCol
import Theorems.hex_f0.hex_1e.Thm_GlobalTheory_PsCo_PcdConjLow_offDiagonalBlockSqNorm_eq_sum_ite
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open Formalism.REAL (UJ KG toM)
open GlobalTheory.PsCo.Pc1 (rM Mode)
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcdConjLow
open GlobalTheory.PsCo.PcdConjLow.C3
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.PsCo.PcdConjLow.C3
theorem _root_.solution (g : Matrix (Fin n) (Fin n) ℂ) :
    rM ε g = ∑ i, ∑ j, ‖g i j‖ ^ 2 * (((1 - sg ε i * sg ε j) + (sg ε i - sg ε j)) / 4) := by
  rw [offDiagonalBlockSqNorm_eq_sum_ite]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold sg
  cases hi : ε i <;> cases hj : ε j <;> norm_num [hi, hj]
end GlobalTheory.PsCo.PcdConjLow.C3
