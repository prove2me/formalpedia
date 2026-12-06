-- Prove2me | solution 1 for GlobalTheory.T.polynomialMatrixFamilyRep_lie_directSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:53:57.934017+00:00
-- url     : https://prove2.me/submissions/b750f76d-9a45-4032-b759-8f8e3e619736

import Mathlib
import Definitions.hex_0e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialMatrixFamilyRepLieDirectSum
import Definitions.hex_4b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumSumEqSumPair
import Definitions.hex_e1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialMatrixFamilyRepLieDirectSumStatement
import Theorems.hex_5b.hex_26.Thm_GlobalTheory_GoodMetric_PolyRep_lie_sum
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernSpan GlobalTheory.GoodMetric.PolyRep
open scoped Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {ι : Type} [Fintype ι] {m : ι → ℕ} (ρ σ : PolyRep m) {R : Type} [CommRing R] (A : Mat m R), (ρ.sum σ).lie A = blockSum (ρ.lie A) (σ.lie A) := by
  first | exact @GlobalTheory.GoodMetric.PolyRep.lie_sum | exact GlobalTheory.GoodMetric.PolyRep.lie_sum | (intros; apply GlobalTheory.GoodMetric.PolyRep.lie_sum <;> assumption)
end _root_.GlobalTheory.T
