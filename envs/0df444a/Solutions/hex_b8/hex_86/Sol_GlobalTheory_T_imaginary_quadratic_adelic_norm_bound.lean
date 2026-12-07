-- Prove2me | solution 1 for GlobalTheory.T.imaginary_quadratic_adelic_norm_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:25:00.664093+00:00
-- url     : https://prove2.me/submissions/0fadbe4a-45b4-49f6-b766-61d053d71a0c

import Mathlib
import Definitions.hex_df.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImaginaryQuadraticAdelicNormBound
import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_67.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImaginaryQuadraticAdelicNormBoundStatement
import Theorems.hex_a3.hex_5b.Thm_GlobalTheory_CompanionTheory_MajHeightK_adelicNorm_ratVec_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.GA
open scoped NumberField.AdeleRing Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → IsTotallyComplex K → ∀ (w : InfinitePlace K) (M : ℕ), 0 < M → ∀ z : Fin 3 → K, (∀ i, ∃ a : 𝓞 K, (a : K) = (M : K) * z i) → Reduction.adelicNorm (Reduction.ratVec z : Fin 3 → 𝔸[K]) ≤ (M : ℝ) ^ 2 * (∑ i, w (z i)) ^ 2 := by
  first | exact @GlobalTheory.CompanionTheory.MajHeightK.adelicNorm_ratVec_le | exact GlobalTheory.CompanionTheory.MajHeightK.adelicNorm_ratVec_le | (intros; apply GlobalTheory.CompanionTheory.MajHeightK.adelicNorm_ratVec_le <;> assumption)
end _root_.GlobalTheory.T
