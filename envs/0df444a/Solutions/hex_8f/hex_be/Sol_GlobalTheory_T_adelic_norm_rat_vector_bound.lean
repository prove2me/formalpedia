-- Prove2me | solution 1 for GlobalTheory.T.adelic_norm_rat_vector_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:21:53.202224+00:00
-- url     : https://prove2.me/submissions/73d2a518-74c9-4167-bafc-22737dbf46ec

import Mathlib
import Definitions.hex_f9.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicNormRatVectorBound
import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_f6.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicNormRatVectorBoundStatement
import Theorems.hex_9e.hex_f8.Thm_GlobalTheory_CompanionTheory_MajHeight_adelicNorm_ratVec_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.GA
open scoped NumberField.AdeleRing
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ M : ℕ, 0 < M → ∀ z : Fin 3 → ℚ, (∀ i, ∃ k : ℤ, (M : ℚ) * z i = k) → Reduction.adelicNorm (Reduction.ratVec z : Fin 3 → 𝔸[ℚ]) ≤ M * ∑ i, |((z i : ℚ) : ℝ)| := by
  first | exact @GlobalTheory.CompanionTheory.MajHeight.adelicNorm_ratVec_le | exact GlobalTheory.CompanionTheory.MajHeight.adelicNorm_ratVec_le | (intros; apply GlobalTheory.CompanionTheory.MajHeight.adelicNorm_ratVec_le <;> assumption)
end _root_.GlobalTheory.T
