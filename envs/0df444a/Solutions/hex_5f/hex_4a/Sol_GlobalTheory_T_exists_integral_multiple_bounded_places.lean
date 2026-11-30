-- Prove2me | solution 1 for GlobalTheory.T.exists_integral_multiple_bounded_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T13:25:24.893277+00:00
-- url     : https://prove2.me/submissions/a5fecd19-1328-4aed-a5ee-ccc459243ee9

import Mathlib
import Definitions.hex_0a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIntegralMultipleBoundedPlaces
import Definitions.hex_c5.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncSum
import Definitions.hex_9e.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIntegralMultipleBoundedPlacesStatement
import Theorems.hex_06.hex_6f.Thm_GlobalTheory_CompanionTheory_Mass_MeanV_exists_common_denominator


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.Mass.MeanV PositivityTheory.Rg.Mass NumberField IsDedekindDomain MeasureTheory Topology Filter
open scoped ENNReal NNReal Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (T : Finset (HeightOneSpectrum (𝓞 F))) (K : ∀ v : HeightOneSpectrum (𝓞 F), Set (Fv F v)), (∀ v ∈ T, IsCompact (K v)) → ∃ N : ℕ, 0 < N ∧ ∀ x ∈ IntOut T, (∀ v ∈ T, algebraMap F (Fv F v) x ∈ K v) → ∃ y : 𝓞 F, (y : F) = (N : F) * x := by
  first | exact @GlobalTheory.CompanionTheory.Mass.MeanV.exists_common_denominator | exact GlobalTheory.CompanionTheory.Mass.MeanV.exists_common_denominator | (intros; apply GlobalTheory.CompanionTheory.Mass.MeanV.exists_common_denominator <;> assumption)
end _root_.GlobalTheory.T
