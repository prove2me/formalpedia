-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaAvg.omL_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:59:25.748613+00:00
-- url     : https://prove2.me/submissions/9c733693-10f2-4cf3-9f3b-069c0831472f

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_fc.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariant
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_09.hex_79.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherExtra
import Definitions.hex_96.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_RationalUnitsHaarCharacterOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct Pointwise Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaAvg
variable {F : Type} [Field F] {R : Type} [CommRing R] [Algebra F R] {κ : Type} [Fintype κ]
namespace GlobalTheory.CompanionTheory.ThetaAvg
theorem _root_.solution (w w' : (κ → R) × (κ → R)) : omL R κ w w' = w.1 ⬝ᵥ w'.2 - w'.1 ⬝ᵥ w.2 := rfl
end GlobalTheory.CompanionTheory.ThetaAvg
