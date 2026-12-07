-- Prove2me | solution 2 for GlobalTheory.T.constantCoeff_pIterate_invariantDerivation_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:26:54.230335+00:00
-- url     : https://prove2.me/submissions/6c8d0dd7-b3d5-4166-8f56-427709a054d4

import Mathlib
import Definitions.hex_22.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffPIterateInvariantDerivationCoord
import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_8e.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffPIterateInvariantDerivationCoordStatement
import Theorems.hex_5d.hex_88.Thm_GlobalTheory_FrobIter_constantCoeff_iterate_invDer_X_sub_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.LawDer
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (B O Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q] (θ : B →+* O), IsFrame p Q θ → ∀ (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B), IsLift θ μ → ∀ (l : MvPowerSeries (Fin d) Q) (j : Fin d), QL μ ⊤ l → In (RingHom.ker θ) (cob1 (up Q μ) l) → lin l = Pi.single j 1 → ∀ c : Fin d → B, (∀ i, algebraMap B Q (c i) = (p : Q) * coeff (Finsupp.single i p) l) → ∀ u : Fin d → B, constantCoeff ((invDer μ u)^[p] (X j)) - ∑ i, c i * u i ^ p ∈ RingHom.ker θ ⊔ Ideal.span {(p : B)} := by
  first | exact @GlobalTheory.FrobIter.constantCoeff_iterate_invDer_X_sub_mem | exact GlobalTheory.FrobIter.constantCoeff_iterate_invDer_X_sub_mem | (intros; apply GlobalTheory.FrobIter.constantCoeff_iterate_invDer_X_sub_mem <;> assumption)
end _root_.GlobalTheory.T
