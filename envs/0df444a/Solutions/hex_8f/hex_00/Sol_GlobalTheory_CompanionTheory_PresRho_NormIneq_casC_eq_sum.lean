-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PresRho.NormIneq.casC_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:09:37.709177+00:00
-- url     : https://prove2.me/submissions/c293175f-af28-4d3a-bf37-fef289c28d86

import Mathlib
import Definitions.hex_59.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqZeroOfMem
import Definitions.hex_c7.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CasimirElement
import Definitions.hex_5b.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfLowExponentCasimir
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_29.hex_40.Thm_UpperTheory_Reformulated_B_CasimirElement_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Automorphic.HarishChandra GlobalTheory.CompanionTheory.PresRho
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresRho GlobalTheory.CompanionTheory.PresRho.NormIneq
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.PresRho.NormIneq
theorem _root_.solution (σ : Fin n → ℂ) :
    casC σ = ∑ a, σ a ^ 2 + ∑ a, σ a * ((n : ℂ) - 1 - 2 * ((a : ℕ) : ℂ)) :=
  _root_.UpperTheory.Reformulated.B.CasimirElement.main σ
end GlobalTheory.CompanionTheory.PresRho.NormIneq
