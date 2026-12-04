-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.mem_placeOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T21:08:24.166235+00:00
-- url     : https://prove2.me/submissions/d86a1b99-3c07-4ce5-8423-687c669d06e8

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_e4.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsPowPrincipal
import Definitions.hex_ae.hex_93.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProdNormEmbeddingsEqAbsNorm
import Definitions.hex_65.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_ProductFormulaLogNormsStatement
import Definitions.hex_77.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceOverPInducedByAlgebraicPadicEmbedding
import Definitions.hex_b6.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_NormEqOneOfValuationEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Fl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution (κ : F →+* ℂ_[p]) (y : 𝓞 F) :
    y ∈ (placeOf κ).asIdeal ↔ ‖κ (y : F)‖ < 1 := Iff.rfl
end GlobalTheory.CompanionTheory.Ar.Flat
