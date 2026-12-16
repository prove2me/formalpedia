-- Prove2me | solution 1 for GlobalTheory.T.hilbertEisenstein_fourier_expansion_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:33:21.636238+00:00
-- url     : https://prove2.me/submissions/00eef2d8-454f-495f-bf41-21f909633869

import Mathlib
import Definitions.hex_70.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinFourierExpansionSupport
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_bf.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinFourierExpansionSupportStatement
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_HilbFam_fourier_with_support
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField UpperHalfPlane GlobalTheory.HilbFam GlobalTheory.QFam
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization (Emb Frac latM qPow upperHalf cK omegaFactor IsPartialZeta HasExpansion)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (iterD partialD)
open scoped Classical MatrixGroups nonZeroDivisors
open GlobalTheory.LatVal (Sz)
open GlobalTheory.LatJet (EisExp IsEis FR)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (k : ℕ) (𝔞 𝔟 : Frac F) (G : (Emb F → ℂ) → ℂ), HasExpansion 𝔞 𝔟 k G → ∃ (Z : ℂ → ℂ) (a : F → ℂ), IsPartialZeta (ClassGroup.mk F 𝔞)⁻¹ Z ∧ a 0 = (2 : ℂ)⁻¹ ^ Module.finrank ℚ F * Z (1 - (k : ℂ)) ∧ (∀ ξ, ξ ≠ 0 → ∃ n : ℤ, a ξ = n) ∧ (∀ ξ, ξ ≠ 0 → a ξ ≠ 0 → ξ ∈ ((𝔞 * 𝔟 : Frac F) : FractionalIdeal (𝓞 F)⁰ F) ∧ ∀ i : Emb F, 0 < i ξ) ∧ ∀ w ∈ upperHalf F, HasSum (fun ξ : F ↦ a ξ * qPow ξ w) ((cK F k : ℂ) * G w / (omegaFactor 𝔞 : ℂ) ^ k) := by
  first | exact @GlobalTheory.HilbFam.fourier_with_support | exact GlobalTheory.HilbFam.fourier_with_support | (intros; apply GlobalTheory.HilbFam.fourier_with_support <;> assumption)
end _root_.GlobalTheory.T
