-- Prove2me | solution 1 for GlobalTheory.T.hilbert_eisenstein_jet_add_direction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:10:48.646662+00:00
-- url     : https://prove2.me/submissions/3b03e236-8d90-425a-8eef-1ce7f4fcd67a

import Mathlib
import Definitions.hex_fe.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinJetAddDirection
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_27.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinJetAddDirectionStatement
import Theorems.hex_5d.hex_c1.Thm_GlobalTheory_HilbFam_jet_add_dir_of_hasLevel
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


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
theorem _root_.solution : EisExp → ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], 2 ≤ Module.finrank ℚ F → ∀ (s N : ℕ) (L : Lat F), 1 ≤ s → 0 < N → HasLevel N L → ∀ (τ c t v : ℂ) (κ : Emb F → ℕ), 0 < τ.im → jet (2 * s) L κ τ (c + v) t = ∑ μ ∈ Finset.Iic κ, ((∏ i, rco (2 * s) (κ i) (μ i) : ℤ) : ℂ) * v ^ (∑ i, (κ i - μ i)) * jet (2 * s) L μ τ c t := by
  first | exact @GlobalTheory.HilbFam.jet_add_dir_of_hasLevel | exact GlobalTheory.HilbFam.jet_add_dir_of_hasLevel | (intros; apply GlobalTheory.HilbFam.jet_add_dir_of_hasLevel <;> assumption)
end _root_.GlobalTheory.T
