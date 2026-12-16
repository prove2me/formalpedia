-- Prove2me | solution 1 for GlobalTheory.T.hilbert_eisenstein_jet_smul_direction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:15:16.642556+00:00
-- url     : https://prove2.me/submissions/03421183-40f9-4734-a68f-436e035dd787

import Mathlib
import Definitions.hex_4f.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinJetSmulDirection
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_fa.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertEisensteinJetSmulDirectionStatement
import Theorems.hex_89.hex_d7.Thm_GlobalTheory_HilbFam_jet_smul_dir_of_hasLevel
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
theorem _root_.solution : EisExp → ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], 2 ≤ Module.finrank ℚ F → ∀ (s N : ℕ) (L : Lat F), 1 ≤ s → 0 < N → HasLevel N L → ∀ (τ c t v : ℂ) (κ : Emb F → ℕ), 0 < τ.im → jet (2 * s) L κ τ (v * c) (v * t) = v ^ (∑ i, κ i) * jet (2 * s) L κ τ c t := by
  first | exact @GlobalTheory.HilbFam.jet_smul_dir_of_hasLevel | exact GlobalTheory.HilbFam.jet_smul_dir_of_hasLevel | (intros; apply GlobalTheory.HilbFam.jet_smul_dir_of_hasLevel <;> assumption)
end _root_.GlobalTheory.T
