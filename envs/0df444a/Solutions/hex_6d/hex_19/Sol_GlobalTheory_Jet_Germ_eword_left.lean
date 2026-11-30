-- Prove2me | solution 1 for GlobalTheory.Jet.Germ.eword_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:57:26.330188+00:00
-- url     : https://prove2.me/submissions/bcd579ed-b107-4fa2-9891-069807a07670

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_35.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivedModuleCoefficientsAndStableFlows
import Definitions.hex_f9.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_JetUniquenessAlgebraicStatement
import Definitions.hex_fc.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HighestWeightGapBound
import Theorems.hex_2c.hex_3b.Thm_Formalism_REAL_rdLeft


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Jet GlobalTheory.Jet.Germ
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.Jet.Germ
theorem _root_.solution (w : List (Fin n × Fin n)) (f : Matrix (Fin n) (Fin n) ℂ → ℂ) (h : Matrix (Fin n) (Fin n) ℂ) :
    Eword ε w (fun x => f (h * x)) = fun g => Eword ε w f (h * g) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    funext g
    show Eab ε p.1 p.2 (Eword ε w fun x => f (h * x)) g = Eab ε p.1 p.2 (Eword ε w f) (h * g)
    rw [ih]
    show Rd _ (fun x => Eword ε w f (h * x)) g + Complex.I * Rd _ (fun x => Eword ε w f (h * x)) g =
      Rd _ (Eword ε w f) (h * g) + Complex.I * Rd _ (Eword ε w f) (h * g)
    rw [rdLeft n (Eword ε w f) _ h g, rdLeft n (Eword ε w f) _ h g]
end GlobalTheory.Jet.Germ
