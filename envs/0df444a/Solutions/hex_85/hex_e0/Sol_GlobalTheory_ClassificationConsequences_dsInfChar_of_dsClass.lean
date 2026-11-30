-- Prove2me | solution 1 for GlobalTheory.ClassificationConsequences.dsInfChar_of_dsClass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:49:46.017154+00:00
-- url     : https://prove2.me/submissions/c618e6d8-192b-47fd-968f-64920c9fcfb6

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_d3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KTypesAboveOfDsClass
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_26.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConsequencesOfDsClass
import Theorems.hex_bd.hex_1b.Thm_GlobalTheory_ClassificationConsequences_hasInfChar_of_uEquiv
import Theorems.hex_7c.hex_f1.Thm_GlobalTheory_LowestKTypeDetermines_exists_model


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ClassificationConsequences
open GlobalTheory.LowestKTypeDetermines
variable {n : ℕ} {ε : Fin n → Bool} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {τ : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')}
namespace GlobalTheory.ClassificationConsequences
theorem _root_.solution (h : DSClass) : DSInfChar := by
  intro n ε lam H _ _ σ hl hσ
  obtain ⟨G, i1, i2, π, hπ, huniq⟩ := exists_model h ε hl
  exact hasInfChar_of_uEquiv (huniq H σ hσ) hπ.2.1
end GlobalTheory.ClassificationConsequences
