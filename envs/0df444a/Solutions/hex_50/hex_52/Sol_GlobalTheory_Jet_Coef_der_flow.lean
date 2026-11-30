-- Prove2me | solution 1 for GlobalTheory.Jet.Coef.der_flow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:18:08.184077+00:00
-- url     : https://prove2.me/submissions/4d6cd098-ebed-4fef-9ed1-b8dbc0d6a58b

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_35.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivedModuleCoefficientsAndStableFlows
import Theorems.hex_b9.hex_6f.Thm_GlobalTheory_Jet_Coef_der_right
import Theorems.hex_27.hex_a3.Thm_Formalism_REAL_expUJ
import Theorems.hex_cc.hex_34.Thm_Formalism_REAL_oneParam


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
open GlobalTheory GlobalTheory.Jet GlobalTheory.Jet.Coef
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ V}
namespace GlobalTheory.Jet.Coef
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (hD : IsDer ε σ V E) {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X)
    (v : V) (s : ℝ) :
    HasDerivAt (fun t : ℝ => σ (NormedSpace.exp ((t : ℂ) • X)) (v : H))
      (σ (NormedSpace.exp ((s : ℂ) • X)) (act E X v : V)) s := by
  have hg := Formalism.REAL.expUJ n ε X hX s
  have h1 := der_right hσ hD hX hg v
  have h1' : HasDerivAt (fun t : ℝ => σ (NormedSpace.exp ((s : ℂ) • X) * NormedSpace.exp ((t : ℂ) • X)) (v : H))
      (σ (NormedSpace.exp ((s : ℂ) • X)) (act E X v : V)) (s - s) := by
    rw [sub_self]; exact h1
  have h2 := HasDerivAt.comp_sub_const s s h1'
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  have ht : s + (t - s) = t := by ring
  show σ (NormedSpace.exp ((t : ℂ) • X)) (v : H) =
    σ (NormedSpace.exp ((s : ℂ) • X) * NormedSpace.exp (((t - s : ℝ) : ℂ) • X)) (v : H)
  rw [← Formalism.REAL.oneParam n X s (t - s), ht]
end GlobalTheory.Jet.Coef
