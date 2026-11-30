-- Prove2me | solution 1 for GlobalTheory.FilGrowth.pfil_le_wtSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:43:42.564457+00:00
-- url     : https://prove2.me/submissions/3a6032cc-a627-4d27-9fd7-d30b514ef73e

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Definitions.hex_e8.hex_00.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_SumOfSquaresIdentityHolds
import Definitions.hex_ec.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightLeOfMemWtSpan
import Theorems.hex_1c.hex_21.Thm_GlobalTheory_FilGrowth_wtSpan_mono
import Theorems.hex_1b.hex_62.Thm_GlobalTheory_FilGrowth_word_mem_wtSpan
import Theorems.hex_ff.hex_71.Thm_GlobalTheory_FilGrowth_kSpan_le_wtSpan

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
open GlobalTheory GlobalTheory.FilGrowth
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {n : ℕ} {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ V}
namespace GlobalTheory.FilGrowth
theorem _root_.solution (hE : GlRel E) (hU : KUnit ε E) {μ : Fin n → ℝ} {u : V}
    (hu : KHighest ε E μ u) (j : ℕ) : pfil ε E u j ≤ wtSpan E (Real.sqrt (ckv ε μ) + j) := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨w, hw, -, y, hy, rfl⟩
  refine wtSpan_mono ?_ (word_mem_wtSpan hE w (kSpan_le_wtSpan hE hU hu hy))
  have : (w.length : ℝ) ≤ j := by exact_mod_cast hw
  linarith
end GlobalTheory.FilGrowth
