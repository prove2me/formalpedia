-- Prove2me | solution 1 for Formalism.MainNotions.BlockEstimateWords.block_theorem_family_at_thresholds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:56:08.909861+00:00
-- url     : https://prove2.me/submissions/5f8c2f1e-f4bd-4a49-8b47-517a5265b22c

import Definitions.hex_a9.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialGaugeOfGaugeIdentitySlices
import Definitions.hex_26.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateTheorem
import Definitions.hex_7d.hex_2f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PoissonSummationDecay
import Definitions.hex_e2.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsdFormConjRewrite
import Definitions.hex_97.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualCovolumeChangeOfVariables
import Definitions.hex_d3.hex_4b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateWords
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Filter Topology MeasureTheory
open scoped ComplexConjugate ComplexOrder InnerProductSpace nonZeroDivisors NumberField
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BlockEstimateWords
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.LocalFrameAxioms Formalism.FourierDecayAlt Formalism.MainNotions.InterlacingSignCuts Formalism.MainNotions.BridgeLemma₅
attribute [local instance] Classical.propDecidable
namespace Formalism.MainNotions.BlockEstimateWords
theorem _root_.solution {E₃ : ℝ} (hE₃ : 0 ≤ E₃) {CA CA' : ℝ} (hCA : blockThresholdFirst E₃ ≤ CA) (hCA' : blockThresholdSecond E₃ ≤ CA')
    {E₀ Eg E₁ E₂ : ℝ} (h0 : E₀ ≤ CA) (hg : Eg ≤ CA) (h1 : 0 < E₁) (h1' : E₁ ≤ CA) (h2 : 0 < E₂) (h2' : E₂ ≤ CA)
    (CB Co Cd Cv K1 K2 Cs cD C₁ Cg₁ Cg₂ : ℝ) {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (Gm : BlockEstimateTheorem.GM)
    (hO : ∀ x (i : Fm.Ix x), OpenAll (Fm.D x i) Gm) :
    BlockEstimateTheorem.KudlaFamilyStatement Fm Gm 5 CB Co Cd Cv K1 K2 Cs cD C₁ Cg₁ Cg₂ E₀ Eg E₁ E₂ E₃ CA CA' := by
  unfold blockThresholdFirst at hCA
  unfold blockThresholdSecond at hCA'
  rw [dif_pos hE₃] at hCA hCA'
  exact (block_family_of_open E₃ hE₃).choose_spec.choose_spec CA hCA CA' hCA' E₀ Eg E₁ E₂ h0 hg h1 h1' h2 h2'
    CB Co Cd Cv K1 K2 Cs cD C₁ Cg₁ Cg₂ Fm Gm hO
end Formalism.MainNotions.BlockEstimateWords
