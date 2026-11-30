-- Prove2me | solution 1 for Formalism.MainNotions.BlockEstimateWords.block_statement_uniform_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:56:08.097235+00:00
-- url     : https://prove2.me/submissions/57fc3162-9b86-4a2e-bab6-5dd26062b952

import Definitions.hex_a9.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialGaugeOfGaugeIdentitySlices
import Definitions.hex_26.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateTheorem
import Definitions.hex_7d.hex_2f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PoissonSummationDecay
import Definitions.hex_e2.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsdFormConjRewrite
import Definitions.hex_97.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualCovolumeChangeOfVariables
import Definitions.hex_d3.hex_4b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateWords
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
theorem _root_.solution (hO : ∀ (D : D7) (Gm : BlockEstimateTheorem.GM), OpenAll D Gm) : BlockEstimateTheorem.UniformExportStatement := by
  intro Kst CB Co Cd Cv C1 C2 Cs c C₁ Cg₁ Cg₂ E₀ Eg E₁ E₂ E₃ hK h1 h2 h3
  obtain ⟨Ca, Cb, h⟩ := block_statement_of_open Kst hK E₃ h3.le
  refine ⟨max Ca (max E₀ (max Eg (max E₁ E₂))), Cb, fun C hC C' hC' D Gm => ?_⟩
  have b1 : Ca ≤ C := le_trans (le_max_left _ _) hC
  have b2 : max E₀ (max Eg (max E₁ E₂)) ≤ C := le_trans (le_max_right _ _) hC
  have b3 : max Eg (max E₁ E₂) ≤ C := le_trans (le_max_right _ _) b2
  have b4 : max E₁ E₂ ≤ C := le_trans (le_max_right _ _) b3
  exact h C b1 C' hC' E₀ Eg E₁ E₂ (le_trans (le_max_left _ _) b2) (le_trans (le_max_left _ _) b3) h1
    (le_trans (le_max_left _ _) b4) h2 (le_trans (le_max_right _ _) b4) CB Co Cd Cv C1 C2 Cs c C₁ Cg₁ Cg₂ D Gm (hO D Gm)
end Formalism.MainNotions.BlockEstimateWords
