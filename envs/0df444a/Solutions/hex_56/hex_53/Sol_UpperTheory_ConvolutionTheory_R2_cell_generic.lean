-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R2.cell_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T23:42:37.963907+00:00
-- url     : https://prove2.me/submissions/3dd293ad-c785-4d6f-b2ea-50903b13fe6f

import Definitions.hex_97.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_CellGeneric
import Definitions.hex_34.hex_5c.Def_GroundTheory_HeightsAndTheta_Theta_Weil_Birational
import Definitions.hex_76.hex_64.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_HomCommTrivial
import Theorems.hex_a2.hex_02.Thm_UpperTheory_ConvolutionTheory_R2_cellGeneric


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open scoped Classical
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.R2
variable {F : Type} [Field F] [NumberField F]
namespace UpperTheory.ConvolutionTheory.R2
theorem _root_.solution (s : Finset (G1 F)) : ∃ t, ∀ g ∈ s, g * t ∈ Cell F := by
  obtain ⟨x, hx⟩ := cellGeneric F s
  exact ⟨nL x, hx⟩
end UpperTheory.ConvolutionTheory.R2
