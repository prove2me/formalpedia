-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R2.eq_top_of_nU_nL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-17T23:43:51.897988+00:00
-- url     : https://prove2.me/submissions/75b606e1-2977-416a-b83d-a12b123250c2

import Definitions.hex_97.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_CellGeneric
import Definitions.hex_34.hex_5c.Def_GroundTheory_HeightsAndTheta_Theta_Weil_Birational
import Definitions.hex_76.hex_64.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_HomCommTrivial
import Theorems.hex_a2.hex_02.Thm_UpperTheory_ConvolutionTheory_R2_cellGeneric
import Theorems.hex_81.hex_19.Thm_UpperTheory_ConvolutionTheory_R2_mD_mul_wW
import Theorems.hex_3e.hex_29.Thm_UpperTheory_ConvolutionTheory_R2_mem_cell_iff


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
theorem _root_.solution (H : Subgroup (G1 F)) (hn : ∀ b, nU b ∈ H) (hl : ∀ c, nL c ∈ H) : H = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨x, hx⟩ := cellGeneric F {g}
  obtain ⟨b₁, a, b₂, h⟩ := (mem_cell_iff _).1 (hx g (Finset.mem_singleton_self g))
  rw [← H.mul_mem_cancel_right (hl x), h, mul_assoc (nU b₁), mD_mul_wW]
  exact mul_mem (mul_mem (hn _) (mul_mem (mul_mem (hn _) (hl _)) (hn _))) (hn _)
end UpperTheory.ConvolutionTheory.R2
