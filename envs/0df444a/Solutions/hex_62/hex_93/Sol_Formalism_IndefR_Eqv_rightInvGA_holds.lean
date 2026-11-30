-- Prove2me | solution 1 for Formalism.IndefR.Eqv.rightInvGA_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:21:47.321146+00:00
-- url     : https://prove2.me/submissions/1682f445-d62a-4092-aad7-a23fa0540677

import Definitions.hex_bd.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_PeterssonNormOfUpLift
import Definitions.hex_fd.hex_f6.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_RightInv
import Theorems.hex_87.hex_c5.Thm_Formalism_IndefR_Eqv_rightInv_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Pointwise
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Eqv
theorem _root_.solution (V : HSp D) : RightInvGA V := by
  intro hM hC hU K μ 𝓕 h ψ hψ k
  have := hM
  have := hC
  have hH : μ.IsHaarMeasure := h.1.1
  have := hU μ hH
  exact rightInv_holds (GA D V) (GQ V) μ 𝓕 h.2 ψ hψ k
end Formalism.IndefR.Eqv
