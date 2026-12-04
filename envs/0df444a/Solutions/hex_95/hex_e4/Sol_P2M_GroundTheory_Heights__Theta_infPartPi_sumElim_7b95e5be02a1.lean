-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_infPartPi_sumElim_7b95e5be02a1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:21:58.514438+00:00
-- url     : https://prove2.me/submissions/ffa6f515-a1cb-4e56-8070-790f7e9a85d6

import Mathlib
import Definitions.hex_59.hex_16.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierTheta
import Definitions.hex_89.hex_18.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourier
import Definitions.hex_5e.hex_83.Def_GroundTheory_HeightsAndTheta_Theta_Weil_PartialFourierCoordinates

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix NumberField NumberField.mixedEmbedding MeasureTheory
  TensorProduct Module
open scoped NumberField.AdeleRing SchwartzMap
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
namespace GroundTheory.Heights₂.Theta
theorem _root_.solution (a : ι → 𝔸[K]) (x : κ → 𝔸[K]) :
    infPartPi (Sum.elim a x : (ι ⊕ κ) → 𝔸[K]) = Sum.elim (infPartPi a) (infPartPi x) := by
  funext s
  cases s <;> rfl
end GroundTheory.Heights₂.Theta
