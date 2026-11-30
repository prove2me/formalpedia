-- Prove2me | solution 1 for Formalism.IndefR.Eqv.continuous_atH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:54:22.603294+00:00
-- url     : https://prove2.me/submissions/dd726914-1b50-49a1-93f4-2d63c65e11b4

import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Theorems.hex_41.hex_dd.Thm_Formalism_IndefR_Eqv_continuous_atM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta NumberField Matrix
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
open Classical
variable (D : D7)
variable (V : HSp D)
namespace Formalism.IndefR.Eqv
theorem _root_.solution (τ : D.what₂.Tau) :
    Continuous fun u : {g : Matrix (Fin V.rank) (Fin V.rank) ℂ // gᴴ * gramAt D V τ * g = gramAt D V τ} =>
      atH D V τ u.1 u.2 := by
  refine continuous_induced_rng.2 ?_
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact (continuous_atM D V τ).comp continuous_subtype_val
  · have hi : Continuous fun g : Matrix (Fin V.rank) (Fin V.rank) ℂ => ginv D V τ g :=
      (continuous_const.matrix_mul continuous_id.matrix_conjTranspose).matrix_mul continuous_const
    exact (continuous_atM D V τ).comp (hi.comp continuous_subtype_val)
end Formalism.IndefR.Eqv
