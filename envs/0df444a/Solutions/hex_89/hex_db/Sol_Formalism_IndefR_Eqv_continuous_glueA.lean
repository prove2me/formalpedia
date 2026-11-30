-- Prove2me | solution 1 for Formalism.IndefR.Eqv.continuous_glueA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:23:06.867857+00:00
-- url     : https://prove2.me/submissions/2e5b2ab8-2ed7-4e1e-8d32-abacaa7d6c6f

import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Theorems.hex_13.hex_f3.Thm_Formalism_IndefR_Eqv_glueA_eq_homeo
import Theorems.hex_9b.hex_ff.Thm_Formalism_IndefR_Eqv_continuous_repr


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
namespace Formalism.IndefR.Eqv
theorem _root_.solution (z : Af D.host.F ⊗[D.host.F] D.host.E) : Continuous fun y => glueA D y z := by
  have e : (fun y => glueA D y z) = fun y => (G5.tensCoordH (basE D) (AF D.host.F)).symm
      (fun k => pairA D.host.F ((basA D).repr y k) ((basAf D).repr z k)) := funext fun y => glueA_eq_homeo D y z
  rw [e]
  have hp : Continuous fun p : Ainf D.host.F × Af D.host.F => pairA D.host.F p.1 p.2 := continuous_id
  exact (G5.tensCoordH (basE D) (AF D.host.F)).symm.continuous.comp
    (continuous_pi fun k => hp.comp ((continuous_repr D k).prodMk continuous_const))
end Formalism.IndefR.Eqv
