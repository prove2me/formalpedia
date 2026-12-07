-- Prove2me | solution 2 for GlobalTheory.SWQ.continuous_Bd_gen
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:00:18.86049+00:00
-- url     : https://prove2.me/submissions/e51aaa9d-f07c-4410-97a3-70e40d2646cf

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_8b.hex_82.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousBdGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.SWQ
theorem solution {F : Type} [Field F] {N : ℕ} (R : Type) [CommRing R] [Algebra F R]
    [TopologicalSpace R] [IsTopologicalRing R] (a : Fin N → F) (y : Fin N → R) :
    Continuous fun x => Bd R a x y := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
