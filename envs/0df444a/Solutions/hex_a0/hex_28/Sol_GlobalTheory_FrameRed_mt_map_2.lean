-- Prove2me | solution 2 for GlobalTheory.FrameRed.mt_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:10:47.549968+00:00
-- url     : https://prove2.me/submissions/186ac679-d61c-4a54-aec8-23e7d0e8a38d

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_5b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameMatrixMovedHomIntegralReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FrameRed
variable {D : D7}
theorem solution (V : HSp D) (g : GA D V) :
    (Formalism.L2.Theta.mt V g).map (toEAf D) = (finE V g).val := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
