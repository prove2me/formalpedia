-- Prove2me | solution 2 for GlobalTheory.ThA.TorusJac.aT_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:42:40.241317+00:00
-- url     : https://prove2.me/submissions/2253d0df-8a09-43d1-ad84-07bef692cdfc

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_53.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LebesgueRootCoordinatesMapBesselTorusConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.TorusJac
variable {k r : ℕ}
theorem solution (α : ℂ) : aT k r α = Matrix.diagonal (dT k r α) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
