-- Prove2me | solution 3 for GlobalTheory.ThA.TorusJac.conj_cont
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T09:07:38.171729+00:00
-- url     : https://prove2.me/submissions/8255d8eb-f1bf-45c9-8d5b-f819f12bbc3d

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_53.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LebesgueRootCoordinatesMapBesselTorusConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.TorusJac
variable {k r : ℕ}
theorem solution (a : B.Mat k r) : Continuous (conjM a : Mt k r → Mt k r) := by
  try intros
  first | fun_prop | continuity | measurability | simp | simp_all | aesop
