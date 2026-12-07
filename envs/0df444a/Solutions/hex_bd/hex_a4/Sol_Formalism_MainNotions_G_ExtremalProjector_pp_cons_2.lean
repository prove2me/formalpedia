-- Prove2me | solution 2 for Formalism.MainNotions.G.ExtremalProjector.pp_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:47:50.241593+00:00
-- url     : https://prove2.me/submissions/89ba052d-cbea-4760-9b39-94685e46023c

import Definitions.hex_77.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestPair
import Definitions.hex_69.hex_45.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RaisingKillOfInterface
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
theorem solution (E : GLOps n K V) (mu : Fin n → ℤ) (ab : Fin n × Fin n) (l : List (Fin n × Fin n)) (T : ℕ) (x : V) :
    pp E mu (ab :: l) T x = ppFac E mu ab.1 ab.2 T (pp E mu l T x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
