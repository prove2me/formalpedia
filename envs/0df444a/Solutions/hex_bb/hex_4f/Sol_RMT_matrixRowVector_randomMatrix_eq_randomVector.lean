-- Prove2me | solution 1 for RMT.matrixRowVector_randomMatrix_eq_randomVector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:53:41.82874+00:00
-- url     : https://prove2.me/submissions/1fc2d156-a1a8-49a8-b07b-a3c9a128fd1e

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {m n : ℕ}
    (A : Fin m → Fin n → Ω → ℝ) (ω : Ω) (i : Fin m) :
    matrixRowVector (randomMatrix A ω) i =
      HansonWright.randomVector (fun j => A i j) ω := by
  rfl
end RMT
