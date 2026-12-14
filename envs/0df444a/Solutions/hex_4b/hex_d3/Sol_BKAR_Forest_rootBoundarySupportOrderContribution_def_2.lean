-- Prove2me | solution 2 for BKAR.Forest.rootBoundarySupportOrderContribution_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:43:12.287842+00:00
-- url     : https://prove2.me/submissions/141784fd-ae39-4469-991d-6c39c1e99885

import Mathlib
import Definitions.hex_19.hex_4d.Def_BKAR_OrderedAssembly_AllBranchesTelescoping
import Definitions.hex_70.hex_da.Def_BKAR_OrderedAssembly_AllBranchesFibers
set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
set_option maxHeartbeats 120000
theorem solution
    (choices : ActiveExtensionChoice V)
    (ρ : (Edge V → ℝ) → ℝ)
    (I : ForestIndex V) (order : List (Edge V)) :
    rootBoundarySupportOrderContribution choices ρ I order =
      (if I.edges = ∅ ∧ order = [] then ρ zeroConfig else 0) +
        boundarySupportOrderTreeFiber choices (Forest.empty V) [] [] 1
          I order ρ := by
  try intros
  first | rfl | trivial | assumption | simp | (ext; simp) | ring | omega | norm_num | simp_all
