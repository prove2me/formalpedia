-- Prove2me | solution 2 for BKAR.Forest.firstBoundarySupportContribution_eq_localBoundarySupportContribution_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:47:48.714484+00:00
-- url     : https://prove2.me/submissions/95e3a015-3c73-40fe-86d6-2790f3bd899f

import Definitions.hex_30.hex_3e.Def_BKAR_OrderedAssembly_AllBranches
import Definitions.hex_20.hex_d4.Def_BKAR_OrderedAssembly_AllBranchesRegrouping
set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem solution
    (choices : ActiveExtensionChoice V)
    (I : ForestIndex V) (ρ : (Edge V → ℝ) → ℝ) :
    firstBoundarySupportContribution choices I ρ =
      localBoundarySupportContribution choices (Forest.empty V) [] [] 1 I ρ := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
