-- Prove2me | solution 3 for BKAR.Forest.firstBoundarySupportContribution_eq_localBoundarySupportContribution_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:09:34.007053+00:00
-- url     : https://prove2.me/submissions/8e4e10b9-e15f-41ad-9baa-3a9aab2d39c6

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold firstBoundarySupportContribution; try unfold choices; try unfold localBoundarySupportContribution; first | rfl | simp_all | ring | omega | grind | aesop)
