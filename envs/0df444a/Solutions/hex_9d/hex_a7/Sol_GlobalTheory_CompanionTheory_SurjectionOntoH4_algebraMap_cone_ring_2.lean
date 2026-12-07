-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.SurjectionOntoH4.algebraMap_cone_ring
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:09:34.599823+00:00
-- url     : https://prove2.me/submissions/665781f7-fe5c-4e53-bdf9-df14b76e12ec

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_92.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CombinatorialCechAcyclic
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4
open CrystallineSemistableComparison.Onto
variable (n d : ℕ)
variable {n d}
variable (K : Type) [Field K]
variable {K}
theorem solution (S : Finset (Fin d)) (b : Bp K n d) : algebraMap (Bp K n d) (R0 K n d S) b = poly n K S b := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
