-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.ThetaLoc.neg_cE_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:54:37.079128+00:00
-- url     : https://prove2.me/submissions/1afe5211-c19f-4be8-83f1-ceb79e37a876

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_3b.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMulPowEqIncl
import Definitions.hex_a9.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartExtendBaseChange
import Theorems.hex_82.hex_7f.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_ratE_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.ThetaLoc
variable {K : Type} [Field K] {n d : ℕ}
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.ThetaLoc
theorem _root_.solution {S : Finset (Fin d)} (k : Fin d) : -cE S k ∈ (cone S : AddSubmonoid (Gam n d)) := by
  have e : -cE S k = ∑ j ∈ S, (ratE j k : Gam n d) := by
    simp [cE, ratE, ← Finset.sum_neg_distrib]
  rw [e]
  exact sum_mem fun j hj => ratE_mem hj k
end GlobalTheory.CompanionTheory.SurjectionOntoH4.ThetaLoc
