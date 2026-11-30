-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.mon_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:27:58.191075+00:00
-- url     : https://prove2.me/submissions/a4543cb3-9cd3-4d61-b02b-9c55a52d669b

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
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4
theorem _root_.solution {M : AddSubmonoid (Gam n d)} (g g' : Gam n d) (hg : g ∈ M) (hg' : g' ∈ M) :
    mon K g hg * mon K g' hg' = mon K (g + g') (M.add_mem hg hg') := by
  simp only [mon, AddMonoidAlgebra.single_mul_single, mul_one]
  rfl
end GlobalTheory.CompanionTheory.SurjectionOntoH4
