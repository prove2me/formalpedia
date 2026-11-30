-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.incl_mon
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:27:41.747862+00:00
-- url     : https://prove2.me/submissions/bbaebcd6-377f-4340-bc83-1a652f84b03c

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
theorem _root_.solution {M M' : AddSubmonoid (Gam n d)} (h : M ≤ M') (g : Gam n d) (hg : g ∈ M) :
    incl h (mon K g hg) = mon K g (h hg) := by
  simp only [incl, mon, AddMonoidAlgebra.mapDomainAlgHom_apply]
  simp
  rfl
end GlobalTheory.CompanionTheory.SurjectionOntoH4
