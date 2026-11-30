-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.ThetaOne.mon_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:54:25.609188+00:00
-- url     : https://prove2.me/submissions/f9b74b9f-f004-41b0-9383-73ba2ef7ccad

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_e3.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ToConeSurjective
import Definitions.hex_78.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartSingletonBaseChange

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.ThetaOne
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.ThetaOne
theorem _root_.solution {K : Type} [Field K] {n d : ℕ} {M : AddSubmonoid (Gam n d)} {g : Gam n d} (hg : g ∈ M) (h : g = 0) :
    mon K g hg = 1 := by
  subst h
  rfl
end GlobalTheory.CompanionTheory.SurjectionOntoH4.ThetaOne
