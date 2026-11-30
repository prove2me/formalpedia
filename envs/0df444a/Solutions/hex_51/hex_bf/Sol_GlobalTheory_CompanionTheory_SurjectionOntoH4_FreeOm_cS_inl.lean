-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.FreeOm.cS_inl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:58:52.673154+00:00
-- url     : https://prove2.me/submissions/06e1e4e4-383b-447c-980d-13f57ff60f9d

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_3b.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMulPowEqIncl
import Definitions.hex_4d.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolyEqPolyEquiv
import Definitions.hex_e3.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ToConeSurjective
import Definitions.hex_0f.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KaehlerFreeConeRing
import Theorems.hex_de.hex_a2.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_FreeOm_ratE_inl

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.FreeOm
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
variable {K : Type} [Field K] {n d : ℕ}
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.FreeOm
theorem _root_.solution (k : Fin d) (S : Finset (Fin d)) (l : Fin n) : (cS k S : Gam n d) (Sum.inl l) = 0 := by
  simp [cS, Finset.sum_apply, ratE_inl]
end GlobalTheory.CompanionTheory.SurjectionOntoH4.FreeOm
