-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.res_toR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:31:50.360317+00:00
-- url     : https://prove2.me/submissions/d6744b09-4421-49c7-9bde-20b6ead12091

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
variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A] {n d : ℕ} (C : ChartRings K A n d)
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4
theorem _root_.solution {S T : Finset (Fin d)} (h : S ⊆ T) (c : A) : C.res h (toR C S c) = toR C T c := by
  simp [toR, C.res_comp]
end GlobalTheory.CompanionTheory.SurjectionOntoH4
