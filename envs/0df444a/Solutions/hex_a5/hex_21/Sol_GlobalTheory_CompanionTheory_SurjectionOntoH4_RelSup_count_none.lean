-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup.count_none
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:51:34.371798+00:00
-- url     : https://prove2.me/submissions/2d7b9651-77c0-4ace-a1f8-13a77f58706a

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_24.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegMul
import Definitions.hex_83.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialMemExceptionalIdeal
import Definitions.hex_fa.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialFormInRelativeImage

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
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.LaurentD
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup
variable {K : Type} [Field K] {n d : ℕ}
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup
theorem _root_.solution {a : ℕ} {f : Fin a → E n d} {e : E n d} (h : ∀ i, f i ≠ e) :
    ∑ i, (if f i = e then (1 : ℤ) else 0) = 0 := by
  simp [h]
end GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSup
