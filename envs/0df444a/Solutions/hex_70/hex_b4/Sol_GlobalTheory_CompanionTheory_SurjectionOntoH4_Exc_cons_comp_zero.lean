-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.Exc.cons_comp_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:49:23.908222+00:00
-- url     : https://prove2.me/submissions/d9e0e469-dcd9-49e5-9c9d-410674b4c739

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_d0.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsetSystemInjectiveExtension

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.Exc
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
variable {ι : Type}
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.Exc
theorem _root_.solution {n : ℕ} (a : ι) (i : Fin (n + 1) → ι) :
    (Fin.cons a i : Fin (n + 2) → ι) ∘ (0 : Fin (n + 2)).succAbove = i := by
  funext k
  simp [Fin.succAbove_zero]
end GlobalTheory.CompanionTheory.SurjectionOntoH4.Exc
