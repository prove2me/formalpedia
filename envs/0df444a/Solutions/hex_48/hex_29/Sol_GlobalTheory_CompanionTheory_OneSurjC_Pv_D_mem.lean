-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OneSurjC.Pv.D_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:01:01.855225+00:00
-- url     : https://prove2.me/submissions/ffb6b50b-f4db-4f27-84c2-1882950114da

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SglMem
import Theorems.hex_bb.hex_8d.Thm_GlobalTheory_CompanionTheory_OneSurjC_Pv_zero
import Theorems.hex_4b.hex_60.Thm_GlobalTheory_CompanionTheory_OneSurjC_Vn_zero
import Theorems.hex_5f.hex_53.Thm_GlobalTheory_CompanionTheory_OneSurjC_Pv_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OneSurjC
universe w w'
variable {R : Type} [CommRing R]
variable {K : DCx.{w} R}
namespace GlobalTheory.CompanionTheory.OneSurjC
namespace Pv
theorem _root_.solution {n : ℕ} {x : ∀ p q, K.X p q} (h : Pv K n x) : K.D x ∈ K.T n := by
  cases n with
  | zero =>
    have : x = 0 := by
      funext p q
      exact h p q (by omega)
    rw [this, map_zero]
    exact Submodule.zero_mem _
  | succ m => exact K.D_mem m x h.mem
end Pv
end GlobalTheory.CompanionTheory.OneSurjC
