-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OneSurjC.prevB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:42:56.678172+00:00
-- url     : https://prove2.me/submissions/fcd58755-4376-4396-ae55-3f41de69049c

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
theorem _root_.solution {n : ℕ} (u : K.tot.X n) (w : ∀ p q, K.X p q) (hw : Pv K n w) (h : u.1 = K.D w) : u ∈ K.tot.B n := by
  cases n with
  | zero =>
    have h0 : w = 0 := by
      funext p q
      exact hw p q (by omega)
    rw [h0, map_zero] at h
    exact Subtype.ext h
  | succ m => exact ⟨⟨w, hw.mem⟩, Subtype.ext h.symm⟩
end GlobalTheory.CompanionTheory.OneSurjC
