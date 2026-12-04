-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OneSurjC.piB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:40:32.152145+00:00
-- url     : https://prove2.me/submissions/cfcb73b0-5ebf-4708-8db0-a34766a3b5f3

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SglMem
import Theorems.hex_bb.hex_8d.Thm_GlobalTheory_CompanionTheory_OneSurjC_Pv_zero
import Theorems.hex_4b.hex_60.Thm_GlobalTheory_CompanionTheory_OneSurjC_Vn_zero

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
variable {ι : Type} [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.OneSurjC
theorem _root_.solution (A : Sy.{w} R ι) (p s : ℕ) (y : (colK A p).X s) : y ∈ (colK A p).B s ↔ ∀ i, y i ∈ (A.K (ent i)).B s := by
  cases s with
  | zero =>
    constructor
    · intro h i
      have h0 : y = 0 := h
      rw [h0]
      exact Submodule.zero_mem _
    · intro h
      exact funext h
  | succ s =>
    constructor
    · rintro ⟨u, rfl⟩ i
      exact ⟨u i, rfl⟩
    · intro h
      choose u hu using h
      exact ⟨u, funext hu⟩
end GlobalTheory.CompanionTheory.OneSurjC
