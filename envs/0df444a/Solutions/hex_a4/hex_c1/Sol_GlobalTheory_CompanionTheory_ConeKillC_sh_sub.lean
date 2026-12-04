-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeKillC.sh_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:14:14.687471+00:00
-- url     : https://prove2.me/submissions/4bf48301-8039-456b-bb43-8d56c9f1c215

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBOfSub
import Theorems.hex_40.hex_79.Thm_GlobalTheory_CompanionTheory_ConeKillC_mem_B_of_sub
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_CompanionTheory_ConeKillC_sub_of_mem_B
import Theorems.hex_8b.hex_16.Thm_GlobalTheory_CompanionTheory_ConeKillC_sh_mem_B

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
set_option linter.unusedVariables false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeKillC
universe w
variable {R : Type} [CommRing R]
variable {A A' : Cx.{w} R}
namespace GlobalTheory.CompanionTheory.ConeKillC
theorem _root_.solution {n : ℕ} (h : ∀ m, m + 1 = n → Subsingleton (A.H m)) : Subsingleton ((sh A).H n) := by
  cases n with
  | zero =>
    refine sub_of_mem_B fun x _ => ?_
    have e : x = 0 := Subsingleton.elim (α := PUnit.{w + 1}) _ _
    rw [e]
    exact Submodule.zero_mem _
  | succ m =>
    refine sub_of_mem_B fun x hx => ?_
    exact sh_mem_B _ (mem_B_of_sub (h m rfl) _ (sh_cocycle x hx))
end GlobalTheory.CompanionTheory.ConeKillC
