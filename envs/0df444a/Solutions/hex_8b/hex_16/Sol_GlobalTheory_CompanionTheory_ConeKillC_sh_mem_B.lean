-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeKillC.sh_mem_B
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:24:19.636147+00:00
-- url     : https://prove2.me/submissions/59fb4f1e-1581-4b40-9d1d-765145e165d2

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBOfSub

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
theorem _root_.solution {n : ℕ} (x : A.X n) (h : x ∈ A.B n) : (show (sh A).X (n + 1) from x) ∈ (sh A).B (n + 1) := by
  cases n with
  | zero =>
    have e : x = 0 := h
    subst e
    exact Submodule.zero_mem _
  | succ n =>
    obtain ⟨y, rfl⟩ := h
    refine ⟨(-y : A.X n), ?_⟩
    change -(A.d n (-y)) = A.d n y
    rw [map_neg, neg_neg]
end GlobalTheory.CompanionTheory.ConeKillC
