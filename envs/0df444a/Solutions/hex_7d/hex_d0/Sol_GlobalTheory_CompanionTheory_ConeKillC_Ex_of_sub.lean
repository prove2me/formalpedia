-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeKillC.Ex_of_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T13:23:43.834006+00:00
-- url     : https://prove2.me/submissions/dde6a59e-5626-4d51-bafb-7cf2761d9144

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
variable {ι : Type} [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.ConeKillC
theorem _root_.solution (P : PM.{w} R ι) (h : ∀ S, Subsingleton (P.M S)) : P.Ex := by
  have h2 : ∀ n, Subsingleton (P.cech.cx.X n) := fun n =>
    show Subsingleton (∀ i : Fin (n + 1) → ι, P.M (ent i)) from inferInstance
  have h3 := h ∅
  exact ⟨fun x => (h2 _).elim _ _, fun x _ => Subsingleton.elim _ _, fun y _ => ⟨0, (h2 _).elim _ _⟩,
    fun n y _ => ⟨0, (h2 _).elim _ _⟩⟩
end GlobalTheory.CompanionTheory.ConeKillC
