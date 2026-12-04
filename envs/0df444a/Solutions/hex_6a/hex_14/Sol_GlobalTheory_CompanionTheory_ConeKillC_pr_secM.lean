-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeKillC.pr_secM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:14:04.225231+00:00
-- url     : https://prove2.me/submissions/599c6e45-3269-4291-92ad-52e06993140d

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBOfSub
import Theorems.hex_2e.hex_e7.Thm_GlobalTheory_CompanionTheory_ConeKillC_cls_surj
import Theorems.hex_79.hex_de.Thm_GlobalTheory_CompanionTheory_ConeKillC_pr_inc
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj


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
variable {K L : Cx.{w} R}
namespace GlobalTheory.CompanionTheory.ConeKillC
theorem _root_.solution (t : AD K L) (u : NH t) (c : ℕ) (l : K.H c →ₗ[R] L.H c) (y : K.H c) :
    (pr t).mapH c (secM t u c l y) = y := by
  obtain ⟨x, hx, rfl⟩ := cls_surj K c y
  change (pr t).mapH c ((sec u).mapH c (K.cls x hx) + (inc t).mapH c (l (K.cls x hx))) = _
  rw [map_add, pr_inc, add_zero]
  rfl
end GlobalTheory.CompanionTheory.ConeKillC
