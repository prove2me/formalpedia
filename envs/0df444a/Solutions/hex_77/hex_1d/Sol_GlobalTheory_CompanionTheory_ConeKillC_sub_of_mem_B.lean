-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeKillC.sub_of_mem_B
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:24:03.864679+00:00
-- url     : https://prove2.me/submissions/90a63266-c91f-4dff-930e-4db65dd7243d

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBOfSub
import Theorems.hex_2e.hex_e7.Thm_GlobalTheory_CompanionTheory_ConeKillC_cls_surj
import Theorems.hex_d3.hex_20.Thm_GlobalTheory_CompanionTheory_ConeKillC_cls_eq_zero
import Theorems.hex_33.hex_d8.Thm_CrystallineSemistableComparison_CechClassBoundaries_cls_eq_zero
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
theorem _root_.solution {n : ℕ} (h : ∀ x, K.d n x = 0 → x ∈ K.B n) : Subsingleton (K.H n) := by
  refine ⟨fun c c' => ?_⟩
  obtain ⟨x, hx, rfl⟩ := cls_surj K n c
  obtain ⟨y, hy, rfl⟩ := cls_surj K n c'
  rw [(cls_eq_zero K x hx).2 (h x hx), (cls_eq_zero K y hy).2 (h y hy)]
end GlobalTheory.CompanionTheory.ConeKillC
