-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeKillC.cone_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:14:00.738646+00:00
-- url     : https://prove2.me/submissions/6a24b291-c5f6-44ee-9fe7-bb799b3b6b98

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBOfSub
import Theorems.hex_40.hex_79.Thm_GlobalTheory_CompanionTheory_ConeKillC_mem_B_of_sub
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_CompanionTheory_ConeKillC_sub_of_mem_B
import Theorems.hex_20.hex_ae.Thm_CrystallineSemistableComparison_B_ClD_e1
import Theorems.hex_da.hex_fc.Thm_CrystallineSemistableComparison_B_ClD_e2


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
theorem _root_.solution (t : AD K L) (u : NH t) (j : ℕ) (hL : Subsingleton (L.H j)) (hK : Subsingleton (K.H j)) :
    Subsingleton ((cone t).H j) := by
  refine sub_of_mem_B fun z hz => ?_
  obtain ⟨b, x⟩ := z
  have h1 : L.d j b + t.r j x = 0 := congrArg Prod.fst hz
  have h2 : K.d j x = 0 := congrArg Prod.snd hz
  have h3 : L.d j (b + u.h j x) = 0 := by
    have := u.eq j x
    rw [h2, map_zero, sub_zero] at this
    rw [map_add, this, h1]
  have m1 := mem_B_of_sub hL _ h3
  have m2 := mem_B_of_sub hK _ h2
  cases j with
  | zero =>
    have e2 : x = 0 := m2
    subst e2
    have e1 : b + u.h 0 0 = 0 := m1
    rw [map_zero, add_zero] at e1
    subst e1
    exact Submodule.zero_mem _
  | succ j =>
    obtain ⟨c, hc⟩ := m1
    obtain ⟨y, rfl⟩ := m2
    refine ⟨(c - u.h j y, y), ?_⟩
    refine Prod.ext ?_ rfl
    change L.d j (c - u.h j y) + t.r j y = b
    rw [← u.eq j y, map_sub, hc]
    abel
end GlobalTheory.CompanionTheory.ConeKillC
