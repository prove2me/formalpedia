-- Prove2me | solution 1 for CrystallineSemistableComparison.B.main_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:04:31.398991+00:00
-- url     : https://prove2.me/submissions/65667a64-023a-497d-832a-4a8536c4329e

import Mathlib
import Definitions.hex_14.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDpOfCompOnGens
import Definitions.hex_51.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_PropsA
import Definitions.hex_bb.hex_32.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_PropsE
import Definitions.hex_e3.hex_9d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FGlue
import Definitions.hex_ce.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FGlob
import Definitions.hex_9e.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_ZariskiCocycleRefinement
import Definitions.hex_da.hex_89.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FLineUniv
import Definitions.hex_0f.hex_6d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FReesUp
import Definitions.hex_08.hex_c8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FReesDown
import Definitions.hex_96.hex_ac.Def_BuildAid_D2
import Definitions.hex_b6.hex_d2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubsingletonH
import Theorems.hex_fc.hex_06.Thm_CrystallineSemistableComparison_B_local_of
import Theorems.hex_d3.hex_92.Thm_CrystallineSemistableComparison_B_global_of
import Theorems.hex_6a.hex_79.Thm_CrystallineSemistableComparison_B_slow_zero
import Theorems.hex_d0.hex_72.Thm_CrystallineSemistableComparison_B_slow_id
import Theorems.hex_61.hex_14.Thm_CrystallineSemistableComparison_B_level_all
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id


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
open CategoryTheory DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.B
open PAlg CH
variable {l : ℕ} [Fact l.Prime]
namespace CrystallineSemistableComparison.B
theorem _root_.solution (hD : D.Out l) : Main l := fun d j =>
  (global_of (local_of hD) d j).imp fun N hN {_} _ F κ ε 𝒜 n =>
    ⟨fun k => (level_all F κ ε k n j N 0 slow_zero fun hn => hN F κ ε k n 0 slow_zero hn (Or.inr rfl) 𝒜).1,
      (level_all F κ ε false n j N id slow_id fun hn => hN F κ ε false n id slow_id hn (Or.inl rfl) 𝒜).2⟩
end CrystallineSemistableComparison.B
