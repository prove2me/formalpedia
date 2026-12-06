-- Prove2me | solution 1 for CrystallineSemistableComparison.B.level_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:45:54.449463+00:00
-- url     : https://prove2.me/submissions/d69cda1c-59ff-443f-972b-6d5467444db2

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
import Theorems.hex_46.hex_c3.Thm_CrystallineSemistableComparison_B_subsingleton_H
import Theorems.hex_c5.hex_a2.Thm_CrystallineSemistableComparison_B_acr_zero
import Theorems.hex_60.hex_33.Thm_CrystallineSemistableComparison_B_upTo_zero
import Theorems.hex_da.hex_2e.Thm_CrystallineSemistableComparison_B_om_zero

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
theorem _root_.solution {O : Type} [CommRing O] (F : Fn O) (κ : O →+* OC l) (k : Bool) (j : ℕ) (s : Acris l)
    (S : Submodule (Acris l) (Hc F κ k 0 j)) : UpTo s (β F κ k 0 j) ∧ ∀ y, ∃ x ∈ S, β F κ k 0 j x = s • y :=
  upTo_zero (om_zero (Lc F κ k 0) ((base l).cris 0) (acr_zero (base l)) j)
    (subsingleton_H (modF (AcrEl (F.pt κ) 0)) (fun T => acr_zero T.1.obj) j) (β F κ k 0 j) s S
end CrystallineSemistableComparison.B
