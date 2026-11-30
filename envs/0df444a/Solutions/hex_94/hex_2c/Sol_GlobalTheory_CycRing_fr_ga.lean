-- Prove2me | solution 1 for GlobalTheory.CycRing.fr_ga
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:29:21.462813+00:00
-- url     : https://prove2.me/submissions/ff14f3b8-f243-4516-894b-e7f58229fc77

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Definitions.hex_38.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsPrimitiveRootSubIsUnitOfDvdSubOne
import Definitions.hex_f4.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomic
import Theorems.hex_55.hex_50.Thm_GlobalTheory_CycRing_sb_sb
import Theorems.hex_3a.hex_f7.Thm_P2M_GlobalTheory_CycRing_hom_opp__ef9ee486b155
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_CycRing_fr_X
import Theorems.hex_0c.hex_7e.Thm_GlobalTheory_CycRing_ga_X
import Theorems.hex_d0.hex_99.Thm_GlobalTheory_PsiShiftProof_opp_nat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CycRing
open scoped LaurentSeries PowerSeries
open PowerSeries GlobalTheory.PhiGam GlobalTheory.PhiGam.Inh GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters GlobalTheory.PsiLemmaCompare GlobalTheory.PsiShiftProof
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l]
namespace GlobalTheory.CycRing
theorem _root_.solution (a : k⟦X⟧) : fr k l (ga k l a) = ga k l (fr k l a) := by
  refine sb_sb ?_ a
  change fr k l _ = ga k l _
  rw [← frob_eq, ← opp_nat, ← opp_nat, map_sub, map_sub, hom_opp' _ _ fr_X, hom_opp' _ _ ga_X, map_one, map_one,
    mul_comm]
end GlobalTheory.CycRing
