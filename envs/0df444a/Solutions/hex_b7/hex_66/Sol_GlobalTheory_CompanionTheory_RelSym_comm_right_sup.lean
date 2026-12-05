-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RelSym.comm_right_sup
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:18:10.08328+00:00
-- url     : https://prove2.me/submissions/79795610-092e-411a-aaa7-c9c9f4b496a4

import Mathlib
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_5c.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_WildPro
import Definitions.hex_fd.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationSymmetry
import Theorems.hex_4e.hex_74.Thm_GlobalTheory_CompanionTheory_RelSym_commutator_le_of_map
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RelSym
variable {G : Type*} [Group G]
theorem solution {N : Subgroup G} [N.Normal] {A X Y : Subgroup G} (hX : ⁅A, X⁆ ≤ N)
    (hY : ⁅A, Y⁆ ≤ N) : ⁅A, X ⊔ Y⁆ ≤ N := by
  rw [commutator_le_of_map] at hX hY ⊢
  rw [Subgroup.map_sup]
  exact Subgroup.le_centralizer_iff.mp
    (sup_le (Subgroup.le_centralizer_iff.mp hX) (Subgroup.le_centralizer_iff.mp hY))
