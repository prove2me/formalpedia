-- Prove2me | solution 1 for CrystallineSemistableComparison.D.graded_naturality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T17:44:42.445855+00:00
-- url     : https://prove2.me/submissions/e45b1bed-e33e-4db9-b5d1-fc6b0c17840d

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_1f.hex_2b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SmulMemFiltrationGraded
import Theorems.hex_7e.hex_fc.Thm_CrystallineSemistableComparison_D_grF_apply
import Theorems.hex_19.hex_7c.Thm_CrystallineSemistableComparison_D_un_map
import Theorems.hex_2f.hex_18.Thm_CrystallineSemistableComparison_D_nat_mem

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
open CategoryTheory TensorProduct GroundTheory.PAdicHodge CrystallineSemistableComparison.CH
open CrystallineSemistableComparison CrystallineSemistableComparison.D
open PAlg
variable {l : ℕ} [Fact l.Prime]
namespace CrystallineSemistableComparison.D
theorem _root_.solution (h : RGr l) {A B : PAlg l} (f : A ⟶ B) (n r : ℕ) (z : (FilF l n r).obj A) (x : A.W)
    (hx : fv z - A.toAcr n x * A.dxi n r ∈ A.Fil n (r + 1)) :
    grF h B n r (((FilF l n r).map f).hom z) = ((UnF l n).map f).hom (grF h A n r z) := by
  rw [grF_apply h B _ _ (nat_mem f n r z x hx), grF_apply h A z x hx]
  exact (un_map f n x).symm
end CrystallineSemistableComparison.D
