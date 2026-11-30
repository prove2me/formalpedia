-- Prove2me | solution 1 for GlobalTheory.T.block_sum_semisimple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:21:33.023527+00:00
-- url     : https://prove2.me/submissions/29a16c09-45ce-4ebe-9a75-751a203c26ef

import Mathlib
import Definitions.hex_d0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockSumSemisimple
import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_cf.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SemisimplificationConstituents
import Definitions.hex_fc.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockSumSemisimpleStatement
import Theorems.hex_b4.hex_98.Thm_GlobalTheory_isSS_blockSum_of_isIrred


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k Γ : Type} [Field k] [Group Γ] {r t : ℕ} (ρ : Γ →* Matrix (Fin r) (Fin r) k) (χ : Fin t → (Γ →* kˣ)), GlobalTheory.IndefiniteRowSideFullHecke.SemisimplificationConstituents.IsIrred (matRep ρ) → IsSS (GlobalTheory.IndefiniteRowSideFullHecke.SemisimplificationConstituents.blockSum ρ χ) := by
  first | exact @GlobalTheory.isSS_blockSum_of_isIrred | exact GlobalTheory.isSS_blockSum_of_isIrred | (intros; apply GlobalTheory.isSS_blockSum_of_isIrred <;> assumption)
end _root_.GlobalTheory.T
