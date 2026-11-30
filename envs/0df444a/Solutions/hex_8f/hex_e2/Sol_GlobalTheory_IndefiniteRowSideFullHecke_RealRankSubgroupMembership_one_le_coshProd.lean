-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.RealRankSubgroupMembership.one_le_coshProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:15:49.143132+00:00
-- url     : https://prove2.me/submissions/a622ae56-c881-4faa-8ecc-53863923211a

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_0f.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SingularValueFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.RealRankSubgroupMembership
open scoped TensorProduct NNReal Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling
variable {n : ℕ} (ε : Fin n → Bool)
namespace GlobalTheory.IndefiniteRowSideFullHecke.RealRankSubgroupMembership
theorem _root_.solution (X : Matrix (Fin n) (Fin n) ℂ) : 1 ≤ coshProd ε X :=
  Finset.prod_induction _ (fun r => 1 ≤ r) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
    fun _ _ => Real.one_le_cosh _
end GlobalTheory.IndefiniteRowSideFullHecke.RealRankSubgroupMembership
