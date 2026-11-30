-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.EisT.slash_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:07:48.245044+00:00
-- url     : https://prove2.me/submissions/9dd3999c-a995-4a21-a2f8-b65ab26502a4

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_f0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit
import Definitions.hex_56.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitModularFormStatement
import Definitions.hex_25.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoSlashValueAtInfty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane Filter Topology
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.EisT
open Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped Pointwise
namespace GlobalTheory.HeckeFamilyMatrices.EisT
theorem _root_.solution (N l : ℕ) (k : ℤ) (f : ModularForm (Lev N l) k) (u : SL(2, ℤ)) (hu : u ∈ Lev N l) :
    (⇑f) ∣[k] u = ⇑f := by
  have : ((u : GL (Fin 2) ℝ)) ∈ (Lev N l : Subgroup (GL (Fin 2) ℝ)) := Subgroup.mem_map_of_mem _ hu
  exact SlashInvariantFormClass.slash_action_eq f _ this
end GlobalTheory.HeckeFamilyMatrices.EisT
