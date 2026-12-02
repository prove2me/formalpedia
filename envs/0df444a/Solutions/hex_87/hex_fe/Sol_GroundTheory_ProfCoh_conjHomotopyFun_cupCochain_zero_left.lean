-- Prove2me | solution 1 for GroundTheory.ProfCoh.conjHomotopyFun_cupCochain_zero_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T15:54:33.967488+00:00
-- url     : https://prove2.me/submissions/59f55d8f-a22d-4876-bac0-b572da7e45ac

import Mathlib
import Definitions.hex_f4.hex_6e.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_ConjHomotopy
import Definitions.hex_fc.hex_6c.Def_GroundTheory_TateCohomology_CupCochains
import Definitions.hex_dd.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConjHomotopyFunCupCochainZeroRight
import Theorems.hex_fc.hex_c7.Thm_GroundTheory_ProfCoh_cupCochain_seqTuple
import Theorems.hex_bc.hex_0b.Thm_GroundTheory_ProfCoh_cupCochain_seqTuple_prismSeq_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory TensorProduct Finset GroundTheory.GroupCoh
universe u
variable {k Γ : Type u} [CommRing k] [Group Γ] {A B : Rep.{u} k Γ}
namespace GroundTheory.ProfCoh
theorem _root_.solution (g : Γ) {s m : ℕ} (h : 0 + (s + 1) = m + 1)
    (F : (Fin 0 → Γ) → A) (E : (Fin (s + 1) → Γ) → B) :
    conjHomotopyFun (A ⊗ B) g m (cupCochain h F E) =
      cupCochain (show 0 + s = m by omega) F (conjHomotopyFun B g s E) := by
  obtain rfl : m = s := by omega
  funext γ
  rw [← seqTuple_tupleSeq γ]
  set Y := tupleSeq γ
  rw [conjHomotopyFun_seqTuple, cupCochain_seqTuple, conjHomotopyFun_seqTuple, map_sum, tmul_sum]
  refine sum_congr rfl fun j _ => ?_
  have e := cupCochain_seqTuple_prismSeq_add g h F E Y j
  rw [zero_add] at e
  rw [e, map_smul, tmul_smul]
end GroundTheory.ProfCoh
