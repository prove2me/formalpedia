-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.rho_of_strictMono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T00:13:37.592506+00:00
-- url     : https://prove2.me/submissions/8fa88ff7-b10e-4419-a68c-1fb32a11bb03

import Mathlib
import Definitions.hex_b3.hex_44.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ConsCompSuccAboveZero
import Definitions.hex_c3.hex_83.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Chains
import Theorems.hex_d7.hex_44.Thm_GroundTheory_Arith_SchemeCoh_bd_single
import Theorems.hex_30.hex_35.Thm_GroundTheory_Arith_SchemeCoh_lin_single
import Theorems.hex_76.hex_f4.Thm_GroundTheory_Arith_SchemeCoh_mem_ordFrom
import Theorems.hex_3f.hex_d5.Thm_GroundTheory_Arith_SchemeCoh_ocone_single_of_not_lt
import Theorems.hex_b5.hex_0f.Thm_GroundTheory_Arith_SchemeCoh_bd_ocone_add_ocone_bd
import Theorems.hex_2a.hex_92.Thm_GroundTheory_Arith_SchemeCoh_minIdx_of_strictMono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory
universe w
variable {ι : Type w}
variable [LinearOrder ι]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution : ∀ (n : ℕ) (i : Fin (n + 1) → ι), StrictMono i →
    rho n i = Finsupp.single i 1
  | 0, _, _ => rfl
  | n + 1, i, hi => by
    have h1 : lin (rho n) (bd n (Finsupp.single i 1)) = bd n (Finsupp.single i 1) := by
      rw [bd_single, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_zsmul, lin_single, one_smul,
        solution n _ (hi.comp (Fin.strictMono_succAbove k))]
    change ocone (minIdx i) (lin (rho n) (bd n (Finsupp.single i 1))) = _
    rw [h1, minIdx_of_strictMono hi]
    have key := bd_ocone_add_ocone_bd n (i 0) (c := Finsupp.single i 1)
      (Finsupp.single_mem_supported ℤ _ (mem_ordFrom.2 ⟨hi, le_rfl⟩))
    rw [ocone_single_of_not_lt (lt_irrefl _), map_zero, zero_add] at key
    exact key
end GroundTheory.Arith.SchemeCoh
