-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.rho_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T00:08:04.815144+00:00
-- url     : https://prove2.me/submissions/44d20bc5-de45-4c9c-be6c-805f32809d8f

import Mathlib
import Definitions.hex_b3.hex_44.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ConsCompSuccAboveZero
import Definitions.hex_c3.hex_83.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Chains
import Theorems.hex_30.hex_35.Thm_GroundTheory_Arith_SchemeCoh_lin_single
import Theorems.hex_e1.hex_d9.Thm_GroundTheory_Arith_SchemeCoh_map_mem_supported
import Theorems.hex_6a.hex_4d.Thm_GroundTheory_Arith_SchemeCoh_mem_rangeIn
import Theorems.hex_b5.hex_66.Thm_GroundTheory_Arith_SchemeCoh_single_mem_rangeIn
import Theorems.hex_84.hex_89.Thm_GroundTheory_Arith_SchemeCoh_bd_mem_rangeIn
import Theorems.hex_3f.hex_70.Thm_GroundTheory_Arith_SchemeCoh_mem_ordIn
import Theorems.hex_1d.hex_45.Thm_GroundTheory_Arith_SchemeCoh_strictMono_of_fin_one
import Theorems.hex_22.hex_2b.Thm_GroundTheory_Arith_SchemeCoh_ocone_mem_ordIn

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
theorem _root_.solution : ∀ (n : ℕ) (i : Fin (n + 1) → ι),
    rho n i ∈ Finsupp.supported ℤ ℤ (ordIn (Set.range i))
  | 0, i => Finsupp.single_mem_supported ℤ _ (mem_ordIn.2 ⟨strictMono_of_fin_one _, subset_rfl⟩)
  | n + 1, i => by
    refine ocone_mem_ordIn i ?_
    refine map_mem_supported _ (fun j hj z => ?_) (bd_mem_rangeIn (single_mem_rangeIn i 1))
    rw [lin_single]
    exact Submodule.smul_mem _ z (Finsupp.supported_mono
      (fun k hk => mem_ordIn.2 ⟨(mem_ordIn.1 hk).1, (mem_ordIn.1 hk).2.trans (mem_rangeIn.1 hj)⟩)
      (solution n j))
end GroundTheory.Arith.SchemeCoh
