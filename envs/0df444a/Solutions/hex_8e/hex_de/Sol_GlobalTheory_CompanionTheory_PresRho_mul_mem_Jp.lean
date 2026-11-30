-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PresRho.mul_mem_Jp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:39:30.679516+00:00
-- url     : https://prove2.me/submissions/ec52c7ba-620d-43eb-8252-7451e9af1656

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_c7.hex_b4.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_VermaCoordEqZeroOfMemNPlusU
import Definitions.hex_59.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqZeroOfMem
import Theorems.hex_42.hex_af.Thm_GlobalTheory_CompanionTheory_PresRho_vermaIdeal_le_Jp
import Theorems.hex_ea.hex_81.Thm_GlobalTheory_CompanionTheory_PresRho_sqSpan_le_Jp
import Theorems.hex_6f.hex_d1.Thm_GlobalTheory_CompanionTheory_PresRho_mul_mem_sqSpan
import Theorems.hex_45.hex_a3.Thm_GroundTheory_Automorphic_HarishChandra_mul_mem_vermaIdeal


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
open GroundTheory.Automorphic.HarishChandra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresRho
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.PresRho
theorem _root_.solution (v : U n) {x : U n} (hx : x ∈ Jp n) : v * x ∈ Jp n := by
  obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.1 hx
  rw [mul_add]
  exact Submodule.add_mem _ (vermaIdeal_le_Jp (mul_mem_vermaIdeal _ v hy))
    (sqSpan_le_Jp (mul_mem_sqSpan v hw))
end GlobalTheory.CompanionTheory.PresRho
