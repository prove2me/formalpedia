-- Prove2me | solution 1 for P2M_LateralTheory_DivDb_CycleCount__CycleCount_of_731ad4e3fc14
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:59:59.750076+00:00
-- url     : https://prove2.me/submissions/24cfca12-1d11-4c78-b834-a763ace7859c

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_8c.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PowEig
import Definitions.hex_ed.hex_b1.Def_Development_EtaleCohomology_DivisorCycles_CycleCount2
import Theorems.hex_64.hex_66.Thm_P2M_LateralTheory_DivDb_CycleCount__eig_root_074c90e224d8
import Theorems.hex_1c.hex_c7.Thm_P2M_LateralTheory_DivDb_CycleCount__eigs_ebfec3bda312
import Theorems.hex_44.hex_0f.Thm_P2M_LateralTheory_DivDb_CycleCount__fixed_scalar_d8eb13c5693e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.CycleCount₂
open LateralTheory.DivDb
variable {C : Type} [Field C] {N : ℕ}
namespace LateralTheory.DivDb.CycleCount₂
theorem _root_.solution : CycleCount := by
  intro C _ _ _ N n p y π hS hy hπ hdeg hD
  obtain ⟨f, hf, hfe⟩ := eigs p y π hS hy hπ hD
  refine ⟨⟨f, hf, fun i => ?_⟩, fun i hi => fixed_scalar p y π hS hπ hdeg hD f hf hfe i hi⟩
  obtain ⟨w, hw0, hwe, -⟩ := hfe i
  exact eig_root y _ w hw0 hwe
end LateralTheory.DivDb.CycleCount₂
