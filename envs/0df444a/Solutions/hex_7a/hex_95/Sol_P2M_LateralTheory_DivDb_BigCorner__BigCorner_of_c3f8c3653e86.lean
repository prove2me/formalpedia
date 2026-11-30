-- Prove2me | solution 1 for P2M_LateralTheory_DivDb_BigCorner__BigCorner_of_c3f8c3653e86
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:59:20.542126+00:00
-- url     : https://prove2.me/submissions/cc0591c1-cfa0-4f20-ba46-ffe86891e282

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_b0.hex_11.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormalizedMatrixSpan
import Definitions.hex_42.hex_55.Def_Development_EtaleCohomology_DivisorCycles_BigCorner2
import Theorems.hex_ef.hex_11.Thm_P2M_LateralTheory_DivDb_BigCorner__mem_RR_2d18a7c0a484
import Theorems.hex_4e.hex_a3.Thm_P2M_LateralTheory_DivDb_BigCorner__corner_span_f8f762e41151
import Theorems.hex_d6.hex_1b.Thm_P2M_LateralTheory_DivDb_BigCorner__normd_span_7800bcbf2f9b
import Theorems.hex_ea.hex_2d.Thm_P2M_LateralTheory_DivDb_BigCorner__keeps_span_5ad895c59daa

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory.DivDb.BigCorner₂
namespace LateralTheory.DivDb.BigCorner₂
theorem _root_.solution : LateralTheory.DivDb.BigCorner := by
  intro Γ C _ _ N n ρ A p hC hN hK hyp
  refine ⟨RR ρ A hN, fun g => ?_, ⟨fun i => ?_, fun a ha i => ?_⟩, fun g a ha => ?_, fun W hW a ha => ?_⟩
  · exact mem_RR.2 (Submodule.subset_span ⟨1, A.one_mem, g, (one_mul _).symm⟩)
  · exact mem_RR.2 (Submodule.subset_span ⟨p i, hC.1 i, 1, by rw [rone, mul_one]⟩)
  · exact corner_span ρ A p hC hN hyp i (mem_RR.1 ha)
  · exact mem_RR.2 (normd_span ρ A hN g (mem_RR.1 ha))
  · exact keeps_span ρ A hK W hW (mem_RR.1 ha)
end LateralTheory.DivDb.BigCorner₂
