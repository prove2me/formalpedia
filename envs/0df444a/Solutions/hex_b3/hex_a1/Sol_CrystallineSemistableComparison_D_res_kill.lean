-- Prove2me | solution 1 for CrystallineSemistableComparison.D.res_kill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T17:08:35.485486+00:00
-- url     : https://prove2.me/submissions/be86662d-f07a-4e5b-b56c-af27b12bb9a8

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_a0.hex_a2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ResKill
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a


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
universe w v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.D
universe w₁
variable {R : Type} [CommRing R]
namespace CrystallineSemistableComparison.D
theorem _root_.solution {K : Cx.{w} R} {M : Type w₁} [AddCommGroup M] [Module R M] {ε : M →ₗ[R] K.X 0} (a : R)
    (h0 : ∀ x, K.d 0 (ε x) = 0) (hM : ∀ x : M, a • x = 0) (hK : ∀ n (y : K.X n), a • y = 0) : K.ResUpTo a ε :=
  ⟨h0, fun x _ => hM x, fun y _ => ⟨0, by rw [map_zero, hK]⟩, fun n y _ => ⟨0, by rw [map_zero, hK]⟩⟩
end CrystallineSemistableComparison.D
