-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_twist_idealSys_le_2076c68b3770
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T08:35:10.369112+00:00
-- url     : https://prove2.me/submissions/7f6d6b8e-235d-43ac-a49a-d9cc27bd82f2

import Mathlib
import Definitions.hex_70.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsStepThreeAway
import Definitions.hex_fe.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsStepThreeOnW
import Definitions.hex_4c.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PStepThree
import Theorems.hex_34.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_idealMod_le_range_5e99bf35a03e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
variable {k : Type u} [Field k] {Ω : Type w} [Field Ω] [Algebra k Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman
theorem _root_.solution (F : SubSystem k x Ω) (pp : Ideal (Poly k N)) (I : Chart x) :
    (F.twist (idealSys x pp)).sub I ≤ idealChart pp I • F.sub I := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨q, hq, y, hy, rfl⟩
  obtain ⟨a, rfl⟩ := idealMod_le_range pp I hq
  exact Submodule.smul_mem_smul (show a ∈ idealChart pp I from hq) hy
end GroundTheory.Heights₂.Heights.Kleiman
