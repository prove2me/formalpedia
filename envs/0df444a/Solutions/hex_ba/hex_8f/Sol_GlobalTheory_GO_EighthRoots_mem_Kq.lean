-- Prove2me | solution 1 for GlobalTheory.GO.EighthRoots.mem_Kq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:14:32.280358+00:00
-- url     : https://prove2.me/submissions/7058ef27-49f3-44bc-9b37-07055ab1e8dd

import Mathlib
import Definitions.hex_1e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlTieOfCore
import Definitions.hex_b5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFieldsOkEleven
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.BasicNotions
noncomputable section
open GlobalTheory GlobalTheory.GO GlobalTheory.GO.EighthRoots
variable (E : Type) [Field E] [NumberField E] [IsCMField E] (σ : E ≃ₐ[ℚ] E)
namespace GlobalTheory.GO.EighthRoots
theorem _root_.solution (x : E) : x ∈ (quarticFields E σ).Kq ↔ σ x = x := by
  constructor
  · intro h
    exact h true false
  · intro h a b
    cases a <;> cases b
    · rfl
    · exact h.symm
    · exact h
    · rfl
end GlobalTheory.GO.EighthRoots
