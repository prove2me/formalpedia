-- Prove2me | solution 1 for UpperTheory.InertGen.mem_inertField_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:08:45.187209+00:00
-- url     : https://prove2.me/submissions/27327c2a-282c-4092-b3dc-120351274f49

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_e6.hex_f6.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_CycBasic
import Definitions.hex_c1.hex_62.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_InertGen
import Theorems.hex_8c.hex_4b.Thm_UpperTheory_InertGen_mem_inertG_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField
noncomputable section
open UpperTheory UpperTheory.InertGen
open Formalism.HC Formalism.FrobeniusOrbits Formalism.BasicNotions
variable {φ : Frame} (H : HostRaw φ)
namespace UpperTheory.InertGen
theorem _root_.solution (l : ℕ) (x : H.E) : x ∈ inertField H l ↔
    ∀ u : (ZMod H.condN)ˣ, (u : ZMod H.condN).val ≡ 1 [MOD ordCompl[l] H.condN] →
      H.gal.symm (H.art u) x = x := by
  unfold inertField
  rw [IntermediateField.mem_fixedField_iff]
  constructor
  · intro h u hu
    exact h _ ((mem_inertG_iff H l _).2 ⟨u, hu, H.gal.apply_symm_apply _⟩)
  · intro h σ hσ
    obtain ⟨u, hu, e⟩ := (mem_inertG_iff H l σ).1 hσ
    have := h u hu
    rwa [← e, MulEquiv.symm_apply_apply] at this
end UpperTheory.InertGen
