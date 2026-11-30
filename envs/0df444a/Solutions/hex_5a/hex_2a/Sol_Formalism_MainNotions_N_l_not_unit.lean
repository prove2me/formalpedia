-- Prove2me | solution 1 for Formalism.MainNotions.N.l_not_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T20:41:59.558797+00:00
-- url     : https://prove2.me/submissions/8a61dcc8-a352-4fda-9076-e1027e14e459

import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_8d.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleRankR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open NumberField IsDedekindDomain
open scoped Pointwise
namespace Formalism.MainNotions.N
theorem _root_.solution (D : D7) (a : D.nd.Loc) : ¬ IsUnit ((D.nd.l a : ℕ) : D.nd.O a) := by
  intro hu
  have hfg : (⊤ : Submodule ℤ_[D.nd.l a] (D.nd.O a)).FG := Module.Finite.fg_top
  have hle : (⊤ : Submodule ℤ_[D.nd.l a] (D.nd.O a)) ≤
      (Ideal.span {(D.nd.l a : ℤ_[D.nd.l a])}) • (⊤ : Submodule ℤ_[D.nd.l a] (D.nd.O a)) := by
    intro y _
    obtain ⟨u, hu'⟩ := hu
    have : y = (D.nd.l a : ℤ_[D.nd.l a]) • (((u⁻¹ : (D.nd.O a)ˣ) : D.nd.O a) * y) := by
      rw [Algebra.smul_def, map_natCast, ← hu', ← mul_assoc, Units.mul_inv, one_mul]
    rw [this]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial
  have hjac : Ideal.span {(D.nd.l a : ℤ_[D.nd.l a])} ≤ Ideal.jacobson ⊥ := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, PadicInt.maximalIdeal_eq_span_p]
  exact top_ne_bot (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ hfg hle hjac)
end Formalism.MainNotions.N
