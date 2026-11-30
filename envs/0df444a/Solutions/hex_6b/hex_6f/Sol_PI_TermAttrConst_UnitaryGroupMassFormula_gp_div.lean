-- Prove2me | solution 1 for PI.TermAttrConst.UnitaryGroupMassFormula.gp_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:26:36.203902+00:00
-- url     : https://prove2.me/submissions/770d2875-faf8-4165-abf0-059bfca73c7c

import Mathlib
import Definitions.hex_ba.hex_e5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpMfixLeU
import Definitions.hex_2e.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpMfixMapLoc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
set_option linter.style.haveILetI false
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
  IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
  {Λ : Submodule (𝓞 E) S.V}
namespace PI.TermAttrConst.UnitaryGroupMassFormula
theorem _root_.solution (g : ℕ) : ∀ v ∈ Ideal.span {(g : 𝓞 E)} • Λ, ((g : E))⁻¹ • v ∈ Λ := by
  intro v hv
  refine Submodule.smul_induction_on hv ?_ ?_
  · intro a ha w hw
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    by_cases hg : (g : E) = 0
    · rw [hg, inv_zero, zero_smul]
      exact zero_mem _
    · have : ((g : E))⁻¹ • ((t * (g : 𝓞 E)) • w) = t • w := by
        rw [gp_osmul, gp_osmul, map_mul, map_natCast, smul_smul, mul_comm (algebraMap (𝓞 E) E t),
          ← mul_assoc, inv_mul_cancel₀ hg, one_mul]
      rw [this]
      exact Submodule.smul_mem _ t hw
  · intro a b ha hb
    rw [smul_add]
    exact add_mem ha hb
end PI.TermAttrConst.UnitaryGroupMassFormula
