-- Prove2me | solution 1 for UpperTheory.Reformulated.B.CoefficientsOfField.coef_of_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:57:53.518721+00:00
-- url     : https://prove2.me/submissions/1c511bf8-9aff-4db5-888c-d709b7cd210c

import Mathlib
import Definitions.hex_de.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_DirichletPrimeToLPartMulLPowerPart
import Definitions.hex_3a.hex_e2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsIntegralIffNormLeOne
import Definitions.hex_26.hex_92.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_dd.hex_a7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CoefficientsOfField
import Theorems.hex_a7.hex_80.Thm_UpperTheory_integralClosure_isDVR
import Theorems.hex_81.hex_fd.Thm_UpperTheory_padicAlgCl_isIntegral_iff_norm_le_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.CoefficientsOfField
theorem _root_.solution :
    ∀ {l : ℕ} [inst : Fact (Nat.Prime l)]
    (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] ↥K],
    ∃ (c : UpperTheory.V.HV.Coef l),
      ∀ x ∈ K,
        ‖x‖ ≤ (1 : ℝ) → x ∈ c.O := by
  intro l _ K _
  let f : K →ₐ[ℤ_[l]] PadicAlgCl l := K.val.restrictScalars ℤ_[l]
  have hf : Function.Injective f := Subtype.val_injective
  let e := (integralClosure ℤ_[l] K).equivMapOfInjective f hf
  have hd : IsDiscreteValuationRing (integralClosure ℤ_[l] K) := UpperTheory.integralClosure_isDVR K
  have hfin : Module.Finite ℤ_[l] (integralClosure ℤ_[l] K) :=
    IsIntegralClosure.finite ℤ_[l] ℚ_[l] K _
  refine ⟨⟨(integralClosure ℤ_[l] K).map f,
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e,
    Module.Finite.equiv e.toLinearEquiv⟩, fun x hx h1 => ⟨⟨x, hx⟩, ?_, rfl⟩⟩
  exact (isIntegral_algHom_iff f hf).1 ((UpperTheory.padicAlgCl_isIntegral_iff_norm_le_one x).2 h1)
end UpperTheory.Reformulated.B.CoefficientsOfField
