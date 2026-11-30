-- Prove2me | solution 1 for Formalism.ExponentWindows.noZeroSMulDivisors_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T21:28:57.350412+00:00
-- url     : https://prove2.me/submissions/28aab0a1-e710-4454-91e6-88ddd057606a

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
import Theorems.hex_58.hex_f1.Thm_Formalism_ExponentWindows_saturated_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r : ℕ}
namespace Formalism.ExponentWindows
theorem _root_.solution (ϖ : O) (hϖ : Irreducible ϖ) (V : Submodule O (Fin r → O))
    (hV : Saturated ϖ V) : NoZeroSMulDivisors O ((Fin r → O) ⧸ V) := by
  constructor
  intro c x hcx
  by_cases hc : c = 0
  · exact Or.inl hc
  right
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective V x
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hcx
  rw [Submodule.Quotient.mk_eq_zero]
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc hϖ
  apply saturated_pow ϖ V hV n v
  have h1 := V.smul_mem ((u⁻¹ : Oˣ) : O) hcx
  rwa [smul_smul, ← mul_assoc, Units.inv_mul, one_mul] at h1
end Formalism.ExponentWindows
