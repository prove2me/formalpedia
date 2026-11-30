-- Prove2me | solution 1 for PositivityTheory.Xgn.CharZeroFreeModule.exists_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:57:36.719805+00:00
-- url     : https://prove2.me/submissions/5de9745a-df57-47e9-b94f-eba1a1af6605

import Mathlib
import Definitions.hex_30.hex_34.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharZeroFreeModule

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.CharZeroFreeModule
open Polynomial
namespace PositivityTheory.Xgn.CharZeroFreeModule
theorem _root_.solution (E : Type) [Field E] [NumberField E] :
    ∃ a : 𝓞 E, ∀ b : 𝓞 E, ∃ (N : ℤ) (P : ℤ[X]), N ≠ 0 ∧ N • b = aeval a P := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ E
  have halg : IsAlgebraic ℤ α :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ E).mpr (Algebra.IsAlgebraic.isAlgebraic α)
  obtain ⟨y, hy, hint⟩ := halg.exists_integral_multiple
  obtain ⟨a, ha⟩ : ∃ a : 𝓞 E, algebraMap (𝓞 E) E a = y • α := ⟨⟨y • α, hint⟩, rfl⟩
  refine ⟨a, fun b => ?_⟩
  have hb : (b : E) ∈ Algebra.adjoin ℚ {α} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic α), hα]
    trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hb
  obtain ⟨Q, hQ⟩ := hb
  have hQ' : aeval (y • α) (Q.comp (C (y : ℚ)⁻¹ * X)) = (b : E) := by
    have hy' : (y : E) ≠ 0 := Int.cast_ne_zero.mpr hy
    rw [aeval_comp]
    simp only [map_mul, aeval_C, aeval_X, map_inv₀, map_intCast, zsmul_eq_mul]
    rw [inv_mul_cancel_left₀ hy']
    exact hQ
  obtain ⟨N, hN, hs⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ)
    (Q.comp (C (y : ℚ)⁻¹ * X))
  refine ⟨N, IsLocalization.integerNormalization (nonZeroDivisors ℤ) (Q.comp (C (y : ℚ)⁻¹ * X)),
    nonZeroDivisors.ne_zero hN, ?_⟩
  apply RingOfIntegers.coe_injective
  rw [← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_map_algebraMap ℚ, hs, ha]
  simp only [map_zsmul]
  congr 1
  exact hQ'.symm
end PositivityTheory.Xgn.CharZeroFreeModule
