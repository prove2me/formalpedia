-- Prove2me | solution 1 for GroundTheory.Global.RationalSymbol.apply_of_pow_eq_one_of_prime_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:03:38.192007+00:00
-- url     : https://prove2.me/submissions/0894f0da-04df-48ee-8c36-c62aada863e7

import Mathlib
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Definitions.hex_8d.hex_5a.Def_GroundTheory_LocalFields_ExplicitQp
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
import Definitions.hex_29.hex_71.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalLocal
import Theorems.hex_08.hex_c7.Thm_GroundTheory_Global_RationalSymbol_mem_maximalAbelianExtension_of_pow_eq_one
import Theorems.hex_7e.hex_77.Thm_GroundTheory_Global_RationalSymbol_closureEquiv_apply_of_localReciprocityLimit
import Theorems.hex_14.hex_da.Thm_GroundTheory_Global_IdeleClassGroup_mk_surjective
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_66.hex_88.Thm_GroundTheory_LocalField_Padic_apply_of_pow_eq_one_of_prime_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField
noncomputable section
open GroundTheory.Global.RationalSymbol
variable (v : HeightOneSpectrum (𝓞 ℚ))
namespace GroundTheory.Global.RationalSymbol
theorem _root_.solution (x : (v.adicCompletion ℚ)ˣ) (u : ℤ_[prime v]ˣ) (r : ℤ)
    (hx : padicRingEquiv v x = ((u : ℤ_[prime v]) : ℚ_[prime v]) * (prime v : ℚ_[prime v]) ^ r)
    {τ : AlgebraicClosure (v.adicCompletion ℚ) ≃ₐ[v.adicCompletion ℚ]
      AlgebraicClosure (v.adicCompletion ℚ)}
    (hτ : (τ : TopologicalAbelianization (AlgebraicClosure (v.adicCompletion ℚ) ≃ₐ[v.adicCompletion ℚ]
      AlgebraicClosure (v.adicCompletion ℚ))) =
        LocalField.localReciprocityLimit (v.adicCompletion ℚ) (AlgebraicClosure (v.adicCompletion ℚ)) x)
    {n : ℕ} {y : AlgebraicClosure (v.adicCompletion ℚ)} (hy : y ^ (prime v ^ n) = 1) :
    τ y = y ^ (PadicInt.toZModPow n ((u⁻¹ : ℤ_[prime v]ˣ) : ℤ_[prime v])).val := by
  obtain ⟨τ', hτ'⟩ := QuotientGroup.mk_surjective (LocalField.localReciprocityLimit ℚ_[prime v]
    (AlgebraicClosure ℚ_[prime v]) (Units.map (padicRingEquiv v).toRingHom.toMonoidHom x))
  have hmem := mem_maximalAbelianExtension_of_pow_eq_one v
    (pow_pos (Fact.out : (prime v).Prime).pos n) hy
  apply (closureEquiv v).injective
  rw [closureEquiv_apply_of_localReciprocityLimit v x hτ hτ' hmem, map_pow]
  exact LocalField.Padic.apply_of_pow_eq_one_of_prime_pow (prime v) _ u r
    (by rw [Units.coe_map]; exact hx) hτ' (by rw [← map_pow, hy, map_one])
end GroundTheory.Global.RationalSymbol
