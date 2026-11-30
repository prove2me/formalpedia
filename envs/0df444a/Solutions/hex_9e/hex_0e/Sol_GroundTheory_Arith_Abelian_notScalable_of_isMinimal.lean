-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.notScalable_of_isMinimal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:19:02.133084+00:00
-- url     : https://prove2.me/submissions/b9effa47-34c3-4310-8d88-fd916c10497e

import Mathlib
import Definitions.hex_ac.hex_d7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronAdditive
import Definitions.hex_28.hex_f3.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronReduction
import Theorems.hex_99.hex_a4.Thm_GroundTheory_Arith_Abelian_valuation_lt_one_iff_dvd
import Theorems.hex_45.hex_bb.Thm_GroundTheory_Arith_Abelian_scale_map_eq
import Theorems.hex_0d.hex_92.Thm_P2M_GroundTheory_Arith_Abelian___scale_c49f9206b190
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
  {π : 𝒪} (hπ : Irreducible π)
local notation "ι" => algebraMap 𝒪 K
include hπ
namespace GroundTheory.Arith.Abelian
theorem _root_.solution [h : IsMinimal 𝒪 (W.map (algebraMap 𝒪 K))] (hΔ : W.Δ ≠ 0) :
    ∀ C : VariableChange 𝒪, ¬Scalable π (C • W) := by
  rintro C ⟨⟨b₁, h1⟩, ⟨b₂, h2⟩, ⟨b₃, h3⟩, ⟨b₄, h4⟩, ⟨b₆, h6⟩⟩
  have hπK : ι π ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective 𝒪 K)).2 hπ.ne_zero
  have hD := scale_map_eq K (C • W) b₁ b₂ b₃ b₄ b₆ hπK h1 h2 h3 h4 h6
  have hΔ' := Δ_scale (C • W) b₁ b₂ b₃ b₄ b₆ h1 h2 h3 h4 h6
  set W' : WeierstrassCurve 𝒪 := ⟨b₁, b₂, b₃, b₄, b₆⟩
  set D : VariableChange K := ⟨Units.mk0 (ι π) hπK, 0, 0, 0⟩
  have hj : (D * C.map (algebraMap 𝒪 K)) • W.map (algebraMap 𝒪 K) = W'.map (algebraMap 𝒪 K) := by
    rw [mul_smul, map_variableChange, hD]
  have hint : IsIntegral 𝒪 ((D * C.map (algebraMap 𝒪 K)) • W.map (algebraMap 𝒪 K)) := by
    rw [hj]; infer_instance
  have hle := h.val_Δ_maximal.2 hint
  dsimp only at hle
  rw [one_smul, hj] at hle
  have hΔC : (C • W).Δ = ((C.u⁻¹ : 𝒪ˣ) : 𝒪) ^ 12 * W.Δ := variableChange_Δ W C
  set v := IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal 𝒪)
  have hvπ : v (ι π) < 1 := (valuation_lt_one_iff_dvd K hπ π).2 dvd_rfl
  have hW'0 : W'.Δ ≠ 0 := by
    intro h0
    apply hΔ
    have : (C • W).Δ = 0 := by rw [hΔ', h0, mul_zero]
    rw [hΔC] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (Units.ne_zero _))
  have hv0 : 0 < v (ι W'.Δ) := by
    rw [zero_lt_iff, Ne, map_eq_zero]
    exact (map_ne_zero_iff _ (IsFractionRing.injective 𝒪 K)).2 hW'0
  have key : v (ι W.Δ) = v (ι π) ^ 12 * v (ι W'.Δ) := by
    have e2 : W.Δ = ((C.u : 𝒪ˣ) : 𝒪) ^ 12 * (π ^ 12 * W'.Δ) := by
      rw [← hΔ', hΔC, ← mul_assoc, ← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        one_pow, one_mul]
    have hvu' : v (ι ((C.u : 𝒪ˣ) : 𝒪)) = 1 := by
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem]
      exact fun hm => (mem_maximalIdeal _).1 hm (Units.isUnit _)
    rw [e2, map_mul, map_mul, map_pow, map_mul, map_pow, hvu', one_pow, one_mul, map_mul, map_pow,
      map_pow]
  have hlt : v (ι W.Δ) < v (ι W'.Δ) := by
    rw [key]
    exact mul_lt_of_lt_one_left hv0 (pow_lt_one₀ zero_le hvπ (by norm_num))
  have e1 : (valuation_Δ_aux 𝒪 (W.map (algebraMap 𝒪 K)) : WithZero (Multiplicative ℤ)) =
      v (ι W.Δ) := by
    rw [valuation_Δ_aux_eq_of_isIntegral, map_Δ]
  have e2 : (valuation_Δ_aux 𝒪 (W'.map (algebraMap 𝒪 K)) : WithZero (Multiplicative ℤ)) =
      v (ι W'.Δ) := by
    rw [valuation_Δ_aux_eq_of_isIntegral, map_Δ]
  have := hle (by rw [← Subtype.coe_le_coe, e1, e2]; exact hlt.le)
  rw [← Subtype.coe_le_coe, e1, e2] at this
  exact absurd this (not_le.2 hlt)
end GroundTheory.Arith.Abelian
