-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.split_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:04:17.398975+00:00
-- url     : https://prove2.me/submissions/08a1b315-6d4f-45ce-bfa6-45a857184e00

import Mathlib
import Definitions.hex_dc.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronTate
import Definitions.hex_8e.hex_62.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronSplit
import Theorems.hex_a2.hex_e6.Thm_GroundTheory_Arith_Abelian_exists_node
import Theorems.hex_2b.hex_e6.Thm_GroundTheory_Arith_Abelian_tate_step2
import Theorems.hex_2b.hex_62.Thm_GroundTheory_Arith_Abelian_tate_step1
import Theorems.hex_71.hex_ff.Thm_GroundTheory_Arith_Abelian_dvd_iff_residue_eq_zero
import Theorems.hex_9d.hex_90.Thm_GroundTheory_Arith_Abelian_integralModel_map
import Theorems.hex_94.hex_f7.Thm_GroundTheory_Arith_Abelian_splitPoly_origin
import Theorems.hex_71.hex_7a.Thm_GroundTheory_Arith_Abelian_v_unit
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_c9.hex_bd.Thm_P2M_GroundTheory_Arith_Abelian_dvd___of_hasMultiplicativeReduction_dcac0bf59027
import Theorems.hex_e7.hex_11.Thm_P2M_GroundTheory_Arith_Abelian_not_dvd_c__of_hasMultiplicativeReduction_874a53f3a08e
import Theorems.hex_cc.hex_65.Thm_P2M_GroundTheory_Arith_Abelian_vc___one_f832d54f33a8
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
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing IsDiscreteValuationRing Polynomial
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [DecidableEq K]
  [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪]
  (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic]
local notation "ι" => algebraMap 𝒪 K
local notation "v" => addVal 𝒪
namespace GroundTheory.Arith.Abelian
theorem _root_.solution [IsMinimal 𝒪 (W.map (algebraMap 𝒪 K))]
    (hs : (W.map (algebraMap 𝒪 K)).HasSplitMultiplicativeReduction 𝒪) :
    Nonempty ((curveK K W).Point ⧸ E0 K W ≃+ ZMod (v W.Δ).toNat) := by
  obtain ⟨π, hπ⟩ := exists_irreducible 𝒪
  have hm := hs.toHasMultiplicativeReduction
  have hc := not_dvd_c₄_of_hasMultiplicativeReduction K W hπ hm
  have hΔ := dvd_Δ_of_hasMultiplicativeReduction K W hπ hm
  have hres : ∀ {a : 𝒪}, π ∣ a ↔ residue 𝒪 a = 0 := dvd_iff_residue_eq_zero hπ
  obtain ⟨xb, yb, heb, hAb, hBb⟩ := exists_node (W.map (residue 𝒪))
    (by rw [map_Δ]; exact hres.1 hΔ) (by rw [map_c₄]; exact fun h => hc (hres.2 h))
  obtain ⟨x₀, rfl⟩ := IsLocalRing.residue_surjective xb
  obtain ⟨y₀, rfl⟩ := IsLocalRing.residue_surjective yb
  rw [Affine.equation_iff'] at heb
  set C₀ : VariableChange 𝒪 := ⟨1, x₀, 0, y₀⟩ with hC₀
  have h3 : π ∣ (C₀ • W).a₃ := by
    rw [hres]
    simp only [hC₀, variableChange_a₃, inv_one, Units.val_one, one_pow, one_mul, map_add, map_mul,
      map_ofNat]
    simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃] at hBb
    linear_combination hBb
  have h4 : π ∣ (C₀ • W).a₄ := by
    rw [hres]
    simp only [hC₀, variableChange_a₄, inv_one, Units.val_one, one_pow, one_mul, map_add, map_mul,
      map_sub, map_pow, map_ofNat, zero_mul, mul_zero, add_zero, sub_zero]
    simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₄] at hAb
    linear_combination -hAb
  have h6 : π ∣ (C₀ • W).a₆ := by
    rw [hres]
    simp only [hC₀, variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul, map_add, map_mul,
      map_sub, map_pow]
    simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at heb
    linear_combination -heb
  have hc₀ : ¬π ∣ (C₀ • W).c₄ := by
    rw [variableChange_c₄]; simpa [hC₀] using hc

  have hsp := hs.splitMultiplicativeReduction
  rw [integralModel_map, splitPoly_origin W hπ h3 h4 h6] at hsp
  have hc4r : residue 𝒪 W.c₄ ≠ 0 := fun h => hc (hres.2 h)
  have hdeg : (C (residue 𝒪 W.c₄) * (X ^ 2 + C (residue 𝒪 (C₀ • W).a₁) * X -
      C (residue 𝒪 (C₀ • W).a₂))).degree ≠ 0 := by
    rw [degree_C_mul hc4r, show (X ^ 2 + C (residue 𝒪 (C₀ • W).a₁) * X -
      C (residue 𝒪 (C₀ • W).a₂) : Polynomial (ResidueField 𝒪)) = C 1 * X ^ 2 +
      C (residue 𝒪 (C₀ • W).a₁) * X + C (-residue 𝒪 (C₀ • W).a₂) by simp [sub_eq_add_neg],
      degree_quadratic one_ne_zero]
    decide
  obtain ⟨sb, hsb⟩ := hsp.exists_eval_eq_zero hdeg
  obtain ⟨s₀, rfl⟩ := IsLocalRing.residue_surjective sb
  have hs₀ : π ∣ s₀ ^ 2 + (C₀ • W).a₁ * s₀ - (C₀ • W).a₂ := by
    rw [hres]
    simp only [eval_mul, eval_C, eval_sub, eval_add, eval_pow, eval_X] at hsb
    have := (mul_eq_zero.1 hsb).resolve_left hc4r
    simp only [map_sub, map_add, map_mul, map_pow]
    exact this
  obtain ⟨s₁, t2, te, t3, t4, t6⟩ := tate_step1 hπ (C₀ • W) hc₀ h3 h4 h6 hs₀
  obtain ⟨r, s, t, g2, g3, g4, ge, g6⟩ := tate_step2 hπ _ t2 te t3 t4 t6
  set W₂ := (⟨1, r, s, t⟩ : VariableChange 𝒪) • ((⟨1, 0, s₁, 0⟩ : VariableChange 𝒪) • (C₀ • W))
  have eT := tateQuotientEquiv K hπ g2 g3 g4 ge g6
  have hΔ₂ : W₂.Δ = W.Δ := by simp only [W₂, hC₀, vc_Δ_one]
  have hq0 : W₂.a₆ ≠ 0 := a₆_ne_zero K g2 g3 g4
  have hv : v W₂.a₆ = v W.Δ := by
    rw [← hΔ₂]
    have : W₂.Δ = W₂.a₆ * -(W₂.a₁ ^ 6 + 432 * W₂.a₆) := by
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈, g2, g3, g4]
      ring
    have hu : IsUnit (-(W₂.a₁ ^ 6 + 432 * W₂.a₆)) := by
      rw [IsUnit.neg_iff, isUnit_iff_not_dvd hπ]
      intro h
      apply (isUnit_iff_not_dvd hπ).1 (ge.pow 6)
      have := dvd_sub h (dvd_mul_of_dvd_right g6 432)
      rwa [add_sub_cancel_right] at this
    rw [this, addVal_mul, v_unit hu, add_zero]
  exact ⟨(quotientE0VariableChangeEquiv K W C₀).trans ((quotientE0VariableChangeEquiv K (C₀ • W) ⟨1, 0, s₁, 0⟩).trans
    ((quotientE0VariableChangeEquiv K _ ⟨1, r, s, t⟩).trans
      (eT.trans (ZMod.ringEquivCongr (by rw [hv])).toAddEquiv)))⟩
end GroundTheory.Arith.Abelian
