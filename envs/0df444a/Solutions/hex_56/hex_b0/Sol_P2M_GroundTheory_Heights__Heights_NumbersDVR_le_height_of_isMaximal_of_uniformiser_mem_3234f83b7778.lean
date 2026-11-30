-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_le_height_of_isMaximal_of_uniformiser_mem_3234f83b7778
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:09:41.708673+00:00
-- url     : https://prove2.me/submissions/0822770c-d0de-4cc1-b8a3-43dd519de7c8

import Mathlib
import Definitions.hex_ba.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsComponentDim
import Definitions.hex_f6.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CycDim
import Definitions.hex_cf.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSuppAB
import Definitions.hex_22.hex_ea.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_WithBotEqOfLeOfAddOneLe
import Definitions.hex_3d.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PComponentDim
import Theorems.hex_16.hex_65.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ringKrullDim_mvPolynomial_dvr_db7746dc486a
import Theorems.hex_f9.hex_74.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_height_mvPolynomial_field_of_isMaximal_a1323087adc2
import Theorems.hex_9e.hex_ff.Thm_ReciprocityTheory_ChartRestriction_G_Geo_DimF_height_add_height_map_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
universe u
variable {σ : Type*} [Finite σ]
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ) (m : Ideal (MvPolynomial σ O))
    (hm : m.IsMaximal) (hϖm : (C ϖ : MvPolynomial σ O) ∈ m) :
    ((Nat.card σ + 1 : ℕ) : ℕ∞) ≤ m.height := by
  set p0 : Ideal (MvPolynomial σ O) := Ideal.map C (IsLocalRing.maximalIdeal O) with hp0def
  have hp0 : p0 = Ideal.span {C ϖ} := by
    rw [hp0def, hϖ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  let e : (MvPolynomial σ O ⧸ p0) ≃+* MvPolynomial σ (IsLocalRing.ResidueField O) :=
    (MvPolynomial.quotientEquivQuotientMvPolynomial (IsLocalRing.maximalIdeal O)).symm.toRingEquiv
  have hdom : IsDomain (MvPolynomial σ O ⧸ p0) := Function.Injective.isDomain e.toRingHom (by exact e.injective)
  have hp0p : p0.IsPrime := (Ideal.Quotient.isDomain_iff_prime p0).mp hdom
  have hle : p0 ≤ m := by
    rw [hp0]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hϖm)
  have hmb : (m.map (Ideal.Quotient.mk p0)).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hle)
  have h1 : (m.map (Ideal.Quotient.mk p0)).height = Nat.card σ := by
    rw [← e.height_map]
    have := height_mvPolynomial_field_of_isMaximal (k := IsLocalRing.ResidueField O) _
      (Ideal.map_isMaximal_of_equiv e (p := m.map (Ideal.Quotient.mk p0)))
    exact_mod_cast this
  have h0 : 1 ≤ p0.height := by
    rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot, hp0,
      Ideal.span_singleton_eq_bot, C_eq_zero]
    exact hϖ.ne_zero
  have hfin : FiniteRingKrullDim (MvPolynomial σ O) := by
    rw [finiteRingKrullDim_iff_ne_bot_and_top, ringKrullDim_mvPolynomial_dvr]
    exact ⟨by simp, by
      rw [← WithBot.coe_natCast]
      exact ne_of_lt (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _))⟩
  have h2 := DimF.height_add_height_map_le (q := p0) (M := m) hle
  rw [h1] at h2
  calc ((Nat.card σ + 1 : ℕ) : ℕ∞) = 1 + (Nat.card σ : ℕ∞) := by push_cast; ring
    _ ≤ p0.height + (Nat.card σ : ℕ∞) := add_le_add h0 le_rfl
    _ ≤ m.height := h2
end GroundTheory.Heights₂.Heights.NumbersDVR
