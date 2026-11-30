-- Prove2me | solution 1 for GlobalTheory.CMSpreadCompare.cmHost_bar_halfIntegerGenerator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:48:55.243072+00:00
-- url     : https://prove2.me/submissions/e2154409-7ad3-44db-a1fc-0fb2c300ae70

import Mathlib
import Definitions.hex_89.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAlgFamilyIff
import Definitions.hex_15.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FamilyUniformisationFibreTheta
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_27.hex_05.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPicardGroup
import Definitions.hex_07.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LbIsoCubeLBMulRightOf
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_a6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsOfFinOrderOfQuadratic
import Theorems.hex_c3.hex_a9.Thm_GlobalTheory_CMSpreadCompare_map_rt
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CMSpreadCompare
open GlobalTheory.PureType GlobalTheory.IndefiniteRowSideFullHecke.CMUniformizationSpread
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CMSpreadCompare
theorem _root_.solution (H : Host E) : H.bar H.w0 = 1 - H.w0 := by
  have h0 : H.rt ≠ 0 := fun h => by
    have e := H.rt_sq
    rw [h, zero_pow two_ne_zero, zero_eq_neg, Nat.cast_eq_zero] at e
    exact H.d_prime.pos.ne' e
  have h1 : H.bar H.rt = -H.rt := by
    obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
    have e : τ (H.bar H.rt : 𝓞 E) = starRingEnd ℂ (τ (H.rt : E)) := by
      rw [H.bar_eq, IsCMField.complexEmbedding_complexConj]
    have e' : starRingEnd ℂ H.rt0 = -H.rt0 := by
      have hs : H.rt0 ^ 2 = (Complex.I * Real.sqrt H.d) ^ 2 := by
        rw [H.sqrt_neg_disc_sq, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
        simp
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hs with h | h <;> rw [h] <;> simp
    refine RingOfIntegers.coe_injective (τ.injective ?_)
    refine e.trans ?_
    rw [map_neg, map_neg]
    change _ = -τ (H.rt : E)
    rcases map_rt H τ with h | h <;> rw [h] <;> simp [e']
  apply mul_left_cancel₀ (two_ne_zero : (2 : 𝓞 E) ≠ 0)
  have := congrArg H.bar H.two_weight_eq_one_add_root
  rw [map_mul, map_add, map_one, h1, map_ofNat] at this
  linear_combination this + H.two_weight_eq_one_add_root
end GlobalTheory.CMSpreadCompare
