-- Prove2me | solution 1 for GlobalTheory.UT.ThetaAverage.sumV_average
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:12:23.4109+00:00
-- url     : https://prove2.me/submissions/5dc11dd0-f654-4c46-a49d-8142cbaab54c

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_46.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BOfNsmulLeft
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_29.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistBaseChangeAndValuationStatements
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_d1.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ShortestVectorStrictOfMul
import Definitions.hex_71.hex_73.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsLeOnFinset
import Definitions.hex_84.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CoeffRecoveryByTorsionAverages
import Definitions.hex_2e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFrameRatio
import Definitions.hex_e3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtOntoDivisibleKernel
import Definitions.hex_7f.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionIdentificationWithPairing
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThetaConst
import Definitions.hex_de.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaConstantEqSumThetaTermsOddMultiple
import Definitions.hex_6b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuationsSymmetricFrameAndTerms
import Definitions.hex_52.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaConstantValuationsUnitsEveryCoset
import Definitions.hex_2b.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SubsingletonIffUnitThetaConst
import Definitions.hex_67.hex_62.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SectionValueAtTorsionPointEqSumTerms
import Definitions.hex_7a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TxFrameTranslate
import Theorems.hex_9f.hex_c3.Thm_GlobalTheory_TorsRecov_card_tors
import Theorems.hex_cf.hex_0b.Thm_GlobalTheory_TorsRecov_sum_tors
import Theorems.hex_d1.hex_cd.Thm_GlobalTheory_UT_ThetaAverage_nsmul_inj
import Theorems.hex_dd.hex_2a.Thm_GlobalTheory_UT_ThetaAverage_sumV_finset_sum
import Theorems.hex_89.hex_f1.Thm_GlobalTheory_UT_TorsionValue_sumV_comp
import Theorems.hex_56.hex_da.Thm_GlobalTheory_UT_TorsionValue_sumV_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.ThetaAverage
open GlobalTheory.TorusExt GlobalTheory.UT.CoefBasic GlobalTheory.UT.TorsionValue
variable {F : Type} [Field F] {v : AddValuation F (WithTop ℚ)}
theorem solution [IsAlgClosed F] [CharZero F] {X : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    {m : ℕ} (hm : 0 < m) (a : X → F) (u : (Multiplicative X →* Fˣ) → Fˣ) (c : (Multiplicative X →* Fˣ) → F)
    (hc : ∀ τ : Multiplicative X →* Fˣ, τ ^ (m ^ 2) = 1 →
      SumV v (fun χ => (u τ).val * (τ (Multiplicative.ofAdd (m • χ))).val * a χ) (c τ)) (χ₀ : X) :
    SumV v (fun z : X => a (χ₀ + m • z)) (((m : F) ^ (2 * Module.finrank ℤ X))⁻¹ *
      ∑ᶠ τ : {τ : Multiplicative X →* Fˣ // τ ^ (m ^ 2) = 1},
        ((u τ.1 * τ.1 (Multiplicative.ofAdd (m • χ₀)))⁻¹).val * c τ.1) := by
  classical
  have hN : 0 < m ^ 2 := pow_pos hm 2
  have hm0 : (m : F) ≠ 0 := by exact_mod_cast hm.ne'
  haveI : Finite {t : Multiplicative X →* Fˣ // t ^ m ^ 2 = 1} :=
    Nat.finite_of_card_ne_zero (by
      rw [GlobalTheory.TorsRecov.card_tors F X _ hN]; exact pow_ne_zero _ hN.ne')
  letI := Fintype.ofFinite {t : Multiplicative X →* Fˣ // t ^ m ^ 2 = 1}
  rw [finsum_eq_sum_of_fintype]
  have s := sumV_smul (((m : F) ^ (2 * Module.finrank ℤ X))⁻¹) (sumV_finset_sum Finset.univ
    fun τ : {t : Multiplicative X →* Fˣ // t ^ m ^ 2 = 1} =>
      sumV_smul ((u τ.1 * τ.1 (Multiplicative.ofAdd (m • χ₀)))⁻¹).val (hc τ.1 τ.2))
  have e : ∀ χ, ((m : F) ^ (2 * Module.finrank ℤ X))⁻¹ * ∑ τ : {t : Multiplicative X →* Fˣ // t ^ m ^ 2 = 1},
      ((u τ.1 * τ.1 (Multiplicative.ofAdd (m • χ₀)))⁻¹).val *
        ((u τ.1).val * (τ.1 (Multiplicative.ofAdd (m • χ))).val * a χ) =
      if ∃ z, m • χ = m • χ₀ + m ^ 2 • z then a χ else 0 := fun χ => by
    have e₁ : ∀ τ : {t : Multiplicative X →* Fˣ // t ^ m ^ 2 = 1},
        ((u τ.1 * τ.1 (Multiplicative.ofAdd (m • χ₀)))⁻¹).val *
          ((u τ.1).val * (τ.1 (Multiplicative.ofAdd (m • χ))).val * a χ) =
        ((τ.1 (Multiplicative.ofAdd (m • χ₀)))⁻¹).val * (τ.1 (Multiplicative.ofAdd (m • χ))).val * a χ := fun τ => by
      rw [mul_inv, Units.val_mul]
      linear_combination ((τ.1 (Multiplicative.ofAdd (m • χ₀)))⁻¹).val *
        (τ.1 (Multiplicative.ofAdd (m • χ))).val * a χ * (u τ.1).inv_mul
    simp only [e₁]
    rw [← Finset.sum_mul, GlobalTheory.TorsRecov.sum_tors F X _ hN]
    split_ifs
    · rw [Nat.cast_pow, ← pow_mul, inv_mul_cancel_left₀ (pow_ne_zero _ hm0)]
    · rw [zero_mul, mul_zero]
  simp only [e] at s
  have := sumV_comp (f := fun z : X => χ₀ + m • z) (fun z z' h => nsmul_inj hm (add_left_cancel h))
    (fun β hβ => if_neg fun ⟨z, hz⟩ => hβ ⟨z, nsmul_inj hm (by rw [hz, smul_add, sq, mul_smul])⟩) s
  have e₂ : ∀ z : X, ∃ z', m • (χ₀ + m • z) = m • χ₀ + m ^ 2 • z' := fun z => ⟨z, by rw [smul_add, sq, mul_smul]⟩
  simpa only [e₂, if_true] using this
