-- Prove2me | solution 1 for GlobalTheory.UT.ThetaAverage.main
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:54:54.548595+00:00
-- url     : https://prove2.me/submissions/6644cffd-b7d9-4e56-849c-0f533e4c1c90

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
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsNsmulIffEq
import Theorems.hex_25.hex_f4.Thm_GlobalTheory_TorsionIso_torsion_eq
import Theorems.hex_0d.hex_15.Thm_GlobalTheory_TorusExt_isIota_iff_eq
import Theorems.hex_cc.hex_1e.Thm_GlobalTheory_TorusExt_isNsmul_iff_eq
import Theorems.hex_3a.hex_39.Thm_GlobalTheory_TorusExt_isTorusPtF_iff_eq
import Theorems.hex_b2.hex_d0.Thm_GlobalTheory_TorusExt_isTorusPtF_torusPt
import Theorems.hex_d7.hex_d2.Thm_GlobalTheory_TorusExt_nsmul_b
import Theorems.hex_1a.hex_89.Thm_GlobalTheory_UT_AdicValSum_main
import Theorems.hex_b4.hex_1a.Thm_GlobalTheory_UT_SymFrame_main
import Theorems.hex_6c.hex_fa.Thm_GlobalTheory_UT_ThetaAverage_coef_translate
import Theorems.hex_d1.hex_cd.Thm_GlobalTheory_UT_ThetaAverage_nsmul_inj
import Theorems.hex_aa.hex_45.Thm_GlobalTheory_UT_ThetaAverage_sumV_average
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_UT_ThetaAverage_txFrame_translate
import Theorems.hex_f6.hex_09.Thm_GlobalTheory_UT_ThetaAverage_val_translate
import Theorems.hex_05.hex_7b.Thm_GlobalTheory_UT_ThetaConstVal_exists_frm
import Theorems.hex_a4.hex_c6.Thm_GlobalTheory_UT_ThetaSum_theta_const_sum
import Theorems.hex_d8.hex_5c.Thm_GlobalTheory_UT_TxVal_main
import Theorems.hex_f7.hex_95.Thm_GlobalTheory_UT_equiv_qkMul_self
import Theorems.hex_1e.hex_b3.Thm_GlobalTheory_UT_isTor_iff
import Theorems.hex_15.hex_f2.Thm_GlobalTheory_UT_map_qkMul
import Theorems.hex_68.hex_7e.Thm_GlobalTheory_existsUnique_thetaConst
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_7d.hex_75.Thm_GlobalTheory_shortest_vector_strict_of_mul
import Theorems.hex_68.hex_59.Thm_GlobalTheory_twistBaseChange_and_valuation_statements
import Theorems.hex_17.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_Q_pos
import Theorems.hex_bc.hex_04.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_bHom_apply
import Theorems.hex_cd.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_two_Q_eq
import Theorems.hex_6e.hex_56.Thm_ReciprocityTheory_ChartRestriction_G_DVR_Q_nsmul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.TorusExt
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
attribute [local instance] gtGroup
variable (hB : D.TauBimult) {k : ℕ}
end GlobalTheory.TorusExt
end
end
section
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.DVR.QForm
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V} (hϖ : Irreducible ϖ)
  (D : DegData V (maximalIdeal V))
variable {Q : D.toPre.X → ℤ}
end ReciprocityTheory.ChartRestriction.G.DVR.QForm
end
end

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
attribute [local instance] gtGroup
theorem solution : AllUV fun {V} _ _ _ {ϖ} hϖ {D} Q {F} _ _ {v} hv {A} {G} _ _ U => ∀ w₀ ρ, NormW U.toUnifPre w₀ ρ → ∀ (th : SecA A F 1) (ϑ : Fam D.toPre F 1), U.ExpandsF F 1 w₀ th ϑ → ∀ (m : ℕ), Odd m → ∀ (p : QkPt D.toPre F (m ^ 2)) (g' : GtPtF D.toPre F) (w' : Frm D.toPre F 1 g'.b), Cl.SeriesFrame m p g' w' →
  (GenV hϖ hv w' ((Q p.y : ℚ) / (m ^ 2 : ℕ)) ∧ GtV hϖ hv g' (fun χ => (QForm.bOf D.toPre Q p.y χ : ℚ) / m) ∧
    ∀ χ, (Q p.y : ℚ) / (m ^ 2 : ℕ) + (QForm.bOf D.toPre Q p.y χ : ℚ) / m + Q χ = (Q (m • χ + p.y) : ℚ) / (m ^ 2 : ℕ)) ∧
  (∀ τ : Multiplicative D.toPre.X →* Fˣ, τ ^ (m ^ 2) = 1 → ∃ (q : QkPt D.toPre F (m ^ 2)) (g₀ : GtPtF D.toPre F) (x : TFK (R := V) F ⟶ A.A) (t : SecA A F (m ^ 2)) (c : F), q.y = p.y ∧ IsTor τ g₀ ∧ p.g.IsAdd g₀ q.g ∧ QkToAkU U.toUnifPre F (m ^ 2) q x ∧ ThC A ρ m th x t c) ∧
  (∀ c : (Multiplicative D.toPre.X →* Fˣ) → F, (∀ τ : Multiplicative D.toPre.X →* Fˣ, τ ^ (m ^ 2) = 1 → ∃ (q : QkPt D.toPre F (m ^ 2)) (g₀ : GtPtF D.toPre F) (x : TFK (R := V) F ⟶ A.A) (t : SecA A F (m ^ 2)), q.y = p.y ∧ IsTor τ g₀ ∧ p.g.IsAdd g₀ q.g ∧ QkToAkU U.toUnifPre F (m ^ 2) q x ∧ ThC A ρ m th x t (c τ)) →
    ∀ χ₀ : D.toPre.X, SumV v (fun a : D.toPre.X => coef ϑ g' w' (χ₀ + m • a))
      (((m : F) ^ (2 * Module.finrank ℤ D.toPre.X))⁻¹ * ∑ᶠ τ : {τ : Multiplicative D.toPre.X →* Fˣ // τ ^ (m ^ 2) = 1},
        ((τ.1 (Multiplicative.ofAdd p.y) ^ ((m ^ 2 + 1) / 2) * τ.1 (Multiplicative.ofAdd (m • χ₀)))⁻¹).val * c τ.1)) ∧
  ∀ (n r : ℕ) (χ₀ : D.toPre.X), 2 ≤ r → n * r = m ^ 2 → (∀ a, Q (m • χ₀ + p.y) ≤ Q (m • χ₀ + p.y + n • a)) →
    ∀ a : D.toPre.X, a ≠ 0 → Q (m • χ₀ + p.y) < Q (m • (χ₀ + m • a) + p.y) := by
  have hL := GlobalTheory.firstFiveLaws
  obtain ⟨-, h₁, h₂, h₃, h₄⟩ := GlobalTheory.twistBaseChange_and_valuation_statements
  intro V _ _ _ _ hc ϖ hϖ D Q hQ F _ _ _ v hv A G _ _ hG U w₀ ρ hN th ϑ hE m hm p g' w' hS
  have hA : AdmBase V (maximalIdeal V) := ⟨inferInstance, inferInstance, inferInstance, hc⟩
  have hB := D.tau_bimult
  obtain ⟨hg, hw', w, κ, hw, hκ, e⟩ := hS
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.pos.ne'
  refine ⟨?_, fun τ hτ => ?_, fun c hcτ χ₀ => ?_, fun n r χ₀ hr hnr hmin a ha => ?_⟩
  · obtain ⟨a₁, a₂, -⟩ := (TxVal.main hL h₁ h₂ h₃ h₄ V hc ϖ hϖ D Q hQ F v hv).2 m hm.pos p w hw _ hg κ hκ w' hw' e
    refine ⟨a₁, a₂, fun χ => ?_⟩
    have q₁ : QForm.bOf D.toPre Q (m • χ) p.y = m * QForm.bOf D.toPre Q p.y χ := by
      rw [QForm.bOf_comm D (Q := Q), ← QForm.bHom_apply hϖ D hQ, map_nsmul, QForm.bHom_apply, nsmul_eq_mul]
    have q₃ : Q (m • χ + p.y) = m ^ 2 * Q χ + m * QForm.bOf D.toPre Q p.y χ + Q p.y := by
      rw [← q₁, ← Q_nsmul hϖ hQ m χ]
      unfold QForm.bOf
      ring
    rw [q₃]
    push_cast
    field_simp
    ring
  · let q : QkPt D.toPre F (m ^ 2) := qkMk hB p.y (p.g + torusPt D.toPre F (Additive.ofMul τ)) (by
      rw [smul_add, qk_nsmul hB, ← map_nsmul, ← ofMul_pow, hτ, ofMul_one, map_zero, add_zero])
    obtain ⟨f, f₁, -, f₃, f₄, -⟩ := GlobalTheory.TorsionIso.torsion_eq hL V _ hA D A G hG U F (m ^ 2) (pow_pos hm.pos 2)
    have t' : f q ^ (m ^ 2) = 1 := by
      rw [← map_qkMul hB f f₄, ← (f₃ _ _).2 (equiv_qkMul_self hB q), map_qkMul hB f f₄, pow_zero]
    obtain ⟨⟨t, c⟩, hT, -⟩ := GlobalTheory.existsUnique_thetaConst hL V A F ρ hN.2.1 m hm th (f q) t'
    exact ⟨q, _, f q, t, c, rfl, (isTor_iff _ _).2 (isTorusPtF_torusPt τ), (isAdd_iff_eq _ _ _).2 rfl,
      (f₁ _ _).2 rfl, hT⟩
  · have : CharZero (FractionRing V) := IsFractionRing.charZero V
    have : CharZero F := (algebraMap (FractionRing V) F).charZero_iff (algebraMap (FractionRing V) F).injective |>.1 this
    refine sumV_average hm.pos (coef ϑ g' w') (fun τ => τ (Multiplicative.ofAdd p.y) ^ ((m ^ 2 + 1) / 2)) c
      (fun τ hτ => ?_) χ₀
    obtain ⟨q, g₀, x, t, hy, ht, hadd, hx, hT⟩ := hcτ τ hτ
    obtain ⟨wq, hwq⟩ := (SymFrame.main hL V _ hA D F (m ^ 2) hm.pow q).1
    obtain ⟨wq', hwq', eq⟩ := ThetaConstVal.exists_frm D.toPre m q.g.b (m • q.g).b (nsmul_b m q.g) wq hwq.1 κ hκ.1
    have s := (AdicValSum.main V ϖ hϖ F v hv _ _ _ (ThetaSum.theta_const_sum hL V _ hA D A G hG U F w₀ ρ hN th ϑ hE m hm
      q x t (c τ) hx hT wq hwq _ ((isNsmul_iff_eq _ _ _).2 rfl) κ hκ wq' hwq' eq).1).1
    have ht' : IsTor (τ ^ m) (m • g₀) := by
      rw [(isTorusPtF_iff_eq g₀ τ).1 ((isTor_iff _ _).1 ht), ← map_nsmul, ← ofMul_pow]
      exact (isTor_iff _ _).2 (isTorusPtF_torusPt _)
    have hadd' : g'.IsAdd (m • g₀) (m • q.g) := (isAdd_iff_eq _ _ _).2 (by
      rw [(isAdd_iff_eq _ _ _).1 hadd, (isNsmul_iff_eq _ _ _).1 hg, smul_add])
    have hb := (val_translate ht hadd).1
    have co := coef_translate ht' hadd' hw' (w' := wq')
      (c := (τ (Multiplicative.ofAdd p.y) ^ ((m ^ 2 + 1) / 2)).val) (fun z J hJ => by
        have c₃ : val κ q.g.b.left z J = val κ p.g.b.left z J := by rw [hb]
        rw [← eq z J hJ, ← e z J hJ, c₃, Units.val_mul, Units.val_mul,
          txFrame_translate hL.1.mulPull hm.pow hτ hy ht hadd hw hwq z J hJ, _root_.mul_assoc]) ϑ
    have : coef ϑ (m • q.g) wq' = fun χ => (τ (Multiplicative.ofAdd p.y) ^ ((m ^ 2 + 1) / 2)).val *
        (τ (Multiplicative.ofAdd (m • χ))).val * coef ϑ g' w' χ := funext fun χ => by
      rw [co, ofAdd_nsmul, map_pow, MonoidHom.pow_apply]
    rwa [this] at s
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero fun h => by
      rw [h, zero_mul] at hnr
      exact (pow_pos hm.pos 2).ne hnr
    have := GlobalTheory.shortest_vector_strict_of_mul D.toPre.X Q (QForm.bHom hϖ D hQ)
      (fun a b => by rw [QForm.bHom_apply]; unfold QForm.bOf; ring)
      (fun a => by rw [QForm.bHom_apply, QForm.two_Q_eq hϖ D hQ]) (fun a h => QForm.Q_pos hϖ D hQ h) n r hn hr
      (m • χ₀ + p.y) hmin a (fun h => ha (nsmul_inj (pow_pos hm.pos 2) (by rw [← hnr, h, smul_zero])))
    have e₀ : (n * r) • a = m • m • a := by rw [hnr, sq, mul_smul]
    rwa [e₀, add_right_comm, ← smul_add] at this
