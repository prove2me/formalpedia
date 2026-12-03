-- Prove2me | solution 1 for GlobalTheory.UT.SmallPoint.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:30:40.811932+00:00
-- url     : https://prove2.me/submissions/ed7ffde6-5830-46d9-8d08-b610d5cd963f

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_2e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFrameRatio
import Definitions.hex_c5.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EndoEqOfSections
import Definitions.hex_82.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuationsTorusPointsFramesFamilyTerms
import Definitions.hex_21.hex_63.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamCoefVal
import Definitions.hex_af.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralSectionUnitAt
import Definitions.hex_e5.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsValEqOfNonneg
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_75.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFrameVal
import Theorems.hex_35.hex_ba.Thm_GlobalTheory_UT_SmallPoint_le_of_sumV
import Theorems.hex_87.hex_de.Thm_GlobalTheory_UT_SmallPoint_eq_zero_of_val
import Theorems.hex_c7.hex_95.Thm_GlobalTheory_UT_SmallPoint_exists_mul_pow
import Theorems.hex_e5.hex_64.Thm_GlobalTheory_UT_SmallPoint_eq_of_veryAmple
import Theorems.hex_0d.hex_69.Thm_GlobalTheory_UT_SmallPoint_exists_ev
import Theorems.hex_d0.hex_87.Thm_GlobalTheory_UT_SmallPoint_exists_ev_unit
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_60.hex_bb.Thm_GlobalTheory_UT_SmallPoint_exists_fam
import Theorems.hex_22.hex_74.Thm_GlobalTheory_UT_SmallPoint_exists_frame_val
import Theorems.hex_0a.hex_76.Thm_GlobalTheory_UT_SmallPoint_exists_rig
import Theorems.hex_08.hex_0b.Thm_GlobalTheory_UT_SmallPoint_gtV_zero
import Theorems.hex_a1.hex_46.Thm_GlobalTheory_UT_SmallPoint_coef_zero
import Theorems.hex_ef.hex_65.Thm_GlobalTheory_UT_SmallPoint_coef_at_zero
import Theorems.hex_16.hex_ae.Thm_GlobalTheory_ExactTerm_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_7a.hex_06.Thm_GlobalTheory_PhiValue_main
import Theorems.hex_d9.hex_78.Thm_GlobalTheory_UT_CoefBasic_coef_basic
import Theorems.hex_d9.hex_a8.Thm_GlobalTheory_UT_CoefBasic_cst_eq
import Theorems.hex_a0.hex_d0.Thm_GlobalTheory_UT_CoefUnit_exists_fam_coef_val
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_d8.hex_ea.Thm_GlobalTheory_UT_CoefVal_main
import Theorems.hex_d1.hex_e3.Thm_P2M_GlobalTheory_DegPull_exists_good__8835be56d0ec
import Theorems.hex_23.hex_11.Thm_P2M_GlobalTheory_UT_CoefBasic_exists_good__0c0484e460d1
import Theorems.hex_17.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_Q_pos
import Theorems.hex_6e.hex_56.Thm_ReciprocityTheory_ChartRestriction_G_DVR_Q_nsmul
import Theorems.hex_3a.hex_9e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_exists_liftO
import Theorems.hex_9b.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_gen_of_local
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_66.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isZero_iff
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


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
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.SmallPoint
open CoefBasic
namespace GlobalTheory.UT.SmallPoint
theorem _root_.solution : LL → TwistBCSpanStatement → TWM.VRatioGtStatement → TWStatement → UUStatement → AllDV fun {V} _ _ _ {ϖ} hϖ D Q {F} _ _ {v} hv => ∀ (k : ℕ), 1 ≤ k → ∀ (d o : GtPtF D.toPre F) (l : D.toPre.X → ℚ), o.IsZero → GtV hϖ hv d l → (∀ m, |l m| ≤ Q m) → (∀ (n j : ℕ), 1 ≤ n → j = k * n → ∀ (w₁ : Frm D.toPre F j o.b), FrmOne w₁ → ∃ w : Frm D.toPre F j d.b, w.IsGen ∧ ∀ S₁ S₂ : Fam D.toPre F j, ¬ SumV v (coef S₂ o w₁) 0 → ∀ α, SumV v (fun χ => coef S₁ d w χ * coef S₂ o w₁ (α - χ) - coef S₂ d w χ * coef S₁ o w₁ (α - χ)) 0) → d.b = 1 := by
  intro hL hT hVR hTW hUU V _ _ _ _ hc ϖ hϖ D Q hQ F _ _ _ v hv k hk d o l ho hl hlQ H
  have I := GlobalTheory.UT.CoefVal.main hL hT hVR hTW hUU V hc ϖ hϖ D Q hQ F v hv
  have I' := GlobalTheory.UT.CoefUnit.exists_fam_coef_val hL hT hVR hTW hUU V hc ϖ hϖ D Q hQ F v hv
  have hM := D.toPre.P.isLB
  have hob : o.b = 1 := ((isZero_iff o).1 ho).1
  have hob' : TWM.ιS hϖ hv ≫ (1 : _ ⟶ D.toPre.P.A) = o.b := (MonObj.comp_one _).trans hob.symm
  obtain ⟨l', hl', -⟩ := (I d).1
  have hll : ∀ χ, l χ = l' χ := by
    obtain ⟨w, hw⟩ := (coef_basic V D.toPre F 4 d).1
    obtain ⟨ω, hω, -⟩ := (I d).2.1 4 w hw
    have le : ∀ l₁ l₂, GtV hϖ hv d l₁ → GtV hϖ hv d l₂ → ∀ χ, l₁ χ ≤ l₂ χ := fun l₁ l₂ h₁ h₂ χ => by
      obtain ⟨s, hs, -, e⟩ := I' 4 le_rfl d w l₂ ω hw h₂ hω χ
      have := ((I d).2.2.2.2.2.2 4 (by omega) w s hw).2 l₁ ω 0 h₁ hω hs χ
      rw [e, WithTop.coe_le_coe] at this
      linarith
    exact fun χ => le_antisymm (le _ _ hl hl' χ) (le _ _ hl' hl χ)
  obtain ⟨m, hm⟩ := TWM.exists_liftO hϖ hv (D := D) d.b
  obtain ⟨G, hG⟩ : ∃ G : PGen hϖ hv m, G.IsGen := exists_gen_of_local (V := TWO.Ov v) _ hM _ _
  obtain ⟨G₀, hG₀, vG₀⟩ := exists_rig (hϖ := hϖ) (hv := hv) (D := D)
  have A : ∀ n j : ℕ, 1 ≤ n → j = k * n → ∀ (σ₁ σ₂ : PSec D.toPre.P.L j) (x₁ x₂ y₁ y₂ : F), Ev hϖ hv G σ₁ x₁ →
      Ev hϖ hv G σ₂ x₂ → Ev hϖ hv G₀ σ₁ y₁ → Ev hϖ hv G₀ σ₂ y₂ → v y₂ = 0 →
      ((j : ℚ) : WithTop ℚ) ≤ v (x₁ * y₂ - x₂ * y₁) := by
    intro n j hn hj σ₁ σ₂ x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂ hu
    have hj1 : 1 ≤ j := hj ▸ Nat.mul_pos hk hn
    have hj0 : (0 : ℚ) < j := by exact_mod_cast hj1
    obtain ⟨w₁, hw₁⟩ := (coef_basic V D.toPre F j o).2.1 hob
    obtain ⟨w, hw, Hw⟩ := H n j hn hj w₁ hw₁
    obtain ⟨c, ω, hcω, hω, vw⟩ := exists_frame_val G hG G₀ hG₀ hm w hw
    have vw' : ∀ z J, Good D.toPre.P.L z J → (val w (𝟙 _) z J).val * (val G (TWM.ιS hϖ hv).left z J).val ^ j =
        cst F z c * (rigV D.toPre (TF (R := V) F).hom z J).val ^ j := fun z J hJ => by rw [vw z J hJ, vG₀ z J hJ]
    have vw₁ : ∀ z J, Good D.toPre.P.L z J → (val w₁ (𝟙 _) z J).val * (val G₀ (TWM.ιS hϖ hv).left z J).val ^ j =
        cst F z 1 * (rigV D.toPre (TF (R := V) F).hom z J).val ^ j := fun z J hJ => by
      rw [hw₁.2 z J hJ, vG₀ z J hJ, cst_eq, map_one, Units.val_one]
    obtain ⟨S₁, n₁, z₁, e₁⟩ := exists_fam hL.1.globalFns hQ hϖ hv hj1 σ₁
    obtain ⟨S₂, n₂, z₂, e₂⟩ := exists_fam hL.1.globalFns hQ hϖ hv hj1 σ₂
    have hQj : ∀ mu, (Q (j • mu) : ℚ) / j = j * Q mu := fun mu => by
      rw [Q_nsmul hϖ hQ]; push_cast; field_simp
    have bo : ∀ S : Fam D.toPre F j, NuGe D Q F v j S 0 → ∀ mu,
        (((j : ℚ) * Q mu : ℚ) : WithTop ℚ) ≤ v (coef S o w₁ (j • mu)) := fun S hS mu => by
      have := ((I o).2.2.2.2.2.2 j hj1 w₁ S hw₁.1).2 0 0 0 (gtV_zero ho) ((I o).2.2.1 j w₁ hw₁ hob) hS (j • mu)
      rwa [hQj, Pi.zero_apply, add_zero, add_zero, zero_add] at this
    have bd : ∀ S : Fam D.toPre F j, NuGe D Q F v j S 0 → ∀ mu,
        ((ω : ℚ) : WithTop ℚ) ≤ v (coef S d w (j • mu)) := fun S hS mu => by
      refine le_trans (WithTop.coe_le_coe.2 ?_) (((I d).2.2.2.2.2.2 j hj1 w S hw).2 l' ω 0 hl' hω hS (j • mu))
      have := (abs_le.1 (hlQ mu)).1
      rw [hQj, map_nsmul, ← hll, nsmul_eq_mul]
      nlinarith
    have hQ1 : ∀ mu, j • mu ≠ 0 → (j : ℚ) ≤ j * Q mu := fun mu h => by
      have : (1 : ℚ) ≤ Q mu := by exact_mod_cast QForm.Q_pos hϖ D hQ (fun e => h (by rw [e, smul_zero]))
      nlinarith
    have hne : ¬ SumV v (coef S₂ o w₁) 0 := fun h => by
      have := le_of_sumV h 0 j fun χ hχ => by
        by_cases e : ∃ mu, χ = j • mu
        · obtain ⟨mu, rfl⟩ := e
          exact le_trans (WithTop.coe_le_coe.2 (hQ1 mu hχ)) (bo S₂ n₂ mu)
        · rw [coef_zero S₂ o w₁ (z₂ χ fun mu h => e ⟨mu, h⟩), v.map_zero]; exact le_top
      rw [coef_at_zero S₂ o hob' w₁ e₂ hy₂ vw₁, _root_.one_mul, hu, ← WithTop.coe_zero, WithTop.coe_le_coe] at this
      linarith
    have term : ∀ S S' : Fam D.toPre F j, NuGe D Q F v j S 0 → NuGe D Q F v j S' 0 →
        (∀ β, (∀ mu, β ≠ j • mu) → ∀ i, (S.s β).f i = 0) → ∀ χ, χ ≠ 0 →
        ((ω + j : ℚ) : WithTop ℚ) ≤ v (coef S d w χ * coef S' o w₁ (0 - χ)) := fun S S' hS hS' hz χ hχ => by
      by_cases e : ∃ mu, χ = j • mu
      · obtain ⟨mu, rfl⟩ := e
        rw [v.map_mul, zero_sub, ← smul_neg, WithTop.coe_add]
        refine add_le_add (bd S hS mu) (le_trans (WithTop.coe_le_coe.2 (hQ1 (-mu) ?_)) (bo S' hS' (-mu)))
        rwa [smul_neg, neg_ne_zero]
      · rw [coef_zero S d w (hz χ fun mu h => e ⟨mu, h⟩), MulZeroClass.zero_mul, v.map_zero]; exact le_top
    have key := le_of_sumV (Hw S₁ S₂ hne 0) 0 (ω + j) fun χ hχ =>
      v.map_le_sub (term S₁ S₂ n₁ n₂ z₁ χ hχ) (term S₂ S₁ n₂ n₁ z₂ χ hχ)
    rw [sub_zero, coef_at_zero S₁ d hm w e₁ hx₁ vw', coef_at_zero S₂ d hm w e₂ hx₂ vw',
      coef_at_zero S₁ o hob' w₁ e₁ hy₁ vw₁, coef_at_zero S₂ o hob' w₁ e₂ hy₂ vw₁,
      show c * x₁ * (1 * y₂) - c * x₂ * (1 * y₁) = c * (x₁ * y₂ - x₂ * y₁) by ring, v.map_mul, hcω,
      WithTop.coe_add] at key
    exact (WithTop.add_le_add_iff_left WithTop.coe_ne_top).1 key
  have hN : 4 ≤ k * 4 := by omega
  obtain ⟨ρ, y, hy0, hy⟩ := exists_ev_unit hL.1.ample G₀ hG₀ hN
  obtain ⟨x, hx0', hx⟩ := exists_ev G hG ρ
  have hx0 : v x = 0 := by
    obtain ⟨ρ', x', hx'0, hx'⟩ := exists_ev_unit hL.1.ample G hG hN
    obtain ⟨y', hy'0, hy'⟩ := exists_ev G₀ hG₀ ρ'
    have h₁ := A 4 _ (by omega) rfl ρ' ρ x' x y' y hx' hx hy' hy hy0
    have h₂ : (0 : WithTop ℚ) < v (x' * y - x * y') :=
      lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < k * 4)) h₁
    by_contra hne
    have h₃ : 0 < v (x * y') := by
      rw [v.map_mul]; exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne hx0' (Ne.symm hne)) hy'0
    have h₄ := v.map_lt_add h₂ h₃
    rw [sub_add_cancel, v.map_mul, hx'0, hy0, add_zero] at h₄
    exact lt_irrefl _ h₄
  have B : ∀ (σ : PSec D.toPre.P.L (k * 4)) (a b : F), Ev hϖ hv G σ a → Ev hϖ hv G₀ σ b → a * y = x * b := by
    intro σ a b ha hb
    refine sub_eq_zero.1 (eq_zero_of_val (v := v) (u := x * y) (N := k * 4)
      (by rw [v.map_mul, hx0, hy0, add_zero]) (by omega) fun n => ?_)
    obtain ⟨τ₁, hτ₁⟩ := exists_mul_pow hM σ ρ n
    obtain ⟨τ₂, hτ₂⟩ := exists_mul_pow hM ρ ρ n
    have := A (4 * (n + 1)) _ (by omega) (_root_.mul_assoc _ _ _) τ₁ τ₂ _ _ _ _ (ha.mul_pow hτ₁ hx) (hx.mul_pow hτ₂ hx)
      (hb.mul_pow hτ₁ hy) (hy.mul_pow hτ₂ hy) (by rw [v.map_mul, v.map_pow, hy0, nsmul_zero, add_zero])
    convert this using 2
    ring
  have hxne : x ≠ 0 := fun h => by rw [h, v.map_zero] at hx0; exact WithTop.top_ne_zero hx0
  have hyne : y ≠ 0 := fun h => by rw [h, v.map_zero] at hy0; exact WithTop.top_ne_zero hy0
  refine (eq_of_veryAmple hM (isAffineOpen_top _) (hL.1.ample _ D.toPre.P _ hN).2 1 d.b fun z => ?_).symm
  obtain ⟨J, hJ⟩ := exists_good' hM z
  refine ⟨J, hJ, Units.map (cstH (R := V) z).toMonoidHom (Units.mk0 (x / y) (div_ne_zero hxne hyne)) *
    val G (TWM.ιS hϖ hv).left z J ^ (k * 4) * (val G₀ (TWM.ιS hϖ hv).left z J ^ (k * 4))⁻¹, fun σ => ?_⟩
  obtain ⟨a, -, ha⟩ := exists_ev G hG σ
  obtain ⟨b, -, hb⟩ := exists_ev G₀ hG₀ σ
  have e : a = x / y * b := by
    have := B σ a b ha hb
    field_simp
    linear_combination this
  have ea := ha z J hJ
  have eb := hb z J hJ
  rw [hm] at ea
  rw [hob', hob] at eb
  rw [ea, eb, e, Units.val_mul, Units.val_mul, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, cst_eq, cst_eq,
    map_mul]
  have := Units.inv_mul (val G₀ (TWM.ιS hϖ hv).left z J ^ (k * 4))
  show _ = cstH z (x / y) * _ * _ * _
  linear_combination (-(cstH z (x / y) * cstH z b * (val G (TWM.ιS hϖ hv).left z J ^ (k * 4)).val)) * this
end GlobalTheory.UT.SmallPoint
