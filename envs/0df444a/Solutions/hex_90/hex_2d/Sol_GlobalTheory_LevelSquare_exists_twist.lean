-- Prove2me | solution 1 for GlobalTheory.LevelSquare.exists_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:09:07.022+00:00
-- url     : https://prove2.me/submissions/d6d717cd-d0b6-4b48-9ce1-97275cfad9dd

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_3e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverMove
import Definitions.hex_75.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaCosetNonvanishingOfHasTh
import Definitions.hex_af.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelEqOfPowEqOfHasTh
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_59.hex_fb.Thm_GlobalTheory_CommPairing_surj_fst
import Theorems.hex_fe.hex_83.Thm_GlobalTheory_CommutatorPairing_exists_ratio
import Theorems.hex_3c.hex_de.Thm_GlobalTheory_CommutatorPairing_surj_fst
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_64.hex_0e.Thm_GlobalTheory_SymLiftOdd_exists_ratio
import Theorems.hex_4a.hex_7f.Thm_GlobalTheory_SymLiftOdd_surj_fst
import Theorems.hex_c3.hex_99.Thm_GlobalTheory_ThetaAct_exists_ratio
import Theorems.hex_73.hex_41.Thm_GlobalTheory_ThetaCoord_exists_symLift_mulPull
import Theorems.hex_1a.hex_7c.Thm_GlobalTheory_ThetaCoord_exists_symLift_one
import Theorems.hex_0f.hex_9c.Thm_GlobalTheory_ThetaCoord_lift_fst_left
import Theorems.hex_ac.hex_df.Thm_GlobalTheory_ThetaCoord_sv_act
import Theorems.hex_50.hex_9f.Thm_GlobalTheory_ThetaCoord_sv_mulPull
import Theorems.hex_37.hex_ba.Thm_GlobalTheory_ThetaCoord_sv_of_isValueAt
import Theorems.hex_f8.hex_10.Thm_GlobalTheory_ThetaCoord_tval_mul
import Theorems.hex_67.hex_da.Thm_GlobalTheory_ThetaPtMove_sv_of_eq_mul
import Theorems.hex_bd.hex_b8.Thm_GlobalTheory_ThetaPtMove_sv_of_isValueAt
import Theorems.hex_00.hex_f2.Thm_GlobalTheory_UT_CoefBasic_pt_eq
import Theorems.hex_c8.hex_40.Thm_GlobalTheory_WeilMul_exists_ratio
import Theorems.hex_a2.hex_7d.Thm_GlobalTheory_exists_gen_negLB
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_9a.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_exists_ratio
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.LevelSquare
open Out ThetaCoord CommPairing VVRank
namespace GlobalTheory.LevelSquare
theorem _root_.solution (hG : GlobalFnsSt) {S : Scheme.{0}} (P : PolAV S) {T : Over S} {k : ℕ} (hk : Odd k) {I : Type}
    {x a : I → (T ⟶ P.A)} (ha : ∀ i, a i ^ k = 1) {c : I → Γ(T.left, ⊤)ˣ}
    (hc : ∀ i, WeilIs P.A P.L ((k : ℤ) ^ 2) (x i) (a i) (c i)) {v v' : I → Γ(T.left, ⊤)}
    (H : IsThetaPtOver P k x v) (H' : IsThetaPtOver P k (fun i => a i * x i) v') :
    ∃ κ : Γ(T.left, ⊤), ∀ i, v i = κ * (c i ^ ((k ^ 2 + 1) / 2) : Γ(T.left, ⊤)ˣ) * v' i := by
  have hL := P.isLB
  have := P.isAb.comm
  obtain ⟨th, s₁, α, τ, U, s₂, w, u, -, hα, hτ, hs₁, hU, hs₂, hw, hv⟩ := H
  obtain ⟨th', s₁', α', τ', U', s₂', w', u', hth', hα', hτ', hs₁', hU', hs₂', hw', hv'⟩ := H'
  obtain ⟨ρ, hρ⟩ := hth' th
  obtain ⟨ν, hν⟩ := exists_gen_negLB hG S P 1 T
  obtain ⟨o, ho, vo⟩ := exists_symLift_one hL hν (k ^ 2)
  obtain ⟨d, hd⟩ := CommutatorPairing.exists_ratio hL (fun _ _ _ => rfl) (fst T P.A).left (lift (𝟙 T) 1).left
    (by rw [← Over.comp_left, lift_fst]; rfl) (surj_fst hG P.isAb T) hα hα'
  obtain ⟨d', hd'⟩ := CommutatorPairing.exists_ratio hL (fun _ _ _ => rfl) (𝟙 T.left) (𝟙 T.left)
    (Category.comp_id _) (fun v => ⟨v, rfl⟩) hτ hτ'
  have main : ∀ i, w i * d' = ρ * d * (c i ^ ((k ^ 2 + 1) / 2) : Γ(T.left, ⊤)ˣ) * w' i := fun i => fn_ext fun z _ => by
    choose J hJ using fun χ : T.left ⟶ P.A.left => exists_chart hL (χ z)
    have hai : a i ^ k ^ 2 = 1 := by rw [sq, pow_mul, ha, one_pow]
    obtain ⟨θ, hθ, vθ⟩ := exists_symLift_mulPull P.isAb hL dvd_rfl hα' hai (ha i ▸ ho)
    have a₁ := tval_mul hG P.isAb hL hk.pow hai (hU i) hθ (hU' i) (hc i) (𝟙 T) hJ 1
    have a₂ := hd _ (lift (𝟙 T) (x i)).left z J hJ
    have a₃ := hd' _ (𝟙 _) z J hJ
    have b₁ := sv_act (hU i).pt_eq (hs₂ i) (𝟙 T) hJ 1
    have b₂ := sv_act (hU' i).pt_eq (hs₂' i) (𝟙 T) hJ 1
    have b₃ := sv_of_isValueAt (hw i) (𝟙 T) hJ
    have b₄ := sv_of_isValueAt (hw' i) (𝟙 T) hJ
    have b₅ := ThetaPtMove.sv_of_eq_mul hρ (lift (𝟙 T) (x i ^ k)).left z hJ
    rw [Category.id_comp, _root_.mul_one, vθ _ _ z J hJ, vo _ _ z J hJ, Category.id_comp, _root_.mul_one] at a₁
    rw [Category.id_comp, _root_.mul_one, sv_mulPull hs₁ _ hJ, b₅, lift_fst_left] at b₁
    rw [Category.id_comp, _root_.mul_one, sv_mulPull hs₁' _ hJ, mul_pow, ha, _root_.one_mul] at b₂
    rw [Category.id_comp, b₁] at b₃
    rw [Category.id_comp, b₂] at b₄
    rw [lift_fst_left] at a₂
    rw [Category.id_comp] at a₃
    have key : tval (U i) (lift (𝟙 T) (1 : T ⟶ P.A)).left z J * bval (b := 1) α (lift (𝟙 T) (x i)).left z J =
        gm (𝟙 T.left) z ⊤ d * gm (𝟙 T.left) z ⊤ (c i) ^ ((k ^ 2 + 1) / 2) *
          (tval (U' i) (lift (𝟙 T) (1 : T ⟶ P.A)).left z J * bval (b := 1) α' (lift (𝟙 T) (a i * x i)).left z J) := by
      apply Additive.ofMul.injective
      replace a₁ := congrArg Additive.ofMul a₁
      replace a₂ := congrArg Additive.ofMul a₂
      simp only [ofMul_mul, ofMul_inv, Over.id_left] at a₁ a₂ ⊢
      linear_combination (norm := abel) a₁ + a₂
    replace key := congrArg Units.val key
    replace a₃ := congrArg Units.val a₃
    simp only [Units.val_mul, Over.id_left] at key a₃ b₃ b₄
    refine (Units.mul_left_inj (val τ' (𝟙 T.left) z J)).1 ?_
    rw [gs_mul _ _ ⊤ trivial, gs_mul _ _ ⊤ trivial, gs_mul _ _ ⊤ trivial, gs_mul _ _ ⊤ trivial, gs_unit _ _ ⊤ trivial,
      gs_unit _ _ ⊤ trivial, gs_unit _ _ ⊤ trivial, map_pow]
    linear_combination (gs (𝟙 T.left) z ⊤ ρ * sv P.A th' (lift (𝟙 T) (x i ^ k)).left z J) * key - b₃ -
      gs (𝟙 T.left) z ⊤ (w i) * a₃ + (gs (𝟙 T.left) z ⊤ ρ * (gm (𝟙 T.left) z ⊤ d).val *
        (gm (𝟙 T.left) z ⊤ (c i) ^ ((k ^ 2 + 1) / 2)).val) * b₄
  refine ⟨u * ρ * d * (d'⁻¹ * u'⁻¹ : Γ(T.left, ⊤)ˣ), fun i => ?_⟩
  rw [hv, hv', (Units.eq_mul_inv_iff_mul_eq _).2 (main i), Units.val_mul]
  have := u'.inv_mul
  linear_combination (-(u * ρ * d * (d'⁻¹ : Γ(T.left, ⊤)ˣ) * (c i ^ ((k ^ 2 + 1) / 2) : Γ(T.left, ⊤)ˣ) * w' i : Γ(T.left, ⊤))) * this
end GlobalTheory.LevelSquare
