-- Prove2me | solution 1 for GlobalTheory.ZH.FrameNorm.torsFrame_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:53:34.20894+00:00
-- url     : https://prove2.me/submissions/11666b2e-505d-46db-bd25-2f6a857c9e05

import Mathlib
import Definitions.hex_0c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValUnitNeZero
import Definitions.hex_b3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitWeightZeroIntegralCoordsStatement
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_d2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormConstSec
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fe.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPosIsGreatestNormMulVecOnKer
import Theorems.hex_37.hex_fa.Thm_GlobalTheory_ZH_FrameNorm_comp_pow_left
import Theorems.hex_84.hex_59.Thm_GlobalTheory_ZH_FrameNorm_eSec_pow
import Theorems.hex_9b.hex_2c.Thm_GlobalTheory_ZH_FrameNorm_corr_val
import Theorems.hex_e5.hex_85.Thm_GlobalTheory_ZH_FrameNorm_mulGen_val
import Theorems.hex_fd.hex_87.Thm_GlobalTheory_ZH_FrameNorm_pullGen_val
import Theorems.hex_36.hex_c9.Thm_GlobalTheory_ZH_FrameNorm_exists_chart_pt
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_ef.hex_cf.Thm_GlobalTheory_ZH_FrameNorm_le_wchart
import Theorems.hex_2b.hex_5e.Thm_GlobalTheory_ZH_FrameNorm_val_res_pull
import Theorems.hex_5c.hex_50.Thm_GlobalTheory_ZH_FrameNorm_val_zpow
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory.ZH.FrameNorm
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.FrameNorm
open CrdCalc
variable {C : Type} [Field C] {X Y : Scheme.{0}}
variable {S : Scheme.{0}} (P : PolAV S) (rig : LB.Gen (P.L.pull (eSec P.A))) (y : Sp C ⟶ S)
namespace GlobalTheory.ZH.FrameNorm
theorem _root_.solution {n : ℕ} {a : baseOver S ⟶ P.A} {τ} (h : IsTorsFrame P rig n a τ) :
    ∃ α : LB.Gen (LB.LinComb P.L (K := Fin 2) ![𝟙 P.A.left, (𝟙 P.A ^ n).left] ![(n : ℤ) ^ 2, -1]), α.IsGen ∧
      (∀ m, ⊤ ≤ (y ≫ eSec P.A) ⁻¹ᵁ P.L.U m →
        valR (y ≫ eSec P.A) (LB.wchart P.L ![𝟙 P.A.left, (𝟙 P.A ^ n).left] fun _ => m) (α.s fun _ => m).val =
          rigVal P rig y m ^ n ^ 2 * (rigVal P rig y m)⁻¹) ∧
      ∃ m : Fin 2 → P.L.ι, ⊤ ≤ (y ≫ a.left) ⁻¹ᵁ P.L.U (m 0) ∧ ⊤ ≤ (y ≫ eSec P.A) ⁻¹ᵁ P.L.U (m 1) ∧
        valR y (LB.wchart P.L (fun _ : Fin 1 => a.left) fun _ => m 0) (τ.s fun _ => m 0).val ^ n ^ 2 =
          valR (y ≫ a.left) (LB.wchart P.L ![𝟙 P.A.left, (𝟙 P.A ^ n).left] m) (α.s m).val *
            rigVal P rig y (m 1) := by
  obtain ⟨hn, -, α, hα, h₀, h₁⟩ := h
  refine ⟨α, hα, fun m hm => ?_, ?_⟩
  · have hk : ∀ k, ⊤ ≤ (y ≫ eSec P.A ≫ ![𝟙 P.A.left, (𝟙 P.A ^ n).left] k) ⁻¹ᵁ P.L.U m := by
      intro k
      fin_cases k
      · exact hm
      · show ⊤ ≤ (y ≫ eSec P.A ≫ (𝟙 P.A ^ n).left) ⁻¹ᵁ P.L.U m
        rwa [eSec_pow]
    have hk' : ∀ k, ⊤ ≤ (y ≫ Sum.elim (fun _ : PUnit => eSec P.A) (fun _ : PUnit => eSec P.A) k) ⁻¹ᵁ P.L.U m := by
      rintro (k | k) <;> exact hm
    have e := corr_val h₀ y (fun _ => m) hk hk'
    refine (pullGen_val _ _ _ α _ y _ hk).symm.trans (e.trans ((mulGen_val _ _ _ _ _ _ _ y _ hk').trans ?_))
    have hw : ⊤ ≤ y ⁻¹ᵁ LB.wchart P.L (fun _ : PUnit => eSec P.A) fun _ => m := le_wchart fun _ => hm
    refine congrArg₂ (· * ·) ((val_zpow y hw _ _).trans ?_) ?_
    · rw [← zpow_natCast, Nat.cast_pow]
      rfl
    · rw [← zpow_neg_one]
      exact (congrArg (fun u : Γ(S, _)ˣ => valR y _ u.val) (zpow_neg_one _).symm).trans (val_zpow y hw _ _)
  · choose Jc hJc using fun χ : S ⟶ P.A.left => exists_chart_pt P.isLB (y ≫ χ)
    have e := corr_val h₁ y Jc (fun _ => hJc _) fun _ => hJc _
    have e₀ : a.left ≫ 𝟙 P.A.left = a.left := Category.comp_id _
    have e₁ : a.left ≫ (𝟙 P.A ^ n).left = 𝟙 S ≫ eSec P.A := comp_pow_left a n hn
    have hm : ⊤ ≤ (y ≫ eSec P.A) ⁻¹ᵁ P.L.U (Jc (𝟙 S ≫ eSec P.A)) := hJc (𝟙 S ≫ eSec P.A)
    refine ⟨fun k => Jc (a.left ≫ ![𝟙 P.A.left, (𝟙 P.A ^ n).left] k), hJc (a.left ≫ 𝟙 _), ?_, ?_⟩
    · show ⊤ ≤ (y ≫ eSec P.A) ⁻¹ᵁ P.L.U (Jc (a.left ≫ (𝟙 P.A ^ n).left))
      rwa [e₁]
    · have e' := e.trans (mulGen_val _ _ _ _ _ _ _ y _ fun _ => hJc _)
      show valR y (LB.wchart P.L (fun _ : Fin 1 => a.left) fun _ => Jc (a.left ≫ 𝟙 _))
        (τ.s fun _ => Jc (a.left ≫ 𝟙 _)).val ^ n ^ 2 = _ * rigVal P rig y (Jc (a.left ≫ (𝟙 P.A ^ n).left))
      rw [e₀, e₁]
      refine Eq.trans ?_ (e'.trans (congrArg₂ (· * ·) (pullGen_val _ _ _ α _ y _ fun _ => hJc _) ?_))
      · refine Eq.trans ?_ (val_zpow y (le_wchart fun _ => hJc _) _ _).symm
        rw [← zpow_natCast, Nat.cast_pow]
      · refine (val_zpow y (le_wchart fun _ => hJc _) _ _).trans ((zpow_one _).trans ?_)
        refine (val_res_pull y _ _ (le_wchart fun _ => hJc _) _).trans ?_
        exact congrArg (fun z => valR z _ _) (Category.comp_id y)
end GlobalTheory.ZH.FrameNorm
