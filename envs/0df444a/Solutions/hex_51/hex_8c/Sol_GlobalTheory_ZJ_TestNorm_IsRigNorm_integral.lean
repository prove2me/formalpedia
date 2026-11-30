-- Prove2me | solution 1 for GlobalTheory.ZJ.TestNorm.IsRigNorm.integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:55:09.352465+00:00
-- url     : https://prove2.me/submissions/c830a57f-1c08-4c18-9e63-10606b2c0601

import Mathlib
import Definitions.hex_ac.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_CubicalExtendsSt
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_72.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsInverseExtensionProperClosure
import Definitions.hex_2f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyThetaExtensionTest
import Definitions.hex_69.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnEqOfFineCharts
import Definitions.hex_c6.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsRigNorm
import Theorems.hex_19.hex_d1.Thm_GlobalTheory_ZJ_TestNorm_wv_eq_of_extends
import Theorems.hex_b0.hex_4c.Thm_GlobalTheory_ZJ_TestNorm_IsLift_over
import Theorems.hex_ce.hex_59.Thm_GlobalTheory_ZJ_TestNorm_IsLift_centre
import Theorems.hex_74.hex_6a.Thm_GlobalTheory_ZJ_TestNorm_exists_lift
import Theorems.hex_84.hex_13.Thm_GlobalTheory_InvExt_isOpenImmersion_a
import Theorems.hex_bf.hex_27.Thm_GlobalTheory_ZJ_Core_Test_isSemiAbelian
import Theorems.hex_38.hex_ae.Thm_GlobalTheory_ZJ_Core_isOpenImmersion_a
import Theorems.hex_b4.hex_c5.Thm_GlobalTheory_ZJ_Core_isPullback_a
import Theorems.hex_d4.hex_c9.Thm_GlobalTheory_ZJ_CubeGen_exists_fac_of_closedPoint
import Theorems.hex_0d.hex_b0.Thm_GlobalTheory_ZJ_TestNorm_gen_mem
import Theorems.hex_06.hex_19.Thm_GlobalTheory_ZJ_TestNorm_un_integral
import Theorems.hex_3b.hex_d1.Thm_GlobalTheory_geometricallyIntegral_of_isSemiAbelian
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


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
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.TestNorm
open CubeGen
variable {p : ℕ} [Fact p.Prime]
variable {C : Core} {T : C.Theta} {y : Sp (OO p) ⟶ C.Z} (τ : C.Test y)
variable {τ} {c c' : Sp (OO p) ⟶ τ.H.left} {q q' : Sp (PadicAlgCl p) ⟶ pullback τ.H.hom (Out.jK τ.V)}
variable (E : T.Ext τ)
variable {E}
namespace GlobalTheory.ZJ.TestNorm
namespace IsRigNorm
theorem _root_.solution {ρ : ℝ} (hρ : IsRigNorm E ρ) {s : Sp (OO p) ⟶ C.A.left} (h : IsLift τ c q)
    (hs : c ≫ τ.f = s ≫ C.a) {a : E.L.L.ι} {b : T.L.L.ι} (ha : c (cPt p) ∈ E.L.L.U a)
    (hb : s (cPt p) ∈ T.L.L.U b) : wv E.w q a b = ρ := by
  have := C.isOpenImmersion_a
  have hG := τ.isSemiAbelian
  have := hG.smooth
  have := geometricallyIntegral_of_isSemiAbelian τ.H
  have hy : (s ≫ C.A.hom) ≫ C.U.ι = y := by
    rw [Category.assoc, ← C.isPullback_a.w, ← Category.assoc, ← hs, h.over]
  obtain ⟨y₁, hy₁⟩ := exists_fac_of_closedPoint τ.y₀ C.U (by
    rw [← h.centre]
    show (c ≫ τ.H.hom ≫ τ.y₀) (cPt p) ∈ C.U
    rw [← Category.assoc, h.1, τ.fac, ← hy]
    exact ((s ≫ C.A.hom) (cPt p)).2)
  let ψ : τ.H.left ⟶ C.A.left := C.isPullback_a.lift τ.f (τ.H.hom ≫ y₁) (by rw [τ.f_over, Category.assoc, hy₁])
  have hψ : ψ ≫ C.a = τ.f := C.isPullback_a.lift_fst _ _ _
  have hφ : jg τ ≫ ψ = τ.φ := (cancel_mono C.a).1 (by rw [Category.assoc, hψ, τ.φ_f])
  have he : eSec C.A ≫ C.A.hom = 𝟙 _ := Over.w η[C.A]
  let s₀ : Sp (OO p) ⟶ C.A.left := (s ≫ C.A.hom) ≫ eSec C.A
  obtain ⟨c₀, q₀, k₁, k₂, k₃⟩ := exists_lift τ (b := s₀ ≫ C.a) (x := gPt p ≫ s₀) (by
    rw [Category.assoc, C.isPullback_a.w, ← hy, ← Category.assoc]
    exact congrArg (· ≫ C.U.ι) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) he).trans (Category.comp_id _))))
    (Category.assoc _ _ _).symm
  have e₁ : c ≫ ψ = s := (cancel_mono C.a).1 (by rw [Category.assoc, hψ, hs])
  have e₂ : c₀ ≫ ψ = s₀ := (cancel_mono C.a).1 (by rw [Category.assoc, hψ, k₂])
  obtain ⟨a₀, ha₀⟩ := exists_chart E.L.isLB (c₀ (cPt p))
  obtain ⟨b₀, hb₀⟩ := exists_chart T.L.isLB (s₀ (cPt p))
  have e₃ := hρ c₀ q₀ (gPt p ≫ s ≫ C.A.hom) a₀ b₀ k₁ (k₃.trans (Category.assoc _ _ _).symm) ha₀
    (by rw [k₃]; exact gen_mem s₀ hb₀)
  have e₄ := un_integral (s ≫ C.A.hom) (U := LB.wchart T.L.L (fun _ : PUnit => eSec C.A) fun _ => b₀)
    (Set.mem_iInter.2 fun _ => hb₀) (T.L.rig.s fun _ => b₀)
  rw [← ((_root_.one_mul _).symm.trans (congrArg (· * _) e₄.symm)).trans e₃]
  exact wv_eq_of_extends E.L.isLB T.L.isLB E.w_gen (IsPullback.of_hasPullback τ.H.hom (Out.jK τ.V)) (eSec τ.H)
    (Over.w η[τ.H]) ψ hφ h.2 k₁.2 (h.1.trans k₁.1.symm) ha ha₀ (by rw [e₁]; exact hb) (by rw [e₂]; exact hb₀)
end IsRigNorm
end GlobalTheory.ZJ.TestNorm
