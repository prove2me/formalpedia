-- Prove2me | solution 1 for GlobalTheory.EmbPull.secCoord_of_germ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:51:22.172153+00:00
-- url     : https://prove2.me/submissions/dcac4103-5365-4556-9304-1f9c7eb48ab7

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_06.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsNonvanishing
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_69.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSegreCoordinates
import Definitions.hex_7e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaEmbeddingSectionsBaseChangeAffine
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_8e.hex_1f.Thm_GlobalTheory_MulFinite_gs_appLE
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1d.hex_a1.Thm_GlobalTheory_SegreCoord_ev_eq
import Theorems.hex_a7.hex_d6.Thm_GlobalTheory_SegreCoord_gs_appLE
import Theorems.hex_70.hex_a0.Thm_GlobalTheory_SegreCoord_secCoord_mk
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.EmbPull
open ReciprocityTheory.ChartRestriction.G.Out VVRank TopologicalSpace
variable {X Y Y' : Scheme.{0}} {L : LB X} {K : Type} [Fintype K]
namespace GlobalTheory.EmbPull
theorem _root_.solution {φ : K → (Y ⟶ X)} {φ' : K → (Y' ⟶ X)} {ε : K → ℤ} {I : Type}
    {σ : I → (LB.LinComb L φ ε).Sec} {σ' : I → (LB.LinComb L φ' ε).Sec} {R : Type} [CommRing R]
    {x : Sp R ⟶ Y} {x' : Sp R ⟶ Y'} (e : ∀ k, x ≫ φ k = x' ≫ φ' k)
    (hσ : ∀ i y j, x y ∈ LB.wchart L φ j → gs x' y (LB.wchart L φ' j) ((σ' i).f j) = gs x y (LB.wchart L φ j) ((σ i).f j))
    {w : I → R} (H : SecCoord _ σ x w) : SecCoord _ σ' x' w := by
  obtain ⟨τ, hτ, H⟩ := H
  have mem : ∀ y j, x' y ∈ LB.wchart L φ' j → x y ∈ LB.wchart L φ j := fun y j hy =>
    Set.mem_iInter.2 fun k => by
      have : (x' ≫ φ' k) y ∈ L.U (j k) := Set.mem_iInter.1 hy k
      rw [← e] at this
      exact this
  have le : ∀ j : PUnit → K → L.ι, ((LB.LinComb L φ' ε).pull x').U j ≤ ((LB.LinComb L φ ε).pull x).U j :=
    fun j y hy => mem_pull.2 (mem y _ (mem_pull.1 hy))
  refine SegreCoord.secCoord_mk (fun j => resG (Sp R) (le j) (τ.s j).val)
    (fun y j => gs (𝟙 _) y _ (τ.s fun _ => j).val) (fun j y hy => gs_res _ y (le j) hy _) (fun y j hy => ?_)
    (fun y j j' hy hy' => ?_) (fun y j i hy => ?_)
  · have hy₁ : y ∈ ((LB.LinComb L φ ε).pull x).U (fun _ => j) := mem_pull.2 (mem y j hy)
    exact (congrArg IsUnit (gs_unit (𝟙 _) y _ hy₁ _)).mpr (Units.isUnit _)
  · have hy₁ : y ∈ ((LB.LinComb L φ ε).pull x).U (fun _ => j) := mem_pull.2 (mem y j hy)
    have hy₂ : y ∈ ((LB.LinComb L φ ε).pull x).U (fun _ => j') := mem_pull.2 (mem y j' hy')
    have q := gen_trans (φ := fun _ : PUnit => x) (ε := fun _ => 1) hτ (𝟙 _) y hy₁ hy₂
    refine (gs_unit (𝟙 _) y _ hy₁ _).trans ((congrArg Units.val q).trans ((Units.val_mul _ _).trans
      (congrArg₂ (· * ·) (congrArg Units.val ?_) (gs_unit (𝟙 _) y _ hy₂ _).symm)))
    unfold trF
    rw [Fintype.prod_unique, zpow_one, Category.id_comp]
    refine (gm_linComb L φ ε x y j j' (mem y j hy) (mem y j' hy')).trans
      (Eq.trans ?_ (gm_linComb L φ' ε x' y j j' hy hy').symm)
    simp only [e]
  · have hy' : y ∈ ((LB.LinComb L φ ε).pull x).U (fun _ => j) := mem_pull.2 (mem y j hy)
    have := congrArg (gs (𝟙 _) y _) (H i (fun _ => j) (fun z hz => mem_pull.1 hz))
    refine (hσ i y j (mem y j hy)).trans ((SegreCoord.gs_appLE x y _ hy' _).symm.trans
      (this.trans ((gs_mul _ y _ hy' _ _).trans (congrArg (· * _) ?_))))
    exact (gs_res _ y _ hy' _).trans (SegreCoord.ev_eq y _).symm
end GlobalTheory.EmbPull
