-- Prove2me | solution 1 for GlobalTheory.CanonLB.isoOfGen_toSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:58:37.268241+00:00
-- url     : https://prove2.me/submissions/0c93493d-4022-4144-aeb4-90b70cff634b

import Mathlib
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Theorems.hex_72.hex_2e.Thm_GlobalTheory_CanonLB_coeff_eq_iso_mul
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_b6.hex_d3.Thm_GlobalTheory_LB_coord_isoOfGen_hom_app
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15


section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
namespace GlobalTheory
namespace TopForm
open LB
variable {k : Type} [CommRing k] {Y : Scheme.{0}} {p : Y ⟶ Sp k} {D : ℕ}
namespace IsFrame
variable {U U' U'' V W : Y.Opens} {ω : FormsOn p D U} {ω' : FormsOn p D U'} {ω'' : FormsOn p D U''}
end IsFrame
end TopForm
open TopForm LB CechPic TangentOrigin
variable {k : Type} [CommRing k] {Y : Scheme.{0}}
namespace CanonLB
variable {p : Y ⟶ Sp k} {D : ℕ} [SmoothOfRelativeDimension D p]
variable (K K' : CanonLB p D) {V W : Y.Opens}
private theorem eq_of_resG_eq_on_affine_cover {ι : Type} (U : ι → Y.Opens) (hU : ⨆ i, U i = ⊤) {V : Y.Opens}
    {a b : Γ(Y, V)}
    (h : ∀ (W : Y.Opens) (i : ι), IsAffineOpen W → ∀ (hW : W ≤ V), W ≤ U i → resG Y hW a = resG Y hW b) :
    a = b := by
  refine Y.sheaf.eq_of_locally_eq' (fun W : {W : Y.Opens // IsAffineOpen W ∧ W ≤ V ∧ ∃ i, W ≤ U i} => W.1) V
    (fun W => homOfLE W.2.2.1) ?_ a b fun W => h W.1 W.2.2.2.choose W.2.1 W.2.2.1 W.2.2.2.choose_spec
  intro x hx
  have hxU : x ∈ ⨆ i, U i := by rw [hU]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hxU
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ V ⊓ U i from ⟨hx, hi⟩) (V ⊓ U i).2
  have hWV' : W ≤ V ⊓ U i := hWV
  exact Opens.mem_iSup.2 ⟨⟨W, hW, hWV'.trans inf_le_left, i, hWV'.trans inf_le_right⟩, hxW⟩
end CanonLB
namespace LB
variable {L : LB Y} {T : Scheme.{0}}
end LB
namespace CanonLB
variable {p : Y ⟶ Sp k} {D : ℕ} [SmoothOfRelativeDimension D p] (K K' : CanonLB p D) {L : LB Y}
  {V W : Y.Opens}
section Point
variable {F : Type} [CommRing F]
end Point
end CanonLB
namespace TopForm
variable {p : Y ⟶ Sp k} {D : ℕ} {U V : Y.Opens}
end TopForm
namespace CanonLB
variable {p : Y ⟶ Sp k} {D : ℕ} [SmoothOfRelativeDimension D p] (K : CanonLB p D) {L : LB Y}
  {V : Y.Opens}
end CanonLB
namespace CanonLB
example {p : Y ⟶ Sp k} [SmoothOfRelativeDimension 1 p] (K : CanonLB p 1) (i j : K.bundle.ι)
    (x : Γ(Y, K.bundle.U i)) (y : Γ(Y, K.bundle.U j)) (hx : K.om i = dOn p ![x])
    (hy : K.om j = dOn p ![y])
    (e : resG Y (inf_le_left : K.bundle.U i ⊓ K.bundle.U j ≤ _) x * resG Y inf_le_right y = 1) :
    (K.bundle.g i j).val = -resG Y inf_le_right y ^ 2 := by
  have h₁ := K.jacobian_inv i inf_le_left _ _ e
  have h₂ : K.jacobian i inf_le_left ![resG Y (inf_le_left : _ ⊓ K.bundle.U j ≤ _) x] = 1 := by
    rw [← K.coeff_om i inf_le_left, hx, resForm_dOn, jacobian]
    simp only [Matrix.vec_single_eq_const, Function.const_apply]
  have h₃ : K.jacobian j inf_le_right ![resG Y (inf_le_right : K.bundle.U i ⊓ _ ≤ _) y] = 1 := by
    rw [← K.coeff_om j inf_le_right, hy, resForm_dOn, jacobian]
    simp only [Matrix.vec_single_eq_const, Function.const_apply]
  rwa [K.jacobian_change i j _ inf_le_right, h₂, h₃, mul_one, mul_one, resG_self] at h₁
section AffineSpace
open MvPolynomial
variable (k) (D : ℕ)
example : (affineSpace k D).jacobian PUnit.unit le_rfl (fun a => polyFn (X a)) = 1 := by
  refine (jacobian_affineSpace _).trans (Eq.trans ?_ (map_one polyFn))
  rw [← Matrix.det_one (n := Fin D)]
  congr 2
  ext a b : 2
  simp [Matrix.one_apply, Pi.single_apply]
example : (affineSpace k 2).jacobian PUnit.unit le_rfl (fun a => polyFn (![X 1, X 0] a)) = -1 := by
  rw [jacobian_affineSpace]
  simp [Matrix.det_fin_two]
  rfl
example : (affineSpace k 1).jacobian PUnit.unit le_rfl (fun a => polyFn (![X 0 ^ 2] a)) =
    2 * polyFn (X 0) := by
  rw [jacobian_affineSpace]
  simp [map_ofNat]
  rfl
example : VanishesAlong (polySec (X 0 ^ 2 - 1 : MvPolynomial (Fin 1) k))
      (spMap (eval fun _ => 1)) ∧
    (affineSpace k 1).jacVal (fun a => polySec (![X 0 ^ 2 - 1] a)) (spMap (eval fun _ => 1))
      PUnit.unit PUnit.unit le_rfl le_rfl = 2 := by
  refine ⟨(vanishesAlong_iff_evalPt _ _ PUnit.unit le_rfl).2
    ((evalPt_spMap _ _).trans (by simp)), ?_⟩
  rw [jacVal_affineSpace]
  simp
end AffineSpace
end CanonLB
end GlobalTheory
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory
open TopForm LB CechPic TangentOrigin
variable {k : Type} [CommRing k] {Y : Scheme.{0}}
open GlobalTheory.CanonLB
variable {p : Y ⟶ Sp k} {D : ℕ} [SmoothOfRelativeDimension D p]
variable (K K' : CanonLB p D) {V W : Y.Opens}
namespace GlobalTheory.CanonLB
theorem _root_.solution (η : FormsOn p D V) :
    (isoOfGen K.isLB K'.isLB (K.iso K') (K.iso_isGen K')).hom.app V (K.toSec V η) =
      K'.toSec V η := by
  refine sec_ext fun a => ?_
  refine eq_of_resG_eq_on_affine_cover K.bundle.U K.isLB.1 fun W b hW e hb => ?_
  rw [coord_isoOfGen_hom_app K.isLB K'.isLB (K.iso K') (K.iso_isGen K') _ a b e
    (le_inf (e.trans inf_le_left) hb) (le_inf (e.trans inf_le_right) hb)]
  rw [coord_toSec, coord_toSec, K.resG_coeff, K'.resG_coeff, resForm_resForm, resForm_resForm]
  exact (K.coeff_eq_iso_mul K' a b _ _ _).symm
end GlobalTheory.CanonLB
