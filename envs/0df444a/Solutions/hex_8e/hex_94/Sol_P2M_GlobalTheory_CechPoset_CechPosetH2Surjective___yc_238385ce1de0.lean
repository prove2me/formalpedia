-- Prove2me | solution 1 for P2M_GlobalTheory_CechPoset_CechPosetH2Surjective___yc_238385ce1de0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:33:42.601841+00:00
-- url     : https://prove2.me/submissions/c252781e-9f45-43e2-8977-6d28918537bf

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_a6.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardNonempty
import Definitions.hex_92.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosetTwoCocycleEqCechImageAddCoboundary
import Theorems.hex_37.hex_64.Thm_GlobalTheory_CechPoset_CechPosetH2Surjective_four
import Theorems.hex_b6.hex_68.Thm_GlobalTheory_CechPoset_CechPosetH2Surjective_yc_term
import Theorems.hex_60.hex_da.Thm_GlobalTheory_CechPoset_CechPosetH2Surjective_erase4
import Theorems.hex_e8.hex_5e.Thm_GlobalTheory_CechPoset_CechPosetH2Surjective_sign4
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_dd.hex_d1.Thm_P2M_GlobalTheory_CechPoset___apply_40f463f33c08
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CechPoset
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CechPoset
open GlobalTheory.CechPoset.CechPosetH2Surjective
variable {κ : Type} [LinearOrder κ] {R : Type} [CommRing R] {F : (NE κ)ᵒᵖ ⥤ CommAlgCat.{0} R}
namespace GlobalTheory.CechPoset.CechPosetH2Surjective
theorem _root_.solution (w : Z2 F) : δ F 2 (yc w.1) = 0 := by
  funext t
  obtain ⟨S, hS⟩ := t
  obtain ⟨i0, i1, i2, i3, h01, h12, h23, rfl⟩ := four hS
  rw [δ_apply, Pi.zero_apply]
  obtain ⟨e0, e1', e2', e3⟩ := erase4 h01 h12 h23
  obtain ⟨s0, s1, s2, s3⟩ := sign4 h01 h12 h23
  let T : {s : Finset κ // s.card = 2 + 1 + 1} := ⟨{i0, i1, i2, i3}, hS⟩
  let G : κ → F.obj (ne T.1 (card_nonempty T)) := fun y => if h : y ∈ T.1 then
    GlobalTheory.cubeSign T.1 y • mp F (homOf (a := ne _ (card_nonempty (GlobalTheory.Cube.eraseIdx T ⟨y, h⟩)))
      (b := ne _ (card_nonempty T)) (Finset.erase_subset y T.1)) (yc w.1 (GlobalTheory.Cube.eraseIdx T ⟨y, h⟩)) else 0
  have hG : ∀ y (h : y ∈ T.1) {i j k : κ}, T.1.erase y = {i, j, k} → i < j → j < k →
      G y = GlobalTheory.cubeSign T.1 y • -V w.1 k j i (ne T.1 (card_nonempty T)) := by
    intro y h i j k e hij hjk
    simp only [G, dif_pos h]
    rw [yc_term w T ⟨y, h⟩ e hij hjk]
  rw [show (∑ i : T.1, _) = ∑ i : T.1, G i from Finset.sum_congr rfl fun i _ => (dif_pos i.2).symm]
  rw [Finset.sum_coe_sort T.1 G]
  have m : ∀ y ∈ ({i0, i1, i2, i3} : Finset κ), y ∈ T.1 := fun _ h => h
  have h02 := h01.trans h12; have h13 := h12.trans h23; have h03 := h01.trans h13
  show ∑ y ∈ ({i0, i1, i2, i3} : Finset κ), G y = 0
  rw [Finset.sum_insert (by simp [h01.ne, h02.ne, h03.ne]), Finset.sum_insert (by simp [h12.ne, h13.ne]),
    Finset.sum_pair h23.ne]
  rw [hG i0 (m _ (by simp)) e0 h12 h23, hG i1 (m _ (by simp)) e1' h02 h23, hG i2 (m _ (by simp)) e2' h01 h13,
    hG i3 (m _ (by simp)) e3 h01 h12]
  simp only [T, s0, s1, s2, s3, V, one_smul, neg_smul]
  abel
end GlobalTheory.CechPoset.CechPosetH2Surjective
