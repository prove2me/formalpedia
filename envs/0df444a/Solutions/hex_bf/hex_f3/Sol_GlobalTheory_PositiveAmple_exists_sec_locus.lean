-- Prove2me | solution 1 for GlobalTheory.PositiveAmple.exists_sec_locus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:08:21.294017+00:00
-- url     : https://prove2.me/submissions/7ca511d1-070b-4e9a-bc42-0b8f0cd6eb49

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_6c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_UnimodularAndTangentOfIsAH
import Definitions.hex_29.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EvalDivOfIsHomogeneous
import Definitions.hex_19.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_RelAmpleThetaBundleProjectiveModel
import Definitions.hex_a1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsThetaSeriesApplyNeZeroOfLargeForm
import Definitions.hex_99.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearEquivOfLifting
import Definitions.hex_38.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HermFormSwapOfIsHermitian
import Definitions.hex_28.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsMonHomOfComplementary
import Definitions.hex_59.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleOfHermFormPos
import Theorems.hex_1b.hex_d0.Thm_P2M_GlobalTheory_PositiveAmple_valAt__g_linComb_1ba6c1faeffd
import Theorems.hex_23.hex_cb.Thm_GlobalTheory_PositiveAmple_top_le_preimage_linComb
import Theorems.hex_2c.hex_20.Thm_GlobalTheory_PositiveAmple_exists_sec_of_values
import Theorems.hex_0b.hex_e3.Thm_GlobalTheory_ComplexPoints_top_le_preimage_basicOpen_iff
import Theorems.hex_41.hex_1c.Thm_GlobalTheory_LatticeHom_le_preimage_nonzeroLocus_iff
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_91.hex_6b.Thm_GlobalTheory_ThetaAmple_top_le_preimage_iSup
import Theorems.hex_85.hex_a2.Thm_GlobalTheory_ThetaQuotient_exists_div_basicOpen
import Theorems.hex_d3.hex_8b.Thm_GlobalTheory_TorusEnd_exists_top_le_preimage_of_iSup_eq_top
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_c8.hex_67.Thm_GlobalTheory_top_le_preimage_basicOpen_iff
import Theorems.hex_10.hex_f4.Thm_GlobalTheory_top_le_preimage_inf
import Theorems.hex_65.hex_fe.Thm_GlobalTheory_top_le_preimage_mono
import Theorems.hex_17.hex_5b.Thm_P2M_GlobalTheory_ComplexPointsGroup_valAt__appLE_86929644a546
import Theorems.hex_c8.hex_5f.Thm_P2M_GlobalTheory_top_le_preimage_of_valAt__ne_zero_a6acb076de42
import Theorems.hex_51.hex_a2.Thm_P2M_GlobalTheory_valAt__appLE_1af07a5a9e22
import Theorems.hex_36.hex_3f.Thm_P2M_GlobalTheory_valAt__res_db2aea6d876c
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.PositiveAmple
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ}
namespace GlobalTheory.PositiveAmple
theorem _root_.solution [IsReduced A.left] [LocallyOfFiniteType A.hom] (u : HolUnif A L g) (hL : L.IsLB)
    (f : A ⟶ A) (F : (Fin g → ℂ) → (Fin g → ℂ)) (hF : ∀ z, u.ex (F z) = u.ex z ≫ f) (κ N : ℕ) {I : Type}
    (s : I → (lbPow L N).Sec) (hs : ⨆ i, Out.nonzeroLocus (s i) = ⊤) (θ : I → (Fin g → ℂ) → ℂ)
    (hθ : ∀ i, u.IsFnPow N (s i) (θ i)) (ψ : (Fin g → ℂ) → ℂ) (t : I → (lbPow L (κ * N)).Sec)
    (ht : ∀ i, u.IsFnPow (κ * N) (t i) fun z => θ i (F z) * ψ z) :
    ∃ r : (lbPow (LB.LinComb L (K := Fin 2) ![𝟙 A.left, f.left] ![(κ : ℤ), -1]) N).Sec,
      ∀ z, ⊤ ≤ (u.ex z).left ⁻¹ᵁ Out.nonzeroLocus r ↔ ψ z ≠ 0 := by
  set M := LB.LinComb L (K := Fin 2) ![𝟙 A.left, f.left] ![(κ : ℤ), -1] with hM
  have hFl : ∀ z, (u.ex z).left ≫ f.left = (u.ex (F z)).left := fun z => by rw [hF]; rfl
  have ch : ∀ (J : (lbPow M N).ι) z, ⊤ ≤ (u.ex z).left ⁻¹ᵁ (lbPow M N).U J ↔
      ⊤ ≤ (u.ex z).left ⁻¹ᵁ L.U (J PUnit.unit 0) ∧ ⊤ ≤ (u.ex (F z)).left ⁻¹ᵁ L.U (J PUnit.unit 1) := fun J z => by
    rw [Cartier.lbPow_U M N J, ← hFl]
    exact (top_le_preimage_linComb L _ _ _ _).trans Fin.forall_fin_two
  obtain ⟨r, hr⟩ := exists_sec_of_values (M := lbPow M N) u.ex u.ex_onto
    (fun J z => ψ z * (u.fr (J PUnit.unit 0) z ^ κ / u.fr (J PUnit.unit 1) (F z)) ^ N) (fun J J' z h => by
      obtain ⟨h₁, h₂⟩ := (top_le_preimage_inf _ _ _).1 h
      have a₀ := (top_le_preimage_inf _ _ _).2 ⟨((ch J z).1 h₁).1, ((ch J' z).1 h₂).1⟩
      have a₁ := (top_le_preimage_inf _ _ _).2 ⟨((ch J z).1 h₁).2, ((ch J' z).1 h₂).2⟩
      have e := valAt'_g_linComb L ![𝟙 A.left, f.left] ![(κ : ℤ), -1] (J PUnit.unit) (J' PUnit.unit)
        (u.ex z).left ((top_le_preimage_inf _ _ _).2 ⟨Cartier.lbPow_U M N J ▸ h₁, Cartier.lbPow_U M N J' ▸ h₂⟩)
      rw [valAt'_g_linComb M _ _ J J' _ h, Fintype.prod_unique, Category.comp_id]
      erw [e]
      rw [Fin.prod_univ_two, u.fr_compat _ _ _ a₀, u.fr_compat _ _ _ a₁]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Category.comp_id, hFl, zpow_natCast, zpow_neg, zpow_one]
      ring) (fun J z₀ h₀ => by
      obtain ⟨i, hi⟩ := TorusEnd.exists_top_le_preimage_of_iSup_eq_top (u.ex (F z₀)).left _ hs
      have l₀ : (lbPow M N).U J ≤ (lbPow L (κ * N)).U fun _ => J PUnit.unit 0 := by
        rw [Cartier.lbPow_U, Cartier.lbPow_U M N J]
        exact LB.wchart_le L ![𝟙 A.left, f.left] (J PUnit.unit) 0
      have l₁ : (lbPow M N).U J ≤ f.left ⁻¹ᵁ (lbPow L N).U fun _ => J PUnit.unit 1 := by
        rw [Cartier.lbPow_U, Cartier.lbPow_U M N J]
        exact LB.wchart_le L ![𝟙 A.left, f.left] (J PUnit.unit) 1
      have vb : ∀ z, ⊤ ≤ (u.ex z).left ⁻¹ᵁ (lbPow M N).U J →
          valAt' (u.ex z).left _ ((f.left.appLE _ _ l₁).hom ((s i).f _)) =
            θ i (F z) * u.fr (J PUnit.unit 1) (F z) ^ N := fun z hz => by
        rw [valAt'_appLE _ _ _ _ _ _ hz, hFl]
        exact hθ i _ _ (by rw [Cartier.lbPow_U]; exact ((ch J z).1 hz).2)
      obtain ⟨φ, hφ⟩ := ThetaQuotient.exists_div_basicOpen (resG _ l₀ ((t i).f _))
        ((f.left.appLE _ _ l₁).hom ((s i).f _))
      refine ⟨_, φ, Scheme.basicOpen_le _ _, ?_, fun z hz => ?_⟩
      · rw [top_le_preimage_basicOpen_iff, vb z₀ h₀]
        exact mul_ne_zero ((LatticeHom.le_preimage_nonzeroLocus_iff u hL (hθ i) _).1 hi)
          (pow_ne_zero _ (u.fr_ne _ _ ((ch J z₀).1 h₀).2))
      · have hz' := top_le_preimage_mono _ (Scheme.basicOpen_le _ _) hz
        have hb := (top_le_preimage_basicOpen_iff _ _ _).1 hz
        rw [vb z hz'] at hb
        rw [hφ _ hz, vb z hz', valAt'_res _ _ _ hz', ht i _ z (top_le_preimage_mono _ l₀ hz'), div_pow, ← pow_mul,
          _root_.mul_assoc, mul_div_mul_left _ _ (left_ne_zero_of_mul hb), mul_div_assoc])
  refine ⟨r, fun z => (ThetaAmple.top_le_preimage_iSup _ _).trans ⟨fun ⟨J, hJ⟩ => ?_, fun h => ?_⟩⟩
  · have h1 := (top_le_preimage_basicOpen_iff _ _ _).1 hJ
    rw [hr J z (top_le_preimage_of_valAt'_ne_zero _ h1)] at h1
    exact left_ne_zero_of_mul h1
  · obtain ⟨i, hi⟩ := TorusEnd.exists_top_le_preimage_of_iSup_eq_top (u.ex z).left _ hL.cover
    obtain ⟨j, hj⟩ := TorusEnd.exists_top_le_preimage_of_iSup_eq_top (u.ex (F z)).left _ hL.cover
    refine ⟨fun _ => ![i, j], ?_⟩
    refine (top_le_preimage_basicOpen_iff _ _ _).2
      ((hr (fun _ => ![i, j]) z ((ch (fun _ => ![i, j]) z).2 ⟨hi, hj⟩)).trans_ne ?_)
    exact mul_ne_zero h (pow_ne_zero _ (div_ne_zero (pow_ne_zero _ (u.fr_ne _ _ hi)) (u.fr_ne _ _ hj)))
end GlobalTheory.PositiveAmple
