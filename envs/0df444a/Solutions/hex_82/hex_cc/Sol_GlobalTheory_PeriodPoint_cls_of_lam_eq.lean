-- Prove2me | solution 1 for GlobalTheory.PeriodPoint.cls_of_lam_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:23:25.988347+00:00
-- url     : https://prove2.me/submissions/b19ccf0a-99bc-4c2a-a5cf-3beb66f04c8e

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EqZeroOfForallAlgHomComplex
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_7c.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_HolFamilyOfIsPullback
import Definitions.hex_9e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsConstOfCover
import Definitions.hex_b5.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_WeilIsExpRiemannForm
import Definitions.hex_fb.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsOfDouble
import Theorems.hex_30.hex_e9.Thm_GlobalTheory_CechPic_cls_cube_two
import Theorems.hex_7f.hex_2a.Thm_GlobalTheory_CechPic_cls_linComb
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_3c.hex_22.Thm_GlobalTheory_CechPic_lam_mul_left
import Theorems.hex_24.hex_ed.Thm_GlobalTheory_CechPic_lam_one_left
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_4c.hex_95.Thm_GlobalTheory_CechPic_pull_lam
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.PeriodPoint
open CechPic
namespace GlobalTheory.PeriodPoint
theorem _root_.solution {S : Scheme.{0}} [IsLocallyNoetherian S] (laws : Out.Laws) (Q : Out.PolAV S) [IsCommMonObj Q.A]
    (hΘ : ∃ t : LB.Gen (Theta Q.A Q.L), t.IsGen) (PP : RigLB Q.A) (hs : PP.IsSymmetric)
    (h : LBIso (abelian₂ Q.A PP.L) (abelian₂ Q.A Q.L)) :
    2 • cls PP.L PP.isLB = 2 • cls Q.L Q.isLB ∧
      pull ((𝟙 Q.A : Q.A ⟶ Q.A) ^ 2).left (cls PP.L PP.isLB) = 4 • cls Q.L Q.isLB := by
  set l := cls Q.L Q.isLB with hl
  set p := cls PP.L PP.isLB with hp
  have hlam : ∀ x y : Q.A ⟶ Q.A, lam p x y = lam l x y := fun x y => by
    have h₁ := (cls_eq_iff (LB.isLB_linComb PP.isLB _ _) (LB.isLB_linComb Q.isLB _ _)).2 h
    have h₂ := congrArg (pull (lift x y).left)
      ((cls_cube_two PP.isLB _ _ _).symm.trans (h₁.trans (cls_cube_two Q.isLB _ _ _)))
    simpa only [pull_lam, lift_fst, lift_snd] using h₂
  have hz : ∀ (M : LB Q.A.left) (hM : M.IsLB), Out.Rigidified Q.A M → pull (1 : Q.A ⟶ Q.A).left (cls M hM) = 0 := by
    intro M hM hr
    have h₀ := (cls_eq_zero_iff (pull_isLB hM (eSec Q.A))).2 hr
    rw [cls_pull hM] at h₀
    rw [Hom.one_def, Over.comp_left, pull_comp]
    exact (congrArg _ h₀).trans (map_zero _)
  have hl0 : pull (1 : Q.A ⟶ Q.A).left l = 0 := hz Q.L Q.isLB Q.rigid
  have hp0 : pull (1 : Q.A ⟶ Q.A).left p = 0 := hz PP.L PP.isLB ⟨PP.rig, PP.rigGen⟩
  have hl2 : pull ((𝟙 Q.A : Q.A ⟶ Q.A) * 𝟙 Q.A).left l = 4 • l := by
    have h₀ := (cls_eq_zero_iff (LB.isLB_linComb Q.isLB _ _)).2 (laws.mulPull S Q 2)
    rw [cls_linComb Q.isLB, Fin.sum_univ_two] at h₀
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pull_id] at h₀
    have e : Out.mulA Q.A 2 = 𝟙 Q.A * 𝟙 Q.A := by rw [← pow_two]
    rw [e, ← hl] at h₀
    norm_num at h₀
    rw [add_neg_eq_zero] at h₀
    rw [← h₀]; rfl
  have hpi : pull ((𝟙 Q.A : Q.A ⟶ Q.A)⁻¹).left p = p := by
    obtain ⟨_, w, hw, -⟩ := hs
    have e := (cls_eq_iff PP.isLB (pull_isLB PP.isLB _)).2 ⟨w, hw⟩
    rw [cls_pull PP.isLB] at e
    rw [Hom.inv_def, Category.id_comp]
    exact e.symm
  have e₁ : lam l (𝟙 Q.A) (𝟙 Q.A) = 2 • l := by
    simp only [lam, hl2, Over.id_left, pull_id, hl0]; abel
  have e₂ : lam l (𝟙 Q.A)⁻¹ (𝟙 Q.A) = -(2 • l) := by
    have := lam_mul_left Q.isLB hΘ (𝟙 Q.A) (𝟙 Q.A)⁻¹ (𝟙 Q.A)
    rw [mul_inv_cancel, lam_one_left, ← hl, e₁] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  have e₃ : lam p (𝟙 Q.A)⁻¹ (𝟙 Q.A) = -(2 • p) := by
    simp only [lam, inv_mul_cancel, hpi, Over.id_left, pull_id, hp0]; abel
  have e₄ : 2 • p = 2 • l := neg_injective (e₃.symm.trans ((hlam _ _).trans e₂))
  refine ⟨e₄, ?_⟩
  have e₅ := (hlam (𝟙 Q.A) (𝟙 Q.A)).trans e₁
  simp only [lam, Over.id_left, pull_id, hp0] at e₅
  rw [pow_two]
  calc _ = (pull ((𝟙 Q.A : Q.A ⟶ Q.A) * 𝟙 Q.A).left p - p - p + 0) + 2 • p := by abel
    _ = 4 • l := by rw [e₅, e₄]; abel
end GlobalTheory.PeriodPoint
