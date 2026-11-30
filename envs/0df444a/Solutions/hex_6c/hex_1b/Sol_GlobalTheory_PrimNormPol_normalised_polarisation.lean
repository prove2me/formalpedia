-- Prove2me | solution 1 for GlobalTheory.PrimNormPol.normalised_polarisation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:05:53.856552+00:00
-- url     : https://prove2.me/submissions/d42eeef6-1bc3-4ff6-ab19-46f941c7f515

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_ee.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NormalisedPolarisation
import Theorems.hex_1f.hex_11.Thm_P2M_GlobalTheory_PrimNormPol_diff__self_668b8844cb5f
import Theorems.hex_6b.hex_a5.Thm_GlobalTheory_PrimNormPol_ptCls_one
import Theorems.hex_7b.hex_55.Thm_GlobalTheory_PrimNormPol_kTriv_norm
import Theorems.hex_22.hex_46.Thm_GlobalTheory_KerPow_HasGen_of_range
import Theorems.hex_2c.hex_7e.Thm_GlobalTheory_PrimNorm_exists_normalised_bundle
import Theorems.hex_8d.hex_ca.Thm_GlobalTheory_PrimNorm_hasGen_iff
import Theorems.hex_39.hex_76.Thm_GlobalTheory_PrimNorm_hasGen_nested
import Theorems.hex_ae.hex_64.Thm_GlobalTheory_PrimNorm_lbIso_iff
import Theorems.hex_15.hex_ca.Thm_GlobalTheory_PrimNorm_lbIso_nested
import Theorems.hex_f9.hex_91.Thm_GlobalTheory_PrimNorm_normCls_left
import Theorems.hex_8e.hex_53.Thm_GlobalTheory_PrimNorm_prod_square_id
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_77.hex_45.Thm_GlobalTheory_relAmple_finite_pow_iso
import Theorems.hex_f4.hex_07.Thm_P2M_GlobalTheory_PrimNorm_diff__comm_c1cdcfc1c35a
import Theorems.hex_ae.hex_d6.Thm_P2M_GlobalTheory_PrimNorm_diff__inv_inv_11404b858906
import Theorems.hex_b4.hex_cc.Thm_P2M_GlobalTheory_PrimNorm_diff__mul_right_0ce901a6f90a
import Theorems.hex_bb.hex_b5.Thm_P2M_GlobalTheory_PrimNorm_diff__ptCls_adj_af9daa558722
import Theorems.hex_12.hex_90.Thm_P2M_GlobalTheory_PrimNorm_diff__ptCls_d2e2402d09ba
import Theorems.hex_5b.hex_51.Thm_P2M_GlobalTheory_PrimNorm_diff__quadratic_0ff6f7f6382a
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.PrimNormPol
open GlobalTheory.MulPull GlobalTheory.PrimNorm
namespace GlobalTheory.PrimNormPol
theorem _root_.solution : Out.Laws → (∀ (S : Scheme.{0}) (P : Out.PolAV S) (M : LB P.A.left), M.IsLB → ∃ t : LB.Gen (Theta P.A M), t.IsGen) → ∀ (K : Type) [Field K] (P : Out.PolAV (Sp K)) (w w' : P.A ⟶ P.A), IsMonHom w → IsMonHom w' → w * w' = 𝟙 P.A → LBIso (cubeLB P.A ![fst P.A P.A ≫ w, snd P.A P.A] P.L) (cubeLB P.A ![fst P.A P.A, snd P.A P.A ≫ w'] P.L) → ∀ M : LB P.A.left, M = cubeLB P.A ![𝟙 P.A, w] P.L → M.IsLB ∧ Out.Rigidified P.A M ∧ Out.Sym P.A M ∧ Out.RelAmple P.A M ∧ Out.KTriv P.A M ∧ LBIso (abelian₂ P.A M) (abelian₂ P.A P.L) ∧ LBIso M (cubeLB P.A ![𝟙 P.A, w] M) ∧ LBIso (cubeLB P.A ![fst P.A P.A ≫ w, snd P.A P.A] M) (cubeLB P.A ![fst P.A P.A, snd P.A P.A ≫ w'] M) := by
  intro hLaws hTh K _ P w w' hw hw' hww ha M hM
  have := P.isAb.comm
  obtain ⟨Q, cub, hQL, hQs, hQΛ⟩ := exists_normalised_bundle hLaws.globalFns P.isAb P.isLB
    (hTh _ P _ P.isLB) w w' hww ha
  obtain ⟨QL, Qrig, QLB, Qgen⟩ := Q
  dsimp only at hQL hQΛ
  subst hQL
  subst hM
  have hL := P.isLB
  have hT := hTh _ P _ P.isLB
  have hc : ∀ (T : Over (Sp K)) (x y z : T ⟶ P.A), diff₃ (ptCls P.L T) x y z = 1 :=
    fun T x y z => diff₃_ptCls hL hT x y z
  have hd : ∀ (T : Over (Sp K)) (x y : T ⟶ P.A),
      diff₂ (fun q : T ⟶ P.A => normCls P.L w q.left) x y = diff₂ (ptCls P.L T) x y := by
    intro T x y
    have hf : (fun q : T ⟶ P.A => normCls P.L w q.left) =
        fun q => diff₂ (ptCls P.L T) q (postHom w T q) := funext fun q => normCls_left w q
    rw [hf]
    refine diff₂_quadratic (hc T) (postHom w T) (postHom w' T) (fun q => ?_)
      (fun a b => diff₂_ptCls_adj hL ha a b) x y
    show q ≫ w * q ≫ w' = q
    rw [Hom.mul_def, ← comp_lift, Category.assoc, ← Hom.mul_def, hww, Category.comp_id]
  have hsym : ∀ (T : Over (Sp K)) (q : T ⟶ P.A), normCls P.L w (q⁻¹).left = normCls P.L w q.left := by
    intro T q
    rw [normCls_left, normCls_left]
    change diff₂ (ptCls P.L T) q⁻¹ (postHom w T q⁻¹) = diff₂ (ptCls P.L T) q (postHom w T q)
    rw [map_inv]
    exact diff₂_inv_inv (hc T) _ _
  have hN : ∀ {Y : Scheme.{0}} {J : Type} [Fintype J] (ψ : J → (Y ⟶ P.A.left)) (δ : J → ℤ),
      ∏ k, normCls P.L w (ψ k) ^ δ k = 1 → HasGen (cubeLB P.A ![𝟙 P.A, w] P.L) ψ δ :=
    fun ψ δ h => hasGen_nested hL _ _ ψ δ h
  refine ⟨QLB, ⟨Qrig, Qgen⟩, ?_, ?_, kTriv_norm hL P.rigid P.ktriv w hd, hQΛ _ _ _, ?_, ?_⟩
  · intro s
    refine ⟨⊤, trivial, ?_⟩
    let q : Over.mk ((P.A.hom ⁻¹ᵁ ⊤).ι ≫ P.A.hom) ⟶ P.A := Over.homMk (P.A.hom ⁻¹ᵁ ⊤).ι
    have e : (q⁻¹).left = (P.A.hom ⁻¹ᵁ ⊤).ι ≫ (ι : P.A ⟶ P.A).left := by
      rw [Hom.inv_def, Over.comp_left]
      rfl
    have hq := hsym _ q
    rw [e] at hq
    refine hN _ _ ?_
    simp only [Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zpow_one, zpow_neg]
    rw [hq]
    exact mul_inv_cancel _
  ·
    have hfin : IsFinite (Over.Hom.left (𝟙 P.A)) := by
      rw [Over.id_left]
      infer_instance
    have hA1 := GlobalTheory.relAmple_finite_pow_iso (Sp K) P.A P.A (𝟙 P.A) P.L 2 two_pos P.isAb P.isAb hL hfin
    have hA2 := GlobalTheory.relAmple_finite_pow_iso (Sp K) P.A P.A (𝟙 P.A) (lbPow P.L 2) 2 two_pos P.isAb P.isAb
      (isLB_lbPow hL 2) hfin
    have hA3 := GlobalTheory.relAmple_finite_pow_iso (Sp K) P.A P.A (𝟙 P.A) _ 2 two_pos P.isAb P.isAb QLB hfin

    have hS : cls P.L (ι : P.A ⟶ P.A).left = cls P.L (Over.Hom.left (𝟙 P.A)) := by
      obtain ⟨U, hU, t, ht⟩ := P.sym (Classical.arbitrary _)
      have hall : ∀ y : P.A.left, (𝟙 P.A.left) y ∈ P.A.hom ⁻¹ᵁ U := fun y => by
        have hy : P.A.hom y = _ := Subsingleton.elim (P.A.hom y) (Classical.arbitrary (Sp K))
        show P.A.hom y ∈ U
        rw [hy]
        exact hU
      have H : GlobalTheory.KerPow.HasGen P.L (fun k => (P.A.hom ⁻¹ᵁ U).ι ≫ ![(ι : P.A ⟶ P.A).left, 𝟙 P.A.left] k)
          ![1, -1] := by
        have hfun : (fun k => (P.A.hom ⁻¹ᵁ U).ι ≫ ![(ι : P.A ⟶ P.A).left, 𝟙 P.A.left] k) =
            ![(P.A.hom ⁻¹ᵁ U).ι ≫ (ι : P.A ⟶ P.A).left, (P.A.hom ⁻¹ᵁ U).ι] := by
          funext k
          fin_cases k <;> simp
        rw [hfun]
        exact ⟨t, ht⟩
      have H' := GlobalTheory.KerPow.HasGen.of_range H (𝟙 P.A.left) hall (φ' := ![(ι : P.A ⟶ P.A).left, (Over.Hom.left (𝟙 P.A))])
        (fun k => by fin_cases k <;> simp)
      have hp := (hasGen_iff hL _ _).1 H'
      simp only [Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zpow_one, zpow_neg] at hp
      exact mul_inv_eq_one.mp hp
    have hsq : normCls P.L w (Over.Hom.left (𝟙 P.A)) ^ 2 = cls P.L (Over.Hom.left (𝟙 P.A)) ^ 2 := by
      have hx : ptCls P.L P.A (𝟙 P.A)⁻¹ = ptCls P.L P.A (𝟙 P.A) := by
        show cls P.L ((𝟙 P.A)⁻¹).left = cls P.L (Over.Hom.left (𝟙 P.A))
        rw [Hom.inv_def, Category.id_comp]
        exact hS
      have hself := diff₂_self (hc P.A) (ptCls_one hL P.rigid P.A) hx
      have hsplit : diff₂ (ptCls P.L P.A) (𝟙 P.A) (𝟙 P.A) =
          diff₂ (ptCls P.L P.A) (𝟙 P.A) (𝟙 P.A ≫ w) * diff₂ (ptCls P.L P.A) (𝟙 P.A) (𝟙 P.A ≫ w') := by
        rw [← diff₂_mul_right (hc P.A), Hom.mul_def, ← comp_lift, Category.assoc, ← Hom.mul_def, hww,
          Category.comp_id]
      have hsw : diff₂ (ptCls P.L P.A) (𝟙 P.A) (𝟙 P.A ≫ w') = diff₂ (ptCls P.L P.A) (𝟙 P.A) (𝟙 P.A ≫ w) := by
        rw [← diff₂_ptCls_adj hL ha, diff₂_comm]
      rw [hsw] at hsplit
      rw [normCls_left, pow_two, ← hsplit, hself]
    have hiso : LBIso (lbPow P.L 2) (lbPow (cubeLB P.A ![𝟙 P.A, w] P.L) 2) := by
      unfold lbPow
      refine LBIso.symm (lbIso_nested hL _ _ _ _ _ _ ?_)
      have h1 : normCls P.L w (𝟙 P.A.left) ^ 2 = cls P.L (𝟙 P.A.left) ^ 2 := by
        simpa only [Over.id_left] using hsq
      simpa [normCls] using h1
    have hLam2 := hA1.2.1.2 P.ample
    have hM2 := hA2.2.2.2 _ (isLB_lbPow QLB 2) hiso hLam2
    exact hA3.2.1.1 hM2
  · refine LBIso.symm (lbIso_nested hL _ _ _ _ _ _ ?_)
    have h1 : ∏ k : ULift.{0} (Finset (Fin 2)),
        normCls P.L w (psum P.A ![𝟙 P.A, w] k.down).left ^ ((-1 : ℤ) ^ (2 - k.down.card)) =
          diff₂ (ptCls P.L P.A) (𝟙 P.A) w :=
      (prod_square_id (𝟙 P.A) w (normCls P.L w)).trans (hd P.A _ _)
    have h2 : normCls P.L w (Over.Hom.left (𝟙 P.A)) = diff₂ (ptCls P.L P.A) (𝟙 P.A) w := by
      rw [normCls_left, Category.id_comp]
    have h3 : normCls P.L w (Over.Hom.left (𝟙 P.A)) = ∏ k : ULift.{0} (Finset (Fin 2)),
        cls P.L (psum P.A ![𝟙 P.A, w] k.down).left ^ ((-1 : ℤ) ^ (2 - k.down.card)) := by
      unfold normCls
      simp only [Over.id_left, Category.id_comp]
    exact h1.trans (h2.symm.trans h3)
  · refine (lbIso_iff QLB _ _ _ _).2 ?_
    have key : HasGen (cubeLB P.A ![𝟙 P.A, w] P.L)
        (Sum.elim (fun I : ULift.{0} (Finset (Fin 2)) => (psum P.A ![fst P.A P.A ≫ w, snd P.A P.A] I.down).left)
          (fun I : ULift.{0} (Finset (Fin 2)) => (psum P.A ![fst P.A P.A, snd P.A P.A ≫ w'] I.down).left))
        (Sum.elim (fun I : ULift.{0} (Finset (Fin 2)) => (-1 : ℤ) ^ (2 - I.down.card))
          (fun I => -((-1 : ℤ) ^ (2 - I.down.card)))) := by
      refine hN _ _ ?_
      rw [Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, zpow_neg, Finset.prod_inv_distrib]
      rw [prod_square_id, prod_square_id, hd, hd, diff₂_ptCls_adj hL ha]
      exact mul_inv_cancel _
    have hp := (hasGen_iff QLB _ _).1 key
    rw [Fintype.prod_sum_type] at hp
    simp only [Sum.elim_inl, Sum.elim_inr, zpow_neg, Finset.prod_inv_distrib] at hp
    exact mul_inv_eq_one.mp hp
end GlobalTheory.PrimNormPol
