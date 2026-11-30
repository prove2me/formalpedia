-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.generic_translate_weights_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:43:01.946288+00:00
-- url     : https://prove2.me/submissions/7277ae0f-18a4-465e-9355-c20588a5ff0f

import Definitions.hex_e2.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_SubstitutionPreservesOfGenerators
import Definitions.hex_d6.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_GeneratedModuleWeightLemmaOfInterfaces
import Theorems.hex_1e.hex_0b.Thm_Formalism_MainNotions_G_GLWeightTheory_genericMatrixInverse_mul
import Theorems.hex_94.hex_9a.Thm_Formalism_MainNotions_G_GLWeightTheory_genericMatrix_mul_inverse
import Theorems.hex_a3.hex_c4.Thm_Formalism_MainNotions_G_GLWeightTheory_generated_submodule_stable
import Theorems.hex_13.hex_d7.Thm_Formalism_MainNotions_G_GLWeightTheory_self_mem_generated_submodule
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_84.hex_3b.Thm_Formalism_MainNotions_G_GLWeightTheory_map_matrixSubst
import Theorems.hex_ae.hex_cb.Thm_Formalism_MainNotions_G_GLWeightTheory_matrixSubst_C
import Theorems.hex_89.hex_4a.Thm_Formalism_MainNotions_G_GLWeightTheory_matrixSubst_comp
import Theorems.hex_55.hex_ab.Thm_Formalism_MainNotions_G_GLWeightTheory_matrixSubst_map
import Theorems.hex_17.hex_9f.Thm_Formalism_MainNotions_G_GLWeightTheory_matrixSubst_one
import Theorems.hex_78.hex_8b.Thm_Formalism_MainNotions_G_GLWeightTheory_scalarExtension_monomial_weights
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {R : Type} [Field R] {ι : Type} [Fintype ι] (LL : Letters ι) {n : ℕ} (S : Set ι)
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (hT : TransvectionExpansion) (hTo : TorusActsThroughWeight) (hGr : BinomialStableContainsComponents) (G : MvPolynomial (ι × Fin n) R) :
    ∀ m ∈ (genericTranslate LL S G).support, wtS LL S m ∈ polWts LL S (polGenSub R LL S G) := by
  classical
  set W := polGenSub R LL S G with hWdef
  have hW2 : ∀ a k, ∀ x ∈ W, binomPol R LL S a k x ∈ W := fun a k x hx =>
    generated_submodule_stable LL S G (binomPol R LL S a k) (Or.inr ⟨a, k, rfl⟩) x hx
  have hWd : ∀ a b k, a ≠ b → ∀ x ∈ W, divPow R LL S a b k x ∈ W := fun a b k hab x hx =>
    generated_submodule_stable LL S G (divPow R LL S a b k) (Or.inl ⟨a, b, k, hab, rfl⟩) x hx
  haveI hdom : IsDomain (GLCoord R n) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors
      (Matrix.det_mvPolynomialX_ne_zero (Fin n) R : (genMat R n).det ≠ 0))
  let K := FractionRing (GLCoord R n)
  let ψ : GLCoord R n →+* K := algebraMap (GLCoord R n) K
  have hψ : Function.Injective ψ := IsFractionRing.injective (GLCoord R n) K
  let φ : R →+* K := ψ.comp (coefficientMap R n)
  have good_of : ∀ h h' : Matrix (Fin n) (Fin n) K,
      (∀ w ∈ W, matrixSubst LL S φ h h' w ∈ scalarExtension φ W) → SubstitutionPreservesExtension LL S φ W h h' := by
    intro h h' hw
    unfold SubstitutionPreservesExtension
    intro x hx
    rw [scalarExtension] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, hwW, rfl⟩ := hy
      rw [matrixSubst_map]
      exact hw w hwW
    | zero => simp
    | add y z _ _ hy hz =>
      rw [map_add]
      exact Submodule.add_mem _ hy hz
    | smul c y _ hy =>
      rw [MvPolynomial.smul_eq_C_mul, map_mul, matrixSubst_C, RingHom.id_apply, ← MvPolynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ c hy
  have good_mul : ∀ h1 h1' h2 h2' : Matrix (Fin n) (Fin n) K, SubstitutionPreservesExtension LL S φ W h1 h1' →
      SubstitutionPreservesExtension LL S φ W h2 h2' → SubstitutionPreservesExtension LL S φ W (h1 * h2) (h2' * h1') := by
    intro h1 h1' h2 h2' g1 g2
    unfold SubstitutionPreservesExtension at g1 g2 ⊢
    intro x hx
    rw [← matrixSubst_comp]
    exact g1 _ (g2 x hx)
  have good_tr : ∀ (a b : Fin n), a ≠ b → ∀ t : K,
      SubstitutionPreservesExtension LL S φ W (Matrix.transvection a b t) (Matrix.transvection a b (-t)) := by
    intro a b hab t
    apply good_of
    intro w hw
    rw [hT R K ι LL n S φ a b hab t w (w.totalDegree + 1) (Nat.lt_succ_self _)]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [← MvPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hWd a b k hab w hw, rfl⟩)
  have good_diag : ∀ u : Fin n → Kˣ, SubstitutionPreservesExtension LL S φ W (Matrix.diagonal fun a => ((u a : Kˣ) : K))
      (Matrix.diagonal fun a => (((u a)⁻¹ : Kˣ) : K)) := by
    intro u
    apply good_of
    intro w hw
    rw [MvPolynomial.as_sum w, map_sum]
    have hmono : ∀ m ∈ w.support, matrixSubst LL S φ (Matrix.diagonal fun a => ((u a : Kˣ) : K))
        (Matrix.diagonal fun a => (((u a)⁻¹ : Kˣ) : K)) (MvPolynomial.monomial m (w.coeff m)) =
        (((∏ a, u a ^ (wtS LL S m a) : Kˣ) : K)) • MvPolynomial.map φ (MvPolynomial.monomial m (w.coeff m)) := by
      intro m _
      rw [hTo R K ι LL n S φ u m (w.coeff m), MvPolynomial.map_monomial, MvPolynomial.smul_monomial,
        smul_eq_mul]
      congr 1
      exact mul_comm _ _
    rw [Finset.sum_congr rfl hmono,
      ← Finset.sum_fiberwise_of_maps_to (g := fun m => wtS LL S m) (t := w.support.image (fun m => wtS LL S m))
        (fun m hm => Finset.mem_image_of_mem _ hm)]
    refine Submodule.sum_mem _ fun ν _ => ?_
    convert Submodule.smul_mem _ (((∏ a, u a ^ (ν a) : Kˣ) : K))
      (show MvPolynomial.map φ (weightComponent LL S ν w) ∈ scalarExtension φ W by
        rw [scalarExtension]
        exact Submodule.subset_span ⟨_, hGr R ι LL n S W hW2 w hw ν, rfl⟩) using 1
    unfold weightComponent
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr ?_ fun m hm => ?_
    · ext m
      simp
    · rw [(Finset.mem_filter.mp hm).2]
  have good_list : ∀ l : List (Matrix.TransvectionStruct (Fin n) K),
      SubstitutionPreservesExtension LL S φ W (l.map Matrix.TransvectionStruct.toMatrix).prod
        (l.reverse.map fun t => Matrix.transvection t.i t.j (-t.c)).prod ∧
      (l.map Matrix.TransvectionStruct.toMatrix).prod *
        (l.reverse.map fun t => Matrix.transvection t.i t.j (-t.c)).prod = 1 ∧
      (l.reverse.map fun t => Matrix.transvection t.i t.j (-t.c)).prod *
        (l.map Matrix.TransvectionStruct.toMatrix).prod = 1 := by
    intro l
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.reverse_nil]
      refine ⟨?_, mul_one 1, mul_one 1⟩
      unfold SubstitutionPreservesExtension
      intro x hx
      rw [matrixSubst_one, MvPolynomial.map_id]
      exact hx
    | cons t l ih =>
      obtain ⟨hg, h1, h2⟩ := ih
      have ht1 : t.toMatrix * Matrix.transvection t.i t.j (-t.c) = 1 := by
        exact t.mul_inv
      have ht2 : Matrix.transvection t.i t.j (-t.c) * t.toMatrix = 1 := by
        exact t.inv_mul
      simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.prod_append,
        List.map_nil, List.prod_nil, mul_one]
      generalize (l.map Matrix.TransvectionStruct.toMatrix).prod = P at hg h1 h2 ⊢
      generalize (l.reverse.map fun t => Matrix.transvection t.i t.j (-t.c)).prod = P' at hg h1 h2 ⊢
      refine ⟨good_mul _ _ _ _ (good_tr t.i t.j t.hij t.c) hg, ?_, ?_⟩
      · rw [mul_assoc, ← mul_assoc P, h1, one_mul, ht1]
      · rw [mul_assoc, ← mul_assoc (Matrix.transvection t.i t.j (-t.c)), ht2, one_mul, h2]
  set A : Matrix (Fin n) (Fin n) K := (genericMatrixInverse R n).map ψ with hAdef
  set A' : Matrix (Fin n) (Fin n) K := (genericMatrixRootWeights R n).map ψ with hA'def
  have hAA' : A * A' = 1 := by
    rw [hAdef, hA'def, ← Matrix.map_mul, genericMatrixInverse_mul, Matrix.map_one _ (map_zero ψ) (map_one ψ)]
  have hA'A : A' * A = 1 := by
    rw [hAdef, hA'def, ← Matrix.map_mul, genericMatrix_mul_inverse, Matrix.map_one _ (map_zero ψ) (map_one ψ)]
  obtain ⟨l1, l2, D, hAdec⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A
  obtain ⟨g1, e1, f1⟩ := good_list l1
  obtain ⟨g2, e2, f2⟩ := good_list l2
  generalize (l1.map Matrix.TransvectionStruct.toMatrix).prod = P1 at hAdec g1 e1 f1
  generalize (l1.reverse.map fun t => Matrix.transvection t.i t.j (-t.c)).prod = P1' at g1 e1 f1
  generalize (l2.map Matrix.TransvectionStruct.toMatrix).prod = P2 at hAdec g2 e2 f2
  generalize (l2.reverse.map fun t => Matrix.transvection t.i t.j (-t.c)).prod = P2' at g2 e2 f2
  have hdiag : Matrix.diagonal D = P1' * A * P2' := by
    rw [hAdec, ← mul_assoc, ← mul_assoc, f1, one_mul, mul_assoc, e2, mul_one]
  have hDinv : Matrix.diagonal D * (P2 * A' * P1) = 1 := by
    rw [hdiag]
    simp only [mul_assoc]
    rw [← mul_assoc P2' P2, f2, one_mul, ← mul_assoc A A', hAA', one_mul, f1]
  have hD0 : ∀ a, D a ≠ 0 := by
    intro a h0
    have h3 := congrFun (congrFun hDinv a) a
    rw [Matrix.diagonal_mul, h0, zero_mul, Matrix.one_apply_eq] at h3
    exact zero_ne_one h3
  let u : Fin n → Kˣ := fun a => Units.mk0 (D a) (hD0 a)
  have gd := good_diag u
  have hu1 : (Matrix.diagonal fun a => ((u a : Kˣ) : K)) = Matrix.diagonal D := by
    ext i j
    simp [u, Matrix.diagonal_apply]
  have hu2 : (Matrix.diagonal fun a => (((u a)⁻¹ : Kˣ) : K)) = Matrix.diagonal fun a => (D a)⁻¹ := by
    ext i j
    simp [u, Matrix.diagonal_apply]
  rw [hu1, hu2] at gd
  have gA := good_mul _ _ _ _ (good_mul _ _ _ _ g1 gd) g2
  have hX : P2' * ((Matrix.diagonal fun a => (D a)⁻¹) * P1') = A' := by
    have hdd : Matrix.diagonal D * Matrix.diagonal (fun a => (D a)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext a
      exact mul_inv_cancel₀ (hD0 a)
    have hAX : A * (P2' * ((Matrix.diagonal fun a => (D a)⁻¹) * P1')) = 1 := by
      rw [hAdec]
      simp only [mul_assoc]
      rw [← mul_assoc P2 P2', e2, one_mul, ← mul_assoc (Matrix.diagonal D), hdd, one_mul, e1]
    calc P2' * ((Matrix.diagonal fun a => (D a)⁻¹) * P1')
        = (A' * A) * (P2' * ((Matrix.diagonal fun a => (D a)⁻¹) * P1')) := by rw [hA'A, one_mul]
      _ = A' := by rw [mul_assoc, hAX, mul_one]
  rw [← hAdec, hX] at gA
  have hGW : MvPolynomial.map φ G ∈ scalarExtension φ W := Submodule.subset_span ⟨G, self_mem_generated_submodule LL S G, rfl⟩
  have hHK : MvPolynomial.map ψ (genericTranslate LL S G) ∈ scalarExtension φ W := by
    rw [genericTranslate, map_matrixSubst, ← hAdef, ← hA'def, ← matrixSubst_map]
    exact gA _ hGW
  intro m hm
  have hsupp : m ∈ (MvPolynomial.map ψ (genericTranslate LL S G)).support := by
    rwa [MvPolynomial.support_map_of_injective _ hψ]
  exact scalarExtension_monomial_weights (LL := LL) (S := S) (φ := φ) (W := W) hGr hW2 _ hHK m hsupp
end Formalism.MainNotions.G.GLWeightTheory
