-- Prove2me | solution 1 for GlobalTheory.NormalDescent.mem_of_forall_mem_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:22:14.564663+00:00
-- url     : https://prove2.me/submissions/d557115e-6d78-490a-975f-f7ab04dbef8b

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_e6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraMapNormCoeff
import Definitions.hex_4f.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemBasicOpenOfMemBasicOpenNormCoeff
import Theorems.hex_ef.hex_cc.Thm_GlobalTheory_NormalDescent_exists_mul_pow_mem_map
import Theorems.hex_1e.hex_d0.Thm_GlobalTheory_NormalDescent_exists_monic_coeff_mem
import Theorems.hex_23.hex_91.Thm_GlobalTheory_NormalDescent_mem_of_aeval_eq_zero
import Theorems.hex_2b.hex_85.Thm_GlobalTheory_NormalDescent_coeff_prod_X_sub_C_mem
import Theorems.hex_22.hex_07.Thm_GlobalTheory_NormalDescent_aeval_eq_zero_of_isRoot
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_01.hex_34.Thm_GlobalTheory_NormalDescent_charK_monic
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.pointOfPrime_primeIdealOf
attribute [local simp] GlobalTheory.QCoh.primeIdealOf_pointOfPrime
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.QCoh.sectionsBaseLinear_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinearEquiv_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinear_add
attribute [local simp] GlobalTheory.QCoh.stalkLinear_zero
attribute [local simp] GlobalTheory.QCoh.structureRingHom_id
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormalDescent
open Polynomial TensorProduct
variable {A B : Type} [CommRing A] [IsDomain A] [CommRing B]
namespace GlobalTheory.NormalDescent
theorem _root_.solution (φ : A →+* B) (hφ : φ.Finite) (b : B) (p : Ideal A) [p.IsPrime]
    (h : ∀ Q : Ideal B, Q.IsPrime → Q.comap φ = p → b ∈ Q) (k : ℕ) (hk : 1 ≤ k) (a : A)
    (ha : algebraMap A (FractionRing A) a = (charK φ hφ (FractionRing A) b).reverse.coeff k) : a ∈ p := by
  classical
  set K := FractionRing A with hKdef
  set χ := charK φ hφ K b with hχdef
  have hχm : χ.Monic := charK_monic φ hφ K b
  by_cases hkN : χ.natDegree < k
  · have h0 : algebraMap A K a = 0 := by
      rw [ha, coeff_reverse, revAt_eq_self_of_lt hkN]
      exact coeff_eq_zero_of_natDegree_lt hkN
    have ha0 : a = 0 := IsFractionRing.injective A K (h0.trans (map_zero _).symm)
    rw [ha0]
    exact p.zero_mem
  push Not at hkN
  obtain ⟨s, hs, n, hsn⟩ := exists_mul_pow_mem_map φ p b h
  obtain ⟨g, hgm, hgc, hg0⟩ := exists_monic_coeff_mem φ hφ p _ hsn
  have hbint : ∃ m : A[X], m.Monic ∧ eval₂ φ b m = 0 := by
    letI := φ.toAlgebra
    haveI : Module.Finite A B := hφ
    exact Algebra.IsIntegral.isIntegral (R := A) b
  obtain ⟨m, hmm, hm0⟩ := hbint
  have hinj : Function.Injective (algebraMap A (AlgebraicClosure K)) := by
    rw [IsScalarTower.algebraMap_eq A K (AlgebraicClosure K), RingHom.coe_comp]
    exact (algebraMap K (AlgebraicClosure K)).injective.comp (IsFractionRing.injective A K)
  obtain ⟨P, -, hP, hPp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (S := integralClosure A (AlgebraicClosure K)) p ⊥ (by
      intro x hx
      rw [Ideal.mem_comap, Ideal.mem_bot] at hx
      have hx0 : x = 0 := hinj (by
        rw [IsScalarTower.algebraMap_apply A (integralClosure A (AlgebraicClosure K))
          (AlgebraicClosure K), hx, map_zero, map_zero])
      rw [hx0]
      exact p.zero_mem)
  have hint : ∀ μ ∈ (χ.map (algebraMap K (AlgebraicClosure K))).roots,
      μ ∈ integralClosure A (AlgebraicClosure K) := by
    intro μ hμ
    have e := aeval_eq_zero_of_isRoot φ hφ K (AlgebraicClosure K) b m hm0 μ (mem_roots'.mp hμ).2
    exact (mem_integralClosure_iff A (AlgebraicClosure K)).mpr ⟨m, hmm, by rwa [aeval_def] at e⟩
  have hmemP : ∀ c : integralClosure A (AlgebraicClosure K),
      (χ.map (algebraMap K (AlgebraicClosure K))).IsRoot (c : AlgebraicClosure K) → c ∈ P := by
    intro c hc
    have e1 : eval₂ φ b (g.comp (C s * X ^ n)) = 0 := by
      rw [eval₂_comp]
      simpa using hg0
    have e2 := aeval_eq_zero_of_isRoot φ hφ K (AlgebraicClosure K) b _ e1 (c : AlgebraicClosure K) hc
    rw [aeval_comp] at e2
    simp only [map_mul, aeval_C, map_pow, aeval_X] at e2
    have e3 : aeval (algebraMap A (integralClosure A (AlgebraicClosure K)) s * c ^ n) g = 0 := by
      apply Subtype.val_injective
      rw [Polynomial.aeval_subalgebra_coe]
      simpa using e2
    have hw := mem_of_aeval_eq_zero P g hgm
      (fun i hi => by rw [← Ideal.mem_comap, hPp]; exact hgc i hi) _ e3
    rcases hP.mem_or_mem hw with h1 | h1
    · have h2 : s ∈ P.comap (algebraMap A (integralClosure A (AlgebraicClosure K))) := h1
      rw [hPp] at h2
      exact (hs h2).elim
    · exact hP.mem_of_pow_mem n h1
  obtain ⟨t, ht⟩ : ∃ t : Multiset (integralClosure A (AlgebraicClosure K)),
      t.map Subtype.val = (χ.map (algebraMap K (AlgebraicClosure K))).roots :=
    ⟨(χ.map (algebraMap K (AlgebraicClosure K))).roots.attach.map fun x => ⟨x.1, hint x.1 x.2⟩,
      by simp [Multiset.map_map]⟩
  have hsplit : (χ.map (algebraMap K (AlgebraicClosure K))).Splits := IsAlgClosed.splits _
  have hprod : χ.map (algebraMap K (AlgebraicClosure K)) =
      ((t.map fun c => X - C c).prod).map (algebraMap (integralClosure A (AlgebraicClosure K))
        (AlgebraicClosure K)) := by
    conv_lhs => rw [hsplit.eq_prod_roots_of_monic (hχm.map _), ← ht]
    rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro c _
    simp
  have hcard : Multiset.card t = χ.natDegree := by
    rw [← Multiset.card_map Subtype.val t, ht, ← hsplit.natDegree_eq_card_roots, natDegree_map]
  have hi : χ.natDegree - k < Multiset.card t := by omega
  have hc := coeff_prod_X_sub_C_mem P t (fun c hct => hmemP c (by
      have hmem : (c : AlgebraicClosure K) ∈ (χ.map (algebraMap K (AlgebraicClosure K))).roots := by
        rw [← ht]
        exact Multiset.mem_map_of_mem _ hct
      exact (mem_roots'.mp hmem).2)) _ hi
  have hval : algebraMap A (AlgebraicClosure K) a =
      algebraMap (integralClosure A (AlgebraicClosure K)) (AlgebraicClosure K)
        ((t.map fun c => X - C c).prod.coeff (χ.natDegree - k)) := by
    rw [IsScalarTower.algebraMap_apply A K (AlgebraicClosure K), ha, coeff_reverse, revAt_le hkN,
      ← Polynomial.coeff_map, hprod, Polynomial.coeff_map]
  have hAR : algebraMap A (integralClosure A (AlgebraicClosure K)) a =
      (t.map fun c => X - C c).prod.coeff (χ.natDegree - k) := by
    apply Subtype.val_injective
    change algebraMap (integralClosure A (AlgebraicClosure K)) (AlgebraicClosure K)
      (algebraMap A (integralClosure A (AlgebraicClosure K)) a) = _
    rw [← IsScalarTower.algebraMap_apply, hval]
    rfl
  have hmemA : a ∈ P.comap (algebraMap A (integralClosure A (AlgebraicClosure K))) := by
    rw [Ideal.mem_comap, hAR]
    exact hc
  rwa [hPp] at hmemA
end GlobalTheory.NormalDescent
