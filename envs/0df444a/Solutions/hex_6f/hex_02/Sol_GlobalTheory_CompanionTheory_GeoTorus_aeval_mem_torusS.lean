-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GeoTorus.aeval_mem_torusS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:27:24.48016+00:00
-- url     : https://prove2.me/submissions/8ec62f72-c28f-44f4-a09f-c4f47529dfbf

import Mathlib
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_7b.hex_25.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassGenus
import Definitions.hex_90.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusMonomialEvalCompat
import Theorems.hex_2a.hex_d5.Thm_P2M_GlobalTheory_CompanionTheory_GeoTorus_mk_add__c2f812bd0342
import Theorems.hex_79.hex_e9.Thm_GlobalTheory_CompanionTheory_GeoTorus_mk_C_mul
import Theorems.hex_07.hex_7f.Thm_P2M_GlobalTheory_CompanionTheory_GeoTorus_mk_zero__17b7903ff710
import Theorems.hex_04.hex_fd.Thm_GlobalTheory_CompanionTheory_GeoTorus_evV_const
import Theorems.hex_62.hex_72.Thm_GlobalTheory_CompanionTheory_GeoTorus_mono_mem
import Theorems.hex_71.hex_83.Thm_GlobalTheory_CompanionTheory_GeoTorus_mem_expS
import Theorems.hex_df.hex_3f.Thm_GlobalTheory_CompanionTheory_GeoTorus_evV_monomial
import Theorems.hex_e5.hex_2f.Thm_CrystallineSemistableComparison_Pb_aeval_mem
import Theorems.hex_90.hex_35.Thm_CrystallineSemistableComparison_Pb_yS_mem
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_e0.hex_ef.Thm_GroundTheory_Arith_SchemeCoh_divisorEquiv_apply_toPlace
import Theorems.hex_6a.hex_05.Thm_GroundTheory_Arith_SchemeCoh_placeEquiv_apply
import Theorems.hex_61.hex_3c.Thm_GroundTheory_FunctionField_Pic_deg_mk
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.divisorEquiv_apply_toPlace
attribute [local simp] GroundTheory.Arith.SchemeCoh.placeEquiv_apply
attribute [local simp] GroundTheory.FunctionField.Pic.deg_mk
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GeoTorus
variable {K : Type} [Field K] {X : Scheme.{0}} {N : ℕ}
namespace GlobalTheory.CompanionTheory.GeoTorus
theorem _root_.solution {K : Type} [Field K] {X : Scheme.{0}} {N d e : ℕ} (i : X ⟶ PSpace K N)
    (y : Fin (d + 1) → MvPolynomial (Fin (N + 1)) K) (hy : ∀ k, (y k).IsHomogeneous e) {V : X.Opens}
    (hV : V ≤ ⨅ k, i ⁻¹ᵁ Proj.basicOpen (grK K N) (y k)) (_he : 0 < e)
    (q : X ⟶ Spec (CommRingCat.of K)) (hq : i ≫ PSpace.str K N = q) (S : Finset (Fin (d + 1)))
    (hS : V ≤ i ⁻¹ᵁ Proj.basicOpen (grK K N) (yS y S)) (ht : ∀ k, IsUnit (tV i y hy V hV k)) {j : ℕ}
    (c : MvPolynomial (Fin (d + 1)) K) (hc : c.IsHomogeneous (j * S.card)) :
    letI := (strV q V).toAlgebra
    evV i (yS y S) V hS (HomogeneousLocalization.Away.mk (grK K N) (yS_mem y hy S) j (MvPolynomial.aeval y c)
      (aeval_mem y hy S c hc)) ∈ torusS K (fun k => (ht k).unit) S := by
  letI := (strV q V).toAlgebra
  have hdeg : ∀ α ∈ c.support, ∑ k, α k = j * S.card := fun α hα => by
    have h := hc (MvPolynomial.mem_support_iff.1 hα)
    rw [← h]
    simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  have hmono : ∀ α ∈ c.support, ∏ k, y k ^ α k ∈ grK K N (j • (S.card * e)) := fun α hα => by
    have := mono_mem y hy (fun k => α k) (hdeg α hα)
    rwa [smul_eq_mul, mul_assoc, ← smul_eq_mul] at this
  have hC : ∀ r : K, MvPolynomial.C r ∈ grK K N (0 • (S.card * e)) := fun r => by
    simpa using MvPolynomial.isHomogeneous_C (Fin (N + 1)) r
  have hCm : ∀ (r : K) (u : MvPolynomial (Fin (N + 1)) K), u ∈ grK K N (j • (S.card * e)) →
      MvPolynomial.C r * u ∈ grK K N (j • (S.card * e)) := fun r u hu => by
    rw [MvPolynomial.C_mul']
    exact Submodule.smul_mem _ r hu
  have key : ∀ s : Finset (Fin (d + 1) →₀ ℕ), s ⊆ c.support → ∀ h,
      evV i (yS y S) V hS (HomogeneousLocalization.Away.mk (grK K N) (yS_mem y hy S) j
        (∑ α ∈ s, MvPolynomial.C (MvPolynomial.coeff α c) * ∏ k, y k ^ α k) h) ∈
        torusS K (fun k => (ht k).unit) S := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ h
      simp only [Finset.sum_empty]
      rw [mk_zero', map_zero]
      exact zero_mem _
    | insert a s ha ih =>
      intro hs h
      have hs' : s ⊆ c.support := (Finset.subset_insert a s).trans hs
      have hA : a ∈ c.support := hs (Finset.mem_insert_self a s)
      have hrest : ∑ α ∈ s, MvPolynomial.C (MvPolynomial.coeff α c) * ∏ k, y k ^ α k ∈ grK K N (j • (S.card * e)) :=
        Submodule.sum_mem _ fun α hα => hCm _ _ (hmono α (hs' hα))
      simp only [Finset.sum_insert ha]
      rw [mk_add' _ (hCm _ _ (hmono a hA)) hrest, map_add]
      refine add_mem ?_ (ih hs' hrest)
      rw [mk_C_mul _ _ (hC _) (hmono a hA), map_mul, evV_const i q hq]
      refine mul_mem ?_ ?_
      · exact Subalgebra.algebraMap_mem _ _
      · rw [evV_monomial i y hy hV S hS ht (fun k => a k) (hdeg a hA)]
        exact Algebra.subset_adjoin ⟨_, mem_expS S j _ (hdeg a hA), rfl⟩
  have hsum : MvPolynomial.aeval y c = ∑ α ∈ c.support, MvPolynomial.C (MvPolynomial.coeff α c) * ∏ k, y k ^ α k := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    rfl
  have gen : ∀ (p : MvPolynomial (Fin (N + 1)) K) (hp : p ∈ grK K N (j • (S.card * e))), MvPolynomial.aeval y c = p →
      evV i (yS y S) V hS (HomogeneousLocalization.Away.mk (grK K N) (yS_mem y hy S) j p hp) ∈
        torusS K (fun k => (ht k).unit) S →
      evV i (yS y S) V hS (HomogeneousLocalization.Away.mk (grK K N) (yS_mem y hy S) j (MvPolynomial.aeval y c)
        (aeval_mem y hy S c hc)) ∈ torusS K (fun k => (ht k).unit) S := by
    rintro _ _ rfl h
    exact h
  have hp := hsum ▸ aeval_mem y hy S c hc
  exact gen _ hp hsum (key _ subset_rfl hp)
end GlobalTheory.CompanionTheory.GeoTorus
