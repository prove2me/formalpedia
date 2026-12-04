-- Prove2me | solution 1 for GlobalTheory.AbLaw.perf_of_projective_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:01:19.959162+00:00
-- url     : https://prove2.me/submissions/fc4e6847-ab52-4789-aa9a-de9049c701b9

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_df.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CechHOneVanishesOnOpenOfIsAffineOpen
import Definitions.hex_9c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_BijOnKerAndExactOfQuasiIsoBaseChange
import Definitions.hex_97.hex_80.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsMatricesOfProjectiveComplex
import Definitions.hex_a4.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactCechOneOfH1Zero
import Definitions.hex_f8.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ThreeTermComplexOfProjectiveCechModel
import Theorems.hex_e8.hex_83.Thm_GlobalTheory_AbLaw_PerfOfModel_termMap_bijOn
import Theorems.hex_ef.hex_93.Thm_GlobalTheory_AbLaw_PerfOfModel_exact_baseChange
import Theorems.hex_67.hex_f4.Thm_GlobalTheory_AbLaw_PerfOfModel_iSup_preimage
import Theorems.hex_8f.hex_93.Thm_GlobalTheory_AbLaw_PerfOfModel_coord_termMap_sum
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_96.hex_53.Thm_GlobalTheory_AbLaw_CechOne_secKerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_1c.hex_45.Thm_GlobalTheory_AbLaw_cechLB_d
import Theorems.hex_51.hex_78.Thm_GlobalTheory_Cohom_exact_cech_one_of_h1Zero
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_21.hex_b3.Thm_GlobalTheory_bijOn_ker_and_exact_of_quasiIso_baseChange
import Theorems.hex_90.hex_31.Thm_GlobalTheory_cochain_d_d_apply
import Theorems.hex_c8.hex_1f.Thm_GlobalTheory_exists_matrices_of_projective_complex
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_b2.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_rs_rs
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.AbLaw
open PerfOfModel
namespace GlobalTheory.AbLaw
theorem _root_.solution :
    ∀ (R : Type) [CommRing R] (Y : Scheme.{0}) (f : Y ⟶ Spec (CommRingCat.of R)) (M : LB Y) (κ : Type) [LinearOrder κ] [Fintype κ] (D : κ → Y.Opens) (K : CochainComplex (ModuleCat.{0} R) ℕ) (φ : K ⟶ cechLB f M D), M.IsLB → ⨆ i, D i = ⊤ → (∀ I : Finset κ, I.Nonempty → IsAffineOpen (⨅ i ∈ I, D i)) → ((∀ p, Module.Finite R (K.X p) ∧ Module.Projective R (K.X p)) ∧ ∀ (R' : Type) [CommRing R'] [Algebra R R'], QuasiIso (((ModuleCat.extendScalars.{0, 0, 0} (algebraMap R R')).mapHomologicalComplex _).map φ)) → Nonempty (Perf f M) := by
  intro R _ Y f M κ _ _ D K φ hM hc hD ⟨hK, hq⟩
  haveI := fun p => (hK p).1
  haveI := fun p => (hK p).2
  obtain ⟨a, b, c, D₀, D₁, u, hcomp, hmat⟩ := exists_matrices_of_projective_complex R (K.X 0)
    (K.X 1) (K.X 2) (K.d 0 1).hom (K.d 1 2).hom
    (LinearMap.ext fun x => cochain_d_d_apply K 0 1 2 x)
  refine ⟨{
    a := a, b := b, c := c, D₀ := D₀, D₁ := D₁, comp := hcomp
    I := κ × M.ι
    W := fun p => (⨅ i ∈ ({p.1} : Finset κ), D i) ⊓ M.U p.2
    ch := fun p => p.2
    le := fun _ => inf_le_right
    cover := ?_
    u := fun k p => SecOnR.coord (f := f) ((φ.f 0).hom (u k) ⟨{p.1}, Finset.card_singleton _⟩) p.2
    sec := ?_
    exact := ?_ }⟩
  · simp only [Finset.iInf_singleton]
    rw [iSup_prod]
    refine top_unique fun y _ => ?_
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 (hc.ge (Set.mem_univ y))
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 (hM.cover.ge (Set.mem_univ y))
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, TopologicalSpace.Opens.mem_iSup.2 ⟨j, hi, hj⟩⟩
  · intro R' _ g Y' π f' H
    letI := g.toAlgebra
    have B := ((termMap_bijOn hM H hD).comp
      (bijOn_ker_and_exact_of_quasiIso_baseChange R R' K _ φ (hq R')).1).comp (hmat R').1
    let S := CechOne.secKerEquiv (M.pull π) f' (iSup_preimage π hc)
    refine ⟨(B.equiv _).trans S.symm.toEquiv, fun v p => ?_⟩
    have hv : (S (S.symm (B.equiv _ v))).1 =
        termMap M D H.w 0 (∑ k, v.1 k ⊗ₜ[R] (φ.f 0).hom (u k)) := by
      rw [S.apply_symm_apply]
      change termMap M D H.w 0 ((φ.f 0).hom.baseChange R' (∑ k, v.1 k ⊗ₜ[R] u k)) = _
      rw [map_sum ((φ.f 0).hom.baseChange R')]
      rfl
    have hle : π ⁻¹ᵁ ((⨅ i ∈ ({p.1} : Finset κ), D i) ⊓ M.U p.2) ≤
        (⨅ i ∈ ({p.1} : Finset κ), π ⁻¹ᵁ D i) ⊓ (M.pull π).U fun _ => p.2 :=
      le_inf ((π.preimage_mono inf_le_left).trans (preimage_biInf D π _).le)
        (le_pull M π inf_le_right)
    refine Eq.trans ?_ (coord_termMap_sum H.w v.1 (fun k => (φ.f 0).hom (u k))
      ⟨{p.1}, Finset.card_singleton _⟩ p.2 hle)
    rw [← hv, CechOne.secKerEquiv_val]
    exact (rs_rs inf_le_right hle _).symm
  · intro R' _ g Y' π f' H h1
    letI := g.toAlgebra
    refine (hmat R').2 ((bijOn_ker_and_exact_of_quasiIso_baseChange R R' K _ φ (hq R')).2
      (exact_baseChange hM H hD ?_))
    rw [cechLB_d f' _ _ 0, cechLB_d f' _ _ 1]
    exact GlobalTheory.Cohom.exact_cech_one_of_h1Zero R' Y' f' _ κ _ (LB.isLB_pull hM π)
      (iSup_preimage π hc) h1
end GlobalTheory.AbLaw
