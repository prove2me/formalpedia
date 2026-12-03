-- Prove2me | solution 1 for GlobalTheory.cech_computes_coh_of_affine_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T06:50:40.554054+00:00
-- url     : https://prove2.me/submissions/f026995f-aa47-435f-94e0-c6417a18bb13

import Mathlib
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Theorems.hex_a0.hex_b9.Thm_GlobalTheory_isAffineOpen_finset_biInf
import Theorems.hex_55.hex_95.Thm_GlobalTheory_cechHEquivCoh_map
import Theorems.hex_91.hex_2e.Thm_GlobalTheory_cechHEquivCoh_toCechH
import Theorems.hex_9b.hex_0f.Thm_GlobalTheory_cechModulesFunctor_shortExact_of_isAffineOpen
import Theorems.hex_ed.hex_c3.Thm_P2M_GlobalTheory_cechHEquivCoh___bc66f8b27b79
import Theorems.hex_63.hex_ac.Thm_GlobalTheory_cohOn_subsingleton_of_card_le
import Theorems.hex_a7.hex_b5.Thm_GlobalTheory_coh_subsingleton_of_card_le
import Theorems.hex_73.hex_ff.Thm_GlobalTheory_sectionsOn_exact_of_isAffineOpen
import Theorems.hex_aa.hex_63.Thm_GlobalTheory_sectionsOn_shortExact_of_isAffineOpen
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_39.hex_6b.Thm_GlobalTheory_coh_disjointRestrictEquiv_apply
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_8f.hex_e1.Thm_GlobalTheory_cohOn_pushforwardEquiv_map
import Theorems.hex_75.hex_ff.Thm_GlobalTheory_cohOn_zeroEquiv_pushforwardEquiv
import Theorems.hex_54.hex_b1.Thm_GlobalTheory_coh_pushforwardEquiv_map
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60


attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Opposite
universe w t v u
noncomputable section
open GlobalTheory
attribute [local instance] Abelian.hasFiniteBiproducts
open DirectSum
namespace GlobalTheory
theorem _root_.solution (X : Scheme.{u}) (R : Type v) [CommRing R]
    [Algebra R Γ(X, ⊤)] :
    ((X.IsSeparated ∨ IsAffineHom (pullback.diagonal (terminal.from X))) →
      ∀ (ι : Type) (U : ι → X.Opens), (∀ i, IsAffineOpen (U i)) →
        ∀ s : Finset ι, s.Nonempty → IsAffineOpen (⨅ i ∈ s, U i)) ∧
    (∀ (ι : Type) [LinearOrder ι] [Fintype ι] (U : ι → X.Opens), ⨆ i, U i = ⊤ →
      (∀ s : Finset ι, s.Nonempty → IsAffineOpen (⨅ i ∈ s, U i)) →
      (∃ e : ∀ (F : X.Modules) [F.IsQuasicoherent] (n : ℕ), cechH R F ⊤ U n ≃ₗ[R] coh F n,
        (∀ (F : X.Modules) [F.IsQuasicoherent] (x : sectionsOn F ⊤),
          e F 0 (toCechH R F ⊤ U x) = (cohOn.zeroEquiv R F ⊤).symm x) ∧
        (∀ (F G : X.Modules) [F.IsQuasicoherent] [G.IsQuasicoherent] (φ : F ⟶ G) (n : ℕ)
          (x : cechH R F ⊤ U n),
          e G n ((cechHMap R ⊤ U φ n).hom x) = cohOn.map R φ ⊤ n (e F n x)) ∧
        ∀ (S : ShortComplex X.Modules) (hS : S.ShortExact) [S.X₁.IsQuasicoherent]
          [S.X₃.IsQuasicoherent], ∃ h : (S.map (cechModulesFunctor R ⊤ U)).ShortExact,
            ∀ (n : ℕ) (x : cechH R S.X₃ ⊤ U n),
              e S.X₁ (n + 1) ((h.δ n (n + 1) rfl).hom x) = cohOn.δ R hS ⊤ n (e S.X₃ n x)) ∧
      (∀ (F : X.Modules) [F.IsQuasicoherent] (n : ℕ), Fintype.card ι ≤ n →
        Subsingleton (coh F n)) ∧
      ∀ (κ : Type u) [DecidableEq κ] (F : κ → X.Modules) [∀ k, (F k).IsQuasicoherent] (n : ℕ),
        ∃ e : (⨁ k, coh (F k) n) ≃ₗ[R] coh (∐ F) n, ∀ k x,
          e (DirectSum.lof R κ (fun k => coh (F k) n) k x) = cohOn.map R (Sigma.ι F k) ⊤ n x) ∧
    (IsAffine X → ∀ (S : ShortComplex X.Modules) [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent]
      [S.X₃.IsQuasicoherent],
      (S.Exact → Function.Exact (sectionsOn.map R S.f ⊤) (sectionsOn.map R S.g ⊤)) ∧
      (S.ShortExact → Function.Injective (sectionsOn.map R S.f ⊤) ∧
        Function.Exact (sectionsOn.map R S.f ⊤) (sectionsOn.map R S.g ⊤) ∧
        Function.Surjective (sectionsOn.map R S.g ⊤))) ∧
    (∀ (Y : Scheme.{u}) (f : Y ⟶ X) [Algebra R Γ(Y, ⊤)],
      (∀ r, f.appTop (algebraMap R Γ(X, ⊤) r) = algebraMap R Γ(Y, ⊤) r) →
      (IsAffineHom f ∨ IsFinite f ∨ IsClosedImmersion f) →
      ∃ e : ∀ (G : Y.Modules) [G.IsQuasicoherent] (n : ℕ),
          coh ((Scheme.Modules.pushforward f).obj G) n ≃ₗ[R] coh G n,
        (∀ (G : Y.Modules) [G.IsQuasicoherent] (x : coh ((Scheme.Modules.pushforward f).obj G) 0),
          coh.zeroEquiv G (e G 0 x) = coh.zeroEquiv ((Scheme.Modules.pushforward f).obj G) x) ∧
        ∀ (G G' : Y.Modules) [G.IsQuasicoherent] [G'.IsQuasicoherent] (s : G ⟶ G') (n : ℕ)
          (x : coh ((Scheme.Modules.pushforward f).obj G) n),
          e G' n (cohOn.map R ((Scheme.Modules.pushforward f).map s) ⊤ n x) =
            cohOn.map R s ⊤ n (e G n x)) ∧
    (∀ (κ : Type u) [Finite κ] (F : κ → X.Modules) (n : ℕ),
      ∃ e : coh (biproduct F) n ≃ₗ[R] ∀ k, coh (F k) n,
        ∀ x k, e x k = cohOn.map R (biproduct.π F k) ⊤ n x) ∧
    (∀ (κ : Type w) (U : κ → X.Opens), ⨆ i, U i = ⊤ →
      (Pairwise fun i j => Disjoint (U i) (U j)) → ∀ (F : X.Modules) (n : ℕ),
      (∃ e : coh F n ≃ₗ[R] ∀ i, cohOn F (U i) n, ∀ x i, e x i = cohOn.res R F le_top n x) ∧
      ∀ [∀ i, Algebra R Γ(U i, ⊤)],
        ∀ hU : ∀ i r, (U i).ι.appTop (algebraMap R Γ(X, ⊤) r) = algebraMap R Γ(U i, ⊤) r,
        ∃ e : coh F n ≃ₗ[R] ∀ i, coh (F.restrict (U i).ι) n, ∀ x i, e x i =
          cohOn.pull (σ := RingHom.id R) (hU i) (G := F.restrict (U i).ι)
            ((Scheme.Modules.restrictAdjunction (U i).ι).unit.app F) (V := ⊤) (W := ⊤)
            le_top n x) := by
  refine ⟨fun h ι U hU => ?_, fun ι _ _ U hc hU => ⟨⟨cechHEquivCoh R hc hU,
      cechHEquivCoh_toCechH R hc hU, fun _ _ _ _ => cechHEquivCoh_map R hc hU,
      fun S hS _ _ => ⟨cechModulesFunctor_shortExact_of_isAffineOpen R hU hS,
        cechHEquivCoh_δ R hc hU hS _⟩⟩,
      fun F _ _ hn => coh.subsingleton_of_card_le hc hU F hn,
      fun κ _ F _ n => ⟨coh.sigmaEquiv F R n hc hU, coh.sigmaEquiv_lof F R n hc hU⟩⟩,
    fun _ S _ _ _ => ⟨fun hS => sectionsOn.exact_of_isAffineOpen R hS (isAffineOpen_top X),
      fun hS => sectionsOn.shortExact_of_isAffineOpen R hS (isAffineOpen_top X)⟩,
    fun Y f _ hf h => ?_,
    fun κ _ F n => ⟨cohOn.biproductEquiv R ⊤ n F, cohOn.biproductEquiv_apply R ⊤ n F⟩,
    fun κ U hc hd F n => ⟨⟨coh.disjointEquiv R hc hd F n, coh.disjointEquiv_apply R hc hd F n⟩,
      fun hU => ⟨coh.disjointRestrictEquiv R (fun i => (U i).ι) hU (by simpa using hc)
        (by simpa using hd) F n, coh.disjointRestrictEquiv_apply R _ hU _ _ F n⟩⟩⟩
  · have : IsAffineHom (pullback.diagonal (terminal.from X)) := by
      rcases h with h | h
      · infer_instance
      · exact h
    exact isAffineOpen_finset_biInf hU
  · have : IsAffineHom f := by
      rcases h with h | h | h <;> infer_instance
    exact ⟨coh.pushforwardEquiv R hf, fun G _ x => cohOn.zeroEquiv_pushforwardEquiv R hf G ⊤ x,
      fun _ _ _ _ => coh.pushforwardEquiv_map R hf⟩
end GlobalTheory
