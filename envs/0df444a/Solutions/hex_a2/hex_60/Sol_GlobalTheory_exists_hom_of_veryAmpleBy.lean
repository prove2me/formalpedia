-- Prove2me | solution 1 for GlobalTheory.exists_hom_of_veryAmpleBy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:46:14.386309+00:00
-- url     : https://prove2.me/submissions/f0c4a4fa-fe47-4245-8efe-6c8a7ac08b40

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ConstantThetaDeformationZero
import Definitions.hex_99.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfVeryAmpleBy
import Theorems.hex_eb.hex_97.Thm_GlobalTheory_MapToProj_exists_isRatioFamily
import Theorems.hex_75.hex_7a.Thm_GlobalTheory_MapToProj_ker_le
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_76.hex_76.Thm_GlobalTheory_MapToProj_Propor_of_local
import Theorems.hex_35.hex_66.Thm_GlobalTheory_MapToProj_Propor_unique
import Theorems.hex_e1.hex_91.Thm_GlobalTheory_MapToProj_exists_local
import Theorems.hex_95.hex_0b.Thm_GlobalTheory_MapToProj_exists_iso
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_95.hex_82.Thm_GlobalTheory_IsRatioFamily_unique
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_6a.hex_c1.Thm_GlobalTheory_SecRingIso_Corresp_of_local
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_SecRingIso_Corresp_unique
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_SecRingIso_FnCorresp_unique
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory
open MapToProj
namespace GlobalTheory
theorem _root_.solution : ∀ (R : Type) [CommRing R] (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of R)) (H : LB X) (n : ℕ) (s : Fin (n + 1) → LB.Sec H), H.IsLB → VeryAmpleBy f H s → ∀ (X' : Scheme.{0}) (f' : X' ⟶ Spec (CommRingCat.of R)) (H' : LB X') (s' : Fin (n + 1) → LB.Sec H'), H'.IsLB → (⨆ i, nonzeroLocus (s' i) = ⊤) → (∀ (t : ℕ) (F : MvPolynomial (Fin (n + 1)) R), F.IsHomogeneous t → (∀ k : (H).ι, MvPolynomial.eval₂Hom (cst (f) ((H).U k)) (fun j => (s j).f k) (F) = 0) → (∀ k : (H').ι, MvPolynomial.eval₂Hom (cst (f') ((H').U k)) (fun j => (s' j).f k) (F) = 0)) → ∃ (φ : X' ⟶ X) (w : LB.Iso H' (H.pull φ)), φ ≫ f = f' ∧ w.IsGen ∧ (∀ j, (∀ z (k : (H).ι) (k' : (H').ι), (φ) z ∈ (H).U k → z ∈ (H').U k' → gs (φ) z _ ((s j).f k) = (Geo.Tor.gw (w) (𝟙 _) z k k').val * gs (𝟙 _) z _ ((s' j).f k'))) := by
  intro R _ X f H n s _ ⟨hc, hs⟩ X' f' H' s' _ hc' hv
  choose ha r hr hsur using hs
  have hv' : ∀ d, vanishingForms f s d ⊆ vanishingForms f' s' d := fun d F hF => ⟨hF.1, hv d F hF.1 hF.2⟩
  choose r' hr' using exists_isRatioFamily s'
  choose φ hf hφ using fun i => exists_local f f' (ha i) (hr i) (hsur i) (hr' i) (ker_le f f' hc ha r hr hv' i (hr' i))
  let 𝒰 := X'.openCoverOfIsOpenCover (fun i => nonzeroLocus (s' i)) hc'
  have hcomp : ∀ i j : Fin (n + 1), pullback.fst (nonzeroLocus (s' i)).ι (nonzeroLocus (s' j)).ι ≫ φ i =
      pullback.snd _ _ ≫ φ j := fun i j =>
    ((hφ i).comp _).unique f (by rw [pullback.condition]; exact (hφ j).comp _)
      (by rw [Category.assoc, Category.assoc, hf, hf, pullback.condition_assoc]) (ha i) (hr i) (hsur i)
      fun z => (pullback.fst (nonzeroLocus (s' i)).ι (nonzeroLocus (s' j)).ι z).2
  have hΦ : ∀ i : Fin (n + 1), (nonzeroLocus (s' i)).ι ≫ 𝒰.glueMorphisms φ hcomp = φ i :=
    fun i => 𝒰.ι_glueMorphisms φ hcomp i
  have hP : Propor s s' (𝒰.glueMorphisms φ hcomp) (𝟙 X') := Propor.of_local fun x => by
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 (hc'.ge (Set.mem_univ x))
    exact ⟨_, hi, by rw [hΦ, Category.comp_id]; exact hφ i⟩
  obtain ⟨w, hw, H⟩ := exists_iso hP hc'
  refine ⟨_, w, 𝒰.hom_ext _ _ fun i => ?_, hw, H⟩
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (hΦ i))).trans (hf i)
end GlobalTheory
