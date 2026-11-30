-- Prove2me | solution 1 for GlobalTheory.FrameFinite.exists_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:18:15.630235+00:00
-- url     : https://prove2.me/submissions/ca60952a-7dba-42cf-af76-aadf1155e365

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_d7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsStableBasOfPullback
import Definitions.hex_ab.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LocallyQuasiFiniteOfTrivialOnFibres
import Definitions.hex_9e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteOfAmpleDeterminantFramesPullback
import Theorems.hex_db.hex_f1.Thm_GlobalTheory_FrameFinite_exists_natEquiv
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.FrameFinite
open GlobalTheory.SecAff GlobalTheory.LN GlobalTheory.ThetaAct GlobalTheory.GeomPointSections GlobalTheory.FrameBasis
variable {S S' : Scheme.{0}} {f : S' ⟶ S} {A : Over S} {A' : Over S'} {g : A'.left ⟶ A.left}
  [GrpObj A] [GrpObj A'] {L : LB A.left} {L' : LB A'.left} {w : LB.Iso L' (L.pull g)}
namespace GlobalTheory.FrameFinite
theorem _root_.solution (hg : IsPullback g A'.hom A.hom f) (hw : PGen w) (hL : L.IsLB) (hL' : L'.IsLB) {a : ℤ}
    {κ : Type} {T : κ → Over S'} {n : ℕ} (e : ∀ i, Fin n → SecM A' L' a (T i)) (he : ∀ i, StableBas (e i)) :
    ∃ e' : ∀ i, Fin n → SecM A L a ((Over.map f).obj (T i)), (∀ i, StableBas (e' i)) ∧
      ∀ i j (T' : Over S') (χ : T' ⟶ T i) (ρ : T' ⟶ T j) d, Det (e i) (e j) χ ρ d →
        Det (e' i) (e' j) ((Over.map f).map χ) ((Over.map f).map ρ) d := by
  obtain ⟨Φ, h₁, h₂⟩ := exists_natEquiv hg hw hL hL' a
  refine ⟨fun i k => Φ _ (e i k), fun i T₁ _ u => ?_, ?_⟩
  · let T' : Over S' := Over.mk (Y := T₁.left) (u.left ≫ (T i).hom)
    let u' : T' ⟶ T i := Over.homMk u.left rfl
    have : IsAffine T'.left := ‹IsAffine T₁.left›
    have key : IsBas Γ(T₁.left, ⊤) fun k => pull A L a ((Over.map f).map u') (Φ _ (e i k)) := by
      let E' : SecM A' L' a T' ≃ₗ[Γ(T₁.left, ⊤)] SecM A L a ((Over.map f).obj T') := { Φ T' with map_smul' := h₁ T' }
      obtain ⟨b₁, b₂⟩ := he i T' u'
      have e₁ : (fun k => pull A L a ((Over.map f).map u') (Φ _ (e i k))) =
          E'.toLinearMap ∘ fun k => pull A' L' a u' (e i k) := funext fun k => (h₂ _ _ _ _).symm
      rw [e₁]
      refine ⟨b₁.map' _ E'.ker, ?_⟩
      rw [Set.range_comp, ← Submodule.map_span]
      exact (congrArg (Submodule.map E'.toLinearMap) b₂).trans ((Submodule.map_top _).trans E'.range)
    have gen : ∀ (X : Scheme.{0}) (x x' : X ⟶ S) (_ : x = x') (T₀ : Over S) (v : Over.mk x ⟶ T₀)
        (v' : Over.mk x' ⟶ T₀) (_ : v.left = v'.left) (b : Fin n → SecM A L a T₀),
        IsBas Γ(X, ⊤) (fun k => pull A L a v (b k)) → IsBas Γ(X, ⊤) (fun k => pull A L a v' (b k)) := by
      rintro X x _ rfl T₀ v v' hv b H
      obtain rfl : v = v' := Over.OverMorphism.ext hv
      exact H
    exact gen T₁.left ((u.left ≫ (T i).hom) ≫ f) T₁.hom ((Category.assoc _ _ _).trans (Over.w u)) _
      ((Over.map f).map u') u rfl _ key
  · rintro i j T' χ ρ d ⟨P, hP, rfl⟩
    refine ⟨P, fun k => ?_, rfl⟩
    rw [← h₂, hP]
    exact (map_sum (Φ T').toAddMonoidHom _ _).trans
      (Finset.sum_congr rfl fun l _ => (h₁ _ _ _).trans (congrArg _ (h₂ _ _ _ _)))
end GlobalTheory.FrameFinite
