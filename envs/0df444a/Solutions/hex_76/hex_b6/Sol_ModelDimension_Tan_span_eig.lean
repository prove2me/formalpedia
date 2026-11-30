-- Prove2me | solution 1 for ModelDimension.Tan.span_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:40:43.745127+00:00
-- url     : https://prove2.me/submissions/152e2d95-dc2c-4984-b8b2-992dbb671a9e

import Mathlib
import Definitions.hex_9e.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalFractionField
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_b8.hex_ff.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsCorr
import Theorems.hex_54.hex_19.Thm_ModelDimension_Tan_pt_sum
import Theorems.hex_48.hex_5b.Thm_ModelDimension_Tan_mem_eigSp
import Theorems.hex_18.hex_79.Thm_ModelDimension_Tan_sc_epsHom
import Theorems.hex_57.hex_4d.Thm_ModelDimension_Tan_isTanAt_sc
import Theorems.hex_6a.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_LieCarrier_tan_ext
import Theorems.hex_da.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_LieEx_isTanAt_iff
import Theorems.hex_95.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_LieFib_isTanAt_epsHom
import Theorems.hex_92.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_smul
import Theorems.hex_84.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_smul
import Theorems.hex_09.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_isTanAt_iff
import Theorems.hex_4e.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_tan_ext
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Tan
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (IsGrpPullback pushHom preHom)
variable {R : Type} [CommRing R]
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] {F : Type} [CommRing F]
variable [IsCommMonObj G] [Algebra R F]
namespace ModelDimension.Tan
theorem _root_.solution (hinj : Function.Injective (algebraMap R F)) (z : Spec (CommRingCat.of R) ⟶ X)
    (x : Spec (CommRingCat.of F) ⟶ X) (hx : Spec.map (CommRingCat.ofHom (algebraMap R F)) ≫ z = x)
    {Li : Type} [AddCommGroup Li] [Module F Li] [Module R Li] [IsScalarTower R F Li] (M : LieModel G x Li)
    {O : Type} [CommRing O] (act : O → (G ⟶ G)) (hA : ∀ a, IsMonHom (act a)) (ρ : O →+* Module.End F Li)
    (hρ : M.IsActOf act ρ) (σ : O →+* R) (σ' : O →+* F) (hσ : ∀ a, σ' a = algebraMap R F (σ a))
    {r : ℕ} (ub : Fin r → (epsAt z ⟶ G)) (hut : ∀ i, IsTanAt G z (ub i))
    (hue : ∀ i a, ub i ≫ act a = sc z (σ a) ≫ ub i)
    (hub : ∀ v : epsAt z ⟶ G, IsTanAt G z v → (∀ a, v ≫ act a = sc z (σ a) ≫ v) →
      ∃ cf : Fin r → R, v = (List.ofFn fun i => sc z (cf i) ≫ ub i).prod) :
    ∃ w : Fin r → Li, (∀ i, (M.pt (w i)).left = Spec.map (CommRingCat.ofHom (dualMap (algebraMap R F))) ≫ (ub i).left) ∧
      ∀ e : Li, ((∃ v : epsAt z ⟶ G, IsTanAt G z v ∧
        (M.pt e).left = Spec.map (CommRingCat.ofHom (dualMap (algebraMap R F))) ≫ v.left) ∧ e ∈ eigSp ρ σ') ↔
        e ∈ Submodule.span R (Set.range w) := by
  let j : epsAt x ⟶ epsAt z := LieCarrier.epsHom (algebraMap R F) z x hx
  have hj : ∀ c, sc x (algebraMap R F c) ≫ j = j ≫ sc z c := sc_epsHom _ z x hx
  have hsm : ∀ (c : F) e, M.pt (c • e) = sc x c ≫ M.pt e := fun c e => Over.OverMorphism.ext (M.smul c e)
  have hw : ∀ i, ∃ w, M.pt w = j ≫ ub i := fun i => M.onto _ (LieFib.isTanAt_epsHom _ _ _ _ _ (hut i))
  choose w hw using hw
  have key : ∀ cf : Fin r → R, M.pt (∑ i, cf i • w i) = j ≫ (List.ofFn fun i => sc z (cf i) ≫ ub i).prod := by
    intro cf
    rw [pt_sum]
    refine Eq.trans ?_ (map_list_prod (preHom (G := G) j) _).symm
    rw [List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
    change M.pt (cf i • w i) = j ≫ sc z (cf i) ≫ ub i
    rw [← algebraMap_smul F (cf i) (w i), hsm, hw, ← Category.assoc, hj, Category.assoc]
  refine ⟨w, fun i => congrArg (fun q => q.left) (hw i), fun e => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨v, hvT, hv⟩, hE⟩
    have hv' : M.pt e = j ≫ v := Over.OverMorphism.ext hv
    have hE' := (mem_eigSp ρ _ e).1 hE
    have hv1 : ∀ a, v ≫ act a = sc z (σ a) ≫ v := by
      intro a
      haveI := hA a
      refine LieCarrier.tan_ext _ hinj z _ _ ((LieEx.isTanAt_iff _ _ _).2 ?_) (isTanAt_sc hvT _) ?_
      · rw [← Category.assoc, (LieEx.isTanAt_iff _ _ _).1 hvT, one_comp]
      · have e1 : j ≫ v ≫ act a = j ≫ sc z (σ a) ≫ v := by
          rw [← Category.assoc, ← hv', ← hρ a e, hE' a, hsm, hσ, hv', ← Category.assoc, hj, Category.assoc]
        exact congrArg (fun q => q.left) e1
    obtain ⟨cf, hcf⟩ := hub v hvT hv1
    have : e = ∑ i, cf i • w i := M.inj (by rw [key, hv', ← hcf])
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro he
    obtain ⟨cf, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 he
    refine ⟨⟨(List.ofFn fun i => sc z (cf i) ≫ ub i).prod, (LieEx.isTanAt_iff _ _ _).2 ?_,
      congrArg (fun q => q.left) (key cf)⟩, Submodule.sum_mem _ fun i _ => ?_⟩
    · refine (LieEx.tanSub z G).list_prod_mem fun v hv => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
      exact (LieEx.isTanAt_iff _ _ _).1 (isTanAt_sc (hut i) _)
    · rw [← algebraMap_smul F (cf i) (w i)]
      refine Submodule.smul_mem _ _ ((mem_eigSp ρ _ _).2 fun a => M.inj ?_)
      rw [hρ a, hsm, hw, hσ, ← Category.assoc, hj, Category.assoc, Category.assoc, hue]
end ModelDimension.Tan
