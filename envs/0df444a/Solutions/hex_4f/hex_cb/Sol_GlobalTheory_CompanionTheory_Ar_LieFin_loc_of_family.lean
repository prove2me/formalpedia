-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieFin.loc_of_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:53:29.897819+00:00
-- url     : https://prove2.me/submissions/1c7ee137-a77c-4f73-a261-93e4a7ff77c3

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_7c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieChart
import Definitions.hex_22.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueSemilinearStatement
import Definitions.hex_62.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizationSheafGlueModulesStatement
import Definitions.hex_f9.hex_40.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModulesGlueCoverStatement
import Definitions.hex_ce.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizedModuleBaseChangeStatement
import Definitions.hex_4e.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualModuleFiniteProjectiveStatement
import Definitions.hex_ff.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualNumberPointsGlueStatement
import Definitions.hex_86.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveBis
import Theorems.hex_9f.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_spMap_dual_comp
import Theorems.hex_d0.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_spMap_dual_id
import Theorems.hex_66.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_pt_left_inj
import Theorems.hex_de.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_exists_trL
import Theorems.hex_a4.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_ringHom_unique
import Theorems.hex_81.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_unit_end
import Theorems.hex_6f.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_spMap_dual_alg
import Theorems.hex_0f.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_spMap_fst_dual
import Theorems.hex_ee.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_cmap_alg
import Theorems.hex_af.hex_e5.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_pt_cmap
import Theorems.hex_0a.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_cmap_self
import Theorems.hex_66.hex_c6.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_cmap_comp
import Theorems.hex_1f.hex_12.Thm_GlobalTheory_T_dual_number_points_glue
import Theorems.hex_db.hex_69.Thm_GlobalTheory_T_localization_sheaf_glue_modules


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieFin
variable {S : Scheme.{0}} {G : Over S} [GrpObj G]
namespace GlobalTheory.CompanionTheory.Ar.LieFin
theorem _root_.solution {R : Type} [CommRing R] (x : Sp R ⟶ S) {J : Type} [Finite J] (f : J → R)
    (hf : Ideal.span (Set.range f) = ⊤) {E : Type} [AddCommGroup E] [Module R E] (M : LieModel G x E)
    (F : Idx f → Type) [∀ g, AddCommGroup (F g)] [∀ g, Module R (F g)]
    [∀ g : Idx f, Module (Localization.Away g.1) (F g)]
    [∀ g : Idx f, IsScalarTower R (Localization.Away g.1) (F g)]
    (mg : ∀ g : Idx f, LieModel G (ptAt x g.1) (F g))
    (hqc : ∀ (g g' : Idx f) (h : g.1 ∣ g'.1) (t : R), g'.1 = g.1 * t → ∀ r : F g →ₗ[R] F g',
      (∀ y, ((mg g').pt (r y)).left = spMap (dualMap (cmap h).toRingHom) ≫ ((mg g).pt y).left) →
      IsLocalizedModule (Submonoid.powers t) r) :
    ∃ ρ : ∀ g, E →ₗ[R] F g,
      (∀ g e, ((mg g).pt (ρ g e)).left = spMap (dualMap (algebraMap R (Localization.Away g.1))) ≫ (M.pt e).left) ∧
      ∀ i, IsLocalizedModule (Submonoid.powers (f i)) (ρ ⟨f i, i, dvd_rfl⟩) := by
  have hres : ∀ (g g' : Idx f) (h : g.1 ∣ g'.1), ∃ r : F g →ₗ[R] F g', ∀ y,
      ((mg g').pt (r y)).left = spMap (dualMap (cmap h).toRingHom) ≫ ((mg g).pt y).left :=
    fun g g' h => exists_trL (R := R) _ _ (cmap h).toRingHom (cmap h).commutes (pt_cmap x h) (mg g) (mg g')
  choose res hres using hres
  have hρ : ∀ g : Idx f, ∃ r : E →ₗ[R] F g, ∀ e,
      ((mg g).pt (r e)).left = spMap (dualMap (algebraMap R (Localization.Away g.1))) ≫ (M.pt e).left :=
    fun g => exists_trL (R := R) x (ptAt x g.1) (algebraMap R _) (fun _ => rfl) rfl M (mg g)
  choose ρ hρ using hρ
  have hglue := fun X => GlobalTheory.T.dual_number_points_glue X R J f hf
  refine ⟨ρ, hρ, GlobalTheory.T.localization_sheaf_glue_modules R E J f hf F res ρ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro g h y
    apply pt_left_inj (mg g)
    rw [hres, cmap_self, spMap_dual_id, Category.id_comp]
  · intro g g' g'' h h' h'' y
    apply pt_left_inj (mg g'')
    rw [hres, hres, hres, ← Category.assoc, spMap_dual_comp, cmap_comp h h' h'']
  · intro g g' h e
    apply pt_left_inj (mg g')
    rw [hres, hρ, hρ, ← Category.assoc, spMap_dual_comp, cmap_alg]
  · intro g a h
    obtain ⟨i, -⟩ := g.2
    exact unit_end (A := Localization.Away g.1) (unit_of_dvd h)
  · intro g g' h t ht
    exact hqc g g' h t ht _ (hres g g' h)
  · intro e he
    refine pt_left_inj M (v := 0) ((hglue G.left).2.1 _ _ fun i => ?_)
    have h1 := hρ ⟨f i, i, dvd_rfl⟩ e
    have h2 := hρ ⟨f i, i, dvd_rfl⟩ 0
    rw [he i] at h1
    rw [map_zero] at h2
    exact h1.symm.trans h2
  · intro w hw
    obtain ⟨v0, hv0⟩ := (hglue G.left).2.2 (fun i => ((mg ⟨f i, i, dvd_rfl⟩).pt (w i)).left) (by
      intro i j a b ha hb
      have ea : a = (cmap (dvd_mul_right (f i) (f j))).toRingHom :=
        ringHom_unique (R := R) _ _ ha (cmap_alg _)
      have eb : b = (cmap (dvd_mul_left (f j) (f i))).toRingHom :=
        ringHom_unique (R := R) _ _ hb (cmap_alg _)
      subst ea eb
      have h1 := hres ⟨f i, i, dvd_rfl⟩ ⟨f i * f j, i, dvd_mul_right _ _⟩ (dvd_mul_right _ _) (w i)
      have h2 := hres ⟨f j, j, dvd_rfl⟩ ⟨f i * f j, i, dvd_mul_right _ _⟩ (dvd_mul_left _ _) (w j)
      rw [hw i j] at h1
      exact h1.symm.trans h2)
    have hover : v0 ≫ G.hom = (epsAt x).hom := by
      refine (hglue S).2.1 _ _ fun i => ?_
      rw [← Category.assoc, hv0 i]
      have h1 := Over.w ((mg ⟨f i, i, dvd_rfl⟩).pt (w i))
      refine h1.trans ?_
      have h2 := spMap_dual_alg (algebraMap R (Localization.Away (f i)))
      simp only [epsAt, Over.mk_hom]
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ x) h2.symm
    have htan : IsTanAt G x (Over.homMk v0 hover : epsAt x ⟶ G) := by
      refine (hglue G.left).1 _ _ fun i => ?_
      have h1 := (mg ⟨f i, i, dvd_rfl⟩).tan (w i)
      have h2 := spMap_fst_dual (algebraMap R (Localization.Away (f i)))
      let u : Over.mk (ptAt x (f i)) ⟶ Over.mk x := Over.homMk (spMap (algebraMap R _)) rfl
      have h3 : u ≫ (1 : Over.mk x ⟶ G) = 1 := MonObj.comp_one u
      have h4 := congrArg (fun q => q.left) h3
      simp only [Over.comp_left] at h4
      refine Eq.trans ?_ (h1.trans h4.symm)
      simp only [Over.homMk_left]
      rw [← Category.assoc]
      refine (congrArg (· ≫ v0) h2).trans ?_
      simp only [Category.assoc]
      rw [hv0 i]
    obtain ⟨e, he⟩ := M.onto _ htan
    refine ⟨e, fun i => pt_left_inj (mg ⟨f i, i, dvd_rfl⟩) ?_⟩
    refine (hρ ⟨f i, i, dvd_rfl⟩ e).trans ?_
    rw [he]
    exact hv0 i
end GlobalTheory.CompanionTheory.Ar.LieFin
