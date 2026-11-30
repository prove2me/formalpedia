-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LiePull.ext_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:08:04.180017+00:00
-- url     : https://prove2.me/submissions/45942271-9d47-48ae-b92b-89159837db16

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_d3.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackCorrespondence
import Definitions.hex_73.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapFromSpecStalk
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_6e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeMapStatement
import Definitions.hex_3d.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFreeOverLocalRingStatement
import Definitions.hex_9f.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeDominantCompat
import Theorems.hex_c3.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_LiePull_dualMap_comp
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_33.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_tan_iff
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LiePull
variable {X X' : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω'] {ξ : Sp Ω ⟶ X} {ξ' : Sp Ω' ⟶ X'} {f : X' ⟶ X}
  {i : Ω →+* Ω'} {G : Over X} {G' : Over X'} [GrpObj G] [GrpObj G'] {φ : G'.left ⟶ G.left}
  {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω' V']
  {M : LieModel G ξ V} {M' : LieModel G' ξ' V'} {j : V →+ V'}
  {A A' : Type} [CommRing A] [CommRing A'] {g : A →+* Ω} {g' : A' →+* Ω'} {ρ : A →+* A'}
  {x : Sp A ⟶ X} {x' : Sp A' ⟶ X'}
namespace GlobalTheory.CompanionTheory.Ar.LiePull
theorem _root_.solution (hG : IsGrpPullback G' G f φ)
    (hj : ∀ e, (M'.pt (j e)).left ≫ φ = Spec.map (CommRingCat.ofHom (dualMap i)) ≫ (M.pt e).left)
    (hρ : Spec.map (CommRingCat.ofHom ρ) ≫ x = x' ≫ f) (hρ' : g'.comp ρ = i.comp g)
    (hx' : Spec.map (CommRingCat.ofHom g') ≫ x' = ξ') {e : V} {v : epsAt x ⟶ G} (hv : Ext g x M e v) :
    ∃ v' : epsAt x' ⟶ G', Ext g' x' M' (j e) v' ∧
      v'.left ≫ φ = Spec.map (CommRingCat.ofHom (dualMap ρ)) ≫ v.left := by
  have tw := tan_pull ρ x (x' ≫ f) hρ v hv.1
  have h1 := LieMove.liftEps_left hG (LieCarrier.epsHom ρ x (x' ≫ f) hρ ≫ v)
  have h1' : (LieMove.liftEps hG (LieCarrier.epsHom ρ x (x' ≫ f) hρ ≫ v)).left ≫ φ =
      Spec.map (CommRingCat.ofHom (dualMap ρ)) ≫ v.left := h1
  refine ⟨LieMove.liftEps hG (LieCarrier.epsHom ρ x (x' ≫ f) hρ ≫ v),
    ⟨(LieMove.tan_iff hG _).2 (by rw [LieMove.push_lift]; exact tw), ?_⟩, h1'⟩
  have key : Spec.map (CommRingCat.ofHom (dualMap i)) ≫ Spec.map (CommRingCat.ofHom (dualMap g)) =
      Spec.map (CommRingCat.ofHom (dualMap g')) ≫ Spec.map (CommRingCat.ofHom (dualMap ρ)) := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, dualMap_comp,
      dualMap_comp, hρ']
  refine hG.1.hom_ext ?_ ?_
  · rw [hj, hv.2, Category.assoc, h1', ← Category.assoc, key, Category.assoc]
  · have w₁ := Over.w (M'.pt (j e))
    have w₂ := Over.w (LieCarrier.epsHom g' x' ξ' hx' ≫ LieMove.liftEps hG (LieCarrier.epsHom ρ x (x' ≫ f) hρ ≫ v))
    exact w₁.trans w₂.symm
end GlobalTheory.CompanionTheory.Ar.LiePull
