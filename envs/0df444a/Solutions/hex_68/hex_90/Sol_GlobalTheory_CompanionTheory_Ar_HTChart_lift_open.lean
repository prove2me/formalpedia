-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HTChart.lift_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:24:40.53259+00:00
-- url     : https://prove2.me/submissions/1f57aad1-4c85-4c64-9585-0bd645fab48c

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_39.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NatCastSmulMemHtLat
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_b9.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionLiftIsClosedImmersion
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_89.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateWeilOpenChart
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HTChart
open GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HTTie
namespace GlobalTheory.CompanionTheory.Ar.HTChart
theorem _root_.solution {Y P Z : Scheme.{0}} (o : P ⟶ Y) [IsOpenImmersion o] (c : Z ⟶ P) [IsClosedImmersion c]
    (y₀ : Y) (hy : y₀ ∈ Set.range o) (s : Γ(Z, ⊤)) :
    ∃ (W : Y.Opens) (f : Γ(Y, W)), y₀ ∈ W ∧ ((c ≫ o).app W).hom f =
      Z.presheaf.map (homOfLE (le_top : (c ≫ o) ⁻¹ᵁ W ≤ ⊤)).op s := by
  obtain ⟨y₁, rfl⟩ := hy
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (X := P) (U := ⊤) (x := y₁) trivial
  obtain ⟨t, ht⟩ := Scheme.Hom.app_surjective c V hV
    (Z.presheaf.map (homOfLE (le_top : c ⁻¹ᵁ V ≤ ⊤)).op s)
  refine ⟨o ''ᵁ V, (o.appIso V).inv.hom t, ⟨y₁, hyV, rfl⟩, ?_⟩
  have h1 := ConcreteCategory.congr_hom (o.appIso_inv_app V) t
  have h1' : (o.app (o ''ᵁ V)).hom ((o.appIso V).inv.hom t) = _ := h1
  have h3 : ((c ≫ o).app (o ''ᵁ V)).hom ((o.appIso V).inv.hom t) =
      (c.app (o ⁻¹ᵁ o ''ᵁ V)).hom ((o.app (o ''ᵁ V)).hom ((o.appIso V).inv.hom t)) := by
    rw [Scheme.Hom.comp_app]; rfl
  rw [h3, h1']
  have h2 := ConcreteCategory.congr_hom (c.naturality (eqToHom (o.preimage_image_eq V)).op) t
  have h2' : (c.app (o ⁻¹ᵁ o ''ᵁ V)).hom ((P.presheaf.map (eqToHom (o.preimage_image_eq V)).op).hom t) = _ := h2
  refine h2'.trans ?_
  have h4 : (c.app V).hom t = _ := ht
  refine (congrArg _ h4).trans ?_
  have h5 : ∀ (A B C : (Z.Opens)ᵒᵖ) (a : A ⟶ B) (b : B ⟶ C) (d : A ⟶ C) (s : Z.presheaf.obj A),
      (Z.presheaf.map b).hom ((Z.presheaf.map a).hom s) = (Z.presheaf.map d).hom s := by
    intro A B C a b d s
    have : d = a ≫ b := Subsingleton.elim _ _
    subst this
    rw [CategoryTheory.Functor.map_comp]
    rfl
  exact h5 _ _ _ _ _ _ s
end GlobalTheory.CompanionTheory.Ar.HTChart
