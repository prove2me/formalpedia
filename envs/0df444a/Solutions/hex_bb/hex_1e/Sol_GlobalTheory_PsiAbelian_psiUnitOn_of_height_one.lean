-- Prove2me | solution 1 for GlobalTheory.PsiAbelian.psiUnitOn_of_height_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:59:36.792677+00:00
-- url     : https://prove2.me/submissions/de9aaa9a-c491-4bde-8459-ed736a52ca01

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiUnitOnOfFixedOverUnramifiedExtensionStatement
import Definitions.hex_06.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnramifiedExtTorsionPointsGoodReductionStatement
import Definitions.hex_54.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbeddingStatement
import Definitions.hex_7f.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionIdentificationWithPairing
import Definitions.hex_ed.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiUnitOnAbelianLocusUniformisation
import Theorems.hex_a8.hex_82.Thm_GlobalTheory_PsiAbelian_regAt_of_height_one
import Theorems.hex_b4.hex_63.Thm_GlobalTheory_PsiAbelian_top_le_preimage
import Theorems.hex_3f.hex_34.Thm_GlobalTheory_PsiAbelian_regAt_ev
import Theorems.hex_b8.hex_df.Thm_GlobalTheory_PsiAbelian_ev_injective
import Theorems.hex_76.hex_37.Thm_GlobalTheory_PsiAbelian_exists_ev_eq
import Theorems.hex_13.hex_b8.Thm_GlobalTheory_PsiAbelian_app_eq_iff
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.PsiAbelian
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.PsiAbelian
theorem _root_.solution [IsNoetherianRing R] [IsIntegrallyClosed R] (D : DegPre R) (y : D.X) (U : Set (Sp R))
    (H : ∀ P ∈ U, (P : PrimeSpectrum R).asIdeal.height = 1 → ∃ V : (Sp R).Opens, P ∈ V ∧ PsiUnitOn D y V) :
    PsiUnitOn D y U := by
  intro j V hV hVU hj h
  by_cases hE : V = ⊥
  · subst hE
    have : Subsingleton Γ(Sp (FractionRing R), jK R ⁻¹ᵁ ⊥) := ((jK R).app ⊥).hom.codomain_trivial
    exact ⟨1, isUnit_one, Subsingleton.elim (α := Γ(Sp (FractionRing R), jK R ⁻¹ᵁ ⊥)) _ _⟩
  obtain ⟨P₀, hP₀⟩ : ∃ P, P ∈ V := by
    by_contra! hn
    exact hE (le_bot_iff.1 fun P hP => absurd hP (hn P))
  have hT := top_le_preimage hP₀
  let a : (FractionRing R)ˣ := Units.map ((Scheme.ΓSpecIso (CommRingCat.of (FractionRing R))).hom.hom.comp
    ((Sp (FractionRing R)).presheaf.map (homOfLE (hT.trans h)).op).hom).toMonoidHom ((D.psi y).s j)
  have key : ∀ P ∈ V, (P : PrimeSpectrum R).asIdeal.height = 1 → RegAt a.val P ∧ RegAt a⁻¹.val P := by
    intro P hP h1
    obtain ⟨V₁, hP₁, H₁⟩ := H P (hVU hP) h1
    obtain ⟨_, ⟨W, hW, rfl⟩, hPW, hle⟩ :=
      (Sp R).isBasis_affineOpens.exists_subset_of_mem_open (show P ∈ V ⊓ V₁ from ⟨hP, hP₁⟩) (V ⊓ V₁).isOpen
    have l : W ≤ V := fun x hx => (hle hx).1
    have h' : jK R ⁻¹ᵁ W ≤ jK R ⁻¹ᵁ V := fun x hx => l hx
    obtain ⟨r, ⟨u, rfl⟩, e⟩ := H₁ j W hW (fun x hx => (hle hx).2) (l.trans hj) (h'.trans h)
    have hW' := top_le_preimage hPW
    have e' : ev W hW' u.val = a.val := (app_eq_iff hW' (h'.trans h) _ _).1 e
    have e₂ : ev W hW' u⁻¹.val = a⁻¹.val := by
      apply Units.eq_inv_of_mul_eq_one_left
      rw [← e', ← map_mul, Units.mul_inv, map_one]
    exact ⟨e' ▸ regAt_ev hW' hPW _, e₂ ▸ regAt_ev hW' hPW _⟩
  obtain ⟨r, hr⟩ := exists_ev_eq hV hT (regAt_of_height_one V.isOpen fun P hP h1 => (key P hP h1).1)
  obtain ⟨r', hr'⟩ := exists_ev_eq hV hT (regAt_of_height_one V.isOpen fun P hP h1 => (key P hP h1).2)
  refine ⟨r, IsUnit.of_mul_eq_one r' (ev_injective hT ?_), (app_eq_iff hT h _ _).2 hr⟩
  rw [map_mul, hr, hr', Units.mul_inv, map_one]
end GlobalTheory.PsiAbelian
