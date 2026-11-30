-- Prove2me | solution 1 for GlobalTheory.exists_inv_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:50:09.501405+00:00
-- url     : https://prove2.me/submissions/ac19e3c2-d327-4b69-9791-037b17b54999

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_4a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteOfIsClosedOfFiniteInterClosedPoints
import Definitions.hex_72.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsInverseExtensionProperClosure
import Theorems.hex_84.hex_13.Thm_GlobalTheory_InvExt_isOpenImmersion_a
import Theorems.hex_de.hex_73.Thm_GlobalTheory_InvExt_prime_eq
import Theorems.hex_57.hex_e3.Thm_GlobalTheory_InvExt_special_inv
import Theorems.hex_9b.hex_69.Thm_GlobalTheory_InvExt_exists_test
import Theorems.hex_3e.hex_53.Thm_GlobalTheory_existsUnique_extension_of_finite_specializations
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_forall_isDomain_and_isIntegrallyClosed_stalk_of_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
open GlobalTheory
open InvExt
namespace GlobalTheory
theorem _root_.solution : ∀ C : Core, C.HasTests → SmoothOfRelativeDimension C.g C.GG.hom → C.TestCart → C.FibLaw → ∃ i : C.GG ⟶ C.GG, C.a ≫ i.left = (ι[C.A]).left ≫ C.a := by
  intro C hT hS _ hF
  have := isOpenImmersion_a C
  have := C.flat
  have := C.lft
  have := C.qc
  have := C.proper
  have : Smooth C.GG.hom := SmoothOfRelativeDimension.smooth C.g _
  have : IsLocallyNoetherian C.P.left := LocallyOfFiniteType.isLocallyNoetherian (C.P.hom ≫ C.π)
  have : QuasiCompact C.GG.hom := inferInstanceAs (QuasiCompact (C.G.ι ≫ C.P.hom))
  obtain ⟨z, hz⟩ := C.ne
  have : Nonempty C.G.toScheme := ⟨C.e z⟩
  have hI : IsIntegral C.G.toScheme := isIntegral_of_isOpenImmersion C.G.ι
  have hw : C.a ≫ C.GG.hom = C.A.hom ≫ C.U.ι := by simpa using C.cart.w
  let e := C.a.isoOpensRange
  have he : e.inv ≫ C.a = C.a.opensRange.ι := C.a.isoOpensRange_inv_comp
  have he' : e.hom ≫ C.a.opensRange.ι = C.a := C.a.isoOpensRange_hom_ι
  obtain ⟨Φ, ⟨h1, h2⟩, -⟩ := @existsUnique_extension_of_finite_specializations C.G.toScheme hI
    (C.GG.hom ≫ C.π) inferInstance inferInstance inferInstance
    (forall_isDomain_and_isIntegrallyClosed_stalk_of_smooth C.GG.hom C.normal)
    C.Z C.P.left C.GG.hom C.P.hom _ C.G C.a.opensRange
    (e.inv ≫ (ι[C.A]).left ≫ C.a ≫ C.G.ι) ⟨_, eSec C.A (⟨z, hz⟩ : C.U), rfl⟩
    (by
      have h : C.a ≫ C.G.ι ≫ C.P.hom = C.A.hom ≫ C.U.ι := hw
      simp only [Category.assoc]
      rw [h, Over.w_assoc, ← hw, reassoc_of% he])
    (by
      intro σ _
      let F : Set C.P.left := {w | ∃ (p : ℕ) (_ : Fact p.Prime) (y : Sp (OO p) ⟶ C.Z)
        (τ : C.Test y) (c : Sp (OO p) ⟶ τ.H.left), c ≫ τ.H.hom = spMap τ.j ∧
          (c ≫ τ.f) (cPt p) = σ ∧ w = C.G.ι ((c ≫ (ι[τ.H]).left ≫ τ.f) (cPt p))}
      refine ⟨F, Set.Subsingleton.finite ?_, ?_, ?_⟩
      · rintro _ ⟨p, _, y, τ, c, hc, hσ, rfl⟩ _ ⟨q, _, y', τ', c', hc', hσ', rfl⟩
        obtain rfl := prime_eq _ _ (hσ.trans hσ'.symm)
        rw [special_inv hF τ τ' c hc c' hc' (hσ.trans hσ'.symm)]
      · rintro _ ⟨p, _, y, τ, c, hc, hσ, rfl⟩
        exact Subtype.property _
      · intro p _ α a₀ b hσ ha hb hb'
        obtain ⟨y, τ, c, hc, hcf, rfl⟩ := exists_test hT α (a₀ ≫ e.inv) b
          (by rw [Category.assoc, he, ha]) (by rw [hb, Category.assoc]) hb'
        exact ⟨p, _, y, τ, c, hc, hcf ▸ hσ, Scheme.Hom.comp_apply _ _ _⟩)
  refine ⟨Over.homMk Φ h2, ?_⟩
  rw [← cancel_mono C.G.ι]
  change (C.a ≫ Φ) ≫ C.G.ι = _
  rw [Category.assoc, Category.assoc]
  conv_lhs => rw [← he', Category.assoc, h1, e.hom_inv_id_assoc]
end GlobalTheory
