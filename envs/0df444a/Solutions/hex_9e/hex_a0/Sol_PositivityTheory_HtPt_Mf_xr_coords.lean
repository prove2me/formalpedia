-- Prove2me | solution 1 for PositivityTheory.HtPt.Mf.xr_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:17:17.427497+00:00
-- url     : https://prove2.me/submissions/e560b1f6-95a9-408c-b471-b17ef009a155

import Mathlib
import Definitions.hex_87.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrData
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ea.hex_36.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_MemEigSpOfMemHtDual
import Definitions.hex_47.hex_d6.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFullLevelAt
import Definitions.hex_e0.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsClopenSpecializationsGenPt
import Definitions.hex_f6.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermGenPtInjectiveRangeRegAt
import Definitions.hex_e2.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EssFiniteTypeOfFiniteDimensional
import Definitions.hex_43.hex_76.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MfBase
import Definitions.hex_5c.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MfCoords
import Theorems.hex_d5.hex_b8.Thm_PositivityTheory_HtPt_Mf_exists_point
import Theorems.hex_8a.hex_c7.Thm_PositivityTheory_HtPt_Mf_coordTie_of_all
import Theorems.hex_1c.hex_27.Thm_PositivityTheory_HtPt_Mf_coordTie_comp
import Theorems.hex_5b.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_NormAt_exists_point
import Theorems.hex_7c.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_isClopen_setOf_genPt_specializes
import Theorems.hex_08.hex_25.Thm_GlobalTheory_ProjSpace_isAffineOpen_chart
import Theorems.hex_98.hex_00.Thm_PositivityTheory_HtPt_Mf_isCptGen_of_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.XR
open scoped CategoryTheory.Obj
open GlobalTheory.ProjSpace GlobalTheory.Points GlobalTheory.TuplePoint
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mf
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
namespace PositivityTheory.HtPt.Mf
theorem _root_.solution : ∀ (o : Type) [CommRing o] [IsNoetherianRing o] (X : Scheme.{0}) (s : X ⟶ Sp o), IsProjOver s → ∀ (Ω : Type) [Field Ω] [Algebra o Ω] (ξ : Sp Ω ⟶ X), IsCptGen ξ → ξ ≫ s = spMap (algebraMap o Ω) → ∃ (n : ℕ) (x : Fin n → Ω), CoordTie o ξ x := by
  intro o _ _ X s hs Ω _ _ ξ hgen hover
  obtain ⟨N, i, hi, his⟩ := hs
  haveI := hi
  haveI hLN : IsLocallyNoetherian X := by
    refine isLocallyNoetherian_of_affine_cover
      (S := fun c : Fin (N + 1) => ⟨i ⁻¹ᵁ chart o N c, (isAffineOpen_chart o N c).preimage i⟩) ?_ ?_
    · rw [← Scheme.Hom.preimage_iSup, iSup_chart, Scheme.Hom.preimage_top]
    · intro c
      haveI : IsNoetherianRing Γ(PSpace o N, chart o N c) :=
        isNoetherianRing_of_ringEquiv _ (chartAlgEquiv o N c).toRingEquiv
      exact isNoetherianRing_of_surjective _ _ (i.app (chart o N c)).hom
        (i.app_surjective _ (isAffineOpen_chart o N c))
  have hW := isClopen_setOf_genPt_specializes X Ω ξ hgen
  let W : X.Opens := ⟨{q | GlobalTheory.CompanionTheory.Ar.genPt ξ ⤳ q}, hW.isOpen⟩
  have hrange : Set.range ξ ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    show GlobalTheory.CompanionTheory.Ar.genPt ξ ⤳ ξ x
    rw [Subsingleton.elim x (IsLocalRing.closedPoint Ω)]
    rfl
  let ξ' : Sp Ω ⟶ W.toScheme := IsOpenImmersion.lift W.ι ξ hrange
  have hfac : ξ' ≫ W.ι = ξ := IsOpenImmersion.lift_fac _ _ _
  haveI : IsClosedImmersion W.ι :=
    IsClosedImmersion.of_isPreimmersion _ (by rw [Scheme.Opens.range_ι]; exact hW.isClosed)
  have hy : (ξ' ≫ W.ι ≫ i) ≫ PSpace.str o N = spMap (algebraMap o Ω) := by
    rw [Category.assoc, Category.assoc, his, ← Category.assoc, hfac, hover]
  obtain ⟨t, ht, hpt⟩ := exists_point (ξ' ≫ W.ι ≫ i) hy
  have hgen' : IsCptGen (ξ' ≫ W.ι) := by
    rw [hfac]
    exact hgen
  have hcg : IsCptGen ξ' := isCptGen_of_comp ξ' W.ι hgen'
  have hgp : W.ι (GlobalTheory.CompanionTheory.Ar.genPt ξ') = GlobalTheory.CompanionTheory.Ar.genPt ξ := by
    show (ξ' ≫ W.ι) (IsLocalRing.closedPoint Ω) = ξ (IsLocalRing.closedPoint Ω)
    rw [hfac]
  have hall' : ∀ q : W.toScheme, GlobalTheory.CompanionTheory.Ar.genPt ξ' ⤳ q := by
    intro q
    rw [← W.ι.isOpenEmbedding.toIsInducing.specializes_iff, hgp]
    exact q.2
  have hct : CoordTie o ξ' t := coordTie_of_all (i := W.ι ≫ i) hcg hall' hpt
  have hr : ∀ q : Cpt (ξ' ≫ W.ι), ∃ p, push ξ' W.ι p = q := by
    intro q
    have hq : GlobalTheory.CompanionTheory.Ar.genPt ξ ⤳ q.1 := by
      have h2 := q.2
      rw [← hgp]
      exact h2
    exact ⟨⟨⟨q.1, hq⟩, hall' ⟨q.1, hq⟩⟩, rfl⟩
  have hfin := coordTie_comp W.ι hgen' hr hct
  rw [hfac] at hfin
  exact ⟨N + 1, t, hfin⟩
end PositivityTheory.HtPt.Mf
