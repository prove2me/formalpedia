-- Prove2me | solution 1 for GlobalTheory.Algebraise.eq_top_of_thick
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:09:59.749836+00:00
-- url     : https://prove2.me/submissions/e13b4d3d-1696-44ff-97c1-4b20dcb5fa3d

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_de.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecOfCompatible
import Definitions.hex_b5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquivStatement
import Definitions.hex_1c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRing
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HomExtOfSecPullEq
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_2c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfCompatibleAbelianThickenings
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Algebraise
open ReciprocityTheory.ChartRestriction.G.Geo.Tor SectionRingIso TopologicalSpace
variable {R : Type} [CommRing R] [IsLocalRing R] (I : Ideal R) [IsAdicComplete I R]
namespace GlobalTheory.Algebraise
theorem _root_.solution (G : Over (Spec (CommRingCat.of R))) [UniversallyClosed G.hom] (W : G.left.Opens)
    (h : ∀ z, (fstG I 0 G).left z ∈ W) : W = ⊤ := by
  by_contra hW
  obtain ⟨x, hx⟩ : ∃ x, x ∉ W := by
    by_contra! H
    exact hW (top_le_iff.1 fun x _ => H x)
  have hc : IsClosed (G.hom '' (W : Set G.left)ᶜ) := G.hom.isClosedMap _ W.isOpen.isClosed_compl
  obtain ⟨y, hy, e⟩ : IsLocalRing.closedPoint R ∈ G.hom '' (W : Set G.left)ᶜ :=
    (IsLocalRing.specializes_closedPoint (G.hom x)).mem_closed hc ⟨x, hx, rfl⟩
  have hm : G.hom y ∈ Set.range (thick R I 0) := by
    rw [e]
    have : Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (I ^ (0 + 1)))) = _ :=
      range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective
    refine this.ge ?_
    rw [PrimeSpectrum.mem_zeroLocus, Ideal.mk_ker, zero_add, pow_one]
    exact (IsAdicComplete.le_jacobson_bot I).trans (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).le
  obtain ⟨z, hz⟩ : y ∈ Set.range (pullback.fst G.hom (thick R I 0)) := by
    rw [Scheme.Pullback.range_fst]; exact hm
  exact hy (hz ▸ h z)
end GlobalTheory.Algebraise
