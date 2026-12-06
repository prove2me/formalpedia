-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.exists_opens_orderCertificate_of_isLocalIsomorphism
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:33:41.201642+00:00
-- url     : https://prove2.me/submissions/d6da3737-dc38-4f4b-aa8a-b2fb7689b5a4

import Mathlib
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_29.hex_13.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_ComapSubschemeIso
import Definitions.hex_0d.hex_95.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_CertificateOpenRestriction
import Definitions.hex_4b.hex_ef.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_PrincipalizationCertificate
import Definitions.hex_1d.hex_f0.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_CoverDescent
import Definitions.hex_c7.hex_46.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactReduction
import Definitions.hex_6c.hex_c6.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_DescentHypotheses
import Definitions.hex_53.hex_24.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_OrderCertificateDescent
import Theorems.hex_1b.hex_99.Thm_FunctorialResolution_EmbeddedResolution_OrderCertificate_comap_iso_of_eq_iso_hom_comp
import Theorems.hex_36.hex_6f.Thm_FunctorialResolution_EmbeddedResolution_OrderCertificate_restrict
import Theorems.hex_a8.hex_e7.Thm_FunctorialResolution_EmbeddedResolution_comap_isoRangeOpens_inv
import Theorems.hex_7c.hex_db.Thm_FunctorialResolution_EmbeddedResolution_exists_mem_rangeOpens
import Theorems.hex_73.hex_35.Thm_FunctorialResolution_EmbeddedResolution_preimage_isoRangeOpens_inv
import Theorems.hex_46.hex_0d.Thm_P2M_FunctorialResolution_EmbeddedResolution_rangeOpens___comp_74d803bcd998
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
open FunctorialResolution FunctorialResolution.EmbeddedResolution
variable {A B C : Scheme.{u}}
theorem solution
    (hopen : ∀ (k : Type u) [Field k], OpenImmersionStability k)
    {k : Type u} [Field k] {W W' : Scheme.{u}} (p : W ⟶ Spec (CommRingCat.of k))
    (g : W' ⟶ W) (hg : MaxContactFunctoriality.IsLocalIsomorphism g)
    [AlgebraicGeometry.Surjective g]
    (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData)
    (hcert : OrderCertificate W' (g ≫ p) (N.comap g) μ (g.base ⁻¹' Mem) (Z.comap g))
    (x : ↥W) :
    ∃ V : W.Opens, x ∈ V ∧
      OrderCertificate V.toScheme (V.ι ≫ p) (N.comap V.ι) μ (V.ι.base ⁻¹' Mem) (Z.comap V.ι) := by
  obtain ⟨U, hU, hxU⟩ := exists_mem_rangeOpens g hg x
  refine ⟨rangeOpens g U hU, hxU, ?_⟩
  have hres := hcert.restrict (hopen k) U
  have htr := OrderCertificate.comap_iso_of_eq_iso_hom_comp (isoRangeOpens g U hU).symm
    (rangeOpens_ι_comp g U hU p) hres
  simp only [Iso.symm_hom, comap_isoRangeOpens_inv, preimage_isoRangeOpens_inv] at htr
  exact htr
