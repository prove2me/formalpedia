-- Prove2me | solution 1 for GlobalTheory.FieldPair.exists_threshold_affineLine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T22:53:50.761559+00:00
-- url     : https://prove2.me/submissions/5814029d-9d0c-4ae4-8933-7d0153b923ab

import Mathlib
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Theorems.hex_98.hex_91.Thm_GlobalTheory_FieldPair_klt_uniformiser_iff
import Theorems.hex_8d.hex_4e.Thm_GlobalTheory_FieldPair_effAt_uniformiser_iff
import Theorems.hex_db.hex_b3.Thm_GlobalTheory_FieldPair_Place_isLocModel
import Theorems.hex_c1.hex_57.Thm_GlobalTheory_FieldPair_Place_exists_isFreeGen
import Theorems.hex_6f.hex_68.Thm_GlobalTheory_Discrepancy_DivOver_exists_isAt_affineLine
import Theorems.hex_1a.hex_5e.Thm_GlobalTheory_TopForm_exists_isFreeGen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy
open GlobalTheory GlobalTheory.FieldPair
variable {k K : Type} [Field k] [Field K]
attribute [instance] Place.dvr
namespace GlobalTheory.FieldPair
theorem _root_.solution [PerfectField k] :
    ∃ (R : Subring (Sp (Polynomial k)).functionField)
      (η : Forms (Cartier.constFn (spMap (algebraMap k (Polynomial k)))) 1)
      (t : (Sp (Polynomial k)).functionField),
      IsLocModel (Cartier.constFn (spMap (algebraMap k (Polynomial k)))) R ∧
      ∀ s : ℚ, (Klt _ 1 R η (Finsupp.single t s) ↔ s < 1) ∧
        (EffAt _ 1 R η (Finsupp.single t s) ↔ 0 ≤ s) := by
  obtain ⟨z, E, -⟩ := DivOver.exists_isAt_affineLine (k := k)
  haveI : LocallyOfFiniteType (spMap (algebraMap k (Polynomial k))) :=
    HasRingHomProperty.Spec_iff.2 (RingHom.finiteType_algebraMap.2 inferInstance)
  have hn : topologicalKrullDim (Sp (Polynomial k)) = (1 : ℕ) := by
    change topologicalKrullDim (PrimeSpectrum (Polynomial k)) = _
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
      Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
    norm_num
  obtain ⟨ω, hω⟩ := E.exists_isFreeGen hn
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible (placeEquiv _ E).ring
  exact ⟨_, _, _, (placeEquiv _ E).isLocModel, fun s =>
    ⟨klt_uniformiser_iff (placeEquiv _ E) hω ht s, effAt_uniformiser_iff (placeEquiv _ E) hω ht s⟩⟩
end GlobalTheory.FieldPair
