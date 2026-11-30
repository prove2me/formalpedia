-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.FlagPairExt.exists_coeff_of_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:31:48.888779+00:00
-- url     : https://prove2.me/submissions/d27b7d55-c2c7-4696-b09c-4fbc67e5eefc

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_48.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Cartier
import Definitions.hex_f4.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinGradedFrameIff
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_5a.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocFreeMapMkQIff
import Definitions.hex_37.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelDescentValuationFibre
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FlagPairExt
noncomputable section
variable {O Ω O' Ω' : Type} [CommRing O] [Field Ω] [Algebra O Ω] [CommRing O'] [Algebra O O']
  [Field Ω'] [Algebra Ω Ω'] [Algebra O' Ω'] [Algebra O Ω'] [IsScalarTower O O' Ω']
  [IsScalarTower O Ω Ω'] {K : Type} [Fintype K] {J : K → Type}
variable {r : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Num.FlagPairExt
theorem _root_.solution {ι : Type} (x' : ι → Ω') (c : ι) (R : Subalgebra O Ω)
    (hR : ∀ a ∈ R, algebraMap Ω Ω' a ∈ chartRing O' x' c) (L : AddSubgroup (Fin r → Ω))
    (u : Fin r → Fin r → Ω)
    (hgen : ∀ v ∈ L, ∃ a : Fin r → Ω, (∀ j, a j ∈ R) ∧ v = ∑ j, a j • u j) (e : Fin r → Ω')
    (he : e ∈ spanOver (chartRing O' x' c) (bcMap Ω Ω' (Fin r) '' (L : Set (Fin r → Ω)))) :
    ∃ a : Fin r → Ω', (∀ j, a j ∈ chartRing O' x' c) ∧
      e = ∑ j, a j • bcMap Ω Ω' (Fin r) (u j) := by
  unfold spanOver at he
  induction he using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨t, ht, _, ⟨v, hv, rfl⟩, rfl⟩ := hz
    obtain ⟨a, ha, rfl⟩ := hgen v hv
    refine ⟨fun j => t * algebraMap Ω Ω' (a j), fun j => Subalgebra.mul_mem _ ht (hR _ (ha j)), ?_⟩
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [bcMap_smul, smul_smul]
  | zero => exact ⟨0, fun _ => Subalgebra.zero_mem _, by simp⟩
  | add z t _ _ hz ht =>
    obtain ⟨a, ha, rfl⟩ := hz
    obtain ⟨b, hb, rfl⟩ := ht
    exact ⟨a + b, fun j => Subalgebra.add_mem _ (ha j) (hb j), by
      simp [add_smul, Finset.sum_add_distrib]⟩
  | neg z _ hz =>
    obtain ⟨a, ha, rfl⟩ := hz
    exact ⟨-a, fun j => by simpa using Subalgebra.neg_mem _ (ha j), by simp⟩
end GlobalTheory.CompanionTheory.Ar.Num.FlagPairExt
