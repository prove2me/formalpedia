-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.LatFlag.exists_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T01:43:08.400038+00:00
-- url     : https://prove2.me/submissions/ba690848-2a73-4937-9eb0-9b7e15f975af

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_75.hex_35.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeOneStatement
import Definitions.hex_53.hex_54.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalizationModelOverPlaceStatement
import Definitions.hex_28.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalization
import Definitions.hex_92.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePoint
import Definitions.hex_1c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeTwo
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_71.hex_88.Thm_GroundTheory_Arith_Iwasawa_IsDistinguished_mul
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LatFlag
namespace GlobalTheory.CompanionTheory.Ar.Num.LatFlag
theorem _root_.solution (Ω : Type) [Field Ω] (κ : Type) (x : κ → Ω) (A : Type) [CommRing A] [Algebra A Ω] (m : Ideal A)
    [m.IsPrime] (O : Type) [CommRing O] [Algebra A O] [IsLocalization.AtPrime O m] [Algebra O Ω]
    [IsScalarTower A O Ω] (c : κ) (hA : ∀ a : A, algebraMap A Ω a ∈ chartRing ℤ x c) {s : Ω}
    (hs : s ∈ chartRing O x c) : ∃ t : A, t ∉ m ∧ algebraMap A Ω t * s ∈ chartRing ℤ x c := by
  have hone : algebraMap A Ω 1 = 1 := map_one _
  induction hs using Algebra.adjoin_induction with
  | mem a ha =>
    refine ⟨1, fun h => (inferInstance : m.IsPrime).ne_top ((Ideal.eq_top_iff_one _).2 h), ?_⟩
    rw [hone, one_mul]
    exact Algebra.subset_adjoin ha
  | algebraMap o =>
    obtain ⟨⟨a, t⟩, h⟩ := IsLocalization.surj m.primeCompl o
    refine ⟨t, t.2, ?_⟩
    have h' : algebraMap A Ω t * algebraMap O Ω o = algebraMap A Ω a := by
      rw [IsScalarTower.algebraMap_apply A O Ω, IsScalarTower.algebraMap_apply A O Ω, ← map_mul, mul_comm]
      exact congrArg _ h
    rw [h']
    exact hA a
  | add a b _ _ ha hb =>
    obtain ⟨t, ht, hta⟩ := ha
    obtain ⟨u, hu, hub⟩ := hb
    refine ⟨t * u, fun h => ((inferInstance : m.IsPrime).mem_or_mem h).elim ht hu, ?_⟩
    have e : algebraMap A Ω (t * u) * (a + b) =
        algebraMap A Ω u * (algebraMap A Ω t * a) + algebraMap A Ω t * (algebraMap A Ω u * b) := by
      rw [map_mul]; ring
    rw [e]
    exact add_mem (mul_mem (hA u) hta) (mul_mem (hA t) hub)
  | mul a b _ _ ha hb =>
    obtain ⟨t, ht, hta⟩ := ha
    obtain ⟨u, hu, hub⟩ := hb
    refine ⟨t * u, fun h => ((inferInstance : m.IsPrime).mem_or_mem h).elim ht hu, ?_⟩
    have e : algebraMap A Ω (t * u) * (a * b) = (algebraMap A Ω t * a) * (algebraMap A Ω u * b) := by
      rw [map_mul]; ring
    rw [e]
    exact mul_mem hta hub
end GlobalTheory.CompanionTheory.Ar.Num.LatFlag
