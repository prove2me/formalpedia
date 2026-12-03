-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.LatFlag.formIdeal_isPrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T02:32:24.697145+00:00
-- url     : https://prove2.me/submissions/6fa55478-0837-46b7-af2a-23ef6d6e083f

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_75.hex_35.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeOneStatement
import Definitions.hex_53.hex_54.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalizationModelOverPlaceStatement
import Definitions.hex_28.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalization
import Definitions.hex_92.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePoint
import Definitions.hex_1c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeTwo
import Theorems.hex_ae.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatFlag_mem_formIdeal
import Theorems.hex_7d.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatFlag_mem_of_aeval_eq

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
open GroundTheory.Heights₂.Heights.NumbersDVR (pointConeMap blockWeight IsRelevant IsVerticalDivisor)
variable {K : Type} [Fintype K] [DecidableEq K] {J : K → Type} {Ω : Type} [Field Ω]
  (y : (Σ k, J k) → Ω)
variable {O : Type} [CommRing O] [Algebra O Ω]
namespace GlobalTheory.CompanionTheory.Ar.Num.LatFlag
theorem _root_.solution {c : (k : K) → J k} (hc : segreVec y c ≠ 0) {W : Ideal (MvPolynomial (Σ k, J k) O)}
    (hW : W.IsPrime) (hPW : pointIdeal O y ≤ W)
    (hxW : ∀ b : K → ℕ, (∏ k, X ⟨k, c k⟩ ^ b k : MvPolynomial (Σ k, J k) O) ∉ W) : (formIdeal y c hc W).IsPrime := by
  refine ⟨fun htop => ?_, fun {r1 r2} hab => ?_⟩
  · have h1 : (1 : chartRing O (segreVec y) c) ∈ formIdeal y c hc W := htop ▸ Submodule.mem_top
    obtain ⟨b, h, hh, hv, hm⟩ := (mem_formIdeal y).1 h1
    refine hxW b (mem_of_aeval_eq y hPW hh (isMultiHomog_coord (O := O) c b) ?_ hm)
    rw [hv, aeval_coord, OneMemClass.coe_one, one_mul]
  · obtain ⟨b, h, hh, hv, hm⟩ := (mem_formIdeal y).1 hab
    obtain ⟨b1, h1, hh1, hv1⟩ := exists_form y c hc r1.2
    obtain ⟨b2, h2, hh2, hv2⟩ := exists_form y c hc r2.2
    have hm2 : h1 * h2 * (∏ k, X ⟨k, c k⟩ ^ b k) ∈ W := by
      have e1 := mh_mul hh (isMultiHomog_coord (O := O) c (b1 + b2))
      have e2 := mh_mul' (add_comm b (b1 + b2)) (mh_mul hh1 hh2) (isMultiHomog_coord (O := O) c b)
      refine mem_of_aeval_eq y hPW e1 e2 ?_ (W.mul_mem_right _ hm)
      rw [map_mul, map_mul, map_mul, hv, hv1, hv2, aeval_coord, aeval_coord, Y_add, MulMemClass.coe_mul]
      ring
    rcases hW.mem_or_mem hm2 with h3 | h3
    · rcases hW.mem_or_mem h3 with h4 | h4
      · exact Or.inl ((mem_formIdeal y).2 ⟨b1, h1, hh1, hv1, h4⟩)
      · exact Or.inr ((mem_formIdeal y).2 ⟨b2, h2, hh2, hv2, h4⟩)
    · exact (hxW b h3).elim
end GlobalTheory.CompanionTheory.Ar.Num.LatFlag
