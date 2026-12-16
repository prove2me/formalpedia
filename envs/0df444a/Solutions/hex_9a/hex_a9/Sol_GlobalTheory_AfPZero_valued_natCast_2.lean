-- Prove2me | solution 2 for GlobalTheory.AfPZero.valued_natCast
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T08:45:09.036969+00:00
-- url     : https://prove2.me/submissions/9b14162b-55ed-4508-8dce-23e51d1ce00d

import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_c9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowEqPowOfModEqSim
import Definitions.hex_31.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleAwayFromPEqZeroOfDivisibleCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKGeo GlobalTheory.LKRes
open ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct
open scoped TensorProduct
noncomputable section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
open scoped RestrictedProduct
open GlobalTheory GlobalTheory.AfPZero
theorem _root_.solution (v : HeightOneSpectrum ℤ) (n : ℕ) :
    Valued.v (n : v.adicCompletion ℚ) = v.intValuation (n : ℤ) := by
  have h1 := HeightOneSpectrum.valuedAdicCompletion_eq_valuation (K := ℚ) v (n : ℤ)
  have h2 := HeightOneSpectrum.valuation_of_algebraMap (K := ℚ) v (n : ℤ)
  have h3 : ((n : ℤ) : v.adicCompletion ℚ) = (n : v.adicCompletion ℚ) := by
    first | rfl | simp | (rw [map_intCast, Int.cast_natCast])
  first
  | (rw [← h3, h1]; exact h2)
  | (simp only [map_natCast, Int.cast_natCast] at h1 h2; rw [h1]; exact h2)
  | (simp at h1 h2 ⊢; rw [h1]; exact h2)
