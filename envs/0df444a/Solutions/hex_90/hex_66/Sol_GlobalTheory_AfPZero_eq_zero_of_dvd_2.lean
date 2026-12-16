-- Prove2me | solution 2 for GlobalTheory.AfPZero.eq_zero_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T09:20:58.469101+00:00
-- url     : https://prove2.me/submissions/cf96769e-7cb8-440a-869a-3e497a0177ea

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
theorem _root_.solution (v : HeightOneSpectrum ℤ) (x : v.adicCompletion ℚ)
    (h : ∀ k : ℕ, ∃ n : ℕ, (n : ℤ) ∈ v.asIdeal ^ k ∧
      ∃ y ∈ v.adicCompletionIntegers ℚ, x = (n : v.adicCompletion ℚ) * y) : x = 0 := by
  by_contra hx
  have hv : Valued.v x ≠ 0 := by simpa using hx
  obtain ⟨m, hm⟩ : ∃ m : ℤ, Valued.v x = WithZero.exp m := ⟨WithZero.log (Valued.v x), (WithZero.exp_log hv).symm⟩
  obtain ⟨n, hn, y, hy, rfl⟩ := h (Int.toNat (-m) + 1)
  have h1 : Valued.v y ≤ 1 := (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers ℤ ℚ v).1 hy
  have h2 : Valued.v ((n : v.adicCompletion ℚ)) ≤ WithZero.exp (-((Int.toNat (-m)+1 : ℕ) : ℤ)) := by
    have e : (algebraMap ℤ (v.adicCompletion ℚ) (n:ℤ)) = (n : v.adicCompletion ℚ) := by simp
    rw [← e, IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact (IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_mem _ _ _).2 hn
  rw [map_mul] at hm
  have h3 : WithZero.exp m ≤ WithZero.exp (-((Int.toNat (-m)+1 : ℕ) : ℤ)) := hm ▸ mul_le_of_le_of_le_one h2 h1
  rw [WithZero.exp_le_exp] at h3
  omega
