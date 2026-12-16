-- Prove2me | solution 2 for GlobalTheory.ReducedFibre.exists_notMem_mul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T11:24:23.587713+00:00
-- url     : https://prove2.me/submissions/ab5c836e-fe84-42b9-9e99-af21f4f2af61

import Mathlib
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_28.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowNotMemMaximalIdealPowSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
open GlobalTheory GlobalTheory.ReducedFibre
theorem _root_.solution {A : Type*} [CommRing A] [IsReduced A]
    {Q : Ideal A} (hQ : Q ∈ minimalPrimes A) {x : A} (hx : x ∈ Q) :
    ∃ s : A, s ∉ Q ∧ s * x = 0 := by
  classical
  haveI : Q.IsPrime := Ideal.minimalPrimes_isPrime hQ
  have h := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (A := Localization.AtPrime Q) (q := Q) (I := ⊥) hQ
  have hx' : algebraMap A (Localization.AtPrime Q) x ∈
      ((⊥ : Ideal A).map (algebraMap A (Localization.AtPrime Q))).radical := by
    rw [h]; exact Ideal.mem_map_of_mem _ hx
  rw [Ideal.map_bot] at hx'
  obtain ⟨n, hn⟩ := hx'
  rw [← map_pow, Ideal.mem_bot, IsLocalization.map_eq_zero_iff Q.primeCompl] at hn
  obtain ⟨⟨s, hs⟩, hsx⟩ := hn
  have hsx' : s * x ^ n = 0 := hsx
  refine ⟨s, hs, ?_⟩
  apply IsReduced.eq_zero
  refine ⟨n, ?_⟩
  rcases n with _ | n
  · rw [_root_.pow_zero, _root_.mul_one] at hsx'
    exact absurd (hsx' ▸ Q.zero_mem) hs
  · calc (s * x) ^ (n + 1) = s ^ n * (s * x ^ (n + 1)) := by ring
      _ = 0 := by rw [hsx', MulZeroClass.mul_zero]
