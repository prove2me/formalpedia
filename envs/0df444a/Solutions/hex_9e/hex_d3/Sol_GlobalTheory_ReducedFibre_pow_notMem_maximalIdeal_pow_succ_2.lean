-- Prove2me | solution 2 for GlobalTheory.ReducedFibre.pow_notMem_maximalIdeal_pow_succ
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T11:25:49.429218+00:00
-- url     : https://prove2.me/submissions/e91deafa-90e9-41b4-accf-18cd13734185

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
theorem _root_.solution {R : Type*} [CommRing R] [IsLocalRing R] {π : R}
    (hπ : maximalIdeal R = Ideal.span {π}) (hreg : π ∈ nonZeroDivisors R) (k : ℕ) :
    π ^ k ∉ maximalIdeal R ^ (k + 1) := by
  intro hmem
  have hπm : π ∈ maximalIdeal R := hπ ▸ Ideal.mem_span_singleton_self π
  rw [hπ, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
  obtain ⟨r, hr⟩ := hmem
  have hu : IsUnit (1 - π * r) := by
    refine (IsLocalRing.isUnit_or_isUnit_one_sub_self (π * r)).resolve_left ?_
    have : π * r ∈ maximalIdeal R := Ideal.mul_mem_right _ _ hπm
    exact (IsLocalRing.mem_maximalIdeal _).1 this
  have h0 : π ^ k * (1 - π * r) = 0 := by
    calc π ^ k * (1 - π * r) = π ^ k - π ^ (k + 1) * r := by ring
      _ = 0 := by rw [← hr, sub_self]
  have hk : π ^ k = 0 := hu.mul_left_eq_zero.1 h0
  exact nonZeroDivisors.ne_zero (pow_mem hreg k) hk
