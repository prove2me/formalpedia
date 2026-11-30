-- Prove2me | solution 1 for RamanujanNested.primeRadical_converges
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:01:51.581712+00:00
-- url     : https://prove2.me/submissions/4e4bc7a5-3526-4584-9eb6-6b44d8f7ae73

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.PrimeCounting
public import Definitions.hex_c4.hex_e1.Def_RamanujanNested_PrimeChain
public import Theorems.hex_48.hex_79.Thm_RamanujanNested_primeCoeff_nonneg
public import Theorems.hex_ca.hex_65.Thm_RamanujanNested_primeCoeff_bounded
public import Theorems.hex_b9.hex_5d.Thm_RamanujanNested_truncRadical_monotone


set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology
namespace RamanujanNested
theorem _root_.solution :
    ∃ L : ℝ, Tendsto (truncRadical primeCoeff) atTop (𝓝 L) ∧ L ≤ 17 := by
  have hmono : Monotone (truncRadical primeCoeff) :=
    truncRadical_monotone primeCoeff primeCoeff_nonneg
  have hbdd : BddAbove (Set.range (truncRadical primeCoeff)) := by
    refine ⟨17, ?_⟩
    rintro x ⟨d, rfl⟩
    exact (primeCoeff_bounded d).2
  refine ⟨⨆ i, truncRadical primeCoeff i, tendsto_atTop_ciSup hmono hbdd, ?_⟩
  apply ciSup_le
  intro d
  exact (primeCoeff_bounded d).2
end RamanujanNested
