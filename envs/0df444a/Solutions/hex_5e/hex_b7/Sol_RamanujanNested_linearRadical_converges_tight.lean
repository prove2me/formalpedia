-- Prove2me | solution 1 for RamanujanNested.linearRadical_converges_tight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:41:03.555807+00:00
-- url     : https://prove2.me/submissions/a3da7f5a-0716-4c2f-9cd9-3f11b608c85d

module
public import Definitions.hex_07.hex_3c.Def_RamanujanNested_LinearChain
public import Definitions.hex_b9.hex_62.Def_RamanujanNested_LinearChainGeneral
public import Mathlib
public import Definitions.hex_dc.hex_5a.Def_RamanujanNested_LinearChainTight
public import Theorems.hex_1b.hex_76.Thm_RamanujanNested_linearCoeff_bounded_tight
public import Theorems.hex_b9.hex_5d.Thm_RamanujanNested_truncRadical_monotone


set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology
namespace RamanujanNested
theorem _root_.solution {m N : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hN : 2 * m ≤ N) :
    ∃ L : ℝ, Tendsto (truncRadical (linearCoeff m N)) atTop (𝓝 L) ∧ L ≤ N + tightShift m := by
  have hnonneg : ∀ k, 0 ≤ linearCoeff m N k := fun k => by
    unfold linearCoeff
    have hk2 : (-2 : ℝ) ≤ (k : ℝ) - 2 := by
      have : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
      linarith
    nlinarith [hk2]
  have hmono : Monotone (truncRadical (linearCoeff m N)) :=
    truncRadical_monotone (linearCoeff m N) hnonneg
  have hbdd : BddAbove (Set.range (truncRadical (linearCoeff m N))) := by
    refine ⟨N + tightShift m, ?_⟩
    rintro x ⟨d, rfl⟩
    exact (linearCoeff_bounded_tight hm hm1 hN d).2
  refine ⟨⨆ i, truncRadical (linearCoeff m N) i, tendsto_atTop_ciSup hmono hbdd, ?_⟩
  apply ciSup_le
  intro d
  exact (linearCoeff_bounded_tight hm hm1 hN d).2
end RamanujanNested
