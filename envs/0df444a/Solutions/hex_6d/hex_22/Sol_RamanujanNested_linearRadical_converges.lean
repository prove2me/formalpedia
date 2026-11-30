-- Prove2me | solution 1 for RamanujanNested.linearRadical_converges
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:03:52.121188+00:00
-- url     : https://prove2.me/submissions/65e66f75-6b0a-4b95-81d9-48bfd7b06901

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Definitions.hex_63.hex_99.Def_RamanujanNested_UnboundedChain
public import Mathlib
public import Definitions.hex_07.hex_3c.Def_RamanujanNested_LinearChain
public import Theorems.hex_c7.hex_83.Thm_RamanujanNested_linearCoeff_bounded
public import Theorems.hex_b9.hex_5d.Thm_RamanujanNested_truncRadical_monotone


set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology
namespace RamanujanNested
theorem _root_.solution {m N : ℝ} (hm : 1 ≤ m) (hN : 2 * m ≤ N) :
    ∃ L : ℝ, Tendsto (truncRadical (linearCoeff m N)) atTop (𝓝 L) ∧ L ≤ N := by
  have hnonneg : ∀ k, 0 ≤ linearCoeff m N k := fun k => by
    unfold linearCoeff
    have hk2 : (-2 : ℝ) ≤ (k : ℝ) - 2 := by
      have : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
      linarith
    nlinarith [hk2]
  have hmono : Monotone (truncRadical (linearCoeff m N)) :=
    truncRadical_monotone (linearCoeff m N) hnonneg
  have hbdd : BddAbove (Set.range (truncRadical (linearCoeff m N))) := by
    refine ⟨N, ?_⟩
    rintro x ⟨d, rfl⟩
    exact (linearCoeff_bounded hm hN d).2
  refine ⟨⨆ i, truncRadical (linearCoeff m N) i, tendsto_atTop_ciSup hmono hbdd, ?_⟩
  apply ciSup_le
  intro d
  exact (linearCoeff_bounded hm hN d).2
end RamanujanNested
