-- Prove2me | solution 1 for ExoticMean.Periodization.interval_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:17:56.598263+00:00
-- url     : https://prove2.me/submissions/7e20fd6d-7935-4efb-bbde-cc497fa308b2

module
public import Definitions.hex_bc.hex_2b.Def_ALCS_Examples_ExoticMean
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
open ExoticMean ExoticMean.Periodization
namespace ExoticMean.Periodization
theorem _root_.solution (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    (interval a c 1).val =ᵐ[volume]
      fun r => (interval a b 1).val r + (interval b c 1).val r := by
  apply Eventually.of_forall
  intro r
  change (Ioc a c).indicator (fun _ => (1 : ℝ)) r =
    (Ioc a b).indicator (fun _ => (1 : ℝ)) r +
      (Ioc b c).indicator (fun _ => (1 : ℝ)) r
  by_cases h1 : a < r <;> by_cases h2 : r ≤ b <;> by_cases h3 : r ≤ c <;>
    simp [Set.indicator, h1, h2, h3] <;> linarith
end ExoticMean.Periodization
