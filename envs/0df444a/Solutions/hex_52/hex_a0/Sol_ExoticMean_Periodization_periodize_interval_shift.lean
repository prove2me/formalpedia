-- Prove2me | solution 1 for ExoticMean.Periodization.periodize_interval_shift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:17:52.290318+00:00
-- url     : https://prove2.me/submissions/b86ff357-6a3d-44b6-aa4b-f88dd6d8f711

module
public import Definitions.hex_bc.hex_2b.Def_ALCS_Examples_ExoticMean
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
public import Theorems.hex_0b.hex_3c.Thm_ExoticMean_Periodization_periodize_congr
public import Theorems.hex_1d.hex_7b.Thm_ExoticMean_Periodization_periodize_shifted

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
open ExoticMean ExoticMean.Periodization
namespace ExoticMean.Periodization
theorem _root_.solution (a b : ℝ) :
    periodize (interval a b 1) = translate a (periodize (interval 0 (b - a) 1)) := by
  rw [← periodize_shifted]
  apply periodize_congr
  apply Eventually.of_forall
  intro r
  change (Ioc a b).indicator (fun _ => (1 : ℝ)) r =
    (Ioc 0 (b - a)).indicator (fun _ => (1 : ℝ)) (-a + r)
  have heq : (-a + r ∈ Ioc 0 (b - a)) ↔ r ∈ Ioc a b := by
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  simp only [Set.indicator, heq]
end ExoticMean.Periodization
