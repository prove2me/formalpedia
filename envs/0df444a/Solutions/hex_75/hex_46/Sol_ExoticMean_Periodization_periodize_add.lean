-- Prove2me | solution 1 for ExoticMean.Periodization.periodize_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:18:42.954155+00:00
-- url     : https://prove2.me/submissions/e12269af-ec2c-4044-8ad5-799b17e3abb5

module
public import Definitions.hex_bc.hex_2b.Def_ALCS_Examples_ExoticMean
public import Definitions.hex_1f.hex_c7.Def_ALCS_Examples_Periodization
public import Theorems.hex_54.hex_ce.Thm_ExoticMean_Periodization_TestFunction_summable_shifts
public import Theorems.hex_6a.hex_59.Thm_ExoticMean_Periodization_TestFunction_periodize_ae

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
open ExoticMean ExoticMean.Periodization
namespace ExoticMean.Periodization
theorem _root_.solution (f g h : TestFunction)
    (heq : f.val =ᵐ[volume] fun r => g.val r + h.val r) :
    periodize f = periodize g + periodize h := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [f.periodize_ae, g.periodize_ae, h.periodize_ae,
    Lp.coeFn_add (periodize g).val (periodize h).val, ae_shifts heq] with r hf hg hh ha he
  change (periodize f).val r = ((periodize g).val + (periodize h).val) r
  simp only [Pi.add_apply] at ha
  rw [ha, hf, hg, hh]
  unfold raw
  rw [tsum_congr he, (g.summable_shifts r).tsum_add (h.summable_shifts r)]
end ExoticMean.Periodization
