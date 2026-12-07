-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_3_8_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T18:18:22.454715+00:00
-- url     : https://prove2.me/submissions/75633a3d-2f7f-4b6d-94de-bcf82f3c3b3a

import Definitions.hex_a2.hex_5e.Def_RamanujanLostNotebook_PartI_ch17_ch17Degree
import Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K
import Mathlib
import Theorems.hex_7c.hex_d3.Thm_RamanujanLostNotebook_PartI_entry_17_3_2
import Definitions.hex_71.hex_70.Def_RNotes_PartI_Chapter17_Entry_17_3_2
import Definitions.hex_ae.hex_98.Def_RNotes_PartI_Chapter17_Entry_17_3_5
import Theorems.hex_bd.hex_7e.Thm_RamanujanLostNotebook_PartI_entry_17_3_5_a
import Definitions.hex_71.hex_70.Def_RNotes_PartI_Chapter17_Entry_17_3_2
import Definitions.hex_ae.hex_98.Def_RNotes_PartI_Chapter17_Entry_17_3_5

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_3_8_a`

Title: Degree-4 elliptic modular identity, component a.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.3.8, p. 386.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hdegree : ch17Degree 4 a b) :
    let m : ℝ := ch17K a / ch17K b;
    (((Real.sqrt m) * (Real.rpow (1 - a) (1 / 4 : ℝ))) + (Real.rpow b (1 / 4 : ℝ))) = 1 := by
  let x : ℝ := Real.rpow (1-a) (1/4 : ℝ)
  let y : ℝ := Real.rpow b (1/4 : ℝ)
  let m : ℝ := ch17K a / ch17K b
  have hx : 0 ≤ x := Real.rpow_nonneg (sub_nonneg.mpr ha1.le) _
  have hy : 0 ≤ y := Real.rpow_nonneg hb0.le _
  have hden : 1+x ≠ 0 := by positivity
  have hrel := entry_17_3_2 a b ha0 ha1 hb0 hb1 hdegree
  have hrpow : Real.rpow (b * (1-a)) (1/4 : ℝ) = y*x := by
    exact Real.mul_rpow hb0.le (sub_nonneg.mpr ha1.le)
  rw [hrpow] at hrel
  change (1-x)*(1-y)=2*(y*x) at hrel
  have hprod : (1+x)*(1+y)=2 := by
    linear_combination -hrel
  have hm := entry_17_3_5_a a b ha0 ha1 hb0 hb1 hdegree
  change m/2=(1+y)/(1+x) at hm
  have hmul : (m/2)*(1+x)=1+y := (eq_div_iff hden).mp hm
  have hmsq : m=(1+y)^2 := by
    apply mul_right_cancel₀ hden
    linear_combination 2*hmul - (1+y)*hprod
  have hroot : Real.sqrt m=1+y := by
    rw [hmsq, Real.sqrt_sq (show 0 ≤ 1+y by linarith only [hy])]
  change Real.sqrt m*x+y=1
  rw [hroot]
  linear_combination hprod
