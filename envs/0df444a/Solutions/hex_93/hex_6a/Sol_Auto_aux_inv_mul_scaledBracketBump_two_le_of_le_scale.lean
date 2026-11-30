-- Prove2me | solution 1 for Auto.aux_inv_mul_scaledBracketBump_two_le_of_le_scale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:08:09.484812+00:00
-- url     : https://prove2.me/submissions/e7e77a2b-4d30-4394-9f95-6bfd656ab46a

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_b9.hex_a4.Thm_Auto_aux_scaledBracketBump_two_eq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {t s x : ℝ}
    (ht : 0 < t) (hts : t ≤ s) :
    s⁻¹ * scaledBracketBump 2 s x ≤ t⁻¹ * scaledBracketBump 2 t x := by
  have hs : 0 < s := lt_of_lt_of_le ht hts
  have htplus : 0 < t + |x| :=
    add_pos_of_pos_of_nonneg ht (abs_nonneg x)
  have hsplus : 0 < s + |x| :=
    add_pos_of_pos_of_nonneg hs (abs_nonneg x)
  have hden : (t + |x|) ^ 2 ≤ (s + |x|) ^ 2 := by
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  rw [aux_scaledBracketBump_two_eq hs, aux_scaledBracketBump_two_eq ht]
  have hsne : s ≠ 0 := ne_of_gt hs
  have hsdenne : (s + |x|) ^ 2 ≠ 0 := pow_ne_zero _ (ne_of_gt hsplus)
  have htdenne : (t + |x|) ^ 2 ≠ 0 := pow_ne_zero _ (ne_of_gt htplus)
  have hcancel : s⁻¹ * (s / (s + |x|) ^ 2) = 1 / (s + |x|) ^ 2 := by
    field_simp [hsne, hsdenne]
  rw [hcancel]
  have hrecip : 1 / (s + |x|) ^ 2 ≤ 1 / (t + |x|) ^ 2 :=
    one_div_le_one_div_of_le (pow_pos htplus _) hden
  calc
    1 / (s + |x|) ^ 2 ≤ 1 / (t + |x|) ^ 2 := hrecip
    _ = t⁻¹ * (t / (t + |x|) ^ 2) := by
      field_simp [ne_of_gt ht, htdenne]
end Auto
