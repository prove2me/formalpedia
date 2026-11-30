-- Prove2me | solution 1 for relu_interval_ioo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:25:32.252018+00:00
-- url     : https://prove2.me/submissions/8c3918cd-2748-4953-864f-ddddced4c9da

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
import Theorems.hex_3f.hex_08.Thm_P2M_proj_relu__663cbd470f6b
import Theorems.hex_5c.hex_1e.Thm_relu_proj

set_option autoImplicit true
open Function
open Set
theorem _root_.solution {U : Set NNReal} {a b : Real} (h : Ioo a b = relu ⁻¹' U) :
  (relu '' (Set.Ioo a b) = U) := by
  ext x
  simp only [mem_image, mem_Ioo]
  constructor
  · intro ⟨y,⟨ hya, hyb ⟩,hy'⟩
    have : y ∈ Set.Ioo a b := by
      apply mem_Ioo.mpr
      exact ⟨ hya, hyb ⟩
    rw [h] at this
    simp only [mem_preimage] at this
    rw [hy'] at this
    assumption
  · intro hx
    use x.1
    simp only [NNReal.val_eq_coe]
    rw [relu_proj]
    simp only [and_true]

    by_cases h0 : 0 ∈ U
    · have hneg : ¬ BddBelow (relu ⁻¹' U) := by
        by_contra hneg
        rcases hneg with ⟨ c, hc ⟩
        have hn : Set.Iio 0 ⊆ relu ⁻¹' U := by
          intro z
          simp only [mem_Iio, mem_preimage]
          intro hz
          have : (relu z) = 0 := by
            apply NNReal.coe_eq_zero.mp
            rw [proj_relu']
            linarith
          rw [this]
          assumption
        dsimp [lowerBounds] at hc
        have : - 2 ∈ relu ⁻¹' U := by
          apply hn
          simp only [mem_Iio]
          simp only [Left.neg_neg_iff]
          linarith
        have c2 := hc this
        have : c - 1 ∈ relu ⁻¹' U := by
          apply hn
          simp only [mem_Iio, sub_neg]
          linarith
        specialize hc this
        linarith
      rw [←h] at hneg
      exfalso
      exact hneg bddBelow_Ioo
    · have hpos : x > 0 := by
        have hnonneg : x ≥ 0 := by exact zero_le
        have hzero : x ≠ 0 := by exact ne_of_mem_of_not_mem hx h0
        exact pos_iff_ne_zero.mpr hzero
      have : relu (NNReal.toReal x) = x := by exact relu_proj
      rw [←this] at hx
      have : ↑x ∈ relu ⁻¹' U := by exact hx
      rw [←h] at this
      exact this
