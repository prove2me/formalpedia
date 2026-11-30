-- Prove2me | solution 1 for Auto.aux_whitneyAlpha_spaced
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:13:19.812135+00:00
-- url     : https://prove2.me/submissions/18501b1e-4b93-4052-b39e-c0a21a520b8d

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_64.hex_44.Thm_Auto_aux_whitneyAlpha_even
public import Theorems.hex_99.hex_73.Thm_Auto_aux_whitneyAlpha_odd

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (a : ℤ → ℝ) (ha : SpacedSequence a)
    (hgap : ∀ j : ℤ, (2 : ℝ) ^ 11 * a (j - 1) ≤ a j) :
    SpacedSequence (aux_whitneyAlpha a) := by
  intro k
  rcases k.even_or_odd with ⟨j, hj⟩ | ⟨j, hj⟩
  · subst k
    constructor
    · rw [show j + j = 2 * j by ring, aux_whitneyAlpha_even]
      exact mul_pos (zpow_pos (by norm_num) _) (ha j).1
    · have h0 : aux_whitneyAlpha a (j + j) = (2 : ℝ) ^ (-5 : ℤ) * a j := by
        rw [show j + j = 2 * j by ring, aux_whitneyAlpha_even]
      have h1 : aux_whitneyAlpha a (j + j + 1) = (2 : ℝ) ^ (5 : ℤ) * a j := by
        rw [show j + j + 1 = 2 * j + 1 by ring, aux_whitneyAlpha_odd]
      rw [h0, h1]
      have hfac : 2 * (2 : ℝ) ^ (-5 : ℤ) ≤ (2 : ℝ) ^ (5 : ℤ) := by
        norm_num [zpow_neg]
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hfac (ha j).1.le
  · subst k
    constructor
    · rw [aux_whitneyAlpha_odd]
      exact mul_pos (zpow_pos (by norm_num) _) (ha j).1
    · have h0 : aux_whitneyAlpha a (2 * j + 1) = (2 : ℝ) ^ (5 : ℤ) * a j := by
        exact aux_whitneyAlpha_odd a j
      have h1 : aux_whitneyAlpha a (2 * j + 1 + 1) =
          (2 : ℝ) ^ (-5 : ℤ) * a (j + 1) := by
        rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, aux_whitneyAlpha_even]
      rw [h0, h1]
      have hg : (2 : ℝ) ^ 11 * a j ≤ a (j + 1) := by
        convert hgap (j + 1) using 1; ring_nf
      have hnonneg : 0 ≤ (2 : ℝ) ^ (-5 : ℤ) :=
        (zpow_pos (by norm_num) _).le
      have hscale := mul_le_mul_of_nonneg_left hg hnonneg
      calc
        2 * ((2 : ℝ) ^ (5 : ℤ) * a j) =
            (2 : ℝ) ^ (-5 : ℤ) * ((2 : ℝ) ^ 11 * a j) := by
              norm_num [zpow_neg]
              ring
        _ ≤ (2 : ℝ) ^ (-5 : ℤ) * a (j + 1) := hscale
end Auto
