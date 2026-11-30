-- Prove2me | solution 1 for PositivityTheory.KB.SmoothPartitionUnityBasic.TraceLipschitz.alg_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:28:11.860677+00:00
-- url     : https://prove2.me/submissions/981f2457-b4ff-4cba-acd8-f76ac4e270f1

import Mathlib
import Definitions.hex_f5.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_DotVecMulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.TraceLipschitz
namespace PositivityTheory.KB.SmoothPartitionUnityBasic.TraceLipschitz
theorem _root_.solution {s A δ Zh FinalFormK Sh Sk M m C₁ c : ℝ} (hs : 0 < s) (hm : 0 < m) (hZh : m ≤ Zh)
    (hZk : m ≤ FinalFormK) (hM : M ≤ C₁ * m) (hC₁ : 0 ≤ C₁) (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hc : 0 ≤ c)
    (hSh0 : 0 ≤ Sh) (hSh : Sh ≤ 4 * s * A * Zh) (hS : |Sk - Sh| ≤ M * δ * s * A * c)
    (hZ : |FinalFormK - Zh| ≤ M * δ * c) :
    |(s ^ 2 * FinalFormK)⁻¹ * Sk - (s ^ 2 * Zh)⁻¹ * Sh| ≤ C₁ * (5 * c) * δ / s * A := by
  have hZh0 : 0 < Zh := hm.trans_le hZh
  have hZk0 : 0 < FinalFormK := hm.trans_le hZk
  have hs0 : s ≠ 0 := hs.ne'
  have hZh1 : Zh ≠ 0 := hZh0.ne'
  have hZk1 : FinalFormK ≠ 0 := hZk0.ne'
  have e : (s ^ 2 * FinalFormK)⁻¹ * Sk - (s ^ 2 * Zh)⁻¹ * Sh =
      ((Sk - Sh) * Zh + Sh * (Zh - FinalFormK)) / (s ^ 2 * Zh * FinalFormK) := by
    field_simp <;> ring
  have hden : 0 < s ^ 2 * Zh * FinalFormK := mul_pos (mul_pos (pow_pos hs 2) hZh0) hZk0
  rw [e, abs_div, abs_of_pos hden, div_le_iff₀ hden]
  have h1 : |(Sk - Sh) * Zh + Sh * (Zh - FinalFormK)| ≤ |Sk - Sh| * Zh + Sh * |Zh - FinalFormK| := by
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_of_pos hZh0, abs_of_nonneg hSh0]
  have h4 : 0 ≤ 4 * s * A * Zh := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs.le) hA) hZh0.le
  have h2 : |Sk - Sh| * Zh + Sh * |Zh - FinalFormK| ≤
      M * δ * s * A * c * Zh + 4 * s * A * Zh * (M * δ * c) :=
    add_le_add (mul_le_mul_of_nonneg_right hS hZh0.le)
      (mul_le_mul hSh (by rw [abs_sub_comm]; exact hZ) (abs_nonneg _) h4)
  have hMZ : M ≤ C₁ * FinalFormK := hM.trans (mul_le_mul_of_nonneg_left hZk hC₁)
  have hP : 0 ≤ δ * s * A * c * Zh :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hδ hs.le) hA) hc) hZh0.le
  have eR : C₁ * (5 * c) * δ / s * A * (s ^ 2 * Zh * FinalFormK) = 5 * (C₁ * FinalFormK) * (δ * s * A * c * Zh) := by
    field_simp <;> ring
  have eL : M * δ * s * A * c * Zh + 4 * s * A * Zh * (M * δ * c) = 5 * M * (δ * s * A * c * Zh) := by
    ring
  rw [eR]
  refine (h1.trans h2).trans ?_
  rw [eL]
  exact mul_le_mul_of_nonneg_right (by linarith) hP
end PositivityTheory.KB.SmoothPartitionUnityBasic.TraceLipschitz
