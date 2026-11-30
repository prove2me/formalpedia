-- Prove2me | solution 1 for QFS.lintegral_cutoff_kernel_le
-- status  : ACCEPTED   (prove)
-- author  : @wamlart
-- created : 2026-09-06T04:29:06.96148+00:00
-- url     : https://prove2.me/submissions/fd6ff638-0076-48b1-a487-9bd85c77015c




import Definitions.hex_36.hex_b6.Def_QFS_Translate
import Definitions.hex_ba.hex_0d.Def_QFS_Defs
import Definitions.hex_58.hex_7f.Def_QFS_ConeGap
import Definitions.hex_a6.hex_47.Def_QFS_RefCones
import Definitions.hex_4f.hex_29.Def_QFS_Section4
import Definitions.hex_60.hex_2d.Def_QFS_Cubes
import Definitions.hex_88.hex_c9.Def_QFS_Section3
import Definitions.hex_bb.hex_3b.Def_QFS_Section5
import Definitions.hex_a0.hex_7a.Def_QFS_Section1
import Definitions.hex_6c.hex_30.Def_QFS_ThinCones
import Definitions.hex_c9.hex_cb.Def_QFS_Section3Kernel
import Definitions.hex_32.hex_8c.Def_QFS_LebesgueDiff
import Definitions.hex_a8.hex_5b.Def_QFS_LebesgueDiff2
import Definitions.hex_ab.hex_00.Def_QFS_Renormalization
import Definitions.hex_ad.hex_eb.Def_QFS_FirstJump
import Definitions.hex_2e.hex_c2.Def_QFS_Assembly
import Definitions.hex_19.hex_ee.Def_QFS_PathAssembly
import Definitions.hex_3c.hex_cc.Def_QFS_BlockPaths
import Definitions.hex_ee.hex_45.Def_QFS_Section6
import Definitions.hex_cc.hex_cc.Def_QFS_Rescaling
import Definitions.hex_c2.hex_5e.Def_QFS_Section32
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

open QFS

variable {d : ℕ}


set_option autoImplicit false

theorem solution {Γ : Configuration (EuclideanSpace ℝ (Fin d))}
    {α Λ : ℝ} {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hk : KernelBounds Γ α Λ k) {δ : ℝ} (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ y, ENNReal.ofReal (min (‖x - y‖ ^ 2 / δ ^ 2) 1) * k x y
      ≤ ENNReal.ofReal Λ *
        ∫⁻ u : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (min (‖u‖ ^ 2 / δ ^ 2) 1 * ‖u‖ ^ (-(d : ℝ) - α)) := by
  have hΛ : (0 : ℝ) ≤ Λ := le_trans zero_le_one hk.one_le
  have hFm : Measurable fun u : EuclideanSpace ℝ (Fin d) =>
      ENNReal.ofReal (min (‖u‖ ^ 2 / δ ^ 2) 1 * ‖u‖ ^ (-(d : ℝ) - α)) := by fun_prop
  calc ∫⁻ y, ENNReal.ofReal (min (‖x - y‖ ^ 2 / δ ^ 2) 1) * k x y
      ≤ ∫⁻ y, ENNReal.ofReal (min (‖x - y‖ ^ 2 / δ ^ 2) 1) *
          (ENNReal.ofReal Λ * jumpKernel d α x y) :=
        lintegral_mono fun y => mul_le_mul' le_rfl (hk.upper x y)
    _ = ENNReal.ofReal Λ * ∫⁻ y, ENNReal.ofReal (min (‖y - x‖ ^ 2 / δ ^ 2) 1 *
          ‖y - x‖ ^ (-(d : ℝ) - α)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y => ?_
        rw [jumpKernel, norm_sub_rev x y,
          ENNReal.ofReal_mul (le_min (by positivity) zero_le_one)]
        ring
    _ = ENNReal.ofReal Λ * ∫⁻ u : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (min (‖u‖ ^ 2 / δ ^ 2) 1 * ‖u‖ ^ (-(d : ℝ) - α)) := by
        congr 1
        exact (measurePreserving_sub_right volume x).lintegral_comp hFm
#print axioms solution
