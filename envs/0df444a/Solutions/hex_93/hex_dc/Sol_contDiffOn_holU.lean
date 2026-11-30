-- Prove2me | solution 1 for contDiffOn_holU
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:40:19.286623+00:00
-- url     : https://prove2.me/submissions/c8168492-a819-4c7b-9e3e-776c34fe222c

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_69.hex_0a.Thm_hasDerivWithinAt_holV
public import Theorems.hex_d6.hex_6a.Thm_continuousOn_holA
public import Theorems.hex_9e.hex_d5.Thm_hasDerivWithinAt_holU
public import Theorems.hex_c7.hex_76.Thm_holR_spec
public import Theorems.hex_0f.hex_d0.Thm_seg_mem_ball


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology Asymptotics
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {b : ℝ} (hb0 : 0 < b)
    (hb1 : b < 1) : ContDiffOn ℝ 1 (holU G k) (Icc 0 b) := by
  have hsub : Icc 0 b ⊆ Ico (0 : ℝ) 1 := Icc_subset_Ico_right hb1
  have hd : ∀ r ∈ Icc 0 b, HasDerivWithinAt (holU G k) (star ((-(I * k ^ 2 / 2)) •
      (star (holR G k r) * holV G k r * holA G k r * holR G k r))) (Icc 0 b) r :=
    fun r hr => (hasDerivWithinAt_holU k hG (hsub hr)).mono hsub
  have hRc : ContinuousOn (holR G k) (Ico 0 1) := fun r hr =>
    ((holR_spec k isOpen_ball hG seg_mem_ball).2 r hr).continuousWithinAt
  have hVc : ContinuousOn (holV G k) (Ico 0 1) := fun r hr =>
    (hasDerivWithinAt_holV k hG hr).continuousWithinAt
  have hAc := continuousOn_holA k hG
  have hcont : ContinuousOn (fun r => star ((-(I * k ^ 2 / 2)) •
      (star (holR G k r) * holV G k r * holA G k r * holR G k r))) (Icc 0 b) := by
    apply continuous_star.comp_continuousOn
    have hh := ((((continuous_star.comp_continuousOn hRc).mul hVc).mul hAc).mul hRc).mono hsub
    have hs := hh.const_smul (-(I * k ^ 2 / 2))
    convert hs using 1 <;> ext t <;> simp
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
    contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hb0)]
  refine ⟨fun r hr => (hd r hr).differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact hcont.congr fun r hr => (hd r hr).derivWithin (uniqueDiffOn_Icc hb0 r hr)
