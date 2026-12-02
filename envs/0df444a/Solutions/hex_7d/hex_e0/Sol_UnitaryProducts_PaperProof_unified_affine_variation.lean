-- Prove2me | solution 1 for UnitaryProducts.PaperProof.unified_affine_variation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:18:18.178042+00:00
-- url     : https://prove2.me/submissions/f680d3e5-8ffb-4e3f-b494-d1bf2a0a4eca

module
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
public import Definitions.hex_95.hex_20.Def_UnitaryProducts_PaperProof_TightFTC
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_44.hex_06.Def_UnitaryProducts_PaperProof_UnifiedJumpsSupport
public import Theorems.hex_35.hex_b1.Thm_UnitaryProducts_PaperProof_contDiff_jumpSegment
public import Theorems.hex_3f.hex_ba.Thm_UnitaryProducts_PaperProof_norm_jumpSegment_le
public import Theorems.hex_70.hex_77.Thm_UnitaryProducts_PaperProof_width_jumpSegment
public import Theorems.hex_ab.hex_46.Thm_UnitaryProducts_Corrector_frameLip_nonneg
public import Theorems.hex_96.hex_17.Thm_UnitaryProducts_PaperProof_contDiffOn_frameOp
public import Theorems.hex_97.hex_59.Thm_UnitaryProducts_PaperProof_unified_increment_integral_via_ftc
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology InnerProductSpace
open Complex Real Set Matrix Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "J" => Icc (0 : ℝ) 1
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] {A B Da Db : 𝕄}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hAw : ∀ p q, |hA.eigenvalues p - hA.eigenvalues q| ≤ w)
    (hBw : ∀ p q, |hB.eigenvalues p - hB.eigenvalues q| ≤ w)
    (hpoint : ∀ s ∈ J, ∃ Fd : 𝕄,
      HasDerivWithinAt (fun t ↦ frameOp (jumpSegment A B t) (jumpSegment Da Db t)) Fd J s ∧
      ‖Fd‖ ≤ frameBound w * ‖Db - Da‖ + 2 * frameLip w *
        ‖B - A‖ * ‖jumpSegment Da Db s‖) :
    ‖frameOp B Db - frameOp A Da‖ ≤
      frameBound w * ‖Db - Da‖ + 2 * frameLip w * ‖B - A‖ * max ‖Da‖ ‖Db‖ := by
  let F := fun s ↦ frameOp (jumpSegment A B s) (jumpSegment Da Db s)
  let g := fun s ↦ frameBound w * ‖Db - Da‖ +
    2 * frameLip w * ‖B - A‖ * ‖jumpSegment Da Db s‖
  have hFc : ContDiffOn ℝ 1 F J :=
    contDiffOn_frameOp hw (fun s _ ↦ isHermitian_jumpSegment hA hB s)
      (fun s hs ↦ width_jumpSegment hA hB hAw hBw hs)
      ((contDiff_jumpSegment A B).of_le (by simp)).contDiffOn
      ((contDiff_jumpSegment Da Db).of_le (by simp)).contDiffOn
  have hgc : Continuous g := by
    exact continuous_const.add
      (continuous_const.mul (contDiff_jumpSegment Da Db).continuous.norm)
  have hgd : ∀ s ∈ J, ‖derivWithin F J s‖ ≤ g s := by
    intro s hs
    obtain ⟨Fd, hFd, hbound⟩ := hpoint s hs
    have hFd_eq : derivWithin F J s = Fd :=
      hFd.derivWithin (uniqueDiffOn_Icc_zero_one s hs)
    rw [hFd_eq]
    exact hbound
  have hint := unified_increment_integral_via_ftc hFc hgd (hgc.intervalIntegrable 0 1)
    (show (0 : ℝ) ∈ J from ⟨le_rfl, zero_le_one⟩)
    (show (1 : ℝ) ∈ J from ⟨zero_le_one, le_rfl⟩) zero_le_one
  have hw0 : 0 ≤ w := by simpa using hAw (0 : Fin d) 0
  have hLip : 0 ≤ 2 * frameLip w := mul_nonneg (by norm_num) (frameLip_nonneg hw0)
  have hmajor : ∀ s ∈ J, g s ≤
      frameBound w * ‖Db - Da‖ + 2 * frameLip w * ‖B - A‖ * max ‖Da‖ ‖Db‖ := by
    intro s hs
    apply add_le_add le_rfl
    exact mul_le_mul_of_nonneg_left
      (norm_jumpSegment_le (le_max_left _ _) (le_max_right _ _) hs)
      (mul_nonneg hLip (norm_nonneg _))
  have htotal := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hgc.intervalIntegrable 0 1) intervalIntegrable_const hmajor
  simpa [F, jumpSegment] using hint.trans htotal
end UnitaryProducts.PaperProof
