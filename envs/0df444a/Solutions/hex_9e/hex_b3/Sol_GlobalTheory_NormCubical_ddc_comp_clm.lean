-- Prove2me | solution 1 for GlobalTheory.NormCubical.ddc_comp_clm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:33:14.864884+00:00
-- url     : https://prove2.me/submissions/973f5c41-58de-4c47-9cb8-9655d2ab2aa4

import Mathlib
import Definitions.hex_d1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormMulPullZeroSectionStatement
import Definitions.hex_83.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSqHolomorphicDdcZeroStatement
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_0a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalMetricOfFlatMetric
import Theorems.hex_ac.hex_f9.Thm_GlobalTheory_NormCubical_diff_fderiv_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.NormCubical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.NormCubical
theorem _root_.solution (L : Pt E g →L[ℂ] Pt E g) {u : Pt E g → ℝ} {P : Pt E g}
    (hu : ContDiffAt ℝ 2 u (L P)) (v w : Pt E g) :
    ddc (fun Q => u (L Q)) P v w = ddc u (L P) (L v) (L w) := by
  have hL : Continuous L := L.continuous
  have ev : ∀ a : Pt E g, (fun Q => fderiv ℝ (fun Q => u (L Q)) Q (Complex.I • a)) =ᶠ[nhds P]
      (fun Q => fderiv ℝ u (L Q) (Complex.I • L a)) := by
    intro a
    have : ∀ᶠ Q in nhds P, ContDiffAt ℝ 2 u (L Q) :=
      hL.continuousAt.eventually (hu.eventually (by simp))
    filter_upwards [this] with Q hQ
    have hd : HasFDerivAt (fun Q => u (L Q)) ((fderiv ℝ u (L Q)).comp (L.restrictScalars ℝ)) Q :=
      (hQ.differentiableAt (by norm_num)).hasFDerivAt.comp Q (L.restrictScalars ℝ).hasFDerivAt
    rw [hd.fderiv]
    simp
  have hψ : ∀ a : Pt E g, DifferentiableAt ℝ (fun R => fderiv ℝ u R (Complex.I • L a)) (L P) :=
    fun a => diff_fderiv_apply hu _
  have hc : ∀ a b : Pt E g, fderiv ℝ (fun Q => fderiv ℝ u (L Q) (Complex.I • L a)) P b =
      fderiv ℝ (fun R => fderiv ℝ u R (Complex.I • L a)) (L P) (L b) := by
    intro a b
    have hd := (hψ a).hasFDerivAt.comp P (L.restrictScalars ℝ).hasFDerivAt
    rw [show (fun Q => fderiv ℝ u (L Q) (Complex.I • L a)) =
      (fun R => fderiv ℝ u R (Complex.I • L a)) ∘ L from rfl, hd.fderiv]
    rfl
  simp only [ddc, (ev _).fderiv_eq, hc]
end GlobalTheory.NormCubical
