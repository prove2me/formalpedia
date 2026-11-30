-- Prove2me | solution 1 for GlobalTheory.SqIsoIsom.ddc_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:54:20.428395+00:00
-- url     : https://prove2.me/submissions/654a2b9f-6a9d-4f66-ace0-4564336ca8ea

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricDeterminedByCurvatureZeroSectionStatement
import Definitions.hex_d1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormMulPullZeroSectionStatement
import Definitions.hex_b8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicSmoothOnOpenStatement
import Definitions.hex_0f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSqHolomorphicPluriharmonicStatement
import Definitions.hex_54.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareIsoIsometryCubical
import Theorems.hex_21.hex_fd.Thm_GlobalTheory_SqIsoIsom_du_at
import Theorems.hex_40.hex_b3.Thm_GlobalTheory_SqIsoIsom_dd_apply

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
open GlobalTheory GlobalTheory.SqIsoIsom
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.SqIsoIsom
theorem _root_.solution {s : Set (Pt E g)} {u u₁ u₂ : Pt E g → ℝ} (c : ℝ) (hs : IsOpen s)
    (h1 : ContDiffOn ℝ 2 u₁ s) (h2 : ContDiffOn ℝ 2 u₂ s) (he : ∀ Q ∈ s, u Q = c * u₁ Q + u₂ Q) :
    ∀ P ∈ s, ∀ v w : Pt E g, ddc u P v w = c * ddc u₁ P v w + ddc u₂ P v w := by
  intro P hP v w
  have key : ∀ x, (fun Q => fderiv ℝ u Q x) =ᶠ[nhds P]
      fun Q => c * fderiv ℝ u₁ Q x + fderiv ℝ u₂ Q x := by
    intro x
    filter_upwards [hs.mem_nhds hP] with Q hQ
    have he' : u =ᶠ[nhds Q] fun Q => c * u₁ Q + u₂ Q := by
      filter_upwards [hs.mem_nhds hQ] with R hR using he R hR
    have hd : HasFDerivAt (fun Q => c * u₁ Q + u₂ Q)
        (c • fderiv ℝ u₁ Q + fderiv ℝ u₂ Q) Q :=
      ((du_at h1 hs hQ).hasFDerivAt.const_mul c).add (du_at h2 hs hQ).hasFDerivAt
    rw [he'.fderiv_eq, hd.fderiv]
    simp
  have e : ∀ x y, fderiv ℝ (fun Q => fderiv ℝ u Q x) P y =
      c * fderiv ℝ (fun Q => fderiv ℝ u₁ Q x) P y + fderiv ℝ (fun Q => fderiv ℝ u₂ Q x) P y := by
    intro x y
    have hd : HasFDerivAt (fun Q => c * fderiv ℝ u₁ Q x + fderiv ℝ u₂ Q x)
        (c • fderiv ℝ (fun Q => fderiv ℝ u₁ Q x) P + fderiv ℝ (fun Q => fderiv ℝ u₂ Q x) P) P :=
      ((dd_apply h1 hs hP x).hasFDerivAt.const_mul c).add (dd_apply h2 hs hP x).hasFDerivAt
    rw [(key x).fderiv_eq, hd.fderiv]
    simp
  simp only [ddc, e]
  ring
end GlobalTheory.SqIsoIsom
