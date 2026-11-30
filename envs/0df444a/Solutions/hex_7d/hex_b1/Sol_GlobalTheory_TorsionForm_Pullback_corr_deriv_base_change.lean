-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.corr_deriv_base_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:34:40.859012+00:00
-- url     : https://prove2.me/submissions/deef7d20-0b36-4fa1-84af-998dc658c279

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_ef.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorialPullbackDifferentiable
import Theorems.hex_c5.hex_62.Thm_GlobalTheory_TorsionForm_Pullback_hasFDerivAt_apply_of_vanish
import Theorems.hex_94.hex_c3.Thm_GlobalTheory_SCV_analyticAt_iff_eventually_differentiableAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
namespace GlobalTheory.TorsionForm.Pullback
theorem _root_.solution : ∀ {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] {g m n : ℕ} (N : Fin n → Pt E g → E → Ext m) (φ : E' → E) (β : Fin n → E') (b : E') (z : Fin g → ℂ), (∀ i Q, IsLinearMap ℝ (N i Q)) → (∀ i v, DifferentiableAt ℝ (fun Q => N i Q v) (φ b, z)) → (∀ᶠ c in 𝓝 b, DifferentiableAt ℂ φ c) → DifferentiableAt ℝ (fun P : Pt E' g => ∑ i, N i (φ P.1, P.2) (fderiv ℂ φ P.1 (β i) - fderiv ℂ φ b (β i))) (b, z) ∧ ∀ w : Pt E' g, fderiv ℝ (fun P : Pt E' g => ∑ i, N i (φ P.1, P.2) (fderiv ℂ φ P.1 (β i) - fderiv ℂ φ b (β i))) (b, z) w = ∑ i, N i (φ b, z) (fderiv ℂ (fun c => fderiv ℂ φ c (β i)) b w.1) := by
  intro E E' _ _ _ _ _ _ g m n N φ β b z h1 h2 h3
  have hφb : DifferentiableAt ℂ φ b := h3.self_of_nhds
  have han : AnalyticAt ℂ φ b := GlobalTheory.SCV.analyticAt_iff_eventually_differentiableAt.mpr h3
  have hD : DifferentiableAt ℂ (fderiv ℂ φ) b := han.fderiv.differentiableAt
  have hpair : DifferentiableAt ℝ (fun P : Pt E' g => (φ P.1, P.2)) (b, z) :=
    ((hφb.restrictScalars ℝ).comp (b, z) differentiableAt_fst).prodMk differentiableAt_snd
  have key : ∀ i, ∃ D : Pt E' g →L[ℝ] Ext m,
      HasFDerivAt (fun P : Pt E' g => N i (φ P.1, P.2) (fderiv ℂ φ P.1 (β i) - fderiv ℂ φ b (β i))) D (b, z) ∧
      ∀ w : Pt E' g, D w = N i (φ b, z) (fderiv ℂ (fun c => fderiv ℂ φ c (β i)) b w.1) := by
    intro i
    have hψ : DifferentiableAt ℂ (fun c => fderiv ℂ φ c (β i)) b :=
      hD.clm_apply (differentiableAt_const _)
    have hu : HasFDerivAt (fun P : Pt E' g => fderiv ℂ φ P.1 (β i) - fderiv ℂ φ b (β i))
        (((fderiv ℂ (fun c => fderiv ℂ φ c (β i)) b).restrictScalars ℝ).comp
          (ContinuousLinearMap.fst ℝ E' (Fin g → ℂ))) (b, z) :=
      by
        have h0 : HasFDerivAt (fun c : E' => fderiv ℂ φ c (β i))
            ((fderiv ℂ (fun c => fderiv ℂ φ c (β i)) b).restrictScalars ℝ) b :=
          hψ.hasFDerivAt.restrictScalars ℝ
        have h00 : HasFDerivAt (fun P : Pt E' g => fderiv ℂ φ P.1 (β i))
            (((fderiv ℂ (fun c => fderiv ℂ φ c (β i)) b).restrictScalars ℝ).comp
              (ContinuousLinearMap.fst ℝ E' (Fin g → ℂ))) (b, z) :=
          by
            have h' := h0.comp (b, z) (hasFDerivAt_fst (𝕜 := ℝ) (p := ((b, z) : E' × (Fin g → ℂ))))
            exact h'
        exact h00.sub_const _
    exact hasFDerivAt_apply_of_vanish (fun P : Pt E' g => N i (φ P.1, P.2)) (fun P => h1 i _) (b, z)
      (fun v => by have h' := (h2 i v).comp (b, z) hpair; exact h') _ _ hu (sub_self _)
  choose D hD1 hD2 using key
  have hsum := HasFDerivAt.sum (u := Finset.univ) (fun i _ => hD1 i)
  have hsum' : HasFDerivAt (fun P : Pt E' g => ∑ i, N i (φ P.1, P.2) (fderiv ℂ φ P.1 (β i) - fderiv ℂ φ b (β i)))
      (∑ i, D i) (b, z) := by
    rw [Finset.sum_fn] at hsum
    exact hsum
  refine ⟨hsum'.differentiableAt, fun w => ?_⟩
  rw [hsum'.fderiv, ContinuousLinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hD2 i w
end GlobalTheory.TorsionForm.Pullback
