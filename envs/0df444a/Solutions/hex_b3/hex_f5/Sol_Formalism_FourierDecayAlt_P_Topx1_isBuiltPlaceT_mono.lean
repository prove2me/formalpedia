-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Topx1.isBuiltPlaceT_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:41:47.069048+00:00
-- url     : https://prove2.me/submissions/6ed54b88-e1e7-45d3-a570-42213902e559

import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Definitions.hex_28.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsBuiltClosedForm
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_66.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HighestWeightPolynomials
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset MeasureTheory NumberField Formalism.FourierDecayAlt
open scoped Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Topx1
noncomputable section
namespace Formalism.FourierDecayAlt.P.Topx1
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
    [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
    [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wp x)] [∀ x, FiniteDimensional ℂ (Wq x)]
    {S : C.HidaSetting E Wp Wq} {T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v))}
    {f : ∀ v : Fin S.f, B.Mat S.G.k S.G.r → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))} {χ : ℝ → ℝ}
    {ν' : Fin S.f → Fin (2 * S.G.r + S.G.k + 1) → ℂ} {m₀ : Fin S.f → B.Mat S.G.k S.G.r}
    {Θ : ∀ v : Fin S.f, Top.TopLift S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v))}
    {TP : ∀ v : Fin S.f, Top.TypeProj (D.parOf S v) (T v).base.π (T v).base.z (m₀ v *ᵥ ν' v)}
    {A₀ Cc c : ℝ} (hc : c ≤ Cc) (h : Top.IsBuiltPlaceT Cc S T f χ ν' m₀ Θ TP A₀) :
    Top.IsBuiltPlaceT c S T f χ ν' m₀ Θ TP A₀ := by
  unfold Top.IsBuiltPlaceT JCT.IsBuiltPlace at h ⊢
  obtain ⟨⟨g1, g2, hU, hB, hl1, hl2, hG, hL, hCA, hCk, hk2, hA, hOn⟩, hT⟩ := h
  refine ⟨⟨g1, g2, hU, hB, hl1, hl2, hG, ?_, le_trans hc hCA, hCk, hk2, ?_, hOn⟩, hT⟩
  · intro v
    have h1 := hL v
    have hY : (0 : ℝ) ≤ (S.G.k : ℝ) * S.Ntop * ((S.G.r : ℝ) + 1) ^ 2 + (S.Ntop : ℝ) ^ 2 * ((S.G.r : ℝ) + 1) ^ 2 +
        (S.Ntop : ℝ) ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hc hY]
  · have hY : (0 : ℝ) ≤ ((S.G.r : ℝ) + 1) ^ 4 *
        ((S.Ntop : ℝ) * (2 * (S.G.r : ℝ) + S.G.k + 1) ^ 2 + (2 * (S.G.r : ℝ) + S.G.k + 1) ^ 3) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hc hY]
end Formalism.FourierDecayAlt.P.Topx1
