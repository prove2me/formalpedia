-- Prove2me | solution 1 for GlobalTheory.FlatTransl.translate_isMetric_chernIsFlat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:33:59.55664+00:00
-- url     : https://prove2.me/submissions/08e52fd8-54af-40be-965c-2a6235994ff0

import Mathlib
import Definitions.hex_f0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationPreservesFlatFormStatement
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_b6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricTranslationPullbackFlat
import Theorems.hex_46.hex_5b.Thm_GlobalTheory_FlatTransl_ddc_comp
import Theorems.hex_2f.hex_8f.Thm_GlobalTheory_SCV_contDiffOn_of_differentiableOn
import Theorems.hex_bf.hex_0e.Thm_GlobalTheory_T_translation_preserves_flat_form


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
open GlobalTheory GlobalTheory.FlatTransl
namespace GlobalTheory.FlatTransl
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ},
    IsPeriodMap B τ → ∀ (M : Submodule ℤ (Fl g)) (j : Fl g → Pt E g → ℂ) (h : Pt E g → ℝ),
    IsMetric B τ M j h → ChernIsFlat B τ h → ∀ x : Fl g,
    IsMetric B τ M (translPullFactor τ x j) (fun P => h (transl τ x P)) ∧
      ChernIsFlat B τ (fun P => h (transl τ x P)) := by
  intro g E _ _ _ B τ hτ M j h hM hC x
  obtain ⟨hTd, hpull⟩ := GlobalTheory.T.translation_preserves_flat_form hτ x
  have hU : IsOpen (cov B g) := hτ.1.prod isOpen_univ
  have hmaps : Set.MapsTo (transl τ x) (cov B g) (cov B g) := fun P hP => ⟨hP.1, trivial⟩
  have hTs : ContDiffOn ℝ ∞ (transl τ x) (cov B g) :=
    (GlobalTheory.SCV.contDiffOn_of_differentiableOn hU hTd ∞).restrict_scalars ℝ
  refine ⟨⟨hM.1.comp hTs hmaps, fun P hP => hM.2.1 _ (hmaps hP), fun l hl P hP => ?_⟩,
    fun P hP v w => ?_⟩
  · have hc : transl τ x (transl τ l P) = transl τ l (transl τ x P) :=
      Prod.ext rfl (add_right_comm _ _ _)
    simp only [translPullFactor]
    rw [hc]
    exact hM.2.2 l hl _ (hmaps hP)
  · have hu : ContDiffOn ℝ 2 (fun Q => Real.log (h Q)) (cov B g) :=
      (hM.1.log fun Q hQ => (hM.2.1 Q hQ).ne').of_le (show ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from WithTop.coe_le_coe.2 le_top)
    have e := ddc_comp hU hTd (hTs.of_le (show ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from WithTop.coe_le_coe.2 le_top)) hmaps hu hP v w
    change -ddc ((fun Q => Real.log (h Q)) ∘ transl τ x) P v w = _
    rw [e, hC _ (hmaps hP), ← hpull P hP]
    simp only [pull, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    fin_cases i <;> rfl
end GlobalTheory.FlatTransl
