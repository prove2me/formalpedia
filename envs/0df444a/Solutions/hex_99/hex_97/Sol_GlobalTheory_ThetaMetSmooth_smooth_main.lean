-- Prove2me | solution 1 for GlobalTheory.ThetaMetSmooth.smooth_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:02:14.982771+00:00
-- url     : https://prove2.me/submissions/3331f9e8-ca89-46b7-a871-801a4313ea89

import Mathlib
import Definitions.hex_fd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReQuad
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_70.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodQuadraticFormsSmooth
import Theorems.hex_64.hex_d5.Thm_GlobalTheory_ThetaMetSmooth_re_smooth
import Theorems.hex_c1.hex_86.Thm_GlobalTheory_ThetaMetSmooth_inv_smooth
import Theorems.hex_06.hex_9b.Thm_GlobalTheory_ThetaMetSmooth_zim_smooth
import Theorems.hex_01.hex_89.Thm_GlobalTheory_ThetaMetSmooth_zre_smooth
import Theorems.hex_0c.hex_94.Thm_GlobalTheory_ThetaMetSmooth_p_smooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.ThetaMet
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.ThetaMetSmooth
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
namespace GlobalTheory.ThetaMetSmooth
theorem _root_.solution {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} (hτ : IsPeriodMap B τ) :
    ContDiffOn ℝ ∞ (flat τ) (cov B g) ∧ ContDiffOn ℝ ∞ (quad τ) (cov B g) ∧
      ContDiffOn ℝ ∞ (reQuad τ) (cov B g) := by
  have hflat : ContDiffOn ℝ ∞ (flat τ) (cov B g) := by
    rw [contDiffOn_pi]
    rintro (i | i)
    · exact p_smooth hτ i
    · simp only [flat, flatOf, Sum.elim_inr, Pi.sub_apply]
      refine (zre_smooth i).contDiffOn.sub ?_
      conv => arg 3; ext P; rw [vecMul, dotProduct]
      exact ContDiffOn.sum fun k _ => (p_smooth hτ k).mul (re_smooth hτ k i)
  have hp : ∀ i, ContDiffOn ℝ ∞ (fun P : Pt E g => flat τ P (Sum.inl i)) (cov B g) := fun i =>
    (contDiffOn_pi.1 hflat) (Sum.inl i)
  refine ⟨hflat, ?_, ?_⟩
  · unfold quad
    simp only [dotProduct, mulVec]
    exact ContDiffOn.sum fun i _ => (zim_smooth i).contDiffOn.mul
      (ContDiffOn.sum fun j _ => (inv_smooth hτ i j).mul (zim_smooth j).contDiffOn)
  · unfold reQuad
    simp only [dotProduct, mulVec]
    exact ContDiffOn.sum fun i _ => (hp i).mul
      (ContDiffOn.sum fun j _ => (re_smooth hτ i j).mul (hp j))
end GlobalTheory.ThetaMetSmooth
