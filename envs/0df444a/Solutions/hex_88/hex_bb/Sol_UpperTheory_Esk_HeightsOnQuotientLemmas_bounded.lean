-- Prove2me | solution 1 for UpperTheory.Esk.HeightsOnQuotientLemmas.bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:36:32.874514+00:00
-- url     : https://prove2.me/submissions/3ad83994-0286-4044-828b-0746a752ab71

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_67.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HeightsOnQuotientProof
import Theorems.hex_8b.hex_cb.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_htY_smulc
import Theorems.hex_1a.hex_9c.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_htY_prod
import Theorems.hex_87.hex_67.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_line

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HeightsOnQuotientLemmas
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.HeightsOnQuotientLemmas
theorem _root_.solution (hA : D.Ax) (y : D.Y) : ∃ T₀, ∀ T, T₀ ≤ T → y ∈ D.abelian₂ T := by
  by_cases h : ∃ s0 : Fin 2 → F, s0 ≠ 0 ∧ 1 < D.HtY s0 y
  · obtain ⟨s0, h0, h1⟩ := h
    refine ⟨max 1 (D.HtY s0 y), fun T hT s hs => ?_⟩
    by_cases h2 : D.HtY s y ≤ 1
    · exact h2.trans ((le_max_left _ _).trans hT)
    · push Not at h2
      by_cases hd : s0 0 * s 1 - s0 1 * s 0 = 0
      · obtain ⟨c, hc, rfl⟩ := line h0 hs hd
        rw [htY_smulc D hA s0 h0 c hc]
        exact (le_max_right _ _).trans hT
      · exfalso
        have := htY_prod D hA s0 s hd y
        nlinarith
  · push Not at h
    exact ⟨1, fun T hT s hs => (h s hs).trans hT⟩
end UpperTheory.Esk.HeightsOnQuotientLemmas
