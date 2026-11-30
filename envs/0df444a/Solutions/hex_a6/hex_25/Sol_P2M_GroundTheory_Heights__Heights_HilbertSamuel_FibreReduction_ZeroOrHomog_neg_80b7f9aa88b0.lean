-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_ZeroOrHomog_neg_80b7f9aa88b0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:32:17.497244+00:00
-- url     : https://prove2.me/submissions/d66493af-bd65-43f7-8869-9199fa999dd5

import Mathlib
import Definitions.hex_50.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsReductionComplex
import Definitions.hex_b9.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PReductionComplex
import Theorems.hex_b0.hex_33.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_sub_c3c4623277e0
import Theorems.hex_03.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_zero_f7377cb624d7


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable (y : (Σ k, ι k) → Ω) (p : ℕ)
variable {y p}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
namespace ZeroOrHomog
theorem _root_.solution {c : K → ℤ} {F : MRingOver ℤ ι} (hF : ZeroOrHomog c F) : ZeroOrHomog c (-F) := by
  rcases hF with rfl | ⟨hc, hF⟩
  · left; exact neg_zero
  refine Or.inr ⟨hc, ?_⟩
  have h := GenOnFibres.homog_sub (GenOnFibres.homog_zero _) hF
  rwa [zero_sub] at h
end ZeroOrHomog
end GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
