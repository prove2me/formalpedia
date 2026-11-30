-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_proof_90e6ff5d8009
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:50:51.860768+00:00
-- url     : https://prove2.me/submissions/b06d1696-e0fa-43a4-ba8c-4ec4dc497f13

import Mathlib
import Definitions.hex_fb.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageChi
import Definitions.hex_64.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageTop
import Definitions.hex_e5.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiIndex
import Definitions.hex_56.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageChi
import Theorems.hex_98.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_isSecBasis_fwd_27ad7b72b787
import Theorems.hex_68.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_isSecBasisM_back_b446cfb1178f
import Theorems.hex_42.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_resChi_eq_of_basis_7417eafde078
import Theorems.hex_6f.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_blockGram_eq_0995147e2ed2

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace BlockImageChi
theorem _root_.solution : BlockImageChi.Statement := by
  intro D K _ _ ι _ Ω _ _ d₀ r M N d' hIm hmet hint n
  by_cases h : ∃ p : (Σ s : ℕ, Fin s → MvPolynomial (Σ k, ι k) ℚ), IsSecBasisM d₀.y d₀.k₀ n p.2
  · have hb := h.choose_spec
    unfold blockChi
    rw [dif_pos h, BlockImageChi.blockGram_eq d₀ M N d' hIm hmet hint n _ hb.1,
      BlockImageChi.resChi_eq_of_basis d' (BlockImageChi.isSecBasis_fwd hIm hb)]
  · have h' : ¬ ∃ p : (Σ s : ℕ, Fin s → MvPolynomial (Ix (Fin r)) ℚ), IsSecBasis d'.x n p.2 := by
      rintro ⟨p, hp⟩
      exact h ⟨⟨p.1, fun j => BlockImageChi.backQ d₀.k₀ M (p.2 j)⟩, BlockImageChi.isSecBasisM_back hIm hp⟩
    unfold blockChi resChi
    rw [dif_neg h, dif_neg h']
end BlockImageChi
end GroundTheory.Heights₂.Heights.HilbertSamuel
