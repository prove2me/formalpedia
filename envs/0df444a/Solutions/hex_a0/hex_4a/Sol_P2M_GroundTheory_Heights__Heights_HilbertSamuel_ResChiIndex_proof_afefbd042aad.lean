-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_proof_afefbd042aad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:17:12.485755+00:00
-- url     : https://prove2.me/submissions/9c8f5033-7a72-4b68-aa0b-3c74557ccf52

import Mathlib
import Definitions.hex_31.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResChiIndex
import Definitions.hex_f4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymGram
import Definitions.hex_01.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResChiIndexLattice
import Definitions.hex_e5.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiIndex
import Theorems.hex_6e.hex_36.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_resChi_sub_of_bases_847804a5fb21
import Theorems.hex_13.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_exists_isSecBasis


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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResChiIndex
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ResChiIndex
theorem _root_.solution : ResChiIndex.Statement := by
  intro D Ω _ _ κ _ d d' B hB hx hG n
  have h : ∃ p : (Σ r : ℕ, Fin r → MvPolynomial (Ix κ) ℚ), IsSecBasis d.x n p.2 :=
    ⟨⟨_, _⟩, (exists_isSecBasis d.x n).choose_spec⟩
  have h' : ∃ p : (Σ r : ℕ, Fin r → MvPolynomial (Ix κ) ℚ), IsSecBasis d'.x n p.2 :=
    ⟨⟨_, _⟩, (exists_isSecBasis d'.x n).choose_spec⟩
  unfold resChi
  rw [dif_pos h, dif_pos h']
  exact resChi_sub_of_bases d d' B hB hx hG n h.choose_spec h'.choose_spec
end GroundTheory.Heights₂.Heights.HilbertSamuel.ResChiIndex
