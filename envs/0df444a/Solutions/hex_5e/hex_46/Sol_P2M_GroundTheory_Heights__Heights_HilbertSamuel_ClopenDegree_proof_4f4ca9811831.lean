-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ClopenDegree_proof_4f4ca9811831
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:26:12.133699+00:00
-- url     : https://prove2.me/submissions/e16f53ff-ac6c-4a42-8620-1c4e4e6ccd54

import Mathlib
import Definitions.hex_6c.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsClopenDegree
import Definitions.hex_e1.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsClopenComponents
import Definitions.hex_65.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsComponentDegree
import Definitions.hex_21.hex_f6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsComponentsAdditive
import Definitions.hex_6c.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsIntNumComponents
import Definitions.hex_29.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PClopenDegree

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace ClopenDegree
theorem _root_.solution (h₁ : ClopenComponents.Statement) (h₂ : ComponentDegree.Statement)
    (h₃ : ComponentsAdditive.Statement) (h₄ : IntNumComponents.Statement) : ClopenDegree.Statement := by
  intro K _ _ ι _ P e L A hP hL hA hcl
  obtain ⟨S, hS, hAS, hI⟩ := h₁ K ι P e A hP hA hcl
  rw [hI, hAS, h₃ K ι P e L S hP hL hS, h₄ K ι P e _ S hP hS]
  push_cast
  exact Finset.sum_congr rfl fun W hW => h₂ K ι P e L W hP hL (hS W hW)
end ClopenDegree
end GroundTheory.Heights₂.Heights.HilbertSamuel
