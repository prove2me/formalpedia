-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Idx.IdxHyp.relIndex_GA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:48:00.357645+00:00
-- url     : https://prove2.me/submissions/e4ff9374-4946-46de-a865-17e8ff046afe

import Definitions.hex_58.hex_b5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGap
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_f7.hex_5a.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountIdx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Idx
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.UG.P Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.Gaps.LG
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {k : ℕ} (P : Par F E k)
variable {P} {f : ℕ}
namespace Formalism.MainNotions.Gaps.CC.Idx
namespace IdxHyp
theorem _root_.solution (h : IdxHyp P f) (S : P.Splits) :
    (((P.U S).subgroupOf P.GA).relIndex ((levelAfL P.σ P.J (Formalism.MainNotions.StandardLattice.stdLat E k)).subgroupOf P.GA) : ℝ) =
      Formalism.MainNotions.StandardLattice.idxColLoc (P.gp 0) k ^ f * Formalism.MainNotions.StandardLattice.idxColLoc (P.gp 1) k ^ f * ((P.T : ℝ) ^ k - 1) ^ f := by
  rw [Subgroup.relIndex_subgroupOf (show levelAfL P.σ P.J (Formalism.MainNotions.StandardLattice.stdLat E k) ≤ P.GA from inf_le_left)]
  exact h.relIndex S
end IdxHyp
end Formalism.MainNotions.Gaps.CC.Idx
