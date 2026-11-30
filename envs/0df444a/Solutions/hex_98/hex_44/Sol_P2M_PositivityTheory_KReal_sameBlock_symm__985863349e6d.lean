-- Prove2me | solution 1 for P2M_PositivityTheory_KReal_sameBlock_symm__985863349e6d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:29:52.92605+00:00
-- url     : https://prove2.me/submissions/f4405e85-aeaa-4a0b-b18b-fe036b7a700a

import Definitions.hex_4b.hex_23.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreCasGl
import Definitions.hex_19.hex_db.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreMain
import Theorems.hex_ab.hex_15.Thm_PositivityTheory_KReal_CasGl_sb_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
variable {r s : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
namespace PositivityTheory.KReal
theorem _root_.solution {a b : Ix r s} (h : sameBlock a b) : sameBlock b a := by
  exact (CasGl.sb_iff _ _).2 ((CasGl.sb_iff _ _).1 h).symm
end PositivityTheory.KReal
