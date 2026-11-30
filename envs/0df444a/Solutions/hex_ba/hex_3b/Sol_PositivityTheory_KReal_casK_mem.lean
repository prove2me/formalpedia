-- Prove2me | solution 1 for PositivityTheory.KReal.casK_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:36:35.353234+00:00
-- url     : https://prove2.me/submissions/8dd0dcca-f741-495f-ae97-63e87b55c20b

import Definitions.hex_4b.hex_23.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreCasGl
import Definitions.hex_19.hex_db.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreMain
import Theorems.hex_98.hex_44.Thm_P2M_PositivityTheory_KReal_sameBlock_symm__985863349e6d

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
theorem _root_.solution {ρ : Ix r s → Ix r s → Module.End ℂ M} {N : Submodule ℂ M} (h : KSt ρ N) {x : M}
    (hx : x ∈ N) : casK ρ x ∈ N := by
  simp only [casK, LinearMap.sum_apply]
  refine N.sum_mem fun a _ => N.sum_mem fun b _ => ?_
  split_ifs with hab
  · exact h a b hab _ (h b a (sameBlock_symm' hab) _ hx)
  · exact N.zero_mem
end PositivityTheory.KReal
