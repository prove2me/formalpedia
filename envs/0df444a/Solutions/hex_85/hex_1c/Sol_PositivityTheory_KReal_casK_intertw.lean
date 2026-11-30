-- Prove2me | solution 1 for PositivityTheory.KReal.casK_intertw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:36:33.94666+00:00
-- url     : https://prove2.me/submissions/f38207c1-76d8-4ef0-b7de-16a8155074b1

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
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Ix r s → Ix r s → Module.End ℂ V}
    {ρ' : Ix r s → Ix r s → Module.End ℂ M} (ι : V →ₗ[ℂ] M)
    (h : ∀ a b, sameBlock a b → ∀ v, ι (ρ a b v) = ρ' a b (ι v)) (v : V) :
    ι (casK ρ v) = casK ρ' (ι v) := by
  simp only [casK, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hab
  · simp only [Module.End.mul_apply]
    rw [h a b hab, h b a (sameBlock_symm' hab)]
  · simp
end PositivityTheory.KReal
