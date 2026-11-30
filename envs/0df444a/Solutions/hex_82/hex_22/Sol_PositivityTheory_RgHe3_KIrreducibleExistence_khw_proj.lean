-- Prove2me | solution 1 for PositivityTheory.RgHe3.KIrreducibleExistence.khw_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:01:12.520515+00:00
-- url     : https://prove2.me/submissions/f8f6ec7d-7a24-4af6-8357-8154284aa171

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_03.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_IsKUnitaryOfIsInfUnitary
import Definitions.hex_95.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_IrreducibleKTypes_KIrreducibleExistenceHolds
import Theorems.hex_79.hex_16.Thm_ReciprocityTheory_ChartRestriction_DS_starProjection_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
open PositivityTheory.RgHe3.KIrreducibleExistence
variable {n : ℕ} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ M}
namespace PositivityTheory.RgHe3.KIrreducibleExistence
theorem _root_.solution (hU : IsKUnitary ε E) {S : Submodule ℂ M} [S.HasOrthogonalProjection] (hS : IsKStableSub ε E S)
    {L : Fin n → ℝ} {w : M} (hw : IsKHWVec ε E L w) : IsKHWVec ε E L (S.starProjection w) := by
  refine ⟨fun a => ?_, fun a b hab he => ?_⟩
  · rw [← starProjection_comm hU hS rfl, hw.1 a, map_smul]
  · rw [← starProjection_comm hU hS he, hw.2 a b hab he, map_zero]
end PositivityTheory.RgHe3.KIrreducibleExistence
