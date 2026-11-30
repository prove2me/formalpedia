-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.comap_killB_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:09:40.663222+00:00
-- url     : https://prove2.me/submissions/da39845f-d87b-4850-b08a-8b8bffbe3496

import Definitions.hex_c7.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_HasympAll
import Definitions.hex_06.hex_48.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_NotRelevantOfDimZero
import Theorems.hex_c1.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_le_comap_killB
import Theorems.hex_31.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_killB_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
theorem _root_.solution {P : Ideal (MRing ι)} (hP : IsMultiHomogIdeal P) {T T' : Finset K}
    (h : T ⊆ T') : P.comap (killB T) ≤ P.comap (killB T') := by
  intro x hx
  rw [Ideal.mem_comap] at hx ⊢
  rw [← killB_comp h, AlgHom.comp_apply]
  exact Ideal.mem_comap.mp (le_comap_killB hP T' hx)
end ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
