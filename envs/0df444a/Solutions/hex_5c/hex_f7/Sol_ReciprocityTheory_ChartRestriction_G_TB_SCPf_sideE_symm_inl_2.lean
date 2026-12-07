-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.TB.SCPf.sideE_symm_inl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:45:29.754869+00:00
-- url     : https://prove2.me/submissions/ee6d0768-5ebe-4aff-9dd8-83ac1d63844f

import Definitions.hex_f9.hex_26.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_GermSC
import Definitions.hex_93.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_DiscriminantEstimates_DiscriminantTheorems_WickFormula
import Definitions.hex_a5.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LiftXHasSubst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.SCPf
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O]
variable {k : Type} [CommRing k] [Algebra ℚ k] [Algebra R k]
theorem solution {ι : Type} [Fintype ι] (s : ι → Bool) (i : Fin (Fintype.card {l // s l = true})) :
    (sideE s).symm (Sum.inl i) = ((Fintype.equivFin {l // s l = true}).symm i).1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
