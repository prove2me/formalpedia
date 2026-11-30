-- Prove2me | solution 1 for PositivityTheory.Xgn.RepresentativeAvoidance.weight_wt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:29:35.295822+00:00
-- url     : https://prove2.me/submissions/be76254a-5f65-4661-b7bb-c25c04ef4ede

import Mathlib
import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_7b.hex_7a.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsRepresentativeAvoidingIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GlobalTheory.CompanionTheory.Ar.Flat
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.RepresentativeAvoidance
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace PositivityTheory.Xgn.RepresentativeAvoidance
theorem _root_.solution (m : (Σ k, ι k) →₀ ℕ) (k : K) :
    Finsupp.weight (wt ι) m k = ((∑ i, m ⟨k, i⟩ : ℕ) : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Finset.sum_apply, Fintype.sum_sigma,
    Finset.sum_eq_single k]
  · simp [wt]
  · intro j _ hj
    simp [wt, Pi.single_eq_of_ne hj.symm]
  · simp
end PositivityTheory.Xgn.RepresentativeAvoidance
