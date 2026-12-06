-- Prove2me | solution 1 for GlobalTheory.Amb.smooth_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:24:36.995487+00:00
-- url     : https://prove2.me/submissions/929f73d0-1366-43ed-9079-d8053a67ef02

import Mathlib
import Definitions.hex_d3.hex_77.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_ArMixIff
import Definitions.hex_be.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ChowSegre
import Definitions.hex_62.hex_17.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_TopologicalKrullDimOfPolyCovered
import Definitions.hex_be.hex_b4.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_IsClosedImmersionLift
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback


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
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory GlobalTheory.Amb
variable (k : Type) [CommRing k]
namespace GlobalTheory.Amb
theorem _root_.solution : ∀ (m : ℕ) (n : Fin (m + 1) → ℕ), SmoothOfRelativeDimension (∑ i, n i) (mpStr k m n)
  | 0, n => by
    rw [Fin.sum_univ_one]
    exact (inferInstance : SmoothOfRelativeDimension (n 0) (PSpace.str k (n 0)))
  | m + 1, n => by
    have ih := solution m (Fin.tail n)
    have h1 : SmoothOfRelativeDimension (∑ i, Fin.tail n i)
        (pullback.fst (toSpecBase k (n 0)) (mpStr k m (Fin.tail n))) :=
      (smoothOfRelativeDimension_isStableUnderBaseChange (n := ∑ i, Fin.tail n i)).of_isPullback
        (IsPullback.of_hasPullback _ _).flip ih
    have h2 : SmoothOfRelativeDimension (n 0) (toSpecBase k (n 0)) :=
      (inferInstance : SmoothOfRelativeDimension (n 0) (PSpace.str k (n 0)))
    have e : ∑ i, n i = (∑ i, Fin.tail n i) + n 0 := by
      rw [Fin.sum_univ_succ, add_comm]; rfl
    rw [e]
    exact smoothOfRelativeDimension_comp (n := ∑ i, Fin.tail n i) (m := n 0) (hf := h1) (hg := h2) _ _
end GlobalTheory.Amb
