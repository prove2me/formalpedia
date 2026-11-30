-- Prove2me | solution 1 for GlobalTheory.FlagMod.initSpan_le_of_tri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:48:36.607291+00:00
-- url     : https://prove2.me/submissions/360e184b-9d03-40ca-aa45-598cdf25f580

import Mathlib
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsChartOfIsLocalRing
import Definitions.hex_8c.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueSubMemInitSpan
import Theorems.hex_80.hex_9a.Thm_GlobalTheory_FlagMod_mem_initSpan
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagMod
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {m : ℕ}
variable {N : Type} [AddCommGroup N] [Module R N]
namespace GlobalTheory.FlagMod
theorem _root_.solution {v v' : Fin m → N} {B : Matrix (Fin m) (Fin m) R} (hB : B.BlockTriangular id)
    (h : ∀ i, v' i = ∑ j, B j i • v j) (i : ℕ) : initSpan R v' i ≤ initSpan R v i := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨j, hj, rfl⟩
  exact mem_initSpan.2 ⟨fun k => B k j, fun k hk => hB (show (j : ℕ) < k from lt_of_lt_of_le (show (j : ℕ) < i from hj) hk), (h j).symm⟩
end GlobalTheory.FlagMod
