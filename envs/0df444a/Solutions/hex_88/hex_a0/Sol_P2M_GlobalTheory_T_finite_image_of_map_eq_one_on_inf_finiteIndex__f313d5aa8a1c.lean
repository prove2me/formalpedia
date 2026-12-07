-- Prove2me | solution 1 for P2M_GlobalTheory_T_finite_image_of_map_eq_one_on_inf_finiteIndex__f313d5aa8a1c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:08:46.376026+00:00
-- url     : https://prove2.me/submissions/e5c0ec62-f525-4a87-8cb3-5da4f8550d70

import Mathlib
import Definitions.hex_50.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteImageOfMapEqOneOnInfFiniteIndex
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_2a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteImageOfMapEqOneOnInfFiniteIndexStatement
import Theorems.hex_d4.hex_ef.Thm_GlobalTheory_finite_image_of_map_eq_one_on_inf_finiteIndex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G M : Type) [Group G] [Monoid M] (ρ : G →* M) (I H : Subgroup G), H.FiniteIndex → (∀ σ ∈ I, σ ∈ H → ρ σ = 1) → (ρ '' (I : Set G)).Finite := by
  first | exact @GlobalTheory.finite_image_of_map_eq_one_on_inf_finiteIndex | exact GlobalTheory.finite_image_of_map_eq_one_on_inf_finiteIndex | (intros; apply GlobalTheory.finite_image_of_map_eq_one_on_inf_finiteIndex <;> assumption)
end _root_.GlobalTheory.T
