-- Prove2me | solution 1 for GlobalTheory.CartTriple.chart_of_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:26:31.702052+00:00
-- url     : https://prove2.me/submissions/34a39e95-3b12-4dc7-b145-aaae8c6e1b72

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_82.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AbelianSchemeCubicalBundleExistsAndMaps
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_0d.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsPullCubicalOfIso
import Theorems.hex_d1.hex_e3.Thm_P2M_GlobalTheory_DegPull_exists_good__8835be56d0ec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CartTriple
variable {X Y : Scheme.{0}} {M : LB X} {K : Type} [Fintype K] {φ : K → (Y ⟶ X)} {ε : K → ℤ}
namespace GlobalTheory.CartTriple
theorem _root_.solution (hM : M.IsLB) {u u' : LB.Gen (LB.LinComb M φ ε)} (hu : u.IsGen) (hu' : u'.IsGen)
    {Z : Scheme.{0}} (r : Z ⟶ Y) (z : Z) (α : (Z.presheaf.stalk z)ˣ)
    (h : ∀ J, Good M z J → val u r z J = α * val u' r z J) (q : K → M.ι) (hq : r z ∈ LB.wchart M φ q) :
    gm r z (LB.wchart M φ q) (u.s q) = α * gm r z (LB.wchart M φ q) (u'.s q) := by
  obtain ⟨J, hJ⟩ := GlobalTheory.DegPull.exists_good' hM z
  rw [gen_trans hu r z hq (hJ.mem φ r), gen_trans hu' r z hq (hJ.mem φ r), mul_left_comm]
  exact congrArg _ (h J hJ)
end GlobalTheory.CartTriple
