-- Prove2me | solution 1 for GlobalTheory.SimilPull.sum_quad_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:32:31.314692+00:00
-- url     : https://prove2.me/submissions/45f3319e-f444-4730-9041-c82a9de4efa9

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_15.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsGenSimilitudePull
import Theorems.hex_5c.hex_45.Thm_GlobalTheory_SimilPull_quad_zsmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.SimilPull
variable {A U : Type} [AddCommGroup A] [AddCommGroup U] {q : A → U} {B : A →+ A →+ U}
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
namespace GlobalTheory.SimilPull
theorem _root_.solution (h0 : q 0 = 0) (hq : ∀ x y, q (x + y) = q x + q y + B x y) (h2 : ∀ x, B x x = q x + q x)
    (al : I → J → ℤ) (m : ℤ) (hal : ∀ c c', ∑ r, al r c * al r c' = if c = c' then m else 0) (y : J → A)
    (s : Finset J) : ∑ r, q (∑ c ∈ s, al r c • y c) = m • ∑ c ∈ s, q (y c) := by
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert d s hd ih =>
    simp only [Finset.sum_insert hd, hq, Finset.sum_add_distrib, ih, quad_zsmul h0 hq h2, smul_add]
    have e₁ : ∑ r, (al r d * al r d) • q (y d) = m • q (y d) := by
      rw [← Finset.sum_smul, hal, if_pos rfl]
    have e₂ : ∑ r, B (al r d • y d) (∑ c ∈ s, al r c • y c) = 0 := by
      simp only [map_sum, map_zsmul, AddMonoidHom.zsmul_apply, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun c hc => ?_
      rw [← Finset.sum_smul, hal, if_neg (fun e : c = d => hd (e ▸ hc)), zero_smul]
    rw [e₁, e₂, add_zero]
end GlobalTheory.SimilPull
