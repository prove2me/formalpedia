-- Prove2me | solution 1 for PositivityTheory.Xgf.OntoKer.map_sum_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:44:35.131169+00:00
-- url     : https://prove2.me/submissions/c300f83f-b8e3-4704-99c9-dff1625757b6

import Definitions.hex_a1.hex_1e.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GOntoA
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_bb.hex_21.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GOntoKer
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
set_option maxHeartbeats 100000
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.OntoKer
namespace PositivityTheory.Xgf.OntoKer
theorem _root_.solution {V M : Type} [AddCommGroup V] [Group M] (e : V → M) (he : ∀ z w, e (z + w) = e z * e w) {n : ℕ}
    (v : Fin n → V) : e (∑ k, v k) = (List.ofFn fun k => e (v k)).prod := by
  let F : Multiplicative V →* M := MonoidHom.mk' (fun z => e z.toAdd) fun z w => he _ _
  have := map_list_prod F (List.ofFn fun k => Multiplicative.ofAdd (v k))
  rw [List.map_ofFn, List.prod_ofFn, ← ofAdd_sum] at this
  exact this
end PositivityTheory.Xgf.OntoKer
