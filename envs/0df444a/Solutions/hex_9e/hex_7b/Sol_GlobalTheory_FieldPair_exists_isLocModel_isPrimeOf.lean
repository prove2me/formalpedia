-- Prove2me | solution 1 for GlobalTheory.FieldPair.exists_isLocModel_isPrimeOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:39:38.380543+00:00
-- url     : https://prove2.me/submissions/de34feaf-97aa-4295-8834-c7c2acec4355

import Mathlib
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Theorems.hex_a2.hex_44.Thm_GlobalTheory_FieldPair_Place_isPrimeOf_self
import Theorems.hex_db.hex_b3.Thm_GlobalTheory_FieldPair_Place_isLocModel
import Theorems.hex_71.hex_b9.Thm_GlobalTheory_FieldPair_nonempty_place_affineLine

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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy
open GlobalTheory GlobalTheory.FieldPair
variable {k K : Type} [Field k] [Field K]
attribute [instance] Place.dvr
namespace GlobalTheory.FieldPair
theorem _root_.solution :
    ∃ (R : Subring _) (E : Place (Cartier.constFn (spMap (algebraMap k (Polynomial k))))),
      IsLocModel (Cartier.constFn (spMap (algebraMap k (Polynomial k)))) R ∧ E.IsPrimeOf R :=
  have ⟨E⟩ := nonempty_place_affineLine (k := k)
  ⟨_, E, E.isLocModel, E.isPrimeOf_self⟩
end GlobalTheory.FieldPair
