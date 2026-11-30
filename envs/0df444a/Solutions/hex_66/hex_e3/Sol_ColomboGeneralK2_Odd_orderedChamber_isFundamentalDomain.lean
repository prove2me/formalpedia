-- Prove2me | solution 1 for ColomboGeneralK2.Odd.orderedChamber_isFundamentalDomain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:23:54.480123+00:00
-- url     : https://prove2.me/submissions/455395d5-c4d3-448e-bae0-5f327621babd

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_fb.hex_82.Def_ColomboGeneralK2_OddDeBruijnFinite
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Theorems.hex_19.hex_b8.Thm_ColomboGeneralK2_Odd_orderedChamber_isFundamentalDomain_of_ae_injective
import Theorems.hex_9e.hex_ad.Thm_ColomboGeneralK2_Odd_tupleVolume_ae_injective

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators Pointwise
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution (m : Nat) :
    IsFundamentalDomain (Equiv.Perm (Fin m)) (orderedChamber m)
      (tupleVolume m) :=
  orderedChamber_isFundamentalDomain_of_ae_injective
    tupleVolume_ae_injective
end ColomboGeneralK2.Odd
