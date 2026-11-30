-- Prove2me | solution 1 for ColomboGeneralK2.Odd.orderedChamber_integral_pos_of_central
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:25:37.162046+00:00
-- url     : https://prove2.me/submissions/0373102c-2e87-4e17-a440-16799efa6130

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Mathlib.MeasureTheory.Measure.OpenPos
import Definitions.hex_93.hex_3f.Def_ColomboGeneralK2_OddCentralSimplex
import Theorems.hex_c6.hex_08.Thm_ColomboGeneralK2_Odd_tupleVolume_centralSimplex_pos
import Theorems.hex_f7.hex_c4.Thm_ColomboGeneralK2_Odd_measurableSet_orderedChamber


set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m : Nat} (hm : 0 < m)
    {x : Fin (2 * m) → Real} (hx : StrictMono x)
    (f : (Fin m → Real) → Real)
    (hf : Integrable f (tupleVolume m))
    (hnonneg : ∀ t ∈ orderedChamber m, 0 ≤ f t)
    (hstrict : ∀ t ∈ centralSimplex x, 0 < f t) :
    0 < ∫ t in orderedChamber m, f t ∂tupleVolume m := by
  have hae :
      0 ≤ᵐ[(tupleVolume m).restrict (orderedChamber m)] f := by
    filter_upwards [ae_restrict_mem (measurableSet_orderedChamber m)] with t ht
    exact hnonneg t ht
  apply (setIntegral_pos_iff_support_of_nonneg_ae hae hf.integrableOn).2
  refine lt_of_lt_of_le (tupleVolume_centralSimplex_pos hm hx)
    (measure_mono ?_)
  intro t ht
  exact ⟨(hstrict t ht).ne', ht.1⟩
end ColomboGeneralK2.Odd
