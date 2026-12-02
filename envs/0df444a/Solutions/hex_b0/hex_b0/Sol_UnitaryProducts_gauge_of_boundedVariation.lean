-- Prove2me | solution 1 for UnitaryProducts.gauge_of_boundedVariation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:13:36.793729+00:00
-- url     : https://prove2.me/submissions/d6b9297e-ce47-487c-ba00-11340ef2eeec

module
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Definitions.hex_3b.hex_08.Def_UnitaryProducts_Approximation_LevelPartitions
public import Definitions.hex_da.hex_9a.Def_UnitaryProducts_Approximation_VariationGauge
public import Theorems.hex_82.hex_0d.Thm_UnitaryProducts_variationGauge_sub

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open Set
open scoped Matrix.Norms.L2Operator NNReal ENNReal
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {H : ℝ → 𝕄} {a b : ℝ}
    (hH : BoundedVariationOn H (Icc a b)) : Gauge H (variationGauge H a) a b := by
  refine ⟨fun s hs t ht hst ↦ ?_, fun s hs t ht hst ↦ ?_⟩
  · exact sub_nonneg.mp ((variationGauge_sub hH hs ht hst).symm ▸ ENNReal.toReal_nonneg)
  · rw [variationGauge_sub hH hs ht hst, ← dist_eq_norm]
    exact (hH.mono (Icc_subset_Icc hs.1 ht.2)).dist_le ⟨hst, le_rfl⟩ ⟨le_rfl, hst⟩
end UnitaryProducts
