-- Prove2me | solution 1 for UnitaryProducts.variationGauge_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:12:50.618841+00:00
-- url     : https://prove2.me/submissions/2b135be4-f6ac-4ebc-97e9-055582130fee

module
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Definitions.hex_3b.hex_08.Def_UnitaryProducts_Approximation_LevelPartitions
public import Definitions.hex_da.hex_9a.Def_UnitaryProducts_Approximation_VariationGauge

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open Set
open scoped Matrix.Norms.L2Operator NNReal ENNReal
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {H : ℝ → 𝕄} {a b s t : ℝ}
    (hH : BoundedVariationOn H (Icc a b)) (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (hst : s ≤ t) :
    variationGauge H a t - variationGauge H a s = (eVariationOn H (Icc s t)).toReal := by
  have h₁ := hH.mono (Icc_subset_Icc le_rfl hs.2)
  have h₂ := hH.mono (Icc_subset_Icc hs.1 ht.2)
  have he := congrArg ENNReal.toReal
    (eVariationOn.Icc_add_Icc H (s := univ) hs.1 hst (mem_univ s))
  simp only [univ_inter, ENNReal.toReal_add h₁ h₂] at he
  exact sub_eq_of_eq_add (he.symm.trans (add_comm _ _))
end UnitaryProducts
