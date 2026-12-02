-- Prove2me | solution 1 for UnitaryProducts.regulated_of_boundedVariation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:26:40.113429+00:00
-- url     : https://prove2.me/submissions/a8593029-8112-43e3-b955-b2837dd1bee3

module
public import Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
public import Definitions.hex_3f.hex_1f.Def_UnitaryProducts_Approximation_VariationRegulated
public import Theorems.hex_15.hex_f0.Thm_UnitaryProducts_Gauge_exists_limit
public import Theorems.hex_9b.hex_1c.Thm_UnitaryProducts_variationGauge_one_sided_limits
public import Theorems.hex_b0.hex_b0.Thm_UnitaryProducts_gauge_of_boundedVariation


set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open Set Filter
open scoped Topology Matrix.Norms.L2Operator
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {H : ℝ → 𝕄} {a b : ℝ}
    (hH : BoundedVariationOn H (Icc a b)) : Regulated H a b := by
  -- The cumulative variation φ = ℓ(·) is a nondecreasing gauge for H, so it has one-sided
  -- limits, and `Gauge.exists_limit` transfers them to H.
  let φ := variationGauge H a
  have hg : Gauge H φ a b := gauge_of_boundedVariation hH
  -- Right limits at t ∈ [a,b): φ tends to its infimum over (t,b).
  -- Left limits at t ∈ (a,b]: φ tends to its supremum over (a,t).
  refine ⟨fun t ht ↦ hg.exists_limit ?_ ((variationGauge_one_sided_limits hH).1 t ht),
    fun t ht ↦ hg.exists_limit ?_ ((variationGauge_one_sided_limits hH).2 t ht)⟩
  · filter_upwards [Ioo_mem_nhdsGT ht.2] with x hx
    exact ⟨ht.1.trans hx.1.le, hx.2.le⟩
  · filter_upwards [Ioo_mem_nhdsLT ht.1] with x hx
    exact ⟨hx.1.le, hx.2.le.trans ht.2⟩
end UnitaryProducts
