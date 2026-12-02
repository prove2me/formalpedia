-- Prove2me | solution 1 for UnitaryProducts.variationGauge_one_sided_limits
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:15:32.311167+00:00
-- url     : https://prove2.me/submissions/31cd53f0-68a1-439d-a7cf-ee1996742fc3

module
public import Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
public import Definitions.hex_3f.hex_1f.Def_UnitaryProducts_Approximation_VariationRegulated
public import Theorems.hex_08.hex_70.Thm_UnitaryProducts_variationGauge_mono_bounded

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
    (hH : BoundedVariationOn H (Icc a b)) :
    (∀ t ∈ Ico a b, Tendsto (variationGauge H a) (𝓝[>] t)
      (𝓝 (sInf (variationGauge H a '' Ioo t b)))) ∧
    (∀ t ∈ Ioc a b, Tendsto (variationGauge H a) (𝓝[<] t)
      (𝓝 (sSup (variationGauge H a '' Ioo a t)))) := by
  have hm := (variationGauge_mono_bounded hH).1
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact MonotoneOn.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr ht.2)
      (hm.mono fun x hx ↦ ⟨ht.1.trans hx.1.le, hx.2.le⟩) ⟨variationGauge H a t, by
        rintro _ ⟨x, hx, rfl⟩; exact hm ⟨ht.1, ht.2.le⟩ ⟨ht.1.trans hx.1.le, hx.2.le⟩ hx.1.le⟩
  · exact MonotoneOn.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.mpr ht.1)
      (hm.mono fun x hx ↦ ⟨hx.1.le, hx.2.le.trans ht.2⟩) ⟨variationGauge H a t, by
        rintro _ ⟨x, hx, rfl⟩; exact hm ⟨hx.1.le, hx.2.le.trans ht.2⟩ ⟨ht.1.le, ht.2⟩ hx.2.le⟩
end UnitaryProducts
