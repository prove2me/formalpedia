-- Prove2me | solution 1 for UnitaryProducts.norm_intervalIntegral_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:17:36.295158+00:00
-- url     : https://prove2.me/submissions/63557560-3d93-477f-9148-e54ebbacc7ab

module
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_5d.hex_23.Def_UnitaryProducts_Evolution_DysonSeries

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory NormedSpace
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {f : ℝ → 𝕄} {a t C : ℝ} (hat : a ≤ t)
    (h : ∀ s ∈ Icc a t, ‖f s‖ ≤ C) : ‖∫ s in a..t, f s‖ ≤ C * (t - a) := by
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
    h s (Ioc_subset_Icc_self (by rwa [uIoc_of_le hat] at hs))
  rwa [abs_of_nonneg (by linarith : (0:ℝ) ≤ t - a)] at hn
end UnitaryProducts
