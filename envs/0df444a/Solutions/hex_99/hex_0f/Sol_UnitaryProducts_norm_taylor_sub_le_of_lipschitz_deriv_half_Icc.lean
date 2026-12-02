-- Prove2me | solution 1 for UnitaryProducts.norm_taylor_sub_le_of_lipschitz_deriv_half_Icc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:26:24.082689+00:00
-- url     : https://prove2.me/submissions/4e4bdca8-6cda-4786-a82a-5567d2b0d7e2

module
public import Mathlib
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
public import Definitions.hex_65.hex_55.Def_UnitaryProducts_Comparison_DiscreteAdiabatic
public import Definitions.hex_e1.hex_cc.Def_UnitaryProducts_Corrector_CommutatorRegularity
public import Definitions.hex_52.hex_56.Def_UnitaryProducts_Corrector_IntegratedComparison
public import Definitions.hex_e8.hex_86.Def_UnitaryProducts_Evolution_DuhamelIntegral
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_d8.hex_ac.Def_UnitaryProducts_Walks_Logarithm
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
public import Definitions.hex_39.hex_80.Def_UnitaryProducts_Comparison_UnitStepPathDAT
public import Theorems.hex_ec.hex_8b.Thm_UnitaryProducts_Dressed_norm_borrowed_taylor_right
public import Theorems.hex_13.hex_4e.Thm_UnitaryProducts_Dressed_norm_borrowed_taylor_left

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Set Real UnitaryProducts.Corrector MeasureTheory
open UnitaryProducts
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution (G Gd : ℝ → 𝕄) {a b ℓ : ℝ}
    (hderiv : ∀ s ∈ Icc a b, HasDerivWithinAt G (Gd s) (Icc a b) s)
    (hGdlip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖Gd t - Gd s‖ ≤ ℓ * |t - s|) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖G t - G s - (t - s) • Gd s‖ ≤ ℓ / 2 * (t - s) ^ 2 := by
  intro s hs t ht
  rcases le_total s t with h | h
  · exact (Dressed.norm_borrowed_taylor_left hderiv hGdlip hs ht hs h le_rfl).trans_eq (by ring)
  · rw [← norm_neg, show -(G t - G s - (t - s) • Gd s) = G s - G t - (s - t) • Gd s by module]
    exact (Dressed.norm_borrowed_taylor_right hderiv hGdlip ht hs hs h le_rfl).trans_eq (by ring)
end UnitaryProducts
