-- Prove2me | solution 1 for UnitaryProducts.continuousOn_of_norm_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:23:45.883162+00:00
-- url     : https://prove2.me/submissions/74f61eff-c0cc-47ff-b891-db39b47bae8b

module
public import Definitions.hex_65.hex_55.Def_UnitaryProducts_Comparison_DiscreteAdiabatic
public import Definitions.hex_72.hex_7e.Def_UnitaryProducts_Corrector_Commutator
public import Definitions.hex_f7.hex_a4.Def_UnitaryProducts_Corrector_SeriesIdentity
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set Real
open UnitaryProducts
open UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {E : Type*} [NormedAddCommGroup E]
    {H : ℝ → E} {S : Set ℝ} {L : ℝ}
    (h : ∀ s ∈ S, ∀ t ∈ S, ‖H t - H s‖ ≤ L * |t - s|) :
    ContinuousOn H S := by
  refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal L) fun x hx y hy ↦ ?_).continuousOn
  rw [dist_eq_norm, Real.dist_eq]
  exact (h y hy x hx).trans (by gcongr; exact Real.le_coe_toNNReal L)
end UnitaryProducts
