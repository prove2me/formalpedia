-- Prove2me | solution 1 for FD1D.FiniteLaw.integral_le_of_map_eq_of_expect_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:19:50.774183+00:00
-- url     : https://prove2.me/submissions/25603bd1-77e9-404a-82bc-619ed975ea5a

import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Definitions.hex_1c.hex_53.Def_FD1D_Realization
import Definitions.hex_3f.hex_88.Def_FD1D_MeasureBridge
import Theorems.hex_ea.hex_e6.Thm_FD1D_FiniteLaw_integral_le_expect_of_map_eq
import Theorems.hex_b6.hex_1c.Thm_FD1D_HaarSupportNested_trans


set_option autoImplicit true
open FD1D
noncomputable section
open MeasureTheory
open ProbabilityTheory
open scoped BigOperators ENNReal
open FD1D.FiniteLaw
variable {α β Ω : Type*} [Fintype α]
namespace FD1D.FiniteLaw
theorem _root_.solution
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace Ω]
    (P : Measure Ω) (μ : FiniteLaw α)
    (X : Ω → α) (cost : Ω → ℝ) (bound : α → ℝ) (B : ℝ)
    (hX : AEMeasurable X P)
    (hcost : Integrable cost P)
    (hpoint : ∀ᵐ ω ∂P, cost ω ≤ bound (X ω))
    (hmap : Measure.map X P = μ.toMeasure)
    (hbound : μ.expect bound ≤ B) :
    ∫ ω, cost ω ∂P ≤ B :=
  (integral_le_expect_of_map_eq P μ X cost bound
    hX hcost hpoint hmap).trans hbound
end FD1D.FiniteLaw
