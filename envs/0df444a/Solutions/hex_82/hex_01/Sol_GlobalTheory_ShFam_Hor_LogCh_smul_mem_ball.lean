-- Prove2me | solution 1 for GlobalTheory.ShFam.Hor.LogCh.smul_mem_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:29:47.084382+00:00
-- url     : https://prove2.me/submissions/acf53bc0-2ba4-4abb-9258-eeb5beb51523

import Mathlib
import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanPeriodLatticeComplexSemiAbelianEqTopStatement
import Definitions.hex_f6.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSncCoordinatesComplexPointSmoothVarietyStatement
import Definitions.hex_f3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRealIndependentBasisLatticeFamilyStatement
import Definitions.hex_4f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicFibreExponentialsNearCentreStatement
import Definitions.hex_5c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentialKernelsIsHolomorphicLatticeFamilyStatement
import Definitions.hex_75.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartRescaleFrameChangeStatement
import Definitions.hex_c9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramedChartExponentialToroidalModel
import Theorems.hex_4b.hex_e0.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_mem_ball_zero_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh
open scoped Matrix CategoryTheory.Obj Topology
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh
open Metric
variable {n g r : ℕ}
namespace GlobalTheory.ShFam.Hor.LogCh
theorem _root_.solution {ρ : ℝ} (hρ : 0 < ρ) {z : Fin n → ℂ} {s : ℝ} (hz : z ∈ ball (0 : Fin n → ℂ) s) :
    ρ • z ∈ ball (0 : Fin n → ℂ) (s * ρ) := by
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ, mul_comm]
  exact mul_lt_mul_of_pos_right hz hρ
end GlobalTheory.ShFam.Hor.LogCh
