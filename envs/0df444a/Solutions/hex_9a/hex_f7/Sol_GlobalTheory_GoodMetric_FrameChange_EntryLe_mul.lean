-- Prove2me | solution 1 for GlobalTheory.GoodMetric.FrameChange.EntryLe.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:28:24.739189+00:00
-- url     : https://prove2.me/submissions/cf30c018-ad91-4eb5-b740-ceed12ce9e12

import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_c4.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgePeriodGram
import Definitions.hex_80.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartBoundsOfSchurLemW
import Definitions.hex_a4.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpNormLeOpNormBlockDiagonal
import Definitions.hex_96.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MumfordGoodGrowthBoundHolomorphicFrameChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open Matrix
open scoped ComplexOrder Topology
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.FrameChange
variable {K : Type} [Fintype K]
variable {M N : Matrix K K ℂ} {x y : ℝ}
namespace GlobalTheory.GoodMetric.FrameChange
namespace EntryLe
theorem _root_.solution (hx : 0 ≤ x) (h : EntryLe M x) (h' : EntryLe N y) :
    EntryLe (M * N) (Fintype.card K * x * y) := by
  intro i j
  rw [mul_apply]
  calc ‖∑ l, M i l * N l j‖ ≤ ∑ l, ‖M i l * N l j‖ := norm_sum_le _ _
    _ ≤ ∑ _l : K, x * y := Finset.sum_le_sum fun l _ => by
        rw [norm_mul]; exact mul_le_mul (h i l) (h' l j) (norm_nonneg _) hx
    _ = Fintype.card K * x * y := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
end EntryLe
end GlobalTheory.GoodMetric.FrameChange
