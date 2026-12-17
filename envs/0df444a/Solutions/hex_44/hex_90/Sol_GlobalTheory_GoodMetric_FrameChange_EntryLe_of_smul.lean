-- Prove2me | solution 1 for GlobalTheory.GoodMetric.FrameChange.EntryLe.of_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:38:58.12659+00:00
-- url     : https://prove2.me/submissions/6110bb8d-277a-4807-8a5d-a5a479e10bee

import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_c4.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgePeriodGram
import Definitions.hex_80.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartBoundsOfSchurLemW
import Definitions.hex_a4.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpNormLeOpNormBlockDiagonal
import Definitions.hex_96.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MumfordGoodGrowthBoundHolomorphicFrameChange
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at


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
theorem _root_.solution {w : ℝ} (hw : 0 ≤ w) (h : EntryLe ((w : ℂ) • M) x) (i j : K) :
    ‖M i j‖ * w ≤ x := by
  have := h i j
  rwa [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw,
    mul_comm] at this
end EntryLe
end GlobalTheory.GoodMetric.FrameChange
