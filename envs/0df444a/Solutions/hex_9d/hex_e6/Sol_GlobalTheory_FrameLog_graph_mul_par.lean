-- Prove2me | solution 1 for GlobalTheory.FrameLog.graph_mul_par
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T04:47:07.858692+00:00
-- url     : https://prove2.me/submissions/49a061b6-7d2c-4cf3-8234-fd556ccef05d

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_86.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfB
import Definitions.hex_bf.hex_12.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPf
import Definitions.hex_65.hex_f9.Def_ReciprocityTheory_SemistableReduction_ShareDetA
import Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantLogarithm
import Theorems.hex_50.hex_80.Thm_GlobalTheory_FrameLog_graph_inv
import Theorems.hex_7b.hex_6d.Thm_GlobalTheory_FrameLog_pr_mul_pr
import Theorems.hex_5c.hex_2f.Thm_GlobalTheory_FrameLog_par_iff
import Theorems.hex_bd.hex_10.Thm_GlobalTheory_Frames_Model_FrChg_isUnit
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_0d.hex_d8.Thm_GlobalTheory_PerfectPairing_Val_isUnit
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul mat hermC sgn)
open ReciprocityTheory.ChartRestriction.G
open scoped ComplexOrder
open GlobalTheory GlobalTheory.FrameLog
variable {N : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (X : Data E N)
variable {X}
namespace GlobalTheory.FrameLog
theorem _root_.solution {p : ℕ} {y b : Matrix (Fin N) (Fin N) ℂ} (hb : Par p b)
    (h : (pr N p * y * pr N p + (1 - pr N p)).det ≠ 0) (h' : (pr N p * (y * b) * pr N p + (1 - pr N p)).det ≠ 0) :
    graph p (y * b) = graph p y :=
  graph_inv (pr_mul_pr p) (mul_nonsing_inv _ h.isUnit) (nonsing_inv_mul _ h.isUnit) (mul_nonsing_inv _ h'.isUnit)
    (nonsing_inv_mul _ h'.isUnit) (par_iff.1 hb).2
end GlobalTheory.FrameLog
