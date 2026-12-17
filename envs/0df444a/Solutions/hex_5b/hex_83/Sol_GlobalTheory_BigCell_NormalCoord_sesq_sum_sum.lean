-- Prove2me | solution 1 for GlobalTheory.BigCell.NormalCoord.sesq_sum_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:39:09.203231+00:00
-- url     : https://prove2.me/submissions/b47b06c3-2fb3-42d3-9023-3f609ac0a644

import Mathlib
import Definitions.hex_37.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseLApply
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetrics
import Definitions.hex_3d.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJacobianBlockDecomposition
import Theorems.hex_0e.hex_f9.Thm_GlobalTheory_BigCell_NormalCoord_sesq_sum_left
import Theorems.hex_d7.hex_c4.Thm_GlobalTheory_BigCell_NormalCoord_sesq_sum_right
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_40.hex_53.Thm_GlobalTheory_AddLaw_Proportional_smul_left
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.MixDens GlobalTheory.CovTest
open GlobalTheory.FlagFibre (Low uni dens)
open ReciprocityTheory.L2DbarEstimates (V cHess)
open scoped ContDiff ComplexOrder Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BigCell GlobalTheory.BigCell.NormalCoord
open GlobalTheory.MixDens.NormalCoord
variable {E M : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup M] [Module ℂ M]
namespace GlobalTheory.BigCell.NormalCoord
theorem _root_.solution {β : Type} [Fintype β] {F : E → E → M} (hF : IsSesq F) (e : β → E) (c d : β → ℂ) :
    F (∑ b, c b • e b) (∑ b, d b • e b) = ∑ b, ∑ b', (c b * starRingEnd ℂ (d b')) • F (e b) (e b') := by
  rw [sesq_sum_left hF]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hF.smul_left, sesq_sum_right hF, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [hF.smul_right, smul_smul]
end GlobalTheory.BigCell.NormalCoord
