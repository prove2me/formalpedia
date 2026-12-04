-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_VarIntGraphCompact_proof_72bf9630a28e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:36:24.964495+00:00
-- url     : https://prove2.me/submissions/074a99d7-82bb-4fb3-a40e-c396fa9bdafc

import Mathlib
import Definitions.hex_22.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StVarIntGraphCompact
import Definitions.hex_c8.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PVarIntGraph
import Definitions.hex_c0.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLelongPolyLimit
import Definitions.hex_5a.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PIntegralIndep
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_e6.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PVarIntGraphX
import Theorems.hex_bd.hex_b1.Thm_GroundTheory_Arith_Toric_LowerBound_mono
import Theorems.hex_24.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Closed_ChartMassCompact_1d5e0f1dbfb1
import Theorems.hex_2b.hex_88.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_IsBoundedH_mono_e24ad60e265e
import Theorems.hex_e0.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFrameGraph_graphIdeal_isPrime_89351dd03548
import Theorems.hex_30.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_KilledAt_mono_fdf781e0bf69
import Theorems.hex_d4.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_TorsionForm_mono_2be092ed6a73
import Theorems.hex_69.hex_02.Thm_P2M_GroundTheory_Heights__Heights_Targets_graphIdeal_isPrime_99ea8f7d95b2
import Theorems.hex_9c.hex_58.Thm_P2M_GroundTheory_Heights__Heights_VarIntAdd_ringKrullDim_of_isFiniteProjection_d64b99b5e2d4
import Theorems.hex_84.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_linForm_single_50b347f8c25b
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial Filter Topology Matrix
open scoped ContDiff
open GroundTheory.Heights₂.Heights (varInt SmoothNear localMult linEval linForm linForm_single)
open GroundTheory.Heights₂.Heights.ComplexSets (zeroSet)
namespace GroundTheory.Heights₂.Heights.Targets
namespace VarIntGraphCompact
theorem _root_.solution (hI : VarIntGraphInt.Statement)
    (hM : GroundTheory.Heights₂.Heights.ChartMassCompact.Statement) : VarIntGraphCompact.Statement := by
  intro n e J p F Φ hJ hF hFc hΦ
  refine hI n e J p F Φ hJ hF hΦ fun B hB => ?_
  obtain ⟨U, -, hZU, hFU⟩ := hF
  exact hM (n + 1) e (graphIdeal J p) B F Φ (graphIdeal_isPrime hJ p)
    (VarIntAdd.ringKrullDim_of_isFiniteProjection hB) hB (hFU.continuousOn.mono hZU) hΦ (Or.inl hFc)
end VarIntGraphCompact
end GroundTheory.Heights₂.Heights.Targets
