-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CuspHeight.fd_subset_strip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:02:56.651608+00:00
-- url     : https://prove2.me/submissions/6e8c9bc8-2d4b-450d-9ebd-9a6909cfce47

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_18.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOnTranslateFd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane hiding I
open MeasureTheory Complex CongruenceSubgroup Filter Topology Asymptotics
open scoped MatrixGroups ModularForm Modular ENNReal NNReal Pointwise
open ConjAct
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspHeight
namespace GlobalTheory.CompanionTheory.CuspHeight
theorem _root_.solution : (𝒟 : Set ℍ) ⊆ {z : ℍ | |z.re| ≤ 1 / 2 ∧ 1 / 2 ≤ z.im} := by
  intro z hz
  refine ⟨hz.2, ?_⟩
  have h := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz
  nlinarith [z.im_pos]
end GlobalTheory.CompanionTheory.CuspHeight
