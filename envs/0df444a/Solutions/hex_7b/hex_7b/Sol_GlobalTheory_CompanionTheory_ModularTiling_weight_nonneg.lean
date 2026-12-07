-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ModularTiling.weight_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:18.578391+00:00
-- url     : https://prove2.me/submissions/56e217f2-bcd6-4f84-8304-738166ceb5ae

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_02.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsWeightGamma0NeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularGroup CongruenceSubgroup Complex
open scoped MatrixGroups Modular Pointwise ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModularTiling
attribute [local instance] countableSL
variable (Γ : Subgroup SL(2, ℤ))
variable {Γ}
namespace GlobalTheory.CompanionTheory.ModularTiling
theorem _root_.solution (z : ℍ) : 0 ≤ weight Γ z := by
  unfold weight
  exact Set.indicator_nonneg (fun _ _ => by positivity) z
end GlobalTheory.CompanionTheory.ModularTiling
