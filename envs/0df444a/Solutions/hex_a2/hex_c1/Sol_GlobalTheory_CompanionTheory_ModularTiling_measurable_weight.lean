-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ModularTiling.measurable_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:21:20.439475+00:00
-- url     : https://prove2.me/submissions/ebaefdd5-de3e-40ea-91f2-ed4f7fddc213

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_02.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsWeightGamma0NeZero
import Theorems.hex_0c.hex_70.Thm_GlobalTheory_CompanionTheory_ModularTiling_isClosed_tile
import Theorems.hex_29.hex_a0.Thm_GlobalTheory_CompanionTheory_ModularTiling_measurable_mult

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
theorem _root_.solution [Γ.FiniteIndex] : Measurable (weight Γ) :=
  (measurable_const.div measurable_mult.ennreal_toReal).indicator isClosed_tile.measurableSet
end GlobalTheory.CompanionTheory.ModularTiling
