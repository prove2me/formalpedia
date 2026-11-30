-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntProjection_weylSign_mul_self_452d6b2632d4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:57:45.807477+00:00
-- url     : https://prove2.me/submissions/79fea3c9-17a1-4184-9876-fce7a9abee57

import Mathlib
import Definitions.hex_22.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntProjection
import Definitions.hex_19.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsBlockAltUnique
import Definitions.hex_16.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntMuDegree
import Definitions.hex_ef.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntMuProd
import Definitions.hex_9e.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntMuOne
import Definitions.hex_d5.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntProjection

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial Equiv
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntProjection
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ)
omit [DecidableEq Ψ]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntProjection
theorem _root_.solution (w : Ψ → Perm (Fin N)) : weylSign Ψ N w * weylSign Ψ N w = 1 := by
  unfold weylSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun τ _ => ?_
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntProjection
