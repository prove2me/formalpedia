-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntProjection_muPoly_rename_e29d5e404066
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:57:09.669923+00:00
-- url     : https://prove2.me/submissions/b074eca0-1864-4b16-8f99-b795e69a69ae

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
variable (j : ℕ)
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntProjection
theorem _root_.solution (w : Ψ → Perm (Fin N)) (hw : IsBlockPerm Ψ N j w) :
    rename (weylAct Ψ N w) (muPoly Ψ N j) = muPoly Ψ N j := by
  unfold muPoly
  rw [map_sum, Finset.sum_filter, Finset.sum_filter]
  simp only [rename_X]
  rw [← (Equiv.prodCongrRight fun τ => w τ).sum_comp
    (fun q => if ¬ (q.2 : ℕ) < j then (X q : RootPoly Ψ N) else 0)]
  refine Finset.sum_congr rfl fun ⟨τ, i⟩ _ => ?_
  simp only [weylAct, Equiv.prodCongrRight_apply, hw τ i]
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntProjection
