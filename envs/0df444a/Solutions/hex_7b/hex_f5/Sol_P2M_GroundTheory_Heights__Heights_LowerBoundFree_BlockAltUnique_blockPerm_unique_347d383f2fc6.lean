-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_blockPerm_unique_347d383f2fc6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:29:51.080929+00:00
-- url     : https://prove2.me/submissions/4634e49c-dca8-4cf2-b416-b6a964c3e284

import Mathlib
import Definitions.hex_d5.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntProjection
import Definitions.hex_67.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBlockAltUnique
import Theorems.hex_fc.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_mapDomain_weylAct_apply_431aabe41fd5
import Theorems.hex_b7.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_rhoBlock_inj_0816b653d533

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
open GroundTheory.Heights₂.Heights.LowerBoundFree.BlockAltUnique
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ)
omit [DecidableEq Ψ]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.BlockAltUnique
theorem _root_.solution (b : Ψ × Fin N →₀ ℕ) (w w' : Ψ → Perm (Fin N)) (hw : IsBlockPerm Ψ N j w)
    (hw' : IsBlockPerm Ψ N j w') (h : Finsupp.mapDomain (weylAct Ψ N w) b = rhoBlock Ψ N j)
    (h' : Finsupp.mapDomain (weylAct Ψ N w') b = rhoBlock Ψ N j) : w = w' := by
  funext τ
  refine Equiv.ext fun i => ?_
  have e1 := congrArg (fun c => c (τ, w τ i)) h
  have e2 := congrArg (fun c => c (τ, w' τ i)) h'
  simp only [mapDomain_weylAct_apply] at e1 e2
  exact rhoBlock_inj Ψ N j τ _ _ ((hw τ i).trans (hw' τ i).symm) (e1.symm.trans e2)
end GroundTheory.Heights₂.Heights.LowerBoundFree.BlockAltUnique
