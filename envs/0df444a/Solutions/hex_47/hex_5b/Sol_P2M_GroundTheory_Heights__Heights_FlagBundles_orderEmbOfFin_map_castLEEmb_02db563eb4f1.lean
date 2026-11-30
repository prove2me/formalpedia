-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_orderEmbOfFin_map_castLEEmb_02db563eb4f1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:09:43.653835+00:00
-- url     : https://prove2.me/submissions/f9751f6e-34a3-44eb-9d63-395b2b15b7d8

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_1e.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PGramSumOfMinors

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open Finset
open scoped ComplexConjugate Matrix
noncomputable section
namespace GroundTheory.Heights₂.Heights.FlagBundles
theorem _root_.solution {l N : ℕ} (hl : l ≤ N)
    (h : ((univ : Finset (Fin l)).map (Fin.castLEEmb hl)).card = l) :
    (((univ : Finset (Fin l)).map (Fin.castLEEmb hl)).orderEmbOfFin h : Fin l → Fin N) =
      Fin.castLE hl := by
  symm
  apply Finset.orderEmbOfFin_unique
  · intro x
    exact Finset.mem_map.mpr ⟨x, mem_univ x, rfl⟩
  · intro a b hab
    exact hab
end GroundTheory.Heights₂.Heights.FlagBundles
