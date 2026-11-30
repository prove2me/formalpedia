-- Prove2me | solution 1 for GlobalTheory.Eis.Conv.bdd_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:15:17.080841+00:00
-- url     : https://prove2.me/submissions/71c9d8c2-cb40-42b0-9153-1d7af810cf90

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_28.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemEntries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Conv
open Matrix Formalism.UG GlobalTheory.Doubling
open scoped NNReal
variable {Q X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
namespace GlobalTheory.Eis.Conv
theorem _root_.solution {m n : Type} {f : Q → Matrix m n X} {K : Set X} (hK : IsCompact K) (h : ∀ q i j, f q i j ∈ K) :
    Bdd f := ⟨Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => K,
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hK, fun q i _ j _ => h q i j⟩
end GlobalTheory.Eis.Conv
