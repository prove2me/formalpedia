-- Prove2me | solution 1 for P2M_GlobalTheory_LangWitt_map_add__18fff40fbe13
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:18:19.799907+00:00
-- url     : https://prove2.me/submissions/1fe2acbf-05cc-4ccd-a603-8844203b70e4

import Mathlib
import Definitions.hex_be.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ColMeas
import Definitions.hex_83.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LangXRoot
import Definitions.hex_6c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFrobEqMulField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Col PowerSeries
open GlobalTheory GlobalTheory.LangWitt
open Matrix
variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [CharP k p]
local notation "𝕎" => WittVector p
variable [IsAlgClosed k]
namespace GlobalTheory.LangWitt
theorem _root_.solution {R S : Type} [Ring R] [Ring S] (f : R →+* S) {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) R) : (A + B).map f = A.map f + B.map f :=
  map_add f.mapMatrix A B
end GlobalTheory.LangWitt
