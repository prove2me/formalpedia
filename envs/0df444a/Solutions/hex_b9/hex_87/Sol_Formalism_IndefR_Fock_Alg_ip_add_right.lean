-- Prove2me | solution 1 for Formalism.IndefR.Fock.Alg.ip_add_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:32:11.886946+00:00
-- url     : https://prove2.me/submissions/38eda13a-709b-4398-9f7f-111bbc2e41c2

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_44.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_TraceSingleMulSingle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Datum Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Alg
open Formalism.IndefR.Fock.Sk
variable {ι X : Type} [DecidableEq ι] {Sm : Set (X → ℂ)} {aP aM : ι → (X → ℂ) → (X → ℂ)} {v : X → ℂ}
  {ip : (X → ℂ) → (X → ℂ) → ℂ}
namespace Formalism.IndefR.Fock.Alg
theorem _root_.solution (hs : IsSesq Sm ip) {f g h : X → ℂ} (hf : f ∈ Sm) (hg : g ∈ Sm) (hh : h ∈ Sm) :
    ip h (f + g) = ip h f + ip h g := by
  have e := (hs f g h 1 hf hg hh).2
  rwa [one_smul, map_one, one_mul] at e
end Formalism.IndefR.Fock.Alg
