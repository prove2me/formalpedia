-- Prove2me | solution 1 for Formalism.IndefR.Fock.Alg.ip_smul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:58:20.122741+00:00
-- url     : https://prove2.me/submissions/b52c11ad-17ed-40c2-bf35-fcbb681bd9b5

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_44.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_TraceSingleMulSingle
import Theorems.hex_94.hex_27.Thm_Formalism_IndefR_Fock_Alg_ip_zero_right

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
theorem _root_.solution (hs : IsSesq Sm ip) (h0 : (0 : X → ℂ) ∈ Sm) (c : ℂ) {g h : X → ℂ} (hg : g ∈ Sm) (hh : h ∈ Sm) :
    ip h (c • g) = starRingEnd ℂ c * ip h g := by
  have e := (hs 0 g h c h0 hg hh).2
  rwa [zero_add, ip_zero_right hs h0 hh, zero_add] at e
end Formalism.IndefR.Fock.Alg
