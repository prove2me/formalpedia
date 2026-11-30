-- Prove2me | solution 1 for Formalism.IndefR.Fock.Alg.opPow_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:06:04.481519+00:00
-- url     : https://prove2.me/submissions/2e607e42-1318-4fc9-b4a7-e71a400882c6

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_44.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_TraceSingleMulSingle
import Theorems.hex_b5.hex_04.Thm_Formalism_IndefR_Fock_Alg_opPow_eq
import Theorems.hex_06.hex_af.Thm_Formalism_IndefR_Fock_Alg_lpow_mem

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
namespace Formalism.IndefR.Fock.Alg
theorem _root_.solution (h : IsCCR Sm aP aM) (hv : v ∈ Sm) (k : ι →₀ ℕ) : opPow aP k v ∈ Sm := by
  rw [opPow_eq]
  exact lpow_mem h hv _
end Formalism.IndefR.Fock.Alg
