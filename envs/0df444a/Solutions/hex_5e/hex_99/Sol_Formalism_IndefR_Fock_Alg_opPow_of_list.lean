-- Prove2me | solution 1 for Formalism.IndefR.Fock.Alg.opPow_of_list
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:32:45.616979+00:00
-- url     : https://prove2.me/submissions/87ac7fc6-bf82-43ac-b972-bc29b146ef89

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_44.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_TraceSingleMulSingle
import Theorems.hex_b5.hex_04.Thm_Formalism_IndefR_Fock_Alg_opPow_eq
import Theorems.hex_0f.hex_11.Thm_Formalism_IndefR_Fock_Alg_lpow_perm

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
theorem _root_.solution (h : IsCCR Sm aP aM) (hv : v ∈ Sm) (k : ι →₀ ℕ) (l : List ι)
    (hl : (l : Multiset ι) = Finsupp.toMultiset k) : opPow aP k v = lpow aP l v := by
  rw [opPow_eq]
  apply lpow_perm h hv
  have e : ((Finsupp.toMultiset k).toList : Multiset ι) = (l : Multiset ι) := by
    rw [Multiset.coe_toList, hl]
  exact Multiset.coe_eq_coe.mp e
end Formalism.IndefR.Fock.Alg
