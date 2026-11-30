-- Prove2me | solution 1 for Formalism.IndefR.Fock.Alg.opPow_add_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:37:09.921461+00:00
-- url     : https://prove2.me/submissions/3f15d5e0-b488-430d-bd16-d540d495e75b

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_44.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_TraceSingleMulSingle
import Theorems.hex_5e.hex_99.Thm_Formalism_IndefR_Fock_Alg_opPow_of_list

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
theorem _root_.solution (h : IsCCR Sm aP aM) (hv : v ∈ Sm) (k : ι →₀ ℕ) (j : ι) :
    opPow aP (k + Finsupp.single j 1) v = aP j (opPow aP k v) := by
  rw [opPow_of_list h hv (k + Finsupp.single j 1) (j :: (Finsupp.toMultiset k).toList)]
  · rfl
  · rw [← Multiset.cons_coe, Multiset.coe_toList, map_add, Finsupp.toMultiset_single, one_smul, add_comm,
      Multiset.singleton_add]
end Formalism.IndefR.Fock.Alg
