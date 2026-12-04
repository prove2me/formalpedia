-- Prove2me | solution 1 for Formalism.L2.KerInert.RepRec.intOff_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:15:44.908957+00:00
-- url     : https://prove2.me/submissions/a053ce30-3a68-4105-b3f9-a2c8fe5c577a

import Definitions.hex_e7.hex_99.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepRec
import Definitions.hex_b1.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepComb
import Definitions.hex_8b.hex_f6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepDataRec
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepRec
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker
namespace Formalism.L2.KerInert.RepRec
theorem _root_.solution {S S' : Finset ℕ} (hSS : S ⊆ S') {r : ℂ} (h : IntOff S r) : IntOff S' r :=
  ⟨h.1, fun q _ lam hq => h.2 q lam (fun hm => hq (hSS hm))⟩
end Formalism.L2.KerInert.RepRec
