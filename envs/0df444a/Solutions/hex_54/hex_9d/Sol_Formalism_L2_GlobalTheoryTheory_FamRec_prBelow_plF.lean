-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.prBelow_plF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:14:28.766068+00:00
-- url     : https://prove2.me/submissions/8a3e1a08-216e-4d0a-a1b9-d9c5816742b3

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_92.hex_ec.Thm_Formalism_BasicNotions_liesOver_of_mem
import Theorems.hex_9d.hex_d9.Thm_Formalism_BasicNotions_resChar_mem
import Theorems.hex_be.hex_55.Thm_Formalism_LFunctionChainParameters_LChain2_prBelow_iff
import Theorems.hex_e6.hex_19.Thm_Formalism_MainNotions_J_liesOver_of_mem
import Theorems.hex_50.hex_cc.Thm_Formalism_MainNotions_J_resChar_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (D : D7) (w : D.what₂.places.Pl) :
    LChain2.prBelow (plF D w) = D.what₂.places.resChar w :=
  (LChain2.prBelow_iff (plF D w) _).2
    (J.liesOver_of_mem _ (D.what₂.places.resChar_prime w) (D.plEq w) (J.resChar_mem D w))
end Formalism.L2.GlobalTheoryTheory.FamRec
