-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.FamRec.length_eq_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T00:53:16.041868+00:00
-- url     : https://prove2.me/submissions/0de4549e-1f3e-4cfa-8c9f-178e6d5e16b1

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_02.hex_bb.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_length_twist
import Theorems.hex_68.hex_64.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_lenEq_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution : LenEq := lenEq_of length_twist
end Formalism.L2.GlobalTheoryTheory.FamRec
