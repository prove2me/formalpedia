-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.FamRec.fieldwise_local_agreement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:59:08.645132+00:00
-- url     : https://prove2.me/submissions/32b83067-05b8-46cc-87b7-ce4b71bef83e

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_49.hex_93.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_lattice_N_prime_eq
import Theorems.hex_68.hex_e9.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_localTie_of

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
theorem _root_.solution : FieldwiseLocalAgreement := localTie_of lattice_N_prime_eq
end Formalism.L2.GlobalTheoryTheory.FamRec
