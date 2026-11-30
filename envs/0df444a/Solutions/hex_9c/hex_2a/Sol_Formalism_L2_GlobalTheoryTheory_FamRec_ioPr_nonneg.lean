-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.ioPr_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:22:23.963198+00:00
-- url     : https://prove2.me/submissions/a7945694-998a-4e6f-94ff-6bea4f7af628

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_81.hex_23.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_prBelow_eq
import Theorems.hex_59.hex_a8.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_ioPr_resChar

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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D) (m : ℕ) (A : Mx D)
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (hio : IoPrime L) (hio0 : ∀ w, 0 ≤ L.io w) (z : slopeLatticeData.FinPl D.what₂.LL) :
    0 ≤ ioPr L (LChain2.prBelow z) := by
  rw [prBelow_eq, ioPr_resChar L hio]
  exact hio0 _
end Formalism.L2.GlobalTheoryTheory.FamRec
