-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.FamRec.sgR_famOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T21:25:36.179433+00:00
-- url     : https://prove2.me/submissions/0bb54597-d500-4269-a66a-192565367847

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_15.hex_72.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_ramE_eq
import Theorems.hex_fd.hex_da.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sgZ_apply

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
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D) (m : ℕ) (A : Mx D)
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (u : D.what₂.Word) (z : slopeLatticeData.FinPl D.what₂.LL) :
    (famOf L m A).sgR u z =
      (⌊DV.ur D (plB D z) (L.sg u (plB D z))⌋ : ℝ) / (D.what₂.places.ramIdx (plB D z) : ℝ) := by
  show (sgZ L u z : ℝ) / LChain2.ramE z = _
  rw [sgZ_apply, ramE_eq]
end Formalism.L2.GlobalTheoryTheory.FamRec
