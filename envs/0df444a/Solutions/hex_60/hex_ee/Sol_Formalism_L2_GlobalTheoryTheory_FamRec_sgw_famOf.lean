-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.sgw_famOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:45:18.93327+00:00
-- url     : https://prove2.me/submissions/fde30d20-d32d-435f-9055-962477ccf160

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_4f.hex_45.Thm_Formalism_MainNotions_Lnk_sum_lifts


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
theorem _root_.solution (hm : D.R.m = m) (u : D.what₂.Word) (z : slopeLatticeData.FinPl D.what₂.LL) :
    (famOf L m A).sgw u z = L.sg u (plB D z) := by
  show ∑ j : Fin m, (L.gainD (j.val + 1) (plB D z) + L.F (j.val + 1) (plB D z) - L.E u (j.val + 1) (plB D z)) = _
  unfold SizeData₂.sg
  rw [Lnk.sum_lifts D m hm (fun j => L.gainD j (plB D z) + L.F j (plB D z) - L.E u j (plB D z))]
end Formalism.L2.GlobalTheoryTheory.FamRec
