-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.FamRec.EeJ_famOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T21:05:42.808307+00:00
-- url     : https://prove2.me/submissions/5141f232-03ff-4a4c-adb0-4b735247b746

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_c4.hex_2e.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_lE_eq
import Theorems.hex_b6.hex_c1.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sum_SOf
import Theorems.hex_cc.hex_44.Thm_P2M_Formalism_L2_GlobalTheoryTheory_FamRec_sz_eq__056179ff5697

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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D)
variable (m : ℕ) (A : Mx D)
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (u : D.what₂.Word) (j : Fin m) :
    (famOf L m A).EeJ u j = ∑ w ∈ L.supp, SizeData₂.sz w (L.E u (j.val + 1) w) := by
  show 2 * ∑ z ∈ SOf L, LChain2.lE z * L.E u (j.val + 1) (plB D z) = _
  have h := sum_SOf L (fun w => SizeData₂.lwP w * (D.what₂.places.ramIdx w : ℝ) * L.E u (j.val + 1) w)
    (fun w hw => by rw [L.E_supp u _ w hw, mul_zero])
  rw [Finset.sum_congr rfl (fun z _ => by rw [lE_eq D z]), h, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun w _ => (sz_eq' w _).symm)
end Formalism.L2.GlobalTheoryTheory.FamRec
