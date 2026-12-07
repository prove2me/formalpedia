-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.FamRec.not_T_of_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T20:57:41.368491+00:00
-- url     : https://prove2.me/submissions/9d50192d-179e-4324-beba-e80b73f40b3b

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_e4.hex_0a.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_place_mem_of_twist_prime
import Theorems.hex_c7.hex_70.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_plF_plB
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution {z : slopeLatticeData.FinPl D.what₂.LL} (hz : z ∉ SOf L) (u : D.what₂.Word) :
    D.what₂.places.resChar (plB D z) ≠ (D.mem u).A.T := fun h =>
  hz (by have := place_mem_of_twist_prime L h; rwa [plF_plB] at this)
end Formalism.L2.GlobalTheoryTheory.FamRec
