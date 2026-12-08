-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.FamRec.localTie_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:13:31.463714+00:00
-- url     : https://prove2.me/submissions/5fea4e07-c8fd-44fc-a16b-fddb7cc12936

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_40.hex_50.Thm_P2M_Formalism_L2_GlobalTheoryTheory_FamRec_rank_eq_card__ce62fdd2fc36
import Theorems.hex_be.hex_a1.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_EeJ_famOf
import Theorems.hex_17.hex_3f.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_Fo_famOf
import Theorems.hex_b5.hex_1e.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_Ga_famOf
import Theorems.hex_f2.hex_a5.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_Ta_famOf
import Theorems.hex_bc.hex_a7.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_IO_famOf
import Theorems.hex_58.hex_10.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_del_famOf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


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
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (hN : NprimeEq) : FieldwiseLocalAgreement := by
  intro D L m A hm hdef hfull hτ hio hD
  refine ⟨fun u => ⟨?_, rfl, ?_, ?_, rfl, rfl, rfl, fun j => EeJ_famOf L m A u j⟩, rfl, rfl, Fo_famOf L m A hm,
    Ga_famOf L m A hm hτ, Ta_famOf L m A hτ, IO_famOf L m A hio, del_famOf L m A hD⟩
  · show (Fintype.card (D.div.Nu u).ι : ℝ) = _
    rw [rank_eq_card' (D.div.Nu u) (hfull u).2]
  · rw [hN D L m A hdef u]; rfl
  · rw [hN D L m A hdef u]; rfl
end Formalism.L2.GlobalTheoryTheory.FamRec
