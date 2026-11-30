-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.del_famOf_rr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:22:21.481136+00:00
-- url     : https://prove2.me/submissions/329b0068-1619-4648-bd8f-188c0c491daa

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_7b.hex_a7.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_card_RR
import Theorems.hex_55.hex_c8.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_card_all
import Theorems.hex_a7.hex_73.Thm_Formalism_BasicNotions_D7_RRFull_D_eq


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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution {D : D7} (L : SizeData₂ D) (m : ℕ) (A : Mx D) (h : 0 < D.what₂.Dall) :
    (famOf L m A).del = D.what₂.delp := by
  have hR : (0 : ℝ) < (D.what₂.Dall : ℝ) := by exact_mod_cast h
  show 1 - (Fintype.card D.div.RR.ι : ℝ) /
    (Fintype.card (D.div.RR.ι ⊕ Fin (D.what₂.Dall - D.what₂.Drows)) : ℝ) = _
  rw [card_all D h, card_RR, D.what₂.D_eq]
  field_simp
  ring
end Formalism.L2.GlobalTheoryTheory.FamRec
