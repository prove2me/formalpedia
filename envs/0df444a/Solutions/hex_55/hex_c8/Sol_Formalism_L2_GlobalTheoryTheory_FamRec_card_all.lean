-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.card_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:09:30.819704+00:00
-- url     : https://prove2.me/submissions/a07b8963-337b-4bab-8445-435615667414

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_7b.hex_a7.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_card_RR
import Theorems.hex_a9.hex_85.Thm_Formalism_BasicNotions_D7_Drows_le_Dall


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
theorem _root_.solution (D : D7) (h : 0 < D.what₂.Dall) :
    Fintype.card (D.div.RR.ι ⊕ Fin (D.what₂.Dall - D.what₂.Drows)) = D.what₂.Dall := by
  have hle := D.Drows_le_Dall h
  rw [Fintype.card_sum, Fintype.card_fin, card_RR]
  omega
end Formalism.L2.GlobalTheoryTheory.FamRec
