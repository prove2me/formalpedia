-- Prove2me | solution 1 for GlobalTheory.HeightCounting.FitTw.chSideL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:43:11.394685+00:00
-- url     : https://prove2.me/submissions/ee4ef791-6b6b-405d-bc38-d60bc7ce344c

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_18.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValSqNonsplit
import Definitions.hex_fc.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideMultiplicityCharacter
import Theorems.hex_d0.hex_05.Thm_GlobalTheory_HeightCounting_FitTw_choiceL
import Theorems.hex_5e.hex_37.Thm_GlobalTheory_HeightCounting_FitTw_nctL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FitTw
variable {D : D7}
set_option maxHeartbeats 4000000
namespace GlobalTheory.HeightCounting.FitTw
theorem _root_.solution {L : LocAll (lay0 D)} {Pl : PlSide D} {M : MtFam D} {C : NChoice D} {big : D.what₂.places.Pl → Finset ℂ}
    (Sp : NdSpec Pl M C big L.X L.T) {cf : CharFrame D} {X : NExpTied D} {tp : TupTied D cf C}
    (h : ChoiceSide D cf M X C tp) : ChoiceSide (withLoc L) (cfL L cf) (mtL L M) (expL L X) (chL L C) (tpL L tp) where
  nct := nctL Sp h.nct
  choice := choiceL L h.choice
  off := h.off
  adm := h.adm
  psi := h.psi
  eMt_level := h.eMt_level
end GlobalTheory.HeightCounting.FitTw
