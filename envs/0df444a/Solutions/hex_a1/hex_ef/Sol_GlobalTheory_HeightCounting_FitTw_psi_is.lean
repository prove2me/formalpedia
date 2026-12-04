-- Prove2me | solution 1 for GlobalTheory.HeightCounting.FitTw.psi_is
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:10:03.470476+00:00
-- url     : https://prove2.me/submissions/1949f457-f553-425e-8531-0c911f0ca2ac

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_e2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnramifiedHeckeCharIdeleValueUniformiser
import Definitions.hex_18.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValSqNonsplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FitTw
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host NumberField IsDedekindDomain Neutral.B1
namespace GlobalTheory.HeightCounting.FitTw
theorem _root_.solution {D : D7} {cf : CharFrame D} {C : NChoice D} (tp : TupTied D cf C) (nct : NChTie D C) (a : D.nd.Loc) :
    IsPsi (D.nd.l a) (D.nd.Q a) (tp.psi (D.nd.w a)) := by
  rw [nct.Q_eq a, ← D.nd.w_l a]
  exact tp.psi_is _ (D.nd.w_tw a)
end GlobalTheory.HeightCounting.FitTw
