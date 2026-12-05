-- Prove2me | solution 1 for GlobalTheory.T.correctionSt_of_transportSt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:10:58.205437+00:00
-- url     : https://prove2.me/submissions/681ceb5b-9ade-4fb3-9ec4-1d864ce3e7fa

import Mathlib
import Definitions.hex_27.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CorrectionOfTransport
import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_50.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CorrectionOfTransportStatement
import Theorems.hex_01.hex_34.Thm_GlobalTheory_AdIsomCorrection_correction_of_transport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Matrix
open Formalism.L2.DIV (Pl)
open Formalism.IndefR.Lev (EAf)
open Formalism.IndefR.Datum (IsSelfDualC)
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ D : D7, TransportSt D → CorrectionSt D := by
  first | exact @GlobalTheory.AdIsomCorrection.correction_of_transport | exact GlobalTheory.AdIsomCorrection.correction_of_transport | (intros; apply GlobalTheory.AdIsomCorrection.correction_of_transport <;> assumption)
