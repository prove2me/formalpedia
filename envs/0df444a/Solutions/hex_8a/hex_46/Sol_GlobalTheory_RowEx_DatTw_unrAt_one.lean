-- Prove2me | solution 1 for GlobalTheory.RowEx.DatTw.unrAt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T23:51:33.484416+00:00
-- url     : https://prove2.me/submissions/f76dd1e4-9b70-45e9-bbf6-c3c27ddbce28

import Mathlib
import Definitions.hex_21.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_TwistPlacesOffPrimeQZero
import Definitions.hex_ef.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HoldsUIff
import Definitions.hex_d0.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBare
import Definitions.hex_2a.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CopyLIntegral
import Definitions.hex_fc.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Hypotheses2
import Definitions.hex_ab.hex_5f.Def_P2M_NonzeroPlacesLifts_435d0cd3ea15
import Definitions.hex_57.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TwistedDataOffBaseLevel
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Col2 GlobalTheory.Mem.R3
open GlobalTheory GlobalTheory.RowEx GlobalTheory.RowEx.DatTw
open Formalism.L2.Host
namespace GlobalTheory.RowEx.DatTw
theorem _root_.solution {L : Type} [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 L)) : (1 : HChar L).UnrAt v := fun _ _ => rfl
end GlobalTheory.RowEx.DatTw
