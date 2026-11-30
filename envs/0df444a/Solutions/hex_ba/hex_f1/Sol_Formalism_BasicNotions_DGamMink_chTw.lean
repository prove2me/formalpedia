-- Prove2me | solution 1 for Formalism.BasicNotions.DGamMink.chTw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:52:16.650647+00:00
-- url     : https://prove2.me/submissions/6b31a25d-b8da-4b98-bfe0-b5e60ac296b2

import Definitions.hex_d9.hex_08.Def_Formalism_LocalRingCardinality_DataMink
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_0d.hex_76.Def_Formalism_FlagUnipotentLattices_CardSubmodulesAndLinearEquivBounds
import Definitions.hex_57.hex_ac.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_MinkowskiNumberDvdFactorial
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions
open Formalism.HermitianLatticeCounting.S6 (minkowskiM minkowskiExp)
namespace Formalism.BasicNotions
namespace DGamMink
theorem _root_.solution {D : D7} (h : DGamMink D) (hD : DGamDef D) (u : D.what₂.Word) (μ : D.what₂.Tup) :
    (D.chTw u μ).DGam = minkM (2 * D.R.f * D.R.N D.R.m) :=
  (hD.one D.u₀ u μ).trans h
end DGamMink
end Formalism.BasicNotions
