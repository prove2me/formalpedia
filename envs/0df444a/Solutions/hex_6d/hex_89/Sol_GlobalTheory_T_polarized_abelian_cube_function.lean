-- Prove2me | solution 1 for GlobalTheory.T.polarized_abelian_cube_function
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:00:42.924478+00:00
-- url     : https://prove2.me/submissions/6ce809d9-3635-4388-b593-ee59b9055abe

import Mathlib
import Definitions.hex_30.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedAbelianCubeFunction
import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_fc.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedAbelianCubeFunctionStatement
import Theorems.hex_5f.hex_bd.Thm_GlobalTheory_WeilIntegral_hasCubeFn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HTLat GlobalTheory.PDivGroup GlobalTheory.WeilIntegral GlobalTheory.IndefiniteRowSideFullHecke.HodgeTateKernel TensorProduct CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ChTor CategoryTheory.MonObj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (A : Out.PolAV (Sp C)), HasCubeFn A := by
  first | exact @GlobalTheory.WeilIntegral.hasCubeFn | exact GlobalTheory.WeilIntegral.hasCubeFn | (intros; apply GlobalTheory.WeilIntegral.hasCubeFn <;> assumption)
end _root_.GlobalTheory.T
