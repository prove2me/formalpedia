-- Prove2me | solution 1 for GlobalTheory.W1.smul_smul_mapDR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:59:14.841671+00:00
-- url     : https://prove2.me/submissions/f34f0eb4-a2bb-48e9-b791-50806597404f

import Mathlib
import Definitions.hex_63.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KaehlerOneFormsToExtensionDeRhamMulSelf
import Definitions.hex_16.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormsBaseChangeStatement
import Definitions.hex_25.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamFormTraceExistsUnique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.W1 GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory GlobalTheory.W1
namespace GlobalTheory.W1
theorem _root_.solution (k K L : Type) [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] (c : K) (x : L) (ω : DR k K) :
    (c • x) • mapDR k K L ω = x • mapDR k K L (c • ω) := by
  rw [map_smul, smul_assoc, smul_comm]
end GlobalTheory.W1
