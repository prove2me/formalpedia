-- Prove2me | solution 1 for GlobalTheory.T.injective_etaleSheafOfLinearMapsFromModule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:35:33.362422+00:00
-- url     : https://prove2.me/submissions/4d0f2613-6dd1-41e9-ad72-5b6e6dcc73ce

import Mathlib
import Definitions.hex_a4.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveEtaleSheafOfLinearMapsFromModule
import Definitions.hex_d8.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoinductionAugmentationCompDEqZero
import Definitions.hex_e3.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveEtaleSheafOfLinearMapsFromModuleStatement
import Theorems.hex_28.hex_2c.Thm_GlobalTheory_EtC_homSh_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (J : Shv R) [Injective J] (M : ModuleCat.{1} (ULift.{1} R)) [Projective M], Injective ((homSh J).obj (op M)) := by
  first | (exact @GlobalTheory.EtC.homSh_injective) | (exact GlobalTheory.EtC.homSh_injective) | (intros; apply GlobalTheory.EtC.homSh_injective  <;> assumption)
end _root_.GlobalTheory.T
