-- Prove2me | solution 1 for GlobalTheory.T.etaleCoinductionComplexAugmentation_quasiIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:57:38.179142+00:00
-- url     : https://prove2.me/submissions/b333587d-fe46-4dbc-aabe-dea77da79068

import Mathlib
import Definitions.hex_76.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoinductionComplexAugmentationQuasiIso
import Definitions.hex_d8.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoinductionAugmentationCompDEqZero
import Definitions.hex_91.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoinductionComplexAugmentationQuasiIsoStatement
import Theorems.hex_cb.hex_8f.Thm_GlobalTheory_EtC_coindAug_quasiIso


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
theorem _root_.solution : ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (J : Shv R), (∀ P : PSh, Module.Injective (ULift.{1} R) ((free R).obj P ⟶ J)) → QuasiIso (coindAug φ J) := by
  first | (exact @GlobalTheory.EtC.coindAug_quasiIso) | (exact GlobalTheory.EtC.coindAug_quasiIso) | (intros; apply GlobalTheory.EtC.coindAug_quasiIso  <;> assumption)
end _root_.GlobalTheory.T
