-- Prove2me | solution 1 for GlobalTheory.KeyOriginBC.inclD_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:09:12.563262+00:00
-- url     : https://prove2.me/submissions/2fc0356a-fefb-4c94-b494-48140427ee78

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
import Definitions.hex_56.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointAtZero
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIffEtaleAt
import Definitions.hex_f3.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorFiniteProjectiveBaseChange
import Definitions.hex_34.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapMaximalIdealEqOrigin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KeyOriginBC
variable {B B₁ : Type} [CommRing B] [CommRing B₁] (β : B →+* B₁)
variable (D : Type) [CommRing D] [Algebra B D]
namespace GlobalTheory.KeyOriginBC
theorem _root_.solution :
    (inclD β D).comp (algebraMap B D) = (algebraMap B₁ (BC β D)).comp β := by
  ext b
  simp [inclD, Algebra.TensorProduct.algebraMap_apply]
  rfl
end GlobalTheory.KeyOriginBC
