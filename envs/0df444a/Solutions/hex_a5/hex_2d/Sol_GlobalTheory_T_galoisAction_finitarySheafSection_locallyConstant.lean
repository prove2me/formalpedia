-- Prove2me | solution 1 for GlobalTheory.T.galoisAction_finitarySheafSection_locallyConstant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:40:35.745365+00:00
-- url     : https://prove2.me/submissions/035730c4-f2eb-437e-a1cc-5a00fce3d63b

import Mathlib
import Definitions.hex_a1.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisActionFinitarySheafSectionLocallyConstant
import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_67.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantApply
import Definitions.hex_d5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisActionFinitarySheafSectionLocallyConstantStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (F : Shv R), Finitary F → ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] (x : Sec F (Spec (CommRingCat.of Ω))), IsLocallyConstant (fun τ : Ω ≃ₐ[K] Ω => Sec.res (Spec.map (CommRingCat.ofHom (τ : Ω →+* Ω))) x) := by
  first | (exact @GlobalTheory.EtC.galois_sec_isLocallyConstant) | (exact GlobalTheory.EtC.galois_sec_isLocallyConstant) | (intros; apply GlobalTheory.EtC.galois_sec_isLocallyConstant  <;> assumption)
end _root_.GlobalTheory.T
