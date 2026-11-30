-- Prove2me | solution 1 for GlobalTheory.T.exists_coinducedSheaf_injectiveResolution_freeExact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T22:03:23.625788+00:00
-- url     : https://prove2.me/submissions/a8defd98-a524-4329-8d6f-c6e406e22a12

import Mathlib
import Definitions.hex_ab.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoinducedSheafInjectiveResolutionFreeExact
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_ca.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftHom
import Definitions.hex_20.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoinducedSheafInjectiveResolutionFreeExactStatement
import Theorems.hex_15.hex_1f.Thm_GlobalTheory_EtC_coindRes_exists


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
theorem _root_.solution : ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (J : Shv R) [Injective J], (∀ P : PSh, Module.Injective (ULift.{1} R) ((free R).obj P ⟶ J)) → ∃ (C : Cx R) (ε : sgl ((restr φ).obj ((coind φ).obj J)) ⟶ C), C.IsStrictlyGE 0 ∧ (∀ t, Injective (C.X t)) ∧ QuasiIso ε ∧ ∀ (P : PSh) (n : ℤ), 0 < n → Subsingleton (CohomologyClass (sgl ((free R).obj P)) C n) := by
  first | (exact @GlobalTheory.EtC.coindRes_exists) | (exact GlobalTheory.EtC.coindRes_exists) | (intros; apply GlobalTheory.EtC.coindRes_exists  <;> assumption)
end _root_.GlobalTheory.T
