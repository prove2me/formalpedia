-- Prove2me | solution 1 for GlobalTheory.T.etale_localization_of_injective_cokernel_killed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:24:45.260862+00:00
-- url     : https://prove2.me/submissions/a16ee346-a07f-4fe7-92a7-3ce9353229a9

import Mathlib
import Definitions.hex_ce.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalizationOfInjectiveCokernelKilled
import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_f4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalizationOfInjectiveCokernelKilledStatement
import Theorems.hex_29.hex_6a.Thm_GlobalTheory_etale_localization_of_cokernel_killed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct Pointwise
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S : Type) [CommRing S] (A B : Type) [CommRing A] [CommRing B] [Algebra S A] [Algebra S B] (ι : A →ₐ[S] B), Function.Injective ι → ∀ (p : Ideal S) [p.IsPrime] (s : S), s ∉ p → (∀ y : B, s • y ∈ ι.range) → Algebra.Etale (Localization.AtPrime p) (TensorProduct S (Localization.AtPrime p) A) → Algebra.Etale (Localization.AtPrime p) (TensorProduct S (Localization.AtPrime p) B) := by
  first | exact @GlobalTheory.etale_localization_of_cokernel_killed | exact GlobalTheory.etale_localization_of_cokernel_killed | (intros; apply GlobalTheory.etale_localization_of_cokernel_killed <;> assumption)
end _root_.GlobalTheory.T
