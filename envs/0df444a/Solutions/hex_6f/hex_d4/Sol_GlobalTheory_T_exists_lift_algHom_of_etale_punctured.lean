-- Prove2me | solution 1 for GlobalTheory.T.exists_lift_algHom_of_etale_punctured
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:36:24.216033+00:00
-- url     : https://prove2.me/submissions/2f496ef2-212e-422f-9efc-5ce24205f553

import Mathlib
import Definitions.hex_83.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftHomOfEtalePunctured
import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_2e.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftHomOfEtalePuncturedStatement
import Theorems.hex_75.hex_7b.Thm_GlobalTheory_LiftHom_liftHom_of_etale_punctured


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsRegularLocalRing R], IsAdicComplete (maximalIdeal R) R → 3 ≤ ringKrullDim R → ∀ f ∈ maximalIdeal R, f ≠ 0 → ∀ (A : Type) [CommRing A] [Algebra R A] [Module.Finite R A], (∀ (p : Ideal R) [p.IsPrime], p ≠ maximalIdeal R → Algebra.Etale (Localization.AtPrime p) (TensorProduct R (Localization.AtPrime p) A)) → ∀ (B : Type) [CommRing B] [Algebra R B] [Module.Finite R B] [Module.Free R B] (φ : A →ₐ[R] B ⧸ (Ideal.span {f}).map (algebraMap R B)), ∃ ψ : A →ₐ[R] B, (Ideal.Quotient.mkₐ R ((Ideal.span {f}).map (algebraMap R B))).comp ψ = φ := by
  first | exact @GlobalTheory.LiftHom.liftHom_of_etale_punctured | exact GlobalTheory.LiftHom.liftHom_of_etale_punctured | (intros; apply GlobalTheory.LiftHom.liftHom_of_etale_punctured <;> assumption)
end _root_.GlobalTheory.T
