-- Prove2me | solution 1 for UpperTheory.mem_ringOfIntegers_modularTowerTop_of_forall_valuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:57:14.278132+00:00
-- url     : https://prove2.me/submissions/52652822-baea-4569-b776-0bc130870e0d

import Definitions.hex_fa.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsPrimitiveRootTopZeta
import Definitions.hex_ae.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KmapSubMemOfASet
import Mathlib.RingTheory.Valuation.LocalSubring
import Definitions.hex_55.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_MemRingOfIntegersModularTowerTopOfForallValuatio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 Polynomial
attribute [local instance] algMdl algPoly algRat
private theorem valCrit {R K : Type} [CommRing R] [Field K] (A : R →+* K) (x : K)
    (h : ∀ V : ValuationSubring K, (∀ r, A r ∈ V) → x ∈ V) : A.IsIntegralElem x := by
  letI := A.toAlgebra
  by_contra hx
  have hx' : x ∉ (integralClosure R K).toSubring := hx
  obtain ⟨V, hV, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hx'
  exact hxV (h V fun r => hV ((integralClosure R K).algebraMap_mem r))
end

set_option autoImplicit false
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 Polynomial
attribute [local instance] algMdl algPoly algRat
namespace UpperTheory
theorem _root_.solution :
    ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} (X : Tower Ω ε) (M : ℕ) (f : topL X M), (∀ W : ValuationSubring X.K, X.OverY W → (f : X.K) ∈ W) → f ∈ FunctionField.ringOfIntegers Ω (topL X M) := by
  intro Ω _ _ ε X M f hf
  have key := valCrit ((topL X M).subtype.comp (algebraMap (Polynomial Ω) (topL X M))) (f : X.K) (by
    intro V hV
    apply hf V
    refine ⟨fun c => ?_, ?_⟩
    · have h1 := hV (Polynomial.C c)
      change ((jPoly X _ (Polynomial.C c) : X.K)) ∈ V at h1
      rwa [coe_jPoly, Polynomial.aeval_C] at h1
    · have h2 := hV Polynomial.X
      change ((jPoly X _ Polynomial.X : X.K)) ∈ V at h2
      rwa [coe_jPoly, Polynomial.aeval_X] at h2)
  exact RingHom.IsIntegralElem.of_map Subtype.val_injective key
end UpperTheory
