-- Prove2me | solution 2 for GlobalTheory.CMNorm.lam_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:09:04.23307+00:00
-- url     : https://prove2.me/submissions/70c235b7-5fa2-4c64-802d-d9ef10dd75b4

import Mathlib
import Definitions.hex_6e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLinearTensorModuleDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CMNorm
open Matrix
variable {A R Λ : Type} [CommRing A] [CommRing R] [CommRing Λ] [Algebra A R]
theorem solution {T₁ : Type} [AddCommGroup T₁] [Module A T₁] (e₁ : LinearMap.BilinForm A T₁)
    (f₁ : (Unit → R) ≃ₗ[A] T₁) (r : R) : lam e₁ f₁ r = e₁ (f₁ (r • (1 : Unit → R))) (f₁ 1) := by 
  rfl
