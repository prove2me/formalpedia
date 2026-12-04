-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.ts_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:52:05.556649+00:00
-- url     : https://prove2.me/submissions/474559ab-d8cb-43a2-ace5-6e1bce3723e0

import Definitions.hex_7f.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RhoTopStepOfPair
import Definitions.hex_e8.hex_e4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestCloudBOfThree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial
variable (p n' : ℕ) {W Qq O Kf : Type} [CommRing W] [Field Qq] [Algebra W Qq] [CommRing O] [IsDomain O] [Field Kf]
  [Algebra O Kf] (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (w : O) {m : ℕ} (r : ℕ)
variable (TT : Finset (Fin n')) (d : Fin n' → ℕ) (rest lam : Fin n' → Fin (m + 1) → ℤ)
variable {p n' ι σ w r}
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution {X : Fin n' → Fin (m + 1) → ℤ} {Ψ : Module.Dual Kf (Vsp Kf X) ≃ₗ[Kf] Vsp Kf X}
    {A : Submodule O (Module.Dual Kf (Vsp Kf X))} {B : Submodule O (Vsp Kf X)}
    (h : A.map (Ψ.toLinearMap.restrictScalars O) ≤ B) : ∀ T ∈ A, Ψ T ∈ B := fun T hT => h ⟨T, hT, rfl⟩
end Formalism.MainNotions.TestSideCounting
