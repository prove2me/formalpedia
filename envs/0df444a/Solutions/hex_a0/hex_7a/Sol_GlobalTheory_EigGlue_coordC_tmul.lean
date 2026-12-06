-- Prove2me | solution 1 for GlobalTheory.EigGlue.coordC_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:44:51.099911+00:00
-- url     : https://prove2.me/submissions/c6c8c04f-7fad-483f-ad42-cff26f82bc2b

import Mathlib
import Definitions.hex_77.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HodgeTateLatticePointFinrankTateModule
import Definitions.hex_27.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicPointTraceDual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.HTLat GlobalTheory.EigenSplit Classical
open scoped TensorProduct NNReal
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EigGlue
variable {p : ℕ} [Fact p.Prime] (C : Type) [Field C] [Algebra ℤ_[p] C] {E : Type} [Field E]
  {T : Type} [AddCommGroup T] [Module ℤ_[p] T] (ρ : 𝓞 E →+* Module.End ℤ_[p] T)
variable {m : ℕ} (ℓ : Fin m → (T →ₗ[ℤ_[p]] ℤ_[p] ⊗[ℤ] 𝓞 E))
namespace GlobalTheory.EigGlue
theorem _root_.solution (j : Fin m) (c : C) (t : T) : coordC C ℓ j (c ⊗ₜ t) = c • inclC C (ℓ j t) := by
  rw [coordC, LinearMap.liftBaseChange_tmul]
  rfl
end GlobalTheory.EigGlue
