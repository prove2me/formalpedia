-- Prove2me | solution 1 for P2M_GlobalTheory_UStab__U_mul_0fd331b41c00
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:35:34.918493+00:00
-- url     : https://prove2.me/submissions/2c223e2a-a2c5-491e-919b-52013dd5a457

import Mathlib
import Definitions.hex_5b.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LandherrCSA
import Definitions.hex_39.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryConjugateLocal
import Theorems.hex_23.hex_6b.Thm_P2M_GlobalTheory_UStab__U_val_ae6446f230fe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UStab
open GlobalTheory.HermCSA
open scoped TensorProduct
variable {R : Type} [Ring R] (σ : R →+ R)
namespace GlobalTheory.UStab
theorem _root_.solution (hm : ∀ x y, σ (x * y) = σ y * σ x) (hi : ∀ x, σ (σ x) = x) (u v : Rˣ) :
    σU σ hm hi (u * v) = σU σ hm hi v * σU σ hm hi u := by
  ext; simp only [Units.val_mul, ← σU_val σ hm hi, hm]
end GlobalTheory.UStab
