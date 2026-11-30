-- Prove2me | solution 1 for GlobalTheory.LKTrip.simR_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:11:43.188498+00:00
-- url     : https://prove2.me/submissions/db34b2a4-e2db-44ab-8982-f2b7d37616c4

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain
open scoped TensorProduct RestrictedProduct
open GlobalTheory GlobalTheory.LKTrip
variable (F : Type) [Field F] [NumberField F] [IsCMField F] {n : ℕ} (H : Matrix (Fin n) (Fin n) F)
variable {F H}
namespace GlobalTheory.LKTrip
theorem _root_.solution (R : Type) [CommRing R] [Algebra ℚ R] (g : GQpts F H) :
    ((simR R (bc R g) : Rˣ) : R) = algebraMap ℚ R (simQ g : ℚ) := rfl
end GlobalTheory.LKTrip
