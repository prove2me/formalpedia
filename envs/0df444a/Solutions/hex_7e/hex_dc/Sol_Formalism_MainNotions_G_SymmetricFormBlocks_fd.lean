-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.fd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:14:12.826268+00:00
-- url     : https://prove2.me/submissions/0b7c90f1-e47b-42e7-b0b3-dc89d20f931f

import Definitions.hex_3c.hex_64.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockValuationZpOfNumericBound
import Definitions.hex_b6.hex_ad.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ValFactSumLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open Finset Formalism.GM Formalism.GM.M
open scoped Nat
variable (p : ℕ) [hp : Fact p.Prime]
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution {A B x y : ℕ} (hA : A ∣ x !) (hB : B ∣ y !) : A * B ∣ (x + y)! := (mul_dvd_mul hA hB).trans (Nat.factorial_mul_factorial_dvd_factorial_add x y)
end Formalism.MainNotions.G.SymmetricFormBlocks
