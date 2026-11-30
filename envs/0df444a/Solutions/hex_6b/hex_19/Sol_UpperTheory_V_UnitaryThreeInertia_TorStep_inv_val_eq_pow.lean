-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.TorStep.inv_val_eq_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:14:14.728143+00:00
-- url     : https://prove2.me/submissions/fb099e8b-9b95-496f-a573-69099032857c

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_bd.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TorStep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.TorStep
variable {R : Type} [CommRing R]
namespace UpperTheory.V.UnitaryThreeInertia.TorStep
theorem _root_.solution [Finite R] (z : GL (Fin 3) R) :
    ∃ k : ℕ, ((z⁻¹ : GL (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) = (z : Matrix (Fin 3) (Fin 3) R) ^ k := by
  refine ⟨orderOf z - 1, ?_⟩
  rw [← Units.val_pow_eq_pow_val]
  congr 1
  rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel (orderOf_pos z), pow_orderOf_eq_one]
end UpperTheory.V.UnitaryThreeInertia.TorStep
