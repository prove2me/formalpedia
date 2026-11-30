-- Prove2me | solution 1 for Formalism.L2.Col.polOf_fnOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:47:10.613699+00:00
-- url     : https://prove2.me/submissions/101b400a-67b3-4eb6-9bac-ab35b68d1062

import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Forms Matrix MvPolynomial
open Formalism.L2.DIV (VV)
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (G : ι → Matrix (Fin n) (Fin n) ℂ) (sh : ι → ℤ) (o : Frames G) (P : MvPolynomial (ι × Fin n × Fin n) ℂ) :
    polOf G sh o (fnOf G sh (fun τ => (o.1 τ)⁻¹) P) = P := by
  exact LinearMap.congr_fun (LinearMap.exists_leftInverse_of_injective (fnOf G sh fun τ => (o.1 τ)⁻¹)
    (LinearMap.ker_eq_bot.mpr (fnOf_injective G sh _
      (fun τ => by rw [det_nonsing_inv]; exact (isUnit_det_fr o τ).ringInverse) o))).choose_spec P
end Formalism.L2.Col
