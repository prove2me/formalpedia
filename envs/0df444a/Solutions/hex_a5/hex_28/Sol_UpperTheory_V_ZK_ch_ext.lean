-- Prove2me | solution 1 for UpperTheory.V.ZK.ch_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:31:57.915381+00:00
-- url     : https://prove2.me/submissions/b4f0c7b4-1533-4eab-9cc1-4466445fd93e

import Definitions.hex_d0.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_HasVal
import Definitions.hex_8e.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_ToInhPartialProd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.ZK
variable (A : Type) [CommRing A] {G : Type}
namespace UpperTheory.V.ZK
theorem _root_.solution {n : ℕ} {M : Type} [AddCommGroup M] [Module A M] {f g : Ch A G n →ₗ[A] M}
    (h : ∀ x, f (Finsupp.single x 1) = g (Finsupp.single x 1)) (z : Ch A G n) : f z = g z := by
  have : f = g := Finsupp.lhom_ext' fun x => LinearMap.ext_ring (h x)
  rw [this]
end UpperTheory.V.ZK
