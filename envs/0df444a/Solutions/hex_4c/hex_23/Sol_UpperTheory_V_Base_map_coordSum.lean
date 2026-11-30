-- Prove2me | solution 1 for UpperTheory.V.Base.map_coordSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:57:22.727189+00:00
-- url     : https://prove2.me/submissions/7da000e8-d13c-4079-bf12-6250edc66968

import Definitions.hex_31.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_RestrictionMemInvariantH1
import Definitions.hex_0c.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_ContinuousCocycleMapApply
import Theorems.hex_75.hex_8d.Thm_UpperTheory_V_Base_coordSum_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.Gal TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Base
variable {R O ι N N' : Type} [CommRing R] [CommRing O] [Algebra R O] [Fintype ι] [AddCommGroup N] [Module R N]
  [AddCommGroup N'] [Module O N'] [Module R N'] [IsScalarTower R O N']
namespace UpperTheory.V.Base
theorem _root_.solution (b : Module.Basis ι R O) (j : N →ₗ[R] N') (f : N → N) (f' : N' →ₗ[O] N')
    (h : ∀ x, j (f x) = f' (j x)) (x : ι → N) : f' (coordSum b j x) = coordSum b j fun i => f (x i) := by
  simp [coordSum_apply, h]
end UpperTheory.V.Base
