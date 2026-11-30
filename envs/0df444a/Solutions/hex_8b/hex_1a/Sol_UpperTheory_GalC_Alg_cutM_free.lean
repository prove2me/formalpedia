-- Prove2me | solution 1 for UpperTheory.GalC.Alg.cutM_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:33:58.053391+00:00
-- url     : https://prove2.me/submissions/32233586-012b-411e-a2d4-1bce41e6d6fc

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK
import Theorems.hex_66.hex_1a.Thm_UpperTheory_GalC_Alg_cutM_tf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Alg
open Formalism.BasicNotions TensorProduct
variable {O X M : Type} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M]
  (T : Subalgebra O (X → O)) (act : T →ₐ[O] Module.End O M) (S : Set X)
variable [Fintype X] (hs : ∀ x y : X, x ≠ y → ∃ f ∈ T, (f : X → O) x ≠ (f : X → O) y)
include hs
omit hs [Fintype X]
namespace UpperTheory.GalC.Alg
theorem _root_.solution [IsPrincipalIdealRing O] [Module.Free O M] [Module.Finite O M] : Module.Free O (cutM T act S) :=
  haveI := cutM_tf T act S
  inferInstance
end UpperTheory.GalC.Alg
