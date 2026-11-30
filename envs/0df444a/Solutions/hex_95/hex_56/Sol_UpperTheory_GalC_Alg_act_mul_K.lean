-- Prove2me | solution 1 for UpperTheory.GalC.Alg.act_mul_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:43:12.498182+00:00
-- url     : https://prove2.me/submissions/4341b752-3241-4e1a-bee6-743a7d4cd68f

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK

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
namespace UpperTheory.GalC.Alg
theorem _root_.solution (f g : T) (v : FractionRing O ⊗[O] M) : (act f).baseChange (FractionRing O) ((act g).baseChange (FractionRing O) v) =
    (act (f * g)).baseChange (FractionRing O) v := by
  rw [map_mul, LinearMap.baseChange_mul]; rfl
end UpperTheory.GalC.Alg
