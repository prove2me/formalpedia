-- Prove2me | solution 1 for UpperTheory.GalC.Alg.qK_desc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:36:41.453524+00:00
-- url     : https://prove2.me/submissions/4cf60501-0222-4e53-b3d3-e65aa1a2565f

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK
import Theorems.hex_0a.hex_49.Thm_UpperTheory_GalC_Alg_qK_comm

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
theorem _root_.solution (β : Module.End O M) (h : ∀ f : T, β * act f = act f * β) (v : FractionRing O ⊗[O] M) :
    (desc T act S β h).baseChange (FractionRing O) (qK T act S v) =
      qK T act S (β.baseChange (FractionRing O) v) := qK_comm T act S (desc_mk T act S β h) v
end UpperTheory.GalC.Alg
