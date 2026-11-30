-- Prove2me | solution 1 for Formalism.L2.G.sec_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:40:55.121803+00:00
-- url     : https://prove2.me/submissions/5e38f7e9-4a88-4563-8091-27b4f9f23528

import Definitions.hex_c9.hex_ee.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_IdemMulCompl
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable (F : Type) [Field F] [NumberField F] (E : Type) [Field E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n] (w : HeightOneSpectrum (𝓞 F))
namespace Formalism.L2.G
theorem _root_.solution (X : GL n (E ⊗[F] w.adicCompletion F)) :
    (sec F E w X : Matrix n n (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) =
      (1 - epsW F E w) • 1 + mapE F E w (X : Matrix n n (E ⊗[F] w.adicCompletion F)) := rfl
end Formalism.L2.G
