-- Prove2me | solution 1 for Formalism.L2.G.Model.rel_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:30:05.862575+00:00
-- url     : https://prove2.me/submissions/cfac616d-8a44-485f-b816-dd617ba7f8a5

import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SwRowGenMonomial
import Definitions.hex_e4.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_ElementaryDivisorBasis
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_51.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SpanTopOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
variable (K : Type) [Field K] (k : ℕ) (ν : Fin k → ℕ)
variable {K k ν}
namespace Formalism.L2.G.Model
theorem _root_.solution {u u' : Module.End K (VK K k ν)} {U U' : Module.End K (PK K k)} (h1 : Rel u U)
    (h2 : Rel u' U') : Rel (u * u') (U * U') := fun x => by
  rw [Module.End.mul_apply, Module.End.mul_apply, h1, h2]
end Formalism.L2.G.Model
