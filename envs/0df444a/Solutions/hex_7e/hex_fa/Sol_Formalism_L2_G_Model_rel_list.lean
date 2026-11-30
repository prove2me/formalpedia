-- Prove2me | solution 1 for Formalism.L2.G.Model.rel_list
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:48:48.632967+00:00
-- url     : https://prove2.me/submissions/5bbd579d-e92c-4f85-8f52-83610fd64b48

import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SwRowGenMonomial
import Definitions.hex_e4.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_ElementaryDivisorBasis
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_51.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SpanTopOf
import Theorems.hex_c3.hex_8e.Thm_Formalism_L2_G_Model_rel_one
import Theorems.hex_7a.hex_20.Thm_Formalism_L2_G_Model_rel_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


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
theorem _root_.solution {I : Type} (l : List I) (f : I → Module.End K (VK K k ν)) (g : I → Module.End K (PK K k))
    (h : ∀ i, Rel (f i) (g i)) : Rel (l.map f).prod (l.map g).prod := by
  induction l with
  | nil => exact rel_one
  | cons i l ih => rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]; exact rel_mul (h i) ih
end Formalism.L2.G.Model
