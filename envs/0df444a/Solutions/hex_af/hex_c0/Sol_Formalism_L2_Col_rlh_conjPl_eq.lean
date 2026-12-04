-- Prove2me | solution 1 for Formalism.L2.Col.rlh_conjPl_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:00:07.386903+00:00
-- url     : https://prove2.me/submissions/b4e1468c-b876-44c4-9230-5f13ae31b63f

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_77.hex_8c.Def_Formalism_LocalToGlobal_Columns_RecLevelHost

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP)
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Col
theorem _root_.solution {PP PP' : Pl E} (h : Formalism.L2.DIV.IsConjPl PP PP') : PP' = conjPrime₂ PP := by
  apply HeightOneSpectrum.ext
  ext x
  show x ∈ PP'.asIdeal ↔ cO E x ∈ PP.asIdeal
  exact (h (cO E x) x (by rw [show ((cO E x : 𝓞 E) : E) = star (x : E) from rfl, star_star])).symm
end Formalism.L2.Col
