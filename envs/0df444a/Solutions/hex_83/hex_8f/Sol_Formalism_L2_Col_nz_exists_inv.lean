-- Prove2me | solution 1 for Formalism.L2.Col.nz_exists_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:06:25.666298+00:00
-- url     : https://prove2.me/submissions/c6d9bc40-a6ab-481a-9442-876a7760ee6c

import Mathlib
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_6a.hex_58.Def_Formalism_LocalToGlobal_Columns_RowFormsNZa
import Theorems.hex_43.hex_d2.Thm_Formalism_L2_Col_nz_exists_star

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Col
theorem _root_.solution {z : 𝓞 E} (hz : star ((z : 𝓞 E) : E) * ((z : 𝓞 E) : E) = 1) :
    ∃ z' : 𝓞 E, z' * z = 1 ∧ ((z' : 𝓞 E) : E) = star ((z : 𝓞 E) : E) := by
  obtain ⟨z', hz'⟩ := nz_exists_star z
  refine ⟨z', ?_, hz'⟩
  apply RingOfIntegers.coe_injective
  have e1 : ((z' * z : 𝓞 E) : E) = ((z' : 𝓞 E) : E) * ((z : 𝓞 E) : E) := map_mul (algebraMap (𝓞 E) E) z' z
  have e2 : ((1 : 𝓞 E) : E) = 1 := map_one (algebraMap (𝓞 E) E)
  show ((z' * z : 𝓞 E) : E) = ((1 : 𝓞 E) : E)
  rw [e1, e2, hz', hz]
end Formalism.L2.Col
