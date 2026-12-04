-- Prove2me | solution 1 for Formalism.L2.KerInert.WAP.exists_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:15:15.201956+00:00
-- url     : https://prove2.me/submissions/a4a25b94-712a-4ce0-bd7b-ed2ffac46b5c

import Mathlib
import Definitions.hex_ac.hex_0e.Def_Formalism_PeriodIntegrals_UnimodGenus
import Definitions.hex_f2.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryApproxFin
import Definitions.hex_11.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryApproxFin
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Definitions.hex_27.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWAPlaces
import Theorems.hex_df.hex_8a.Thm_Formalism_L2_KerInert_WAP_lift_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain TensorProduct Matrix
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.WAP
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.KerInert.WAP
theorem _root_.solution (s : 𝓞 E) : ∃ r : 𝓞 (fixF E), phi E r = s * cj E s := by
  apply lift_fixed
  rw [show ((s * cj E s : 𝓞 E) : E) = (s : E) * star (s : E) from rfl, star_mul', star_star, mul_comm]
end Formalism.L2.KerInert.WAP
