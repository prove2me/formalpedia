-- Prove2me | solution 1 for Formalism.L2.KerInert.WAP.mloc_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:06:31.989798+00:00
-- url     : https://prove2.me/submissions/499f4042-9643-49b3-84e9-8623a96fd82f

import Mathlib
import Definitions.hex_ac.hex_0e.Def_Formalism_PeriodIntegrals_UnimodGenus
import Definitions.hex_f2.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryApproxFin
import Definitions.hex_11.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryApproxFin
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Definitions.hex_27.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWAPlaces
import Theorems.hex_88.hex_21.Thm_Formalism_L2_KerInert_WAP_locInt_star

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
variable {v : HeightOneSpectrum (𝓞 (fixF E))} {n : ℕ}
namespace Formalism.L2.KerInert.WAP
theorem _root_.solution {M : Matrix (Fin n) (Fin n) E} (hM : MLoc v M) : MLoc v (star M) := fun i j => by
  rw [Matrix.star_apply]
  exact locInt_star (hM j i)
end Formalism.L2.KerInert.WAP
