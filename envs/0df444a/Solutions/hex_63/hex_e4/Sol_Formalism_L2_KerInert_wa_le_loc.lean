-- Prove2me | solution 1 for Formalism.L2.KerInert.wa_le_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:50:44.470396+00:00
-- url     : https://prove2.me/submissions/b051ad9d-5ecf-4363-ad1d-365a7374d05a

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_9a.hex_a6.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnimodGenus
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.KerInert
theorem _root_.solution (P : Ideal (𝓞 E)) {n : ℕ} (N : Submodule (𝓞 E) (PI.UG.Sp E n)) : N ≤ PI.UG.loc (K := E) P N :=
  fun x hx => ⟨1, Submonoid.one_mem _, by rwa [one_smul]⟩
end Formalism.L2.KerInert
