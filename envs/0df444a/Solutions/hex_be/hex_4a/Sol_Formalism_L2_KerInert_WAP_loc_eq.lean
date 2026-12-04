-- Prove2me | solution 1 for Formalism.L2.KerInert.WAP.loc_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:11:19.543282+00:00
-- url     : https://prove2.me/submissions/caf2aafe-a973-4ad9-89ca-3f2e8537d4c9

import Mathlib
import Definitions.hex_ac.hex_0e.Def_Formalism_PeriodIntegrals_UnimodGenus
import Definitions.hex_f2.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryApproxFin
import Definitions.hex_11.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryApproxFin
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Definitions.hex_27.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWAPlaces
import Theorems.hex_84.hex_d1.Thm_Formalism_L2_KerInert_WAP_hcompl_eq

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
theorem _root_.solution (P P' : Ideal (𝓞 E)) (hP : P.IsPrime) (hP' : P'.IsPrime)
    (h : P.comap (phi E) = P'.comap (phi E)) {n : ℕ} (N : Submodule (𝓞 E) (PI.UG.Sp E n)) :
    PI.UG.loc (K := E) P N = PI.UG.loc (K := E) P' N := by
  unfold PI.UG.loc
  rw [hcompl_eq P P' hP hP' h]
end Formalism.L2.KerInert.WAP
