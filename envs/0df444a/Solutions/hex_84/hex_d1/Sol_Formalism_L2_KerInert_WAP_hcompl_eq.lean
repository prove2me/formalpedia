-- Prove2me | solution 1 for Formalism.L2.KerInert.WAP.hcompl_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:58:22.701863+00:00
-- url     : https://prove2.me/submissions/3a45e1e6-dc63-403e-a26a-2aada1850575

import Mathlib
import Definitions.hex_ac.hex_0e.Def_Formalism_PeriodIntegrals_UnimodGenus
import Definitions.hex_f2.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryApproxFin
import Definitions.hex_11.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryApproxFin
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Definitions.hex_27.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWAPlaces
import Theorems.hex_47.hex_86.Thm_Formalism_L2_KerInert_WAP_exists_norm
import Theorems.hex_ca.hex_5a.Thm_Formalism_L2_KerInert_WAP_gen_iff
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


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
    (h : P.comap (phi E) = P'.comap (phi E)) :
    PI.UG.hcompl (K := E) P = PI.UG.hcompl (K := E) P' := by
  unfold PI.UG.hcompl
  congr 1
  ext s
  obtain ⟨r, hr⟩ := exists_norm s
  show (s ∉ P ∧ _) ↔ (s ∉ P' ∧ _)
  rw [gen_iff P hP s r hr, gen_iff P' hP' s r hr, h]
end Formalism.L2.KerInert.WAP
