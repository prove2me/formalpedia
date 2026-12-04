-- Prove2me | solution 1 for Formalism.L2.KerInert.WAP.mloc_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:03:08.600627+00:00
-- url     : https://prove2.me/submissions/fcef801a-610f-458d-9d01-1dfd1de82f4f

import Mathlib
import Definitions.hex_ac.hex_0e.Def_Formalism_PeriodIntegrals_UnimodGenus
import Definitions.hex_f2.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryApproxFin
import Definitions.hex_11.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryApproxFin
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Definitions.hex_27.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWAPlaces
import Theorems.hex_01.hex_ed.Thm_Formalism_L2_KerInert_WAP_locInt_mul
import Theorems.hex_6f.hex_b7.Thm_Formalism_L2_KerInert_WAP_locInt_sum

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
theorem _root_.solution {M N : Matrix (Fin n) (Fin n) E} (hM : MLoc v M) (hN : MLoc v N) : MLoc v (M * N) := fun i j => by
  rw [Matrix.mul_apply]
  exact locInt_sum _ _ fun k _ => locInt_mul (hM i k) (hN k j)
end Formalism.L2.KerInert.WAP
