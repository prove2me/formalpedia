-- Prove2me | solution 1 for Formalism.L2.KerInert.WAP.locInt_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:20:15.518575+00:00
-- url     : https://prove2.me/submissions/c99d6f1c-bf2d-4d4d-908f-055f786b7f01

import Mathlib
import Definitions.hex_ac.hex_0e.Def_Formalism_PeriodIntegrals_UnimodGenus
import Definitions.hex_f2.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryApproxFin
import Definitions.hex_11.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryApproxFin
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Definitions.hex_27.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWAPlaces
import Theorems.hex_3c.hex_32.Thm_Formalism_L2_KerInert_WAP_locInt_add
import Theorems.hex_29.hex_37.Thm_Formalism_L2_KerInert_WAP_locInt_neg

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
variable {v : HeightOneSpectrum (𝓞 (fixF E))}
namespace Formalism.L2.KerInert.WAP
theorem _root_.solution {e₁ e₂ : E} (h₁ : LocInt v e₁) (h₂ : LocInt v e₂) : LocInt v (e₁ - e₂) := by
  rw [sub_eq_add_neg]
  exact locInt_add h₁ (locInt_neg h₂)
end Formalism.L2.KerInert.WAP
