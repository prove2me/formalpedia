-- Prove2me | solution 1 for Formalism.L2.KerInert.WAP.locInt_star
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:34:22.089479+00:00
-- url     : https://prove2.me/submissions/db05f61e-39df-4e31-9608-74aec11f62a4

import Mathlib
import Definitions.hex_ac.hex_0e.Def_Formalism_PeriodIntegrals_UnimodGenus
import Definitions.hex_f2.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryApproxFin
import Definitions.hex_11.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryApproxFin
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Definitions.hex_27.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWAPlaces
import Theorems.hex_87.hex_75.Thm_Formalism_L2_KerInert_WAP_star_phi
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
theorem solution {e : E} (h : LocInt v e) : LocInt v (star e) := by
  obtain ⟨a, s, hs, h⟩ := h
  refine ⟨cj E a, s, hs, ?_⟩
  rw [← star_phi s, ← star_mul', h]
  rfl
