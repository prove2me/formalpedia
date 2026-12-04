-- Prove2me | solution 1 for Formalism.L2.KerInert.WAP.toEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:23:53.69356+00:00
-- url     : https://prove2.me/submissions/5ac962e7-7b3b-4972-babd-507ca946045d

import Mathlib
import Definitions.hex_ac.hex_0e.Def_Formalism_PeriodIntegrals_UnimodGenus
import Definitions.hex_f2.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryApproxFin
import Definitions.hex_11.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryApproxFin
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Definitions.hex_27.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWAPlaces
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
theorem solution {n : ℕ} (γ : GL (Fin n) E) (x : PI.UG.Sp E n) :
    toEquiv γ x = (γ : Matrix (Fin n) (Fin n) E) *ᵥ x := by
  simp [toEquiv, Matrix.toLin'_apply]
