-- Prove2me | solution 1 for Formalism.IndefR.Tow.OrbStPf.contDiff_pds
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T09:15:25.645875+00:00
-- url     : https://prove2.me/submissions/cf6a0c54-7a75-4502-aa8e-8ef57356f0eb

import Mathlib
import Definitions.hex_6a.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_DifferentiableUpdate
import Theorems.hex_e3.hex_7d.Thm_Formalism_IndefR_Tow_OrbStPf_pds_nil
import Theorems.hex_fa.hex_f9.Thm_Formalism_IndefR_Tow_OrbStPf_pds_cons
import Theorems.hex_22.hex_79.Thm_Formalism_IndefR_Tow_OrbStPf_contDiff_pd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.IndefR.Tow.OrbStPf.pds_nil
attribute [local simp] Formalism.IndefR.Tow.OrbStPf.pds_cons

set_option autoImplicit false
noncomputable section
open scoped ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.OrbStPf
variable {N : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
namespace Formalism.IndefR.Tow.OrbStPf
theorem _root_.solution (L : List (Fin N)) {f : (Fin N → ℝ) → H} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (pds L f) := by
  induction L with
  | nil => simpa using hf
  | cons i L ih => simpa only [pds_cons] using contDiff_pd i ih
end Formalism.IndefR.Tow.OrbStPf
