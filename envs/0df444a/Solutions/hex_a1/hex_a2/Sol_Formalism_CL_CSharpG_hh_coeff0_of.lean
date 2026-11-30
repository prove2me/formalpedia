-- Prove2me | solution 1 for Formalism.CL.CSharpG.hh_coeff0_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T18:56:28.434444+00:00
-- url     : https://prove2.me/submissions/1d9c6fd7-90e9-4e2a-a53d-65c1ec8732f4

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PowerSeries
noncomputable section
open Formalism Formalism.CL
open Formalism.CL.CSharpG
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.CL.CSharpG
theorem _root_.solution {g : ℕ} (h0 : coeff 0 (uu p g) = 0 ∨ coeff 0 (uu p g) = 1) :
    coeff 0 (hh p g) = 0 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  rw [hh, coeff_C_mul, coeff_zero_eq_constantCoeff_apply, map_sub, map_pow, map_pow,
    ← coeff_zero_eq_constantCoeff_apply]
  rcases h0 with h | h <;> rw [h]
  · rw [zero_pow (by omega), zero_pow (by omega), sub_zero, mul_zero]
  · rw [one_pow, one_pow, sub_self, mul_zero]
end Formalism.CL.CSharpG
