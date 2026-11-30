-- Prove2me | solution 1 for Formalism.L2.Th1.B.Iso.fExp_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:42:07.777577+00:00
-- url     : https://prove2.me/submissions/59dad5b7-7963-4754-b7ff-6997fd5c8cd7

import Mathlib
import Definitions.hex_df.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalD
import Definitions.hex_9e.hex_04.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementI
import Definitions.hex_19.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_LinearCoeffLogShiftedWeierstrass
import Theorems.hex_43.hex_84.Thm_Formalism_L2_Th1_B_Iso_fExp_zero
import Theorems.hex_31.hex_08.Thm_Formalism_L2_Th1_B_ParO_fExp_zero
import Theorems.hex_43.hex_a7.Thm_Formalism_L2_Th1_B_fExp_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.Iso
open PowerSeries
open Formalism.L2.Th1.C (wpShift HasSecondLogDeriv)
variable {K : Type} [Field K] [CharZero K]
namespace Formalism.L2.Th1.B.Iso
theorem _root_.solution {f : PowerSeries K} (hf : constantCoeff f = 0) (n : ℕ) :
    fExp (n • f) = fExp f ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero, fExp_zero]
  | succ m ih =>
    have hm : constantCoeff (m • f) = 0 := by rw [map_nsmul, hf, smul_zero]
    rw [succ_nsmul, fExp_add hm hf, ih, pow_succ]
end Formalism.L2.Th1.B.Iso
