-- Prove2me | solution 1 for Formalism.L2.Th1.B.Iso.fExp_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:42:21.241129+00:00
-- url     : https://prove2.me/submissions/145f3889-30ac-418a-acdb-43a5addfbd78

import Mathlib
import Definitions.hex_df.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalD
import Definitions.hex_9e.hex_04.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementI
import Definitions.hex_19.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_LinearCoeffLogShiftedWeierstrass
import Theorems.hex_43.hex_84.Thm_Formalism_L2_Th1_B_Iso_fExp_zero
import Theorems.hex_31.hex_08.Thm_Formalism_L2_Th1_B_ParO_fExp_zero
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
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
theorem _root_.solution {ι : Type} (s : Finset ι) (f : ι → PowerSeries K)
    (hf : ∀ i, constantCoeff (f i) = 0) : fExp (∑ i ∈ s, f i) = ∏ i ∈ s, fExp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, fExp_zero]
  | insert a s ha ih =>
    have hs : constantCoeff (∑ i ∈ s, f i) = 0 := by
      rw [map_sum]; exact Finset.sum_eq_zero fun i _ => hf i
    rw [Finset.sum_insert ha, Finset.prod_insert ha, fExp_add (hf a) hs, ih]
end Formalism.L2.Th1.B.Iso
