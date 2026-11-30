-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.unitary_stabilizer_haar_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:48:02.730257+00:00
-- url     : https://prove2.me/submissions/bcf5dcd4-3930-47a6-9a4c-ebcc39bc6e0d

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Theorems.hex_c6.hex_83.Thm_Formalism_MainNotions_S_Inh_one_mem_unitary_stabilizer_set
import Theorems.hex_84.hex_d7.Thm_Formalism_MainNotions_S_Inh_unitary_stabilizer_mul_mem
import Theorems.hex_a5.hex_fe.Thm_Formalism_MainNotions_S_Inh_unitary_stabilizer_inv_mem
import Theorems.hex_0e.hex_fa.Thm_Formalism_MainNotions_S_Inh_unitary_stabilizer_closed
import Theorems.hex_fb.hex_07.Thm_Formalism_MainNotions_S_Inh_haar_measure_closed_subgroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Matrix MeasureTheory
open scoped ContDiff
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
variable {k r : ℕ}
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) : ∃ μ : Measure (Mt k r), Formalism.MainNotions.S.IsHaarOn (UWset k r z) μ :=
  haar_measure_closed_subgroup _ (one_mem_unitary_stabilizer_set _) (unitary_stabilizer_mul_mem _) (fun a => Hpk k r * aᴴ * Hpk k r)
    ((continuous_const.matrix_mul continuous_id.matrix_conjTranspose).matrix_mul continuous_const)
    (unitary_stabilizer_inv_mem _) (unitary_stabilizer_closed _)
end Formalism.MainNotions.S.Inh
