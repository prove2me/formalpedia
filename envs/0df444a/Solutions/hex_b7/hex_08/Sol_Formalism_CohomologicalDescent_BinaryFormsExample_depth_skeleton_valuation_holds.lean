-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.depth_skeleton_valuation_holds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T07:34:11.949176+00:00
-- url     : https://prove2.me/submissions/fc1e218b-ebeb-42e7-8ae8-91f235130669

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_9b.hex_eb.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_depth_skeleton_second_form_holds
import Theorems.hex_06.hex_1d.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_valuation_unit_holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization
theorem Dn_ne_zero_aux (p w i q : ℕ) (lam2 : Fin q → ℕ) : LD.Dn p w i lam2 ≠ 0 := by
  unfold LD.Dn
  refine Finset.prod_ne_zero_iff.mpr (fun k _ => ?_)
  by_cases hk : (w : ℤ) - ((k : ℤ) - (q : ℤ)) = 0
  · have hc : (k : ℤ) - (q : ℤ) = (w : ℤ) := by linarith
    have hmu : LD.mu p w i lam2 ((k : ℤ) - (q : ℤ)) = 0 := by
      rw [hc]
      unfold LD.mu
      refine le_antisymm (Finset.sup_le fun τ hτ => ?_) (Nat.zero_le _)
      exact le_of_eq (Finset.mem_filter.mp hτ).2.2.2.2
    rw [hmu, pow_zero]; exact one_ne_zero
  · exact pow_ne_zero _ hk
theorem solution : LemmaDSkeleton2Val := by
  intro O K V P q _ _ _ _ _ _ _ _ _ _ S B n w lam2 DelL Mt xi lam l e i' hl hunit hIn ν hν v hvdual hvrange hvwt
  obtain ⟨η, hη, hD⟩ := valuation_unit_holds O l hl hunit _ (Dn_ne_zero_aux (Fintype.card P) w n q lam2)
  have := (depth_skeleton_second_form_holds O K V P q S B n w lam2 DelL Mt xi lam (l : O) e i' hIn ν hν v
    hvdual hvrange hvwt).2 _ η hη (by exact_mod_cast hD)
  exact this

