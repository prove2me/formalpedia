-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.symmetric_commute_abstract_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:50:22.03731+00:00
-- url     : https://prove2.me/submissions/145c7253-447a-4c81-885c-ceaa3473dbcc

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_c9.hex_d1.Thm_Formalism_CohomologicalDescent_Symmetrization_commute_list_prod_of_commute_adjacent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution : SymCommAbstract := by
  intro A _ n x s j hj hx hss hsa hfar
  have hCX : ∀ a : A, Commute s a → Commute (C s) (X - C a : A[X]) := fun a h =>
    ((commute_X (C s)).symm).sub_right (h.map C)
  refine commute_list_prod_of_commute_adjacent (C s) n (fun a => (X - C (x a) : A[X])) j.val hj ?_ ?_
  · obtain ⟨a, ha⟩ : ∃ a, a = x j := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = x ⟨j.val + 1, hj⟩ := ⟨_, rfl⟩
    have hab0 : Commute a b := by rw [ha, hb]; exact hx _ _
    rw [← ha, ← hb] at hsa
    have hsb : s * b = a * s + 1 := by
      have h1 : s * (s * a) * s = s * (b * s - 1) * s := by rw [hsa]
      have h2 : s * (s * a) * s = a * s := by rw [← mul_assoc, hss, one_mul]
      have h3 : s * (b * s - 1) * s = s * b - 1 := by
        rw [mul_sub, sub_mul, mul_one, hss, ← mul_assoc, mul_assoc (s * b), hss, mul_one]
      rw [h2, h3] at h1
      rw [h1]; abel
    show Commute (C s) ((X - C (x ⟨j.val, _⟩)) * (X - C (x ⟨j.val + 1, hj⟩)))
    have hj' : (⟨j.val, by omega⟩ : Fin n) = j := rfl
    rw [hj', ← ha, ← hb]
    have e1 : C s * (X - C a) = (X - C b) * C s + 1 := by
      rw [mul_sub, sub_mul, ← C_mul, hsa, C_sub, C_mul, C_1, X_mul_C]; abel
    have e2 : C s * (X - C b) = (X - C a) * C s - 1 := by
      rw [mul_sub, sub_mul, ← C_mul, hsb, C_add, C_mul, C_1, X_mul_C]; abel
    have hab : (X - C a) * (X - C b) = (X - C b) * (X - C a) :=
      (((Commute.refl (X : A[X])).sub_right (commute_X (C b))).sub_left
        (((commute_X (C a)).symm).sub_right (hab0.map C))).eq
    show C s * ((X - C a) * (X - C b)) = (X - C a) * (X - C b) * C s
    calc C s * ((X - C a) * (X - C b)) = (C s * (X - C a)) * (X - C b) := by rw [mul_assoc]
      _ = ((X - C b) * C s + 1) * (X - C b) := by rw [e1]
      _ = (X - C b) * (C s * (X - C b)) + (X - C b) := by rw [add_mul, one_mul, mul_assoc]
      _ = (X - C b) * ((X - C a) * C s - 1) + (X - C b) := by rw [e2]
      _ = (X - C b) * (X - C a) * C s := by rw [mul_sub, mul_one, mul_assoc]; abel
      _ = _ := by rw [← hab]
  · intro l hl1 hl2
    exact hCX _ (hfar l (fun h => hl1 (by rw [h])) (fun h => hl2 (by rw [h])))
end Formalism.CohomologicalDescent.Symmetrization
