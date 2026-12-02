-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LC.AntiStep_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T08:38:22.151836+00:00
-- url     : https://prove2.me/submissions/84c379c2-521a-48f0-a07f-6afbca105c32

import Definitions.hex_e3.hex_a6.Def_Formalism_PieriBlockIdeals_StatementLC
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_cb.hex_95.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_PermutationWeightInvariant
import Theorems.hex_5b.hex_0b.Thm_Formalism_CohomologicalDescent_Symmetrization_swap_mul_jucysMurphy_eq_sub_one
import Theorems.hex_5a.hex_07.Thm_Formalism_CohomologicalDescent_Symmetrization_swap_adjacent_commute_jucysMurphy_far
import Theorems.hex_14.hex_c3.Thm_Formalism_CohomologicalDescent_LC_commute_casimir_zero
import Theorems.hex_9e.hex_2e.Thm_Formalism_CohomologicalDescent_LC_lc_c_ss
import Theorems.hex_f7.hex_e2.Thm_Formalism_CohomologicalDescent_LC_NoWt_of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LC
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample

theorem solution (h : NoTuple) : AntiStep := by
  intro K P M q _ _ _ _ _ EM n lam2 htop c z j hj hz hc hnot
  set j1 : Fin n := ⟨j.val + 1, hj⟩ with hj1
  set s : Module.End K (Tens (Fin q) P M n) := permY K (Equiv.swap j j1) with hs
  have hss : ∀ x, s (s x) = x := fun x => by
    have := lc_c_ss (k := K) (R := Fin q) (P := P) (M := M) j j1
    rw [← Module.End.mul_apply, this]; rfl
  have hR := swap_mul_jucysMurphy_eq_sub_one K (P := P) EM j hj
  have hRw : ∀ w, s (xJM K EM j w) = xJM K EM j1 (s w) - w := fun w => by
    have := congrArg (fun T : Module.End K (Tens (Fin q) P M n) => T w) hR
    simpa [Module.End.mul_apply, LinearMap.sub_apply] using this
  have hA : ∀ x, xJM K EM j (s x) = s (xJM K EM j1 x) - x := by
    intro x
    have h := hRw (s x)
    rw [hss] at h
    have := congrArg s h
    rw [hss, map_sub, hss] at this
    exact this
  have hB : ∀ w, xJM K EM j1 (s w) = s (xJM K EM j w) + w := by
    intro w; rw [hRw]; abel
  have hjj1 : j ≠ j1 := by intro h; have := congrArg Fin.val h; simp [hj1] at this
  refine eq_neg_of_add_eq_zero_left ?_
  apply NoWt_of h K P M q EM n lam2 htop (c ∘ Equiv.swap j j1) (s z + z) ⟨?_, ?_⟩ hnot
  · have hcom := commute_casimir_zero (k := K) (R := Fin q) (P := P) (M := M) (n := n) EM s
      (fun a b => LinearMap.ext fun x => funext fun g => rfl)
    have hC : Cas K EM 0 (s z) = s (Cas K EM 0 z) := by
      rw [← Module.End.mul_apply, ← hcom.eq, Module.End.mul_apply]
    rw [map_add, hC, hz.1, map_smul, smul_add]
  · intro l
    by_cases hl : l = j
    · subst hl
      simp only [Function.comp_apply, Equiv.swap_apply_left]
      rw [map_add, hA, hz.2, hz.2, map_smul, hc]
      push_cast
      simp only [smul_add, sub_smul, one_smul]
      abel
    · by_cases hl1 : l = j1
      · subst hl1
        simp only [Function.comp_apply, Equiv.swap_apply_right]
        rw [map_add, hB, hz.2, hz.2, map_smul, hc]
        push_cast
        simp only [smul_add, sub_smul, one_smul]
        abel
      · simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hl hl1]
        have hcm := swap_adjacent_commute_jucysMurphy_far K (P := P) EM j hj l hl hl1
        have : xJM K EM l (s z) = s (xJM K EM l z) := by
          rw [← Module.End.mul_apply, ← hcm.eq, Module.End.mul_apply]
        rw [map_add, this, hz.2, map_smul, smul_add]

