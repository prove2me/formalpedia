-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.shape_divisibility_field_holds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T07:29:32.112089+00:00
-- url     : https://prove2.me/submissions/5a1bdacb-32fa-4170-8fdd-ff975375f885

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_63.hex_a5.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_shape_coefficient_holds
import Theorems.hex_b0.hex_10.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_mem_shapes_holds
import Theorems.hex_76.hex_ef.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_shape_eval_zero_holds
import Theorems.hex_5f.hex_ea.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_eval_map_intCast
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
theorem row_regroup_aux {q w i : ℕ} (lam2 τ : Fin q → ℕ) (a : Fin q) (hτ : τ a ≤ w + i) :
    ∏ j ∈ Finset.Ico (lam2 a) (τ a), (X - C ((j : ℤ) - (a.val : ℤ)) : ℤ[X]) =
      ∏ k ∈ Finset.range (q + w + i), (X - C ((k : ℤ) - (q : ℤ))) ^
        (if (lam2 a : ℤ) ≤ ((k : ℤ) - (q : ℤ)) + (a.val : ℤ) ∧ ((k : ℤ) - (q : ℤ)) + (a.val : ℤ) < (τ a : ℤ)
          then 1 else 0) := by
  simp only [pow_ite, pow_one, pow_zero]
  rw [← Finset.prod_filter]
  have ha := a.isLt
  refine Finset.prod_bij' (fun j _ => j + q - a.val) (fun k _ => k + a.val - q) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Ico] at hj
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_, ?_⟩ <;> push_cast [show a.val ≤ j + q by omega] <;> omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    simp only [Finset.mem_Ico]
    omega
  · intro j hj; simp only [Finset.mem_Ico] at hj; omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    omega
  · intro j hj
    simp only [Finset.mem_Ico] at hj
    congr 2
    push_cast [show a.val ≤ j + q by omega]
    ring
theorem solution : ShapeDvdField := by
  intro O K _ _ _ p w i q lam2 hle
  have hdvd : ∀ τ ∈ LD.shapes p w i lam2, shapePoly lam2 τ ∣ DnPoly p w i lam2 := by
    intro τ hτ
    have hb : ∀ a, τ a ≤ w + i := by
      intro a
      have h1 := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hτ).1) a
      have h2 := hle a
      rw [Finset.mem_Icc] at h1; omega
    rw [shapePoly, Finset.prod_congr rfl (fun a _ => row_regroup_aux (w := w) (i := i) lam2 τ a (hb a)),
      Finset.prod_comm]
    simp only [Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_dvd_prod_of_dvd _ _ (fun k _ => pow_dvd_pow _ ?_)
    have : (∑ a : Fin q, if (lam2 a : ℤ) ≤ ((k : ℤ) - (q : ℤ)) + (a.val : ℤ) ∧
        ((k : ℤ) - (q : ℤ)) + (a.val : ℤ) < (τ a : ℤ) then 1 else 0) =
        LD.boxesOfContent lam2 τ ((k : ℤ) - (q : ℤ)) := by
      simp [LD.boxesOfContent, Finset.sum_boole]
    rw [this]
    exact Finset.le_sup (f := fun τ => LD.boxesOfContent lam2 τ ((k : ℤ) - (q : ℤ))) hτ
  have hmap : ((DnPoly p w i lam2).map (Int.castRingHom O)).map (algebraMap O K) =
      (DnPoly p w i lam2).map (Int.castRingHom K) := by
    rw [Polynomial.map_map]; congr 1; ext; simp
  refine ⟨fun τ hτ => ?_, ?_, fun τ hτA hτ => ?_⟩
  · have hA := ((mem_shapes_holds p w i q lam2 τ).mp hτ).1
    rw [shape_coefficient_holds K p i q lam2 τ hA, hmap]
    exact Polynomial.map_dvd _ (hdvd τ hτ)
  · have := eval_map_intCast (A := O) (DnPoly p w i lam2) (w : ℤ)
    push_cast at this
    rw [this]
    congr 1
    simp [DnPoly, LD.Dn, eval_prod]
  · rw [shape_coefficient_holds K p i q lam2 τ hτA]
    have := eval_map_intCast (A := K) (shapePoly lam2 τ) (w : ℤ)
    push_cast at this
    rw [this]
    have hne : LD.boxesOfContent lam2 τ (w : ℤ) ≠ 0 := by
      intro h0; exact hτ ((mem_shapes_holds p w i q lam2 τ).mpr ⟨hτA, h0⟩)
    rw [(shape_eval_zero_holds q lam2 τ (w : ℤ)).mpr hne]
    simp

