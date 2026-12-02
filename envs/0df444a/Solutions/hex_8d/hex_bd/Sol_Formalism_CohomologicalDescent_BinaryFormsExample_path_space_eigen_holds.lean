-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.path_space_eigen_holds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T07:56:44.868539+00:00
-- url     : https://prove2.me/submissions/4a86f85b-3b5a-4e49-ac30-19d49a4d3c50

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_9e.hex_9f.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_path_eigen_holds
import Theorems.hex_b7.hex_ed.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_path_shape_holds
import Theorems.hex_88.hex_da.Thm_Formalism_CohomologicalDescent_Symmetrization_descendToCoinvariants_toSym
import Theorems.hex_e6.hex_30.Thm_Formalism_CohomologicalDescent_Symmetrization_commute_coeff_of_commute_C
import Theorems.hex_87.hex_4f.Thm_Formalism_CohomologicalDescent_Symmetrization_lowering_operators_commute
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

theorem solution : PathSpaceEigen := by
  intro K P M q _ _ _ _ _ _ EM hEM n lam2 tau a z hz
  set T : Module.End K (Tens (Fin q) P M n) :=
    (AApoly K EM n : (Module.End K (Tens (Fin q) P M n))[X]).coeff a.val with hT
  set c : K := (((shapePoly lam2 tau).coeff a.val : ℤ) : K) with hc
  have hperm : ∀ σ, Commute (perm K σ) T := fun σ =>
    Symmetrization.commute_coeff_of_commute_C _ _
      (Symmetrization.lowering_operators_commute K (Fin q) P M EM hEM n σ).2.1 a.val
  have hspan : ∀ y ∈ PathSpace K EM n lam2 tau, T y = c • y := by
    intro y hy
    refine Submodule.span_induction (p := fun y _ => T y = c • y) ?_ (by simp)
      (fun x y _ _ hx hy => by rw [map_add, hx, hy, smul_add])
      (fun r x _ hx => by rw [map_smul, hx, smul_comm]) hy
    rintro y ⟨κ, ρ, hpath, hcas⟩
    have h1 := (path_eigen_holds K P M q EM n κ ρ hpath.step y hcas).2 a.val
    rw [hT, h1, (path_shape_holds q n lam2 tau κ ρ hpath).1]
  obtain ⟨z0, hz0, he⟩ := hz
  rw [← Symmetrization.descendToCoinvariants_toSym T hperm z, ← he,
    Symmetrization.descendToCoinvariants_toSym T hperm z0, hspan z0 hz0, map_smul]

