-- Prove2me | solution 1 for WorldLine.geodesic_is_straight
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:05:35.542522+00:00
-- url     : https://prove2.me/submissions/76bb3834-e476-4d57-800a-9d39165f7957

import Definitions.hex_04.hex_fd.Def_WorldLine

set_option autoImplicit false

open WorldLine

theorem solution (γ : ℝ → Sp) (hγ : IsGeodesic γ) :
    ∃ a v : Sp, ∀ t : ℝ, γ t = a + t • v := by
  have hC : ContDiff ℝ 2 γ := hγ.1
  have hdiff : Differentiable ℝ γ := hC.differentiable (by norm_num)
  have hvel : ∀ t : ℝ, deriv γ t = deriv γ 0 := by
    intro t
    exact is_const_of_deriv_eq_zero hC.differentiable_deriv_two hγ.2 t 0
  have hdiff_aff : Differentiable ℝ (fun s : ℝ => γ 0 + s • deriv γ 0) :=
    (differentiable_const (γ 0)).add (differentiable_id.smul_const (deriv γ 0))
  have haff : ∀ t : ℝ, deriv (fun s : ℝ => γ 0 + s • deriv γ 0) t = deriv γ 0 := by
    intro t
    simpa using (((hasDerivAt_id t).smul_const (deriv γ 0)).const_add (γ 0)).deriv
  refine ⟨γ 0, deriv γ 0, ?_⟩
  intro t
  have heq : Set.univ.EqOn γ (fun s : ℝ => γ 0 + s • deriv γ 0) := by
    exact isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ
      hdiff.differentiableOn hdiff_aff.differentiableOn
      (fun s _ => (hvel s).trans (haff s).symm) (Set.mem_univ (0 : ℝ)) (by simp)
  exact heq (Set.mem_univ t)

