-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittaker.Wt_eq_zero_of_Rop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:58:50.722017+00:00
-- url     : https://prove2.me/submissions/ca9f39bb-da5f-49c3-aaf2-99be646acd4f

import Mathlib
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_3d.hex_68.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_WronskianEqZeroOfModerate
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
import Theorems.hex_d5.hex_91.Thm_GroundTheory_Automorphic_ArchWhittaker_Wt_Rop
import Theorems.hex_36.hex_23.Thm_GroundTheory_Automorphic_ArchWhittaker_Wt_zero
import Theorems.hex_5b.hex_2b.Thm_GroundTheory_Automorphic_ArchWhittaker_exists_Wt_bound_y
import Theorems.hex_4e.hex_ef.Thm_GroundTheory_Automorphic_ArchWhittaker_bT_log_half
import Theorems.hex_57.hex_5a.Thm_GroundTheory_Automorphic_ArchWhittaker_hasDerivAt_Wt_y
import Theorems.hex_a3.hex_24.Thm_GroundTheory_Automorphic_ArchWhittaker_eq_zero_of_first_order


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H}
namespace GroundTheory.Automorphic.ArchWhittaker
theorem _root_.solution {l : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ}
    (hl : hGL2.IsSmoothContinuous (πσ σ) l) {ψ : ℝ → ℂ} {θ : ℝ} (hθ : 0 < θ)
    (hψ : HasDerivAt ψ (I * θ) 0)
    (hW : ∀ (x : ℝ) (w : H), IsSm σ w → lT σ l (σ (nMat x) w) = ψ x * lT σ l w)
    {k : ℤ} {v : H} (hv : IsSm σ v) (hk : v ∈ weightSpace σ k) (hR : Rop σ v = 0) :
    ∀ t, Wt σ l v t = 0 := by
  have hF : ∀ y > 0, HasDerivAt (fun y => Wt σ l v (Real.log y / 2))
      (((((-k : ℤ) : ℝ) / (2 * y) + θ : ℝ) : ℂ) * Wt σ l v (Real.log y / 2)) y := by
    intro y hy
    refine (hasDerivAt_Wt_y hl hψ hW hv hy).congr_deriv ?_
    have e := Wt_Rop hl hψ hW hv hk (Real.log y / 2)
    rw [hR, Wt_zero, bT_log_half hl hψ hW hy] at e
    rw [show Wt σ l (dπ σ lH v) (Real.log y / 2) = -((-2 * θ * y + k) * Wt σ l v (Real.log y / 2)) by
      linear_combination -e]
    have : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    push_cast
    field_simp
    ring
  obtain ⟨C, N, hC⟩ := exists_Wt_bound_y hl hv
  have key := ArchWhittaker.eq_zero_of_first_order (m := -k) (b := θ) hθ hF ⟨C, N, hC⟩
  intro t
  have := key (Real.exp (2 * t)) (Real.exp_pos _)
  rwa [Real.log_exp, mul_div_cancel_left₀ t two_ne_zero] at this
end GroundTheory.Automorphic.ArchWhittaker
