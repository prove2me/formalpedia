-- Prove2me | solution 1 for PDSmooth.Framework.Supplement.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:32:34.064559+00:00
-- url     : https://prove2.me/submissions/038169e9-ba5c-43f9-a4e1-29755c03b631

import Mathlib
import Definitions.hex_71.hex_80.Def_PDSmooth_Framework_Supplement_Problem
import Definitions.hex_f6.hex_1f.Def_PDSmooth_Framework_Supplement_FOA

open PDSmooth
open PDSmooth.Framework
open PDSmooth.Framework.Supplement

/-- Lemma 5.1, p. 21: under the standing assumptions of §5 and the max-structure (5.2)–(5.4) with
`L_h = L_uu + L_uv²/ρ`, for any `u ∈ U`, `δ > 0` and `v̂ ∈ V` with `h(u) − Ψ̄(u,v̂) ≤ δ/2`, the pair
`(Ψ̄(u,v̂), ∇_uΨ̄(u,v̂))` is a `(δ, 2L_h)`-FOA of `h` at `u`: (5.8) and (5.9) hold for all `u' ∈ U`. -/
theorem solution {UU VV : Type*} [NormedAddCommGroup UU] [NormedSpace ℝ UU] [FiniteDimensional ℝ UU]
    [NormedAddCommGroup VV] [NormedSpace ℝ VV] [FiniteDimensional ℝ VV]
    {U U' Wo : Set UU} {h ζ ω : UU → ℝ} {Lh μ : ℝ} (hS : Sec5Setting U U' Wo h ζ ω Lh μ)
    {V V' : Set VV} {Ψ : UU → VV → ℝ} {Luu Luv ρv : ℝ}
    (hM : MaxStructure U U' h V V' Ψ Luu Luv ρv) (hLh : Lh = Luu + Luv ^ 2 / ρv)
    (u : UU) (hu : u ∈ U) (δ : ℝ) (hδ : 0 < δ) (vhat : VV) (hvhat : vhat ∈ V)
    (happrox : h u - Ψ u vhat ≤ δ / 2) :
    IsFOA h U δ (2 * Lh) u (Ψ u vhat) (fderiv ℝ (fun y => Ψ y vhat) u) := by
      intro u' hu'
      have huU' : u ∈ U' := hS.U_sub hu
      have hu'U' : u' ∈ U' := hS.U_sub hu'
      constructor
      · -- gradient inequality
        have hconv := (hM.Ψ_convex vhat hvhat).comp_affineMap (AffineMap.lineMap u u')
        have h0 : (0:ℝ) ∈ (AffineMap.lineMap u u' : ℝ →ᵃ[ℝ] UU) ⁻¹' U := by
          simp [AffineMap.lineMap_apply_zero, hu]
        have h1 : (1:ℝ) ∈ (AffineMap.lineMap u u' : ℝ →ᵃ[ℝ] UU) ⁻¹' U := by
          simp [AffineMap.lineMap_apply_one, hu']
        have hderiv : HasDerivAt ((fun y => Ψ y vhat) ∘ (AffineMap.lineMap u u' : ℝ →ᵃ[ℝ] UU))
            ((fderiv ℝ (fun y => Ψ y vhat) u) (u' - u)) 0 := by
          have hl : HasDerivAt (fun t : ℝ => (AffineMap.lineMap u u' : ℝ →ᵃ[ℝ] UU) t) (u' - u) 0 := by
            have : (fun t : ℝ => (AffineMap.lineMap u u' : ℝ →ᵃ[ℝ] UU) t) = fun t => u + t • (u' - u) := by
              funext t; rw [AffineMap.lineMap_apply]; simp [vsub_eq_sub, vadd_eq_add, add_comm]
            rw [this]
            simpa using ((hasDerivAt_id (0:ℝ)).smul_const (u' - u)).const_add u
          have hf : HasFDerivAt (fun y => Ψ y vhat) (fderiv ℝ (fun y => Ψ y vhat) u)
              ((AffineMap.lineMap u u' : ℝ →ᵃ[ℝ] UU) 0) := by
            rw [AffineMap.lineMap_apply_zero]
            exact (hM.Ψ_diff vhat hvhat u huU').hasFDerivAt
          exact hf.comp_hasDerivAt 0 hl
        have := hconv.le_slope_of_hasDerivAt h0 h1 zero_lt_one hderiv
        rw [slope_def_field] at this
        simp [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at this
        have hmax : Ψ u' vhat ≤ h u' := (hM.h_max u' hu'U').2 ⟨vhat, hvhat, rfl⟩
        rw [map_sub]
        linarith
      · obtain ⟨⟨v', hv', hv'eq⟩, _⟩ := hM.h_max u' hu'U'
        simp only at hv'eq
        set d := ‖u' - u‖ with hd
        set c := ‖v' - vhat‖ with hc
        have hd0 : 0 ≤ d := norm_nonneg _
        have hc0 : 0 ≤ c := norm_nonneg _
        have hρ := hM.ρv_pos
        have hLuud : 0 ≤ Luu * d :=
          le_trans (norm_nonneg _) (hM.lip_uu u' hu' u hu v' hv')
        have hdesc : ‖Ψ u' v' - Ψ u v' - (fderiv ℝ (fun y => Ψ y v') u) (u' - u)‖ ≤ (Luu * d) * d := by
          refine Convex.norm_image_sub_le_of_norm_fderiv_le' (s := segment ℝ u u')
            (f := fun y => Ψ y v') ?_ ?_ (convex_segment u u') (left_mem_segment ℝ u u')
            (right_mem_segment ℝ u u')
          · intro x hx
            exact hM.Ψ_diff v' hv' x (hS.U_sub (hS.U_convex.segment_subset hu hu' hx))
          · intro x hx
            have hxU : x ∈ U := hS.U_convex.segment_subset hu hu' hx
            have h1 := hM.lip_uu x hxU u hu v' hv'
            have h2 : ‖x - u‖ ≤ d := norm_sub_le_of_mem_segment hx
            have h3 : 0 ≤ ‖x - u‖ := norm_nonneg _
            rcases le_or_gt 0 Luu with hL | hL
            · nlinarith
            · have : d = 0 := by nlinarith
              nlinarith
        have hgrad : ((fderiv ℝ (fun y => Ψ y v') u) - (fderiv ℝ (fun y => Ψ y vhat) u)) (u' - u)
            ≤ Luv * c * d := by
          have h1 := hM.lip_uv u hu v' hv' vhat hvhat
          calc _ ≤ ‖((fderiv ℝ (fun y => Ψ y v') u) - (fderiv ℝ (fun y => Ψ y vhat) u)) (u' - u)‖ :=
                le_abs_self _
            _ ≤ ‖(fderiv ℝ (fun y => Ψ y v') u) - (fderiv ℝ (fun y => Ψ y vhat) u)‖ * d :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ Luv * c * d := mul_le_mul_of_nonneg_right h1 hd0
        have hsc : StrongConcaveOn V ρv (fun v => Ψ u v) := hM.Ψ_strongConcave u hu
        have hconc := hsc.2 hv' hvhat (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
          (show (1/2:ℝ) + 1/2 = 1 by norm_num)
        have hmid : (1/2 : ℝ) • v' + (1/2 : ℝ) • vhat ∈ V :=
          hM.V_convex hv' hvhat (by norm_num) (by norm_num) (by norm_num)
        have hmidle : Ψ u ((1/2 : ℝ) • v' + (1/2 : ℝ) • vhat) ≤ h u :=
          (hM.h_max u huU').2 ⟨_, hmid, rfl⟩
        simp only [smul_eq_mul] at hconc
        have hdesc' := le_trans (le_abs_self _) hdesc
        rw [← hc] at hconc
        rw [ContinuousLinearMap.sub_apply] at hgrad
        have hquad : Luv * c * d - ρv / 4 * c ^ 2 ≤ Luv ^ 2 / ρv * d ^ 2 := by
          have : Luv ^ 2 / ρv * d ^ 2 = (Luv * d) ^ 2 / ρv := by ring
          rw [this, le_div_iff₀ hρ]
          nlinarith [sq_nonneg (ρv * c / 2 - Luv * d)]
        rw [← hv'eq, hLh]
        nlinarith
