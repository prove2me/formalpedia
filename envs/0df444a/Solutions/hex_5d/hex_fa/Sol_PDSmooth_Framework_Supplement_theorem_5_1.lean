-- Prove2me | solution 1 for PDSmooth.Framework.Supplement.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:33:36.86354+00:00
-- url     : https://prove2.me/submissions/5de2fe44-16a4-4ec3-b434-0d383cb9c482

import Mathlib
import Definitions.hex_71.hex_80.Def_PDSmooth_Framework_Supplement_Problem
import Definitions.hex_f6.hex_1f.Def_PDSmooth_Framework_Supplement_FOA
import Definitions.hex_10.hex_20.Def_PDSmooth_Framework_Supplement_Alg2

open PDSmooth
open PDSmooth.Framework
open PDSmooth.Framework.Supplement

open PDSmooth.Framework

/-- Theorem 5.1, p. 24 (the case `μ = 0`): for a run of Algorithm 2 with `α₀ = 1`,
`α_t = (2t + 3)/4` (`t ≥ 1`) (5.23):
(5.24) if the oracle outputs are `(δ_t, L̄)`-FOAs, then for every minimizer `u*` of `P` on `U` and
every `t ≥ 0`, `P(z_t) − P* ≤ 4L̄D(u*,u₀)/(t + 2)² + Σ_{i≤t}(i + 2)²δ_i/(t + 2)²`;
(5.25)–(5.26) if `U` is bounded, `h` has the max-structure with `L_h = L_uu + L_uv²/ρ`, `L̄ = 2L_h`, and
the oracle is `(Ψ̄(u_t,v_t), ∇_uΨ̄(u_t,v_t))` with `v_t ∈ V`, `h(u_t) − Ψ̄(u_t,v_t) ≤ δ_t/2` (5.21), then
`Ω(u₀) < +∞` and `Δ̄(z_t, v̄_t) = P(z_t) − Ξ(v̄_t) ≤ 8L_hΩ(u₀)/(t + 2)² + Σ_{i≤t}(i + 2)²δ_i/(t + 2)²`,
stated against every `x ∈ U` in the infimum defining `Ξ`. -/
theorem solution {UU VV : Type*} [NormedAddCommGroup UU] [NormedSpace ℝ UU] [FiniteDimensional ℝ UU]
    [NormedAddCommGroup VV] [NormedSpace ℝ VV] [FiniteDimensional ℝ VV]
    {U U' Wo : Set UU} {h ζ ω : UU → ℝ} {Lh μ : ℝ} (hS : Sec5Setting U U' Wo h ζ ω Lh μ)
    (hμ : μ = 0)
    (Lbar : ℝ) (α δ hhat : ℕ → ℝ) (ghat s : ℕ → UU →L[ℝ] ℝ) (u ubar z w : ℕ → UU)
    (hα0 : α 0 = 1) (hα : ∀ t : ℕ, 1 ≤ t → α t = (2 * (t : ℝ) + 3) / 4)
    (hrun : IsAlg2Run U Wo ζ ω μ Lh Lbar α δ hhat ghat s u ubar z w) :
    ((∀ t, IsFOA h U (δ t) Lbar (u t) (hhat t) (ghat t)) →
      ∀ ustar ∈ U, (∀ x ∈ U, Pobj h ζ ω μ ustar ≤ Pobj h ζ ω μ x) →
      ∀ t : ℕ, Pobj h ζ ω μ (z t) - Pobj h ζ ω μ ustar
        ≤ 4 * Lbar * bregman ω ustar (u 0) / ((t : ℝ) + 2) ^ 2
          + (∑ i ∈ Finset.range (t + 1), ((i : ℝ) + 2) ^ 2 * δ i) / ((t : ℝ) + 2) ^ 2) ∧
    (∀ (V V' : Set VV) (Ψ : UU → VV → ℝ) (Luu Luv ρv : ℝ) (v : ℕ → VV),
      MaxStructure U U' h V V' Ψ Luu Luv ρv → Lh = Luu + Luv ^ 2 / ρv →
      Bornology.IsBounded U → Lbar = 2 * Lh →
      (∀ t, v t ∈ V) → (∀ t, h (u t) - Ψ (u t) (v t) ≤ δ t / 2) →
      (∀ t, hhat t = Ψ (u t) (v t) ∧ ghat t = fderiv ℝ (fun y => Ψ y (v t)) (u t)) →
      BddAbove ((fun x => bregman ω x (u 0)) '' U) ∧
      ∀ t : ℕ, ∀ x ∈ U, Pobj h ζ ω μ (z t) - dualInner Ψ ζ ω μ (vbar α v t) x
        ≤ 8 * Lh * OmegaU ω U (u 0) / ((t : ℝ) + 2) ^ 2
          + (∑ i ∈ Finset.range (t + 1), ((i : ℝ) + 2) ^ 2 * δ i) / ((t : ℝ) + 2) ^ 2) := by
            have h51 : ∀ (V V' : Set VV) (Ψ : UU → VV → ℝ) (Luu Luv ρv : ℝ),
                MaxStructure U U' h V V' Ψ Luu Luv ρv → Lh = Luu + Luv ^ 2 / ρv →
                ∀ u ∈ U, ∀ (δ : ℝ) (vhat : VV), vhat ∈ V → h u - Ψ u vhat ≤ δ / 2 →
                IsFOA h U δ (2 * Lh) u (Ψ u vhat) (fderiv ℝ (fun y => Ψ y vhat) u) := by
              intro V V' Ψ Luu Luv ρv hM hLh u hu δ vhat hvhat happrox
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
                linarith only [hdesc', hgrad, hconc, hmidle, happrox, hquad]
            have hgr : ∀ (V V' : Set VV) (Ψ : UU → VV → ℝ) (Luu Luv ρv : ℝ),
                MaxStructure U U' h V V' Ψ Luu Luv ρv →
                ∀ y ∈ U, ∀ x ∈ U, ∀ vv ∈ V, Ψ y vv + fderiv ℝ (fun y => Ψ y vv) y (x - y) ≤ Ψ x vv := by
              intro V V' Ψ Luu Luv ρv hM u hu u' hu' vhat hvhat
              have huU' : u ∈ U' := hS.U_sub hu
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
              rw [map_sub]
              linarith only [this]
            subst hμ
            -- slope limit for ω
            have hT : ∀ y ∈ Wo, ∀ d : UU, Filter.Tendsto (fun l : ℝ => l⁻¹ * (ω (y + l • d) - ω y))
                (nhdsWithin 0 (Set.Ioi 0)) (nhds (fderiv ℝ ω y d)) := by
              intro y hy d
              have := ((hS.ω_diff y hy).hasFDerivAt.hasLineDerivAt d).tendsto_slope_zero_right
              simpa using this
            -- helper 1: upper bound on increments gives upper bound on derivative
            have hH1 : ∀ y ∈ Wo, ∀ d : UU, ∀ C K : ℝ,
                (∀ l : ℝ, 0 < l → l < 1 → ω (y + l • d) - ω y ≤ l * C + l ^ 2 * K) →
                fderiv ℝ ω y d ≤ C := by
              intro y hy d C K hb
              have hg : Filter.Tendsto (fun l : ℝ => C + l * K) (nhdsWithin 0 (Set.Ioi 0)) (nhds C) := by
                have : Filter.Tendsto (fun l : ℝ => C + l * K) (nhds 0) (nhds (C + 0 * K)) := by
                  exact (tendsto_const_nhds.add (Filter.tendsto_id.mul tendsto_const_nhds))
                simpa using this.mono_left nhdsWithin_le_nhds
              refine le_of_tendsto_of_tendsto (hT y hy d) hg ?_
              have hev : ∀ᶠ l in nhdsWithin (0:ℝ) (Set.Ioi 0), l ∈ Set.Ioo (0:ℝ) 1 :=
                Ioo_mem_nhdsGT (by norm_num)
              filter_upwards [hev] with l hl
              have hl0 := hl.1
              have := hb l hl.1 hl.2
              rw [inv_mul_le_iff₀ hl0]
              linarith only [this]
            have hH2 : ∀ y ∈ Wo, ∀ d : UU, ∀ C : ℝ,
                (∀ l : ℝ, 0 < l → l < 1 → l * C ≤ ω (y + l • d) - ω y) →
                C ≤ fderiv ℝ ω y d := by
              intro y hy d C hb
              refine ge_of_tendsto (hT y hy d) ?_
              have hev : ∀ᶠ l in nhdsWithin (0:ℝ) (Set.Ioi 0), l ∈ Set.Ioo (0:ℝ) 1 :=
                Ioo_mem_nhdsGT (by norm_num)
              filter_upwards [hev] with l hl
              rw [le_inv_mul_iff₀ hl.1]
              exact hb l hl.1 hl.2
            -- strong convexity: D(x,y) ≥ ½‖x-y‖²
            have hSC : ∀ y ∈ U ∩ Wo, ∀ x ∈ U, (1/2) * ‖x - y‖ ^ 2 ≤ bregman ω x y := by
              intro y hy x hx
              have key : fderiv ℝ ω y (x - y) ≤ ω x - ω y - 1/2 * ‖x - y‖ ^ 2 := by
                refine hH1 y hy.2 (x - y) _ (1/2 * ‖x - y‖ ^ 2) ?_
                intro l hl0 hl1
                have hsc := hS.ω_strong.2 hx hy.1 hl0.le (show (0:ℝ) ≤ 1 - l by linarith) (show l + (1 - l) = 1 by ring)
                have he : l • x + (1 - l) • y = y + l • (x - y) := by
                  rw [smul_sub, sub_smul, one_smul]; abel
                rw [he] at hsc
                simp only [smul_eq_mul] at hsc
                linarith only [hsc]
              unfold bregman
              linarith
            -- three-point property
            have h3p : ∀ (ℓ : UU →L[ℝ] ℝ) (κ : ℝ) (ub : UU), 0 ≤ κ → ub ∈ U ∩ Wo →
                (∀ x ∈ U, ℓ ub + κ * ζ ub + Lbar * bregman ω ub (u 0)
                  ≤ ℓ x + κ * ζ x + Lbar * bregman ω x (u 0)) →
                ∀ x ∈ U, ℓ ub + κ * ζ ub + Lbar * bregman ω ub (u 0) + Lbar * bregman ω x ub
                  ≤ ℓ x + κ * ζ x + Lbar * bregman ω x (u 0) := by
              intro ℓ κ ub hκ hub hmin x hx
              have hL := hrun.Lbar_pos
              set L0 := fderiv ℝ ω (u 0) with hL0
              set L1 := fderiv ℝ ω ub with hL1
              have key : L0 (x - ub) - (ℓ x + κ * ζ x - ℓ ub - κ * ζ ub) / Lbar ≤ L1 (x - ub) := by
                refine hH2 ub hub.2 (x - ub) _ ?_
                intro l hl0 hl1
                have hmem : ub + l • (x - ub) ∈ U := by
                  have : ub + l • (x - ub) = (1 - l) • ub + l • x := by
                    rw [smul_sub, sub_smul, one_smul]; abel
                  rw [this]
                  exact hS.U_convex hub.1 hx (by linarith) hl0.le (by ring)
                have hm := hmin _ hmem
                have hz := hS.ζ_convex.2 hub.1 hx (show (0:ℝ) ≤ 1 - l by linarith) hl0.le (show 1 - l + l = 1 by ring)
                have he : (1 - l) • ub + l • x = ub + l • (x - ub) := by
                  rw [smul_sub, sub_smul, one_smul]; abel
                rw [he] at hz
                simp only [smul_eq_mul] at hz
                unfold bregman at hm
                rw [← hL0] at hm
                have e1 : ℓ (ub + l • (x - ub)) = ℓ ub + l * (ℓ x - ℓ ub) := by
                  rw [map_add, map_smul, map_sub, smul_eq_mul]
                have e2 : L0 (ub + l • (x - ub) - u 0) = L0 (ub - u 0) + l * L0 (x - ub) := by
                  rw [show ub + l • (x - ub) - u 0 = (ub - u 0) + l • (x - ub) by abel, map_add, map_smul,
                    smul_eq_mul]
                rw [e1, e2] at hm
                have hκz := mul_le_mul_of_nonneg_left hz hκ
                rw [mul_sub, mul_div_assoc']
                have : l * L0 (x - ub) - (ω (ub + l • (x - ub)) - ω ub)
                    ≤ l * (ℓ x + κ * ζ x - ℓ ub - κ * ζ ub) / Lbar := by
                  rw [le_div_iff₀ hL]; linarith only [hm, hκz]
                linarith
              have e3 : L0 (x - u 0) = L0 (x - ub) + L0 (ub - u 0) := by
                rw [← map_add]; congr 1; abel
              unfold bregman
              rw [← hL0, ← hL1, e3]
              have := mul_le_mul_of_nonneg_left key hL.le
              rw [mul_sub, mul_div_cancel₀ _ hL.ne'] at this
              linarith only [this]
            have hL := hrun.Lbar_pos
            have hsucc : ∀ t : ℕ, accW α (t + 1) = accW α t + α (t + 1) := by
              intro t; unfold accW; rw [Finset.sum_range_succ]
            have hA : ∀ t : ℕ, accW α t = ((t : ℝ) + 2) ^ 2 / 4 := by
              intro t
              induction t with
              | zero => unfold accW; simp [hα0]; norm_num
              | succ n ih =>
                rw [hsucc, ih, hα (n + 1) (by omega)]
                push_cast
                ring
            have hApos : ∀ t, 0 < accW α t := by intro t; rw [hA]; positivity
            have hτ : ∀ t, avgW α (t + 1) * accW α (t + 1) = α (t + 1) := by
              intro t; unfold avgW; field_simp [(hApos (t + 1)).ne']
            have hτ0 : ∀ t, 0 ≤ avgW α (t + 1) := fun t => div_nonneg (hrun.α_pos _).le (hApos _).le
            have hτ1 : ∀ t, avgW α (t + 1) ≤ 1 := by
              intro t; unfold avgW; rw [div_le_one (hApos _), hsucc]; linarith [hApos t]
            have hzU : ∀ t, z t ∈ U := by
              intro t
              induction t with
              | zero => exact hrun.z_zero.1.1
              | succ n ih =>
                rw [hrun.z_succ n]
                exact hS.U_convex ih (hrun.w_succ n).1.1 (by linarith [hτ1 n]) (hτ0 n) (by ring)
            have huU : ∀ t, u t ∈ U := by
              intro t
              cases t with
              | zero => exact hrun.u0_mem.1
              | succ n =>
                rw [hrun.u_succ n]
                exact hS.U_convex (hzU n) (hrun.ubar_succ n).1.1 (by linarith [hτ1 n]) (hτ0 n) (by ring)
            have hs : ∀ t x, s t x = ∑ i ∈ Finset.range (t + 1), α i * ghat i x := by
              intro t x
              induction t with
              | zero => simp [hrun.s_zero, hα0]
              | succ n ih =>
                rw [hrun.s_succ n, Finset.sum_range_succ, ContinuousLinearMap.add_apply,
                  ContinuousLinearMap.smul_apply, smul_eq_mul, ih]
            have hψ : ∀ t x, psiEst ζ ω 0 Lbar α hhat ghat u t x
                = (∑ i ∈ Finset.range (t + 1), α i * (hhat i - ghat i (u i))) + s t x
                  + accW α t * ζ x + Lbar * bregman ω x (u 0) := by
              intro t x
              unfold psiEst accW
              rw [hs]
              simp only [zero_mul, add_zero, map_sub, mul_add, mul_sub, Finset.sum_add_distrib,
                Finset.sum_sub_distrib, Finset.sum_mul]
              ring
            have hψs : ∀ t x, psiEst ζ ω 0 Lbar α hhat ghat u (t + 1) x
                = psiEst ζ ω 0 Lbar α hhat ghat u t x
                  + α (t + 1) * (hhat (t + 1) + ghat (t + 1) (x - u (t + 1)) + ζ x) := by
              intro t x
              unfold psiEst
              rw [Finset.sum_range_succ]
              simp only [zero_mul, add_zero]
              ring
            have hE : ∀ t, errE α δ (t + 1) = errE α δ t + accW α (t + 1) * δ (t + 1) := by
              intro t; unfold errE; rw [Finset.sum_range_succ]
            have hαA : ∀ t, α (t + 1) ^ 2 ≤ accW α (t + 1) := by
              intro t
              rw [hA, hα (t + 1) (by omega)]
              push_cast
              have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
              linarith only [ht]
            have key : (∀ t, IsFOA h U (δ t) Lbar (u t) (hhat t) (ghat t)) →
                ∀ t, ∀ x ∈ U, accW α t * Pobj h ζ ω 0 (z t)
                  ≤ psiEst ζ ω 0 Lbar α hhat ghat u t x + errE α δ t := by
              intro hF t
              induction t with
              | zero =>
                intro x hx
                have hz0 := hrun.z_zero
                have hzx := hz0.2 x hx
                rw [hrun.s_zero] at hzx
                have hf := ((hF 0) (z 0) hz0.1.1).2
                have hsc := hSC (u 0) hrun.u0_mem (z 0) hz0.1.1
                have hA0 : accW α 0 = 1 := by unfold accW; simp [hα0]
                have hE0 : errE α δ 0 = δ 0 := by unfold errE; simp [hA0]
                rw [hA0, hE0]
                unfold Pobj psiEst
                simp only [zero_add, Finset.sum_range_one, hα0, map_sub, zero_mul, add_zero, one_mul] at hzx hf ⊢
                have hsc' := mul_le_mul_of_nonneg_left hsc hL.le
                linarith only [hf, hsc', hzx]
              | succ t ih =>
                intro x hx
                have hub := hrun.ubar_succ t
                have hwv := hrun.w_succ t
                have h3 := h3p (s t) (accW α t) (ubar (t + 1)) (hApos t).le hub.1
                  (fun y hy => by have := hub.2 y hy; simpa using this) x hx
                have hih := ih (ubar (t + 1)) hub.1.1
                rw [hψ] at hih
                have hlow := ((hF (t + 1)) (z t) (hzU t)).1
                have hwm := hwv.2 x hx
                simp only [zero_mul, add_zero, mul_zero, zero_add] at hwm
                have hzc := hS.ζ_convex.2 (hzU t) hwv.1.1 (show 0 ≤ 1 - avgW α (t + 1) by linarith [hτ1 t])
                  (hτ0 t) (by ring)
                rw [← hrun.z_succ t] at hzc
                simp only [smul_eq_mul] at hzc
                have hsc := hSC (ubar (t + 1)) hub.1 (w (t + 1)) hwv.1.1
                have hup := ((hF (t + 1)) (z (t + 1)) (hzU (t + 1))).2
                have hd : z (t + 1) - u (t + 1) = avgW α (t + 1) • (w (t + 1) - ubar (t + 1)) := by
                  rw [hrun.z_succ, hrun.u_succ, smul_sub]; abel
                have hn : ‖z (t + 1) - u (t + 1)‖ = avgW α (t + 1) * ‖w (t + 1) - ubar (t + 1)‖ := by
                  rw [hd, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hτ0 t)]
                have hg1 : ghat (t + 1) (z (t + 1) - u (t + 1))
                    = avgW α (t + 1) * (ghat (t + 1) (w (t + 1)) - ghat (t + 1) (ubar (t + 1))) := by
                  rw [hd, map_smul, map_sub, smul_eq_mul]
                have hg2 : ghat (t + 1) (u (t + 1)) = (1 - avgW α (t + 1)) * ghat (t + 1) (z t)
                    + avgW α (t + 1) * ghat (t + 1) (ubar (t + 1)) := by
                  rw [hrun.u_succ, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
                rw [hn, hg1] at hup
                rw [map_sub] at hlow
                rw [hψs, hψ, hE, map_sub]
                -- abbreviations
                generalize hA1 : accW α (t + 1) = A1 at *
                generalize hA0 : accW α t = A0 at *
                generalize ha : α (t + 1) = a at *
                generalize hτv : avgW α (t + 1) = τ at *
                generalize hN : ‖w (t + 1) - ubar (t + 1)‖ = N at *
                have hA1p : 0 < A1 := by rw [← hA1]; exact hApos _
                have hA0p : 0 < A0 := by rw [← hA0]; exact hApos _
                have hsum : A1 = A0 + a := by rw [← hA1, ← hA0, ← ha]; exact hsucc t
                have hτ' : τ * A1 = a := by rw [← hA1, ← ha, ← hτv]; exact hτ t
                have haA : a ^ 2 ≤ A1 := by rw [← hA1, ← ha]; exact hαA t
                have hτ2 : τ ^ 2 * A1 ≤ 1 := by
                  have e : τ ^ 2 * A1 * A1 = a ^ 2 := by rw [← hτ']; ring
                  exact le_of_mul_le_mul_right (by rw [e, one_mul]; exact haA) hA1p
                have hN0 : 0 ≤ N := by rw [← hN]; exact norm_nonneg _
                have hU1 := mul_le_mul_of_nonneg_left hup hA1p.le
                have hq : A1 * (Lbar / 2 * (τ * N) ^ 2) ≤ Lbar / 2 * N ^ 2 := by
                  have : A1 * (Lbar / 2 * (τ * N) ^ 2) = (Lbar / 2 * N ^ 2) * (τ ^ 2 * A1) := by ring
                  rw [this]
                  have : 0 ≤ Lbar / 2 * N ^ 2 := by positivity
                  exact mul_le_of_le_one_right this hτ2
                have hZ1 := mul_le_mul_of_nonneg_left hzc hA1p.le
                have hlow' := mul_le_mul_of_nonneg_left hlow hA0p.le
                have e1 : A1 * (τ * (ghat (t + 1) (w (t + 1)) - ghat (t + 1) (ubar (t + 1))))
                    = a * (ghat (t + 1) (w (t + 1)) - ghat (t + 1) (ubar (t + 1))) := by
                  rw [← hτ']; ring
                have e2 : A1 * ((1 - τ) * ζ (z t) + τ * ζ (w (t + 1))) = A0 * ζ (z t) + a * ζ (w (t + 1)) := by
                  linear_combination (ζ (w (t + 1)) - ζ (z t)) * hτ' + ζ (z t) * hsum
                have e3 : A1 * ghat (t + 1) (u (t + 1)) = A0 * ghat (t + 1) (z t) + a * ghat (t + 1) (ubar (t + 1)) := by
                  rw [hg2]
                  linear_combination (ghat (t + 1) (ubar (t + 1)) - ghat (t + 1) (z t)) * hτ'
                    + ghat (t + 1) (z t) * hsum
                have e4 : A1 * hhat (t + 1) = A0 * hhat (t + 1) + a * hhat (t + 1) := by
                  rw [hsum]; ring
                have e5 : A1 * ghat (t + 1) (u (t + 1)) = A0 * ghat (t + 1) (u (t + 1)) + a * ghat (t + 1) (u (t + 1)) := by
                  rw [hsum]; ring
                unfold Pobj at hih ⊢
                simp only [zero_mul, add_zero] at hih ⊢
                have hsc' := mul_le_mul_of_nonneg_left hsc hL.le
                linarith only [hU1, hq, e1, hZ1, e2, hlow', e3, e4, e5, h3, hih, hwm, hsc']
            have hEt : ∀ t, errE α δ t = (∑ i ∈ Finset.range (t + 1), ((i : ℝ) + 2) ^ 2 * δ i) / 4 := by
              intro t
              unfold errE; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; rw [hA]; ring
            refine ⟨?_, ?_⟩
            · intro hF ustar hustar _ t
              have hk := key hF t ustar hustar
              have hψu : psiEst ζ ω 0 Lbar α hhat ghat u t ustar
                  ≤ accW α t * Pobj h ζ ω 0 ustar + Lbar * bregman ω ustar (u 0) := by
                unfold psiEst Pobj accW
                simp only [zero_mul, add_zero]
                rw [Finset.sum_mul]
                have : ∑ i ∈ Finset.range (t + 1), α i * (hhat i + ghat i (ustar - u i) + ζ ustar)
                    ≤ ∑ i ∈ Finset.range (t + 1), α i * (h ustar + ζ ustar) := by
                  apply Finset.sum_le_sum; intro i _
                  have := ((hF i) ustar hustar).1
                  exact mul_le_mul_of_nonneg_left (by linarith only [this]) (hrun.α_pos i).le
                linarith only [this]
              rw [hA] at hk hψu
              rw [hEt] at hk
              have hT : (0:ℝ) < ((t:ℝ) + 2) ^ 2 := by positivity
              rw [← add_div, le_div_iff₀ hT]
              generalize ((t:ℝ) + 2) ^ 2 = T at *
              linarith only [hk, hψu]
            · intro V V' Ψ Luu Luv ρv v hM hLh hB hLb hv happ hor
              have hbdd : BddAbove ((fun x => bregman ω x (u 0)) '' U) := by
                have hc : IsCompact U := Metric.isCompact_of_isClosed_isBounded hS.U_closed hB
                apply hc.bddAbove_image
                unfold bregman
                exact (hS.ω_cont.sub continuousOn_const).sub
                  ((fderiv ℝ ω (u 0)).continuous.comp_continuousOn (continuousOn_id.sub continuousOn_const))
              refine ⟨hbdd, ?_⟩
              have hfoa : ∀ t, IsFOA h U (δ t) Lbar (u t) (hhat t) (ghat t) := by
                intro t
                rw [hLb, (hor t).1, (hor t).2]
                exact h51 V V' Ψ Luu Luv ρv hM hLh (u t) (huU t) (δ t) (v t) (hv t) (happ t)
              intro t x hx
              have hk := key hfoa t x hx
              have hconc : ConcaveOn ℝ V (fun vv => Ψ x vv) :=
                strongConcaveOn_zero.mp ((hM.Ψ_strongConcave x hx).mono hM.ρv_pos.le)
              have hApt := hApos t
              have hJ := hconc.le_map_sum (t := Finset.range (t + 1)) (w := fun i => α i / accW α t) (p := v)
                (fun i _ => div_nonneg (hrun.α_pos i).le hApt.le)
                (by rw [← Finset.sum_div]; exact div_self hApt.ne')
                (fun i _ => hv i)
              have hvb : vbar α v t = ∑ i ∈ Finset.range (t + 1), (α i / accW α t) • v i := by
                unfold vbar; rw [Finset.smul_sum]; apply Finset.sum_congr rfl; intro i _
                rw [smul_smul, div_eq_inv_mul]
              rw [← hvb] at hJ
              simp only [smul_eq_mul] at hJ
              have hJ' : ∑ i ∈ Finset.range (t + 1), α i * Ψ x (v i) ≤ accW α t * Ψ x (vbar α v t) := by
                have e : ∑ i ∈ Finset.range (t + 1), α i / accW α t * Ψ x (v i)
                    = (∑ i ∈ Finset.range (t + 1), α i * Ψ x (v i)) / accW α t := by
                  rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; ring
                rw [e, div_le_iff₀ hApt] at hJ
                linarith only [hJ]
              have hψx : psiEst ζ ω 0 Lbar α hhat ghat u t x
                  ≤ accW α t * (Ψ x (vbar α v t) + ζ x) + Lbar * bregman ω x (u 0) := by
                unfold psiEst
                simp only [zero_mul, add_zero]
                have : ∑ i ∈ Finset.range (t + 1), α i * (hhat i + ghat i (x - u i) + ζ x)
                    ≤ ∑ i ∈ Finset.range (t + 1), (α i * Ψ x (v i) + α i * ζ x) := by
                  apply Finset.sum_le_sum; intro i _
                  have := hgr V V' Ψ Luu Luv ρv hM (u i) (huU i) x hx (v i) (hv i)
                  rw [← (hor i).1, ← (hor i).2] at this
                  rw [← mul_add]
                  exact mul_le_mul_of_nonneg_left (by linarith only [this]) (hrun.α_pos i).le
                rw [Finset.sum_add_distrib, ← Finset.sum_mul] at this
                rw [show (∑ i ∈ Finset.range (t + 1), α i) = accW α t from rfl] at this
                linarith only [this, hJ']
              have hD : bregman ω x (u 0) ≤ OmegaU ω U (u 0) := le_csSup hbdd ⟨x, hx, rfl⟩
              have hLh0 : 0 ≤ Lh := by linarith only [hL, hLb]
              have hD' := mul_le_mul_of_nonneg_left hD hLh0
              rw [hA] at hk hψx
              rw [hEt] at hk
              unfold Pobj dualInner
              simp only [zero_mul, add_zero]
              unfold Pobj at hk
              simp only [zero_mul, add_zero] at hk
              have hT : (0:ℝ) < ((t:ℝ) + 2) ^ 2 := by positivity
              rw [← add_div, le_div_iff₀ hT]
              have eL : Lbar * bregman ω x (u 0) = 2 * Lh * bregman ω x (u 0) := by rw [hLb]
              generalize ((t:ℝ) + 2) ^ 2 = T at *
              linarith only [hk, hψx, hD', eL]
