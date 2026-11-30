-- Prove2me | solution 1 for PDSmooth.Framework.Supplement.theorem_5_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:33:58.310253+00:00
-- url     : https://prove2.me/submissions/e0c79586-41a6-4fca-ac21-c9b6279c77b8

import Mathlib
import Definitions.hex_71.hex_80.Def_PDSmooth_Framework_Supplement_Problem
import Definitions.hex_f6.hex_1f.Def_PDSmooth_Framework_Supplement_FOA
import Definitions.hex_10.hex_20.Def_PDSmooth_Framework_Supplement_Alg2

open PDSmooth
open PDSmooth.Framework
open PDSmooth.Framework.Supplement

open PDSmooth.Framework

/-- Theorem 5.2, p. 24 (the case `μ > 0`): for a run of Algorithm 2 with `α₀ = 1`,
`α_t = (1 + √θ)^{t−1}√θ` (`t ≥ 1`), `θ = μ/L̄` (5.27):
(5.28) if the oracle outputs are `(δ_t, L̄)`-FOAs, then for every minimizer `u*` of `P` on `U` and
every `t ≥ 0`, `P(z_t) − P* ≤ (1 + √θ)^{−t}L̄D(u*,u₀) + (1 + √θ)^{−t}Σ_{i≤t}(1 + √θ)^iδ_i`;
(5.29) if `U` is bounded, `h` has the max-structure with `L_h = L_uu + L_uv²/ρ`, `L̄ = 2L_h`, and the
oracle is `(Ψ̄(u_t,v_t), ∇_uΨ̄(u_t,v_t))` with `v_t ∈ V` satisfying (5.21), then `Ω(u₀) < +∞` and
`Δ̄(z_t, v̄_t) ≤ 2(1 + √θ)^{−t}L_hΩ(u₀) + (1 + √θ)^{−t}Σ_{i≤t}(1 + √θ)^iδ_i`, stated against every
`x ∈ U` in the infimum defining `Ξ`. -/
theorem solution {UU VV : Type*} [NormedAddCommGroup UU] [NormedSpace ℝ UU] [FiniteDimensional ℝ UU]
    [NormedAddCommGroup VV] [NormedSpace ℝ VV] [FiniteDimensional ℝ VV]
    {U U' Wo : Set UU} {h ζ ω : UU → ℝ} {Lh μ : ℝ} (hS : Sec5Setting U U' Wo h ζ ω Lh μ)
    (hμ : 0 < μ)
    (Lbar : ℝ) (α δ hhat : ℕ → ℝ) (ghat s : ℕ → UU →L[ℝ] ℝ) (u ubar z w : ℕ → UU)
    (hα0 : α 0 = 1)
    (hα : ∀ t : ℕ, 1 ≤ t → α t = (1 + Real.sqrt (μ / Lbar)) ^ (t - 1) * Real.sqrt (μ / Lbar))
    (hrun : IsAlg2Run U Wo ζ ω μ Lh Lbar α δ hhat ghat s u ubar z w) :
    ((∀ t, IsFOA h U (δ t) Lbar (u t) (hhat t) (ghat t)) →
      ∀ ustar ∈ U, (∀ x ∈ U, Pobj h ζ ω μ ustar ≤ Pobj h ζ ω μ x) →
      ∀ t : ℕ, Pobj h ζ ω μ (z t) - Pobj h ζ ω μ ustar
        ≤ ((1 + Real.sqrt (μ / Lbar)) ^ t)⁻¹ * Lbar * bregman ω ustar (u 0)
          + ((1 + Real.sqrt (μ / Lbar)) ^ t)⁻¹
            * ∑ i ∈ Finset.range (t + 1), (1 + Real.sqrt (μ / Lbar)) ^ i * δ i) ∧
    (∀ (V V' : Set VV) (Ψ : UU → VV → ℝ) (Luu Luv ρv : ℝ) (v : ℕ → VV),
      MaxStructure U U' h V V' Ψ Luu Luv ρv → Lh = Luu + Luv ^ 2 / ρv →
      Bornology.IsBounded U → Lbar = 2 * Lh →
      (∀ t, v t ∈ V) → (∀ t, h (u t) - Ψ (u t) (v t) ≤ δ t / 2) →
      (∀ t, hhat t = Ψ (u t) (v t) ∧ ghat t = fderiv ℝ (fun y => Ψ y (v t)) (u t)) →
      BddAbove ((fun x => bregman ω x (u 0)) '' U) ∧
      ∀ t : ℕ, ∀ x ∈ U, Pobj h ζ ω μ (z t) - dualInner Ψ ζ ω μ (vbar α v t) x
        ≤ 2 * ((1 + Real.sqrt (μ / Lbar)) ^ t)⁻¹ * Lh * OmegaU ω U (u 0)
          + ((1 + Real.sqrt (μ / Lbar)) ^ t)⁻¹
            * ∑ i ∈ Finset.range (t + 1), (1 + Real.sqrt (μ / Lbar)) ^ i * δ i) := by
              classical
              open Filter Topology in
              have hT : ∀ (f : UU → ℝ) (y d : UU), DifferentiableAt ℝ f y →
                  Tendsto (fun s : ℝ => s⁻¹ * (f (y + s • d) - f y)) (𝓝[>] 0) (𝓝 (fderiv ℝ f y d)) := by
                intro f y d hf
                have hl : HasDerivAt (fun s : ℝ => y + s • d) ((1:ℝ) • d) 0 :=
                  ((hasDerivAt_id (0:ℝ)).smul_const d).const_add y
                have hg : HasDerivAt (fun s : ℝ => f (y + s • d)) (fderiv ℝ f y ((1:ℝ) • d)) 0 :=
                  HasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hf.hasFDerivAt hl (by simp)
                have := hg.tendsto_slope_zero_right
                simpa using this
              open Filter Topology in
              have hgrad : ∀ (S : Set UU) (f : UU → ℝ), ConvexOn ℝ S f → ∀ y ∈ S, DifferentiableAt ℝ f y →
                  ∀ x ∈ S, f y + fderiv ℝ f y (x - y) ≤ f x := by
                intro S f hf y hy hd x hx
                have h1 := hT f y (x - y) hd
                have h2 : ∀ᶠ s in 𝓝[>] (0:ℝ), s⁻¹ * (f (y + s • (x - y)) - f y) ≤ f x - f y := by
                  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with s hs
                  obtain ⟨hs0, hs1⟩ := hs
                  have hc := hf.2 hy hx (show 0 ≤ 1 - s by linarith) hs0.le (by ring)
                  have he : (1 - s) • y + s • x = y + s • (x - y) := by module
                  rw [he] at hc
                  simp only [smul_eq_mul] at hc
                  rw [inv_mul_le_iff₀ hs0]
                  nlinarith
                have := le_of_tendsto h1 h2
                linarith
              have hsegU : ∀ x ∈ U, ∀ y ∈ U, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → y + s • (x - y) ∈ U := by
                intro x hx y hy s hs0 hs1
                have := hS.U_convex hy hx (show 0 ≤ 1 - s by linarith) hs0 (by ring)
                have he : (1 - s) • y + s • x = y + s • (x - y) := by module
                rwa [he] at this
              open Filter Topology in
              have hDlb : ∀ x ∈ U, ∀ y ∈ U ∩ Wo, 1 / 2 * ‖x - y‖ ^ 2 ≤ bregman ω x y := by
                intro x hx y hy
                have h1 := (hT ω y (x - y) (hS.ω_diff y hy.2)).sub
                  (((tendsto_id (x := 𝓝 (0:ℝ))).mono_left nhdsWithin_le_nhds).mul_const (‖x - y‖ ^ 2 / 2))
                have h2 : ∀ᶠ s in 𝓝[>] (0:ℝ), s⁻¹ * (ω (y + s • (x - y)) - ω y) - id s * (‖x - y‖ ^ 2 / 2)
                    ≤ ω x - ω y - ‖x - y‖ ^ 2 / 2 := by
                  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with s hs
                  obtain ⟨hs0, hs1⟩ := hs
                  have hc := hS.ω_strong.2 hy.1 hx (show 0 ≤ 1 - s by linarith) hs0.le (by ring)
                  have he : (1 - s) • y + s • x = y + s • (x - y) := by module
                  rw [he] at hc
                  simp only [smul_eq_mul] at hc
                  have hn : ‖y - x‖ = ‖x - y‖ := norm_sub_rev _ _
                  rw [hn] at hc
                  have : s⁻¹ * (ω (y + s • (x - y)) - ω y) ≤ ω x - ω y - (1 - s) * (‖x - y‖ ^ 2 / 2) := by
                    rw [inv_mul_le_iff₀ hs0]
                    nlinarith
                  simp only [id]
                  nlinarith
                have := le_of_tendsto h1 h2
                simp only [zero_mul, sub_zero] at this
                unfold bregman
                linarith
              open Filter Topology in
              have h3pt : ∀ (g : UU →L[ℝ] ℝ) (a c : ℝ) (y : UU), 0 ≤ a → 0 < c → y ∈ U ∩ Wo →
                  (∀ x ∈ U, g y + a * ζ y + c * ω y ≤ g x + a * ζ x + c * ω x) →
                  ∀ x ∈ U, g y + a * ζ y + c * ω y + c * bregman ω x y ≤ g x + a * ζ x + c * ω x := by
                intro g a c y ha hc hy hmin x hx
                have h1 := (hT ω y (x - y) (hS.ω_diff y hy.2)).const_mul c
                have h2 : ∀ᶠ s in 𝓝[>] (0:ℝ), - g (x - y) - a * (ζ x - ζ y)
                    ≤ c * (s⁻¹ * (ω (y + s • (x - y)) - ω y)) := by
                  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with s hs
                  obtain ⟨hs0, hs1⟩ := hs
                  have hm := hmin _ (hsegU x hx y hy.1 s hs0.le hs1.le)
                  have hc' := hS.ζ_convex.2 hy.1 hx (show 0 ≤ 1 - s by linarith) hs0.le (by ring)
                  have he : (1 - s) • y + s • x = y + s • (x - y) := by module
                  rw [he] at hc'
                  simp only [smul_eq_mul] at hc'
                  have hg : g (y + s • (x - y)) = g y + s * g (x - y) := by
                    rw [map_add, map_smul, smul_eq_mul]
                  rw [hg] at hm
                  rw [← mul_assoc, mul_comm c, mul_assoc, le_inv_mul_iff₀ hs0]
                  nlinarith
                have := ge_of_tendsto h1 h2
                have hg2 : g (x - y) = g x - g y := map_sub _ _ _
                unfold bregman
                nlinarith
              have hLb := hrun.Lbar_pos
              have hAsucc : ∀ t, accW α (t + 1) = accW α t + α (t + 1) := by
                intro t; unfold accW; rw [Finset.sum_range_succ]
              have hA0 : accW α 0 = 1 := by unfold accW; simp [hα0]
              have hApos : ∀ t, 0 < accW α t := by
                intro t; unfold accW
                exact Finset.sum_pos (fun i _ => hrun.α_pos i) ⟨0, by simp⟩
              have hEsucc : ∀ t, errE α δ (t + 1) = errE α δ t + accW α (t + 1) * δ (t + 1) := by
                intro t; unfold errE; rw [Finset.sum_range_succ]
              have hE0 : errE α δ 0 = δ 0 := by unfold errE; simp [hA0]
              set θs := Real.sqrt (μ / Lbar) with hθs
              have hθ0 : 0 ≤ θs := Real.sqrt_nonneg _
              have hA : ∀ t : ℕ, accW α t = (1 + θs) ^ t := by
                intro t
                induction t with
                | zero => rw [hA0]; simp
                | succ n ih =>
                  rw [hAsucc, ih, hα (n + 1) (by omega)]
                  simp only [Nat.add_sub_cancel]
                  ring
              have hG2 : ∀ t : ℕ, Lbar * α (t + 1) ^ 2 ≤ (accW α t * μ + Lbar) * accW α (t + 1) := by
                intro t
                have hs2 : θs ^ 2 = μ / Lbar := Real.sq_sqrt (div_nonneg hμ.le hLb.le)
                rw [hA t, hA (t + 1), hα (t + 1) (by omega)]
                simp only [Nat.add_sub_cancel]
                have hLs : Lbar * θs ^ 2 = μ := by
                  rw [hs2]; field_simp
                have hp : (1 : ℝ) ≤ (1 + θs) ^ t := one_le_pow₀ (by linarith)
                have hP0 : (0 : ℝ) ≤ (1 + θs) ^ t := by linarith
                have key : Lbar * ((1 + θs) ^ t * θs) ^ 2 = ((1 + θs) ^ t) ^ 2 * μ := by
                  rw [← hLs]; ring
                rw [key, pow_succ (1 + θs) t]
                generalize (1 + θs) ^ t = P at hp hP0 ⊢
                have hq : (0:ℝ) ≤ P ^ 2 * μ := by positivity
                nlinarith [mul_nonneg hq hθ0, mul_nonneg (mul_nonneg hP0 hLb.le) (by linarith : (0:ℝ) ≤ 1 + θs)]
              have hτ : ∀ t, accW α (t + 1) * avgW α (t + 1) = α (t + 1) ∧
                  accW α (t + 1) * (1 - avgW α (t + 1)) = accW α t ∧
                  0 ≤ avgW α (t + 1) ∧ avgW α (t + 1) ≤ 1 := by
                intro t
                have h1 := hApos (t + 1)
                have h2 := hApos t
                have h3 := hrun.α_pos (t + 1)
                have e1 : accW α (t + 1) * avgW α (t + 1) = α (t + 1) := by
                  unfold avgW; field_simp
                refine ⟨e1, ?_, ?_, ?_⟩
                · rw [mul_sub, e1, hAsucc]; ring
                · unfold avgW; positivity
                · unfold avgW; rw [div_le_one h1, hAsucc]; linarith
              have hcomb : ∀ t (p q : UU), p ∈ U → q ∈ U →
                  (1 - avgW α (t + 1)) • p + avgW α (t + 1) • q ∈ U := by
                intro t p q hp hq
                obtain ⟨-, -, h0, h1⟩ := hτ t
                exact hS.U_convex hp hq (by linarith) h0 (by ring)
              have hzU : ∀ t, z t ∈ U := by
                intro t
                induction t with
                | zero => exact hrun.z_zero.1.1
                | succ n ih => rw [hrun.z_succ n]; exact hcomb n _ _ ih (hrun.w_succ n).1.1
              have huU : ∀ t, u t ∈ U := by
                intro t
                cases t with
                | zero => exact hrun.u0_mem.1
                | succ n => rw [hrun.u_succ n]; exact hcomb n _ _ (hzU n) (hrun.ubar_succ n).1.1
              have hpsi : ∀ t x, psiEst ζ ω μ Lbar α hhat ghat u t x =
                  (∑ i ∈ Finset.range (t + 1), α i * (hhat i - ghat i (u i))) + s t x
                    + accW α t * (ζ x + μ * ω x) + Lbar * bregman ω x (u 0) := by
                intro t x
                induction t with
                | zero =>
                  unfold psiEst
                  simp only [zero_add, Finset.sum_range_one, hα0, hA0, hrun.s_zero, map_sub]
                  ring
                | succ n ih =>
                  have e : psiEst ζ ω μ Lbar α hhat ghat u (n + 1) x = psiEst ζ ω μ Lbar α hhat ghat u n x
                      + α (n + 1) * (hhat (n + 1) + ghat (n + 1) (x - u (n + 1)) + ζ x + μ * ω x) := by
                    unfold psiEst; rw [Finset.sum_range_succ]; ring
                  rw [e, ih, Finset.sum_range_succ _ (n + 1), hrun.s_succ n, hAsucc]
                  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul, map_sub]
                  ring
              have hωconv : ∀ p ∈ U, ∀ q ∈ U, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
                  ω (a • p + b • q) ≤ a * ω p + b * ω q := by
                intro p hp q hq a b ha hb hab
                have := hS.ω_strong.2 hp hq ha hb hab
                simp only [smul_eq_mul] at this
                have : 0 ≤ a * b * (1 / 2 * ‖p - q‖ ^ 2) := by positivity
                linarith
              have hmain : (∀ t, IsFOA h U (δ t) Lbar (u t) (hhat t) (ghat t)) →
                  ∀ t, ∀ x ∈ U, accW α t * Pobj h ζ ω μ (z t)
                    ≤ psiEst ζ ω μ Lbar α hhat ghat u t x + errE α δ t := by
                intro hF t
                clear hT hgrad hsegU hcomb hA hα
                induction t with
                | zero =>
                  intro x hx
                  rw [hpsi, hA0, hE0]
                  obtain ⟨hz0, hz0min⟩ := hrun.z_zero
                  have h1 := hz0min x hx
                  rw [hrun.s_zero] at h1
                  have h2 := ((hF 0) (z 0) hz0.1).2
                  have h3 := hDlb (z 0) hz0.1 (u 0) hrun.u0_mem
                  have h4 : ghat 0 (z 0 - u 0) = ghat 0 (z 0) - ghat 0 (u 0) := map_sub _ _ _
                  simp only [zero_add, Finset.sum_range_one, hα0, one_mul, hrun.s_zero, Pobj]
                  have h5 := mul_le_mul_of_nonneg_left h3 hLb.le
                  linarith only [h1, h2, h4, h5]
                | succ t ih =>
                  intro x hx
                  obtain ⟨e1, e2, hτ0, hτ1⟩ := hτ t
                  set A := accW α t with hAdef
                  set A' := accW α (t + 1) with hA'def
                  set a' := α (t + 1) with ha'
                  set τ := avgW α (t + 1) with hτdef
                  set c := A * μ + Lbar with hc
                  have hApos' : 0 < A := hApos t
                  have hA'pos : 0 < A' := hApos (t + 1)
                  have hcpos : 0 < c := add_pos (mul_pos hApos' hμ) hLb
                  obtain ⟨hub, hubmin⟩ := hrun.ubar_succ t
                  obtain ⟨hw, hwmin⟩ := hrun.w_succ t
                  set ub := ubar (t + 1) with hubdef
                  set ww := w (t + 1) with hwdef
                  -- three point
                  have h3 := h3pt (s t - Lbar • fderiv ℝ ω (u 0)) A c ub hApos'.le hcpos hub (by
                    intro y hy
                    have := hubmin y hy
                    unfold bregman at this
                    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
                      smul_eq_mul, map_sub] at this ⊢
                    linarith only [this]) x hx
                  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
                      smul_eq_mul] at h3
                  have hψt : psiEst ζ ω μ Lbar α hhat ghat u t ub + c * bregman ω x ub
                      ≤ psiEst ζ ω μ Lbar α hhat ghat u t x := by
                    rw [hpsi, hpsi]
                    unfold bregman at h3 ⊢
                    simp only [map_sub] at h3 ⊢
                    linarith only [h3]
                  have hih := ih ub hub.1
                  have hwx : a' * (ghat (t + 1) ww + ζ ww + μ * ω ww) + c * bregman ω ww ub
                      ≤ a' * (ghat (t + 1) x + ζ x + μ * ω x) + c * bregman ω x ub := hwmin x hx
                  have hzt := hzU t
                  have hlow := ((hF (t + 1)) (z t) hzt).1
                  have hDw := hDlb ww hw.1 ub hub
                  -- z' - u'
                  have hzu : z (t + 1) - u (t + 1) = τ • (ww - ub) := by
                    rw [hrun.z_succ t, hrun.u_succ t]; module
                  have hnorm : ‖z (t + 1) - u (t + 1)‖ ^ 2 = τ ^ 2 * ‖ww - ub‖ ^ 2 := by
                    rw [hzu, norm_smul, Real.norm_of_nonneg hτ0]; ring
                  have hG := hG2 t
                  have hkey : A' * (Lbar * τ ^ 2) ≤ c := by
                    have : A' * (A' * (Lbar * τ ^ 2)) ≤ A' * c := by
                      rw [show A' * (A' * (Lbar * τ ^ 2)) = Lbar * (A' * τ) ^ 2 by ring, e1]
                      linarith only [hG]
                    exact le_of_mul_le_mul_left this hA'pos
                  have hq : A' * (Lbar / 2 * ‖z (t + 1) - u (t + 1)‖ ^ 2) ≤ c * (1 / 2 * ‖ww - ub‖ ^ 2) := by
                    rw [hnorm]
                    have := mul_le_mul_of_nonneg_right hkey
                      (mul_nonneg (by norm_num) (sq_nonneg _) : (0:ℝ) ≤ 1 / 2 * ‖ww - ub‖ ^ 2)
                    linarith only [this]
                  have hup := ((hF (t + 1)) (z (t + 1)) (hzU (t + 1))).2
                  have hz' : z (t + 1) = (1 - τ) • z t + τ • ww := hrun.z_succ t
                  have hζc : ζ (z (t + 1)) ≤ (1 - τ) * ζ (z t) + τ * ζ ww := by
                    have := hS.ζ_convex.2 hzt hw.1 (by linarith only [hτ1] : 0 ≤ 1 - τ) hτ0 (by ring)
                    rw [hz']; simpa only [smul_eq_mul] using this
                  have hωc : ω (z (t + 1)) ≤ (1 - τ) * ω (z t) + τ * ω ww := by
                    rw [hz']; exact hωconv _ hzt _ hw.1 _ _ (by linarith only [hτ1]) hτ0 (by ring)
                  have hgz : ghat (t + 1) (z (t + 1)) = (1 - τ) * ghat (t + 1) (z t) + τ * ghat (t + 1) ww := by
                    rw [hz', map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
                  have hζ' : A' * ζ (z (t + 1)) ≤ A * ζ (z t) + a' * ζ ww := by
                    have := mul_le_mul_of_nonneg_left hζc hA'pos.le
                    have ee : A' * ((1 - τ) * ζ (z t) + τ * ζ ww) = A * ζ (z t) + a' * ζ ww := by
                      rw [mul_add, ← mul_assoc, ← mul_assoc, e1, e2]
                    linarith only [this, ee]
                  have hω' : A' * ω (z (t + 1)) ≤ A * ω (z t) + a' * ω ww := by
                    have := mul_le_mul_of_nonneg_left hωc hA'pos.le
                    have ee : A' * ((1 - τ) * ω (z t) + τ * ω ww) = A * ω (z t) + a' * ω ww := by
                      rw [mul_add, ← mul_assoc, ← mul_assoc, e1, e2]
                    linarith only [this, ee]
                  have hg' : A' * ghat (t + 1) (z (t + 1)) = A * ghat (t + 1) (z t) + a' * ghat (t + 1) ww := by
                    rw [hgz, mul_add, ← mul_assoc, ← mul_assoc, e1, e2]
                  have hup' := mul_le_mul_of_nonneg_left hup hA'pos.le
                  have hlow' := mul_le_mul_of_nonneg_left hlow hApos'.le
                  have hψs : psiEst ζ ω μ Lbar α hhat ghat u (t + 1) x = psiEst ζ ω μ Lbar α hhat ghat u t x
                      + a' * (hhat (t + 1) + ghat (t + 1) (x - u (t + 1)) + ζ x + μ * ω x) := by
                    unfold psiEst; rw [Finset.sum_range_succ]; ring
                  have hμω := mul_le_mul_of_nonneg_left hω' hμ.le
                  have m1 : ghat (t + 1) (z (t + 1) - u (t + 1)) = ghat (t + 1) (z (t + 1)) - ghat (t + 1) (u (t + 1)) := map_sub _ _ _
                  have m2 : ghat (t + 1) (z t - u (t + 1)) = ghat (t + 1) (z t) - ghat (t + 1) (u (t + 1)) := map_sub _ _ _
                  have m3 : ghat (t + 1) (x - u (t + 1)) = ghat (t + 1) x - ghat (t + 1) (u (t + 1)) := map_sub _ _ _
                  have hA'eq : A' = A + a' := hAsucc t
                  have hE' : errE α δ (t + 1) = errE α δ t + A' * δ (t + 1) := hEsucc t
                  rw [hψs, hE']
                  unfold Pobj at hih ⊢
                  rw [m1] at hup'
                  rw [m2] at hlow'
                  rw [m3]
                  have hDw' := mul_le_mul_of_nonneg_left hDw hcpos.le
                  have p1 : A' * hhat (t + 1) = A * hhat (t + 1) + a' * hhat (t + 1) := by rw [hA'eq]; ring
                  have p2 : A' * ghat (t + 1) (u (t + 1)) = A * ghat (t + 1) (u (t + 1)) + a' * ghat (t + 1) (u (t + 1)) := by
                    rw [hA'eq]; ring
                  linarith only [hψt, hih, hwx, hlow', hup', hq, hζ', hμω, hg', p1, p2, hDw', hA'eq]
              have hEeq : ∀ t, errE α δ t = ∑ i ∈ Finset.range (t + 1), (1 + θs) ^ i * δ i := by
                intro t; unfold errE; simp only [hA]
              refine ⟨?_, ?_⟩
              · intro hF ustar hus hopt t
                have hm := hmain hF t ustar hus
                have hψ : psiEst ζ ω μ Lbar α hhat ghat u t ustar
                    ≤ accW α t * Pobj h ζ ω μ ustar + Lbar * bregman ω ustar (u 0) := by
                  unfold psiEst accW
                  rw [Finset.sum_mul]
                  have : ∑ i ∈ Finset.range (t + 1), α i * (hhat i + ghat i (ustar - u i) + ζ ustar + μ * ω ustar)
                      ≤ ∑ i ∈ Finset.range (t + 1), α i * Pobj h ζ ω μ ustar := by
                    apply Finset.sum_le_sum
                    intro i _
                    apply mul_le_mul_of_nonneg_left _ (hrun.α_pos i).le
                    have := ((hF i) ustar hus).1
                    unfold Pobj; linarith
                  linarith
                have hApt := hApos t
                have key : accW α t * (Pobj h ζ ω μ (z t) - Pobj h ζ ω μ ustar)
                    ≤ Lbar * bregman ω ustar (u 0) + errE α δ t := by nlinarith
                rw [← hEeq, ← hA t]
                have := mul_le_mul_of_nonneg_left key (inv_nonneg.mpr hApt.le)
                rw [← mul_assoc, inv_mul_cancel₀ hApt.ne', one_mul] at this
                linarith
              · intro V V' Ψ Luu Luv ρv v hM hLh hbdd hLbar hv hvδ hor
                have hbddA : BddAbove ((fun x => bregman ω x (u 0)) '' U) := by
                  have hK : IsCompact U := Metric.isCompact_of_isClosed_isBounded hS.U_closed hbdd
                  apply hK.bddAbove_image
                  unfold bregman
                  exact (hS.ω_cont.sub continuousOn_const).sub
                    ((fderiv ℝ ω (u 0)).continuous.comp_continuousOn (continuousOn_id.sub continuousOn_const))
                refine ⟨hbddA, ?_⟩
                have hρ := hM.ρv_pos
                -- descent lemma
                have hdesc : ∀ v0 ∈ V, ∀ p ∈ U, ∀ q ∈ U,
                    Ψ q v0 ≤ Ψ p v0 + fderiv ℝ (fun y => Ψ y v0) p (q - p) + Luu / 2 * ‖q - p‖ ^ 2 := by
                  intro v0 hv0 p hp q hq
                  have hderiv : ∀ r ∈ Set.Icc (0:ℝ) 1, HasDerivAt
                      (fun r : ℝ => Ψ (p + r • (q - p)) v0 - r * fderiv ℝ (fun y => Ψ y v0) p (q - p)
                        - Luu / 2 * r ^ 2 * ‖q - p‖ ^ 2)
                      (fderiv ℝ (fun y => Ψ y v0) (p + r • (q - p)) (q - p) - fderiv ℝ (fun y => Ψ y v0) p (q - p)
                        - Luu * r * ‖q - p‖ ^ 2) r := by
                    intro r hr
                    have hl : HasDerivAt (fun r : ℝ => p + r • (q - p)) ((1:ℝ) • (q - p)) r :=
                      ((hasDerivAt_id r).smul_const (q - p)).const_add p
                    have hF' := (hM.Ψ_diff v0 hv0 _ (hS.U_sub (hsegU q hq p hp r hr.1 hr.2))).hasFDerivAt
                    have h1 := hF'.comp_hasDerivAt r hl
                    have h2 := (hasDerivAt_id r).mul_const (fderiv ℝ (fun y => Ψ y v0) p (q - p))
                    have h3 := ((hasDerivAt_pow 2 r).const_mul (Luu / 2)).mul_const (‖q - p‖ ^ 2)
                    refine ((h1.sub h2).sub h3).congr_deriv ?_
                    simp only [one_smul, one_mul, Nat.cast_ofNat, show (2:ℕ) - 1 = 1 from rfl, pow_one]
                    ring
                  have hmvt := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc (0:ℝ) 1)
                    (fun r hr => (hderiv r hr).continuousAt.continuousWithinAt)
                    (fun r hr => (hderiv r (interior_subset hr)).differentiableAt.differentiableWithinAt)
                    (C := 0) (by
                      intro r hr
                      rw [interior_Icc] at hr
                      rw [(hderiv r ⟨hr.1.le, hr.2.le⟩).deriv]
                      have hl1 := hM.lip_uu (p + r • (q - p)) (hsegU q hq p hp r hr.1.le hr.2.le) p hp v0 hv0
                      have hnr : ‖p + r • (q - p) - p‖ = r * ‖q - p‖ := by
                        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.1.le]
                      rw [hnr] at hl1
                      have h2' : (fderiv ℝ (fun y => Ψ y v0) (p + r • (q - p)) - fderiv ℝ (fun y => Ψ y v0) p) (q - p)
                          ≤ ‖fderiv ℝ (fun y => Ψ y v0) (p + r • (q - p)) - fderiv ℝ (fun y => Ψ y v0) p‖ * ‖q - p‖ :=
                        le_trans (Real.le_norm_self _) (ContinuousLinearMap.le_opNorm _ _)
                      have h9 := ContinuousLinearMap.sub_apply (fderiv ℝ (fun y => Ψ y v0) (p + r • (q - p)))
                        (fderiv ℝ (fun y => Ψ y v0) p) (q - p)
                      have h2 : fderiv ℝ (fun y => Ψ y v0) (p + r • (q - p)) (q - p) - fderiv ℝ (fun y => Ψ y v0) p (q - p)
                          ≤ ‖fderiv ℝ (fun y => Ψ y v0) (p + r • (q - p)) - fderiv ℝ (fun y => Ψ y v0) p‖ * ‖q - p‖ := by
                        linarith only [h2', h9]
                      have h3 := mul_le_mul_of_nonneg_right hl1 (norm_nonneg (q - p))
                      linarith only [h2, h3, show Luu * (r * ‖q - p‖) * ‖q - p‖ = Luu * r * ‖q - p‖ ^ 2 by ring])
                    0 (by simp) 1 (by simp) zero_le_one
                  simp only [zero_smul, add_zero, one_smul, add_sub_cancel, zero_mul, one_mul, mul_zero,
                    sub_zero, zero_pow two_ne_zero, one_pow] at hmvt
                  linarith only [hmvt]
                -- strong concavity at a maximiser
                open Filter Topology in
                have hsc : ∀ p ∈ U, ∀ vs ∈ V, (∀ v' ∈ V, Ψ p v' ≤ Ψ p vs) →
                    ∀ v' ∈ V, ρv / 2 * ‖v' - vs‖ ^ 2 ≤ Ψ p vs - Ψ p v' := by
                  intro p hp vs hvs hmx v' hv'
                  have h1 : Tendsto (fun r : ℝ => (1 - r) * (ρv / 2 * ‖v' - vs‖ ^ 2)) (𝓝[>] 0)
                      (𝓝 ((1 - 0) * (ρv / 2 * ‖v' - vs‖ ^ 2))) :=
                    (((tendsto_const_nhds.sub tendsto_id).mul_const _)).mono_left nhdsWithin_le_nhds
                  rw [sub_zero, one_mul] at h1
                  apply le_of_tendsto h1
                  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with r hr
                  obtain ⟨hr0, hr1⟩ := hr
                  have hc := (hM.Ψ_strongConcave p hp).2 hvs hv' (show 0 ≤ 1 - r by linarith) hr0.le (by ring)
                  have hmem := hM.V_convex hvs hv' (show 0 ≤ 1 - r by linarith) hr0.le (by ring)
                  have hm := hmx _ hmem
                  simp only [smul_eq_mul] at hc
                  rw [norm_sub_rev] at hc
                  have h4 : r * ((1 - r) * (ρv / 2 * ‖v' - vs‖ ^ 2)) ≤ r * (Ψ p vs - Ψ p v') := by
                    linarith only [hc, hm]
                  exact le_of_mul_le_mul_left h4 hr0
                have hF : ∀ t, IsFOA h U (δ t) Lbar (u t) (hhat t) (ghat t) := by
                  intro t u' hu'
                  rw [(hor t).1, (hor t).2]
                  have hut := huU t
                  have hvt := hv t
                  have hlow := hgrad U (fun y => Ψ y (v t)) (hM.Ψ_convex _ hvt) (u t) hut
                    (hM.Ψ_diff _ hvt _ (hS.U_sub hut)) u' hu'
                  have hmax' := hM.h_max u' (hS.U_sub hu')
                  have hle' : Ψ u' (v t) ≤ h u' := hmax'.2 ⟨v t, hvt, rfl⟩
                  beta_reduce at hlow
                  refine ⟨le_trans hlow hle', ?_⟩
                  obtain ⟨v', hv', hv'eq⟩ := hmax'.1
                  simp only at hv'eq
                  have hmaxu := hM.h_max (u t) (hS.U_sub hut)
                  obtain ⟨vs, hvs, hvseq⟩ := hmaxu.1
                  simp only at hvseq
                  have hub : ∀ y ∈ V, Ψ (u t) y ≤ Ψ (u t) vs := by
                    intro y hy
                    have h7 : Ψ (u t) y ≤ h (u t) := hmaxu.2 (Set.mem_image_of_mem (fun v => Ψ (u t) v) hy)
                    exact h7.trans_eq hvseq.symm
                  have d1 := hdesc v' hv' (u t) hut u' hu'
                  have d2 : fderiv ℝ (fun y => Ψ y v') (u t) (u' - u t)
                      ≤ fderiv ℝ (fun y => Ψ y (v t)) (u t) (u' - u t) +
                        ‖fderiv ℝ (fun y => Ψ y v') (u t) - fderiv ℝ (fun y => Ψ y (v t)) (u t)‖ * ‖u' - u t‖ := by
                    have h8 : (fderiv ℝ (fun y => Ψ y v') (u t) - fderiv ℝ (fun y => Ψ y (v t)) (u t)) (u' - u t)
                        ≤ ‖fderiv ℝ (fun y => Ψ y v') (u t) - fderiv ℝ (fun y => Ψ y (v t)) (u t)‖ * ‖u' - u t‖ :=
                      le_trans (Real.le_norm_self _) (ContinuousLinearMap.le_opNorm _ _)
                    have h9 := ContinuousLinearMap.sub_apply (fderiv ℝ (fun y => Ψ y v') (u t))
                      (fderiv ℝ (fun y => Ψ y (v t)) (u t)) (u' - u t)
                    linarith only [h8, h9]
                  have d3 := hsc (u t) hut vs hvs hub v' hv'
                  have d4 := hsc (u t) hut vs hvs hub (v t) hvt
                  have d5 : ‖v' - v t‖ ≤ ‖v' - vs‖ + ‖v t - vs‖ := by
                    have := norm_sub_le_norm_sub_add_norm_sub v' vs (v t)
                    rw [norm_sub_rev vs (v t)] at this; exact this
                  have hKl := hM.lip_uv (u t) hut v' hv' (v t) hvt
                  have hLuu0 := hM.lip_uu u' hu' (u t) hut (v t) hvt
                  have hδ := hvδ t
                  rw [← hvseq] at hδ
                  rw [hv'eq] at d1
                  have hK0 := norm_nonneg (fderiv ℝ (fun y => Ψ y v') (u t) - fderiv ℝ (fun y => Ψ y (v t)) (u t))
                  have hn0 := norm_nonneg (u' - u t)
                  have ha0 := norm_nonneg (v' - vs)
                  have hb0 := norm_nonneg (v t - vs)
                  have hc0 := norm_nonneg (v' - v t)
                  have hd0 := norm_nonneg (fderiv ℝ (fun y => Ψ y (v t)) u' - fderiv ℝ (fun y => Ψ y (v t)) (u t))
                  generalize ‖fderiv ℝ (fun y => Ψ y v') (u t) - fderiv ℝ (fun y => Ψ y (v t)) (u t)‖ = K
                    at d2 hKl hK0
                  generalize ‖u' - u t‖ = n at d1 d2 hLuu0 hn0 ⊢
                  generalize ‖v' - vs‖ = a at d3 d5 ha0
                  generalize ‖v t - vs‖ = b at d4 d5 hb0
                  generalize ‖v' - v t‖ = c0 at d5 hKl hc0
                  generalize ‖fderiv ℝ (fun y => Ψ y (v t)) u' - fderiv ℝ (fun y => Ψ y (v t)) (u t)‖ = dd
                    at hLuu0 hd0
                  generalize fderiv ℝ (fun y => Ψ y v') (u t) (u' - u t) = F1 at d1 d2
                  generalize fderiv ℝ (fun y => Ψ y (v t)) (u t) (u' - u t) = F0 at d2 ⊢
                  have hLuu : 0 ≤ Luu * n ^ 2 := by
                    have h0 : 0 ≤ Luu * n := le_trans hd0 hLuu0
                    have := mul_nonneg h0 hn0
                    linarith only [this, show Luu * n ^ 2 = Luu * n * n by ring]
                  have hY : ∀ c : ℝ, Luv * c * n ≤ ρv / 2 * c ^ 2 + Luv ^ 2 / (2 * ρv) * n ^ 2 := by
                    intro c
                    have e : Luv ^ 2 / (2 * ρv) * n ^ 2 = (Luv * n) ^ 2 / (2 * ρv) := by ring
                    rw [e]
                    have h1 : 0 ≤ (ρv * c - Luv * n) ^ 2 := sq_nonneg _
                    have h2 : Luv * c * n - ρv / 2 * c ^ 2 ≤ (Luv * n) ^ 2 / (2 * ρv) := by
                      rw [le_div_iff₀ (by positivity)]; linarith only [h1]
                    linarith only [h2]
                  have hKn : K * n ≤ ρv / 2 * a ^ 2 + ρv / 2 * b ^ 2 + Luv ^ 2 / ρv * n ^ 2 := by
                    have e : Luv ^ 2 / ρv * n ^ 2 = 2 * (Luv ^ 2 / (2 * ρv) * n ^ 2) := by field_simp
                    rw [e]
                    rcases le_or_gt 0 Luv with hL | hL
                    · have h1 : K ≤ Luv * (a + b) := le_trans hKl (mul_le_mul_of_nonneg_left d5 hL)
                      have h2 := mul_le_mul_of_nonneg_right h1 hn0
                      have h3 := hY a
                      have h4 := hY b
                      linarith only [h2, h3, h4]
                    · have h1 : K ≤ 0 := le_trans hKl (mul_nonpos_of_nonpos_of_nonneg hL.le hc0)
                      have : K = 0 := le_antisymm h1 hK0
                      rw [this, zero_mul]
                      positivity
                  have hLb2 : Lbar / 2 * n ^ 2 = Luu * n ^ 2 + Luv ^ 2 / ρv * n ^ 2 := by
                    rw [hLbar, hLh]; ring
                  linarith only [hLb2, d1, d2, d3, d4, hδ, hKn, hLuu]
                intro t x hx
                have hm := hmain hF t x hx
                have hApt := hApos t
                have hcv : ConcaveOn ℝ V (fun y => Ψ x y) := by
                  refine ⟨hM.V_convex, ?_⟩
                  intro a ha b hb c d hc hd hcd
                  have := (hM.Ψ_strongConcave x hx).2 ha hb hc hd hcd
                  have h0 : 0 ≤ c * d * (ρv / 2 * ‖a - b‖ ^ 2) := by positivity
                  exact le_trans (by linarith only [this, h0]) this
                have hJ := hcv.le_map_sum (t := Finset.range (t + 1)) (w := fun i => α i / accW α t) (p := v)
                  (fun i _ => (div_pos (hrun.α_pos i) hApt).le)
                  (by rw [← Finset.sum_div]; exact div_self hApt.ne') (fun i _ => hv i)
                have hvb : vbar α v t = ∑ i ∈ Finset.range (t + 1), (α i / accW α t) • v i := by
                  unfold vbar; rw [Finset.smul_sum]
                  refine Finset.sum_congr rfl (fun i _ => ?_)
                  rw [smul_smul, div_eq_inv_mul]
                rw [← hvb] at hJ
                simp only [smul_eq_mul] at hJ
                have hJ2 : ∑ i ∈ Finset.range (t + 1), α i * Ψ x (v i) ≤ accW α t * Ψ x (vbar α v t) := by
                  have := mul_le_mul_of_nonneg_left hJ hApt.le
                  rw [Finset.mul_sum] at this
                  have e : ∀ i, accW α t * (α i / accW α t * Ψ x (v i)) = α i * Ψ x (v i) := fun i => by
                    field_simp
                  simp only [e] at this
                  exact this
                have hψ : psiEst ζ ω μ Lbar α hhat ghat u t x
                    ≤ accW α t * dualInner Ψ ζ ω μ (vbar α v t) x + Lbar * OmegaU ω U (u 0) := by
                  have hO : bregman ω x (u 0) ≤ OmegaU ω U (u 0) := le_csSup hbddA ⟨x, hx, rfl⟩
                  have hs1 : ∑ i ∈ Finset.range (t + 1), α i * (hhat i + ghat i (x - u i) + ζ x + μ * ω x)
                      ≤ ∑ i ∈ Finset.range (t + 1), (α i * Ψ x (v i) + α i * (ζ x + μ * ω x)) := by
                    apply Finset.sum_le_sum
                    intro i _
                    have hl := hgrad U (fun y => Ψ y (v i)) (hM.Ψ_convex _ (hv i)) (u i) (huU i)
                      (hM.Ψ_diff _ (hv i) _ (hS.U_sub (huU i))) x hx
                    rw [← (hor i).1, ← (hor i).2] at hl
                    have := mul_le_mul_of_nonneg_left hl (hrun.α_pos i).le
                    linarith only [this]
                  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hs1
                  unfold psiEst dualInner
                  have hLO := mul_le_mul_of_nonneg_left hO hLb.le
                  unfold accW at hJ2 ⊢
                  linarith only [hs1, hJ2, hLO]
                rw [← hEeq, ← hA t]
                have key : accW α t * (Pobj h ζ ω μ (z t) - dualInner Ψ ζ ω μ (vbar α v t) x)
                    ≤ Lbar * OmegaU ω U (u 0) + errE α δ t := by linarith only [hm, hψ]
                have := mul_le_mul_of_nonneg_left key (inv_nonneg.mpr hApt.le)
                rw [← mul_assoc, inv_mul_cancel₀ hApt.ne', one_mul] at this
                rw [hLbar] at this
                linarith only [this]
