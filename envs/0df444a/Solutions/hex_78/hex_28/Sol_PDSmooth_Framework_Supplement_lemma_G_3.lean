-- Prove2me | solution 1 for PDSmooth.Framework.Supplement.lemma_G_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:33:16.688804+00:00
-- url     : https://prove2.me/submissions/071aad13-bd45-4f62-b4b3-bbe4fb1ba9e9

import Mathlib
import Definitions.hex_71.hex_80.Def_PDSmooth_Framework_Supplement_Problem
import Definitions.hex_f6.hex_1f.Def_PDSmooth_Framework_Supplement_FOA
import Definitions.hex_10.hex_20.Def_PDSmooth_Framework_Supplement_Alg2

open PDSmooth
open PDSmooth.Framework
open PDSmooth.Framework.Supplement

open PDSmooth.Framework

/-- Lemma G.3, p. 42, for a run of Algorithm 2.
(G.11): if the oracle outputs are `(δ_t, L̄)`-FOAs and `u*` minimizes `P` over `U`, then
`ψ_t(u*) ≤ A_t P* + L̄ D(u*, u₀)` for all `t` (hence `ψ*_t ≤ A_t P* + L̄ D(u*, u₀)`).
(G.12): if `U` is bounded, `h` has the max-structure, and `(ĥ_t, ĝ_t) = (Ψ̄(u_t,v_t), ∇_uΨ̄(u_t,v_t))`
for some `v_t ∈ V` (not required to satisfy (5.21)), then `D(·, u₀)` is bounded above on `U`
(`Ω(u₀) < +∞`) and `ψ_t(x) ≤ A_t (Ψ̄(x, v̄_t) + ζ(x) + μω(x)) + L̄Ω(u₀)` for all `t` and `x ∈ U`
(hence `ψ*_t ≤ A_t Ξ(v̄_t) + L̄Ω(u₀)`). -/
theorem solution {UU VV : Type*} [NormedAddCommGroup UU] [NormedSpace ℝ UU] [FiniteDimensional ℝ UU]
    [NormedAddCommGroup VV] [NormedSpace ℝ VV] [FiniteDimensional ℝ VV]
    {U U' Wo : Set UU} {h ζ ω : UU → ℝ} {Lh μ : ℝ} (hS : Sec5Setting U U' Wo h ζ ω Lh μ)
    (Lbar : ℝ) (α δ hhat : ℕ → ℝ) (ghat s : ℕ → UU →L[ℝ] ℝ) (u ubar z w : ℕ → UU)
    (hrun : IsAlg2Run U Wo ζ ω μ Lh Lbar α δ hhat ghat s u ubar z w) :
    ((∀ t, IsFOA h U (δ t) Lbar (u t) (hhat t) (ghat t)) →
      ∀ ustar ∈ U, (∀ x ∈ U, Pobj h ζ ω μ ustar ≤ Pobj h ζ ω μ x) →
      ∀ t : ℕ, psiEst ζ ω μ Lbar α hhat ghat u t ustar
        ≤ accW α t * Pobj h ζ ω μ ustar + Lbar * bregman ω ustar (u 0)) ∧
    (∀ (V V' : Set VV) (Ψ : UU → VV → ℝ) (Luu Luv ρv : ℝ) (v : ℕ → VV),
      MaxStructure U U' h V V' Ψ Luu Luv ρv → Bornology.IsBounded U → (∀ t, v t ∈ V) →
      (∀ t, hhat t = Ψ (u t) (v t) ∧ ghat t = fderiv ℝ (fun y => Ψ y (v t)) (u t)) →
      BddAbove ((fun x => bregman ω x (u 0)) '' U) ∧
      ∀ t : ℕ, ∀ x ∈ U, psiEst ζ ω μ Lbar α hhat ghat u t x
        ≤ accW α t * dualInner Ψ ζ ω μ (vbar α v t) x + Lbar * OmegaU ω U (u 0)) := by
          have hrange : ∀ t : ℕ, ∀ c : ℝ, ∑ i ∈ Finset.range (t + 1), α i * c = accW α t * c := by
            intro t c
            unfold accW
            rw [Finset.sum_mul]
          have hA : ∀ t : ℕ, 0 < accW α t := by
            intro t
            unfold accW
            exact Finset.sum_pos (fun i _ => hrun.α_pos i) ⟨0, by simp⟩
          refine ⟨?_, ?_⟩
          · intro hfoa us hus _ t
            unfold psiEst
            have h1 : ∑ i ∈ Finset.range (t + 1), α i * (hhat i + ghat i (us - u i) + ζ us + μ * ω us)
                ≤ accW α t * Pobj h ζ ω μ us := by
              rw [← hrange]
              refine Finset.sum_le_sum fun i _ => ?_
              refine mul_le_mul_of_nonneg_left ?_ (hrun.α_pos i).le
              have := (hfoa i us hus).1
              unfold Pobj
              linarith
            linarith
          · intro V V' Ψ Luu Luv ρv v hM hbdd hv hor
            have hτ0 : ∀ t, 0 ≤ avgW α t := fun t => (div_pos (hrun.α_pos t) (hA t)).le
            have hτ1 : ∀ t, avgW α t ≤ 1 := by
              intro t
              unfold avgW
              rw [div_le_one (hA t)]
              unfold accW
              exact Finset.single_le_sum (f := α) (fun i _ => (hrun.α_pos i).le) (by simp)
            have hcomb : ∀ t, ∀ x ∈ U, ∀ y ∈ U,
                (1 - avgW α t) • x + avgW α t • y ∈ U := by
              intro t x hx y hy
              exact hS.U_convex hx hy (by linarith [hτ1 t]) (hτ0 t) (by ring)
            have hz : ∀ t, z t ∈ U := by
              intro t
              induction t with
              | zero => exact hrun.z_zero.1.1
              | succ n ih =>
                rw [hrun.z_succ n]
                exact hcomb _ _ ih _ (hrun.w_succ n).1.1
            have hu : ∀ t, u t ∈ U := by
              intro t
              cases t with
              | zero => exact hrun.u0_mem.1
              | succ n =>
                rw [hrun.u_succ n]
                exact hcomb _ _ (hz n) _ (hrun.ubar_succ n).1.1
            have hUc : IsCompact U := Metric.isCompact_of_isClosed_isBounded hS.U_closed hbdd
            have hB : BddAbove ((fun x => bregman ω x (u 0)) '' U) := by
              refine (hUc.image_of_continuousOn ?_).bddAbove
              have hω := hS.ω_cont
              unfold bregman
              fun_prop
            refine ⟨hB, ?_⟩
            intro t x hx
            -- gradient inequality
            have hgrad : ∀ i, hhat i + ghat i (x - u i) ≤ Ψ x (v i) := by
              intro i
              rw [(hor i).1, (hor i).2]
              have hd := hM.Ψ_diff (v i) (hv i) (u i) (hS.U_sub (hu i))
              have hc := hM.Ψ_convex (v i) (hv i)
              set f : UU → ℝ := fun y => Ψ y (v i) with hf
              have hline : HasDerivAt (fun r : ℝ => u i + r • (x - u i)) (x - u i) 0 := by
                simpa using ((hasDerivAt_id (0:ℝ)).smul_const (x - u i)).const_add (u i)
              have hder : HasDerivAt (fun r : ℝ => f (u i + r • (x - u i))) (fderiv ℝ f (u i) (x - u i)) 0 := by
                have h0 : HasFDerivAt f (fderiv ℝ f (u i)) (u i + (0:ℝ) • (x - u i)) := by
                  simpa using hd.hasFDerivAt
                exact h0.comp_hasDerivAt (0:ℝ) hline
              have hslope := hder.tendsto_slope_zero_right
              have hle : fderiv ℝ f (u i) (x - u i) ≤ f x - f (u i) := by
                refine le_of_tendsto hslope ?_
                have hmem : Set.Ioo (0:ℝ) 1 ∈ nhdsWithin (0:ℝ) (Set.Ioi 0) :=
                  Ioo_mem_nhdsGT one_pos
                filter_upwards [hmem] with r hr
                have hcv := hc.2 (hu i) hx (by linarith [hr.2] : (0:ℝ) ≤ 1 - r) hr.1.le (by ring)
                have he : (1 - r) • u i + r • x = u i + r • (x - u i) := by
                  module
                rw [he] at hcv
                simp only [smul_eq_mul] at hcv
                simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
                rw [inv_mul_le_iff₀ hr.1]
                change f (u i + r • (x - u i)) ≤ (1 - r) * f (u i) + r * f x at hcv
                linarith
              change f (u i) + _ ≤ f x
              linarith
            have hconc : ConcaveOn ℝ V (fun w => Ψ x w) :=
              (hM.Ψ_strongConcave x hx).concaveOn (fun r => by have := hM.ρv_pos; positivity)
            have hjen : ∑ i ∈ Finset.range (t + 1), α i * Ψ x (v i) ≤ accW α t * Ψ x (vbar α v t) := by
              have hj := hconc.le_map_centerMass (t := Finset.range (t + 1)) (w := α) (p := v)
                (fun i _ => (hrun.α_pos i).le) (hA t) (fun i _ => hv i)
              have hj' : (accW α t)⁻¹ * ∑ i ∈ Finset.range (t + 1), α i * Ψ x (v i)
                  ≤ Ψ x (vbar α v t) := by
                simpa [Finset.centerMass, vbar, accW] using hj
              rwa [inv_mul_le_iff₀ (hA t)] at hj'
            have hΩ : bregman ω x (u 0) ≤ OmegaU ω U (u 0) :=
              le_csSup hB (Set.mem_image_of_mem _ hx)
            have h2 : Lbar * bregman ω x (u 0) ≤ Lbar * OmegaU ω U (u 0) :=
              mul_le_mul_of_nonneg_left hΩ hrun.Lbar_pos.le
            have h1 : ∑ i ∈ Finset.range (t + 1), α i * (hhat i + ghat i (x - u i) + ζ x + μ * ω x)
                ≤ ∑ i ∈ Finset.range (t + 1), (α i * Ψ x (v i) + α i * (ζ x + μ * ω x)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [← mul_add]
              refine mul_le_mul_of_nonneg_left ?_ (hrun.α_pos i).le
              linarith [hgrad i]
            rw [Finset.sum_add_distrib, hrange] at h1
            unfold psiEst dualInner
            nlinarith
