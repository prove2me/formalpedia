-- Prove2me | solution 1 for MonotoneMVJump.Compare.theorem_8
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T02:30:27.499648+00:00
-- url     : https://prove2.me/submissions/692d9932-3678-4e2f-bf4c-e35265b5875c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_0a.hex_e6.Def_MonotoneMVJump_Compare_PDE
import Theorems.hex_6f.hex_53.Thm_MonotoneMVJump_Compare_moments_RT

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MonotoneMVJump.Compare.T8Aux

/-- `(−1/f)'/(−1/f) = −f'/f` at a point where `f ≠ 0`, with Mathlib's `deriv` convention. -/
lemma deriv_neg_inv_div (f : ℝ → ℝ) (w : ℝ) (hf : f w ≠ 0) :
    deriv (fun v => -1 / f v) w / (-1 / f w) = -(deriv f w / f w) := by
  by_cases hd : DifferentiableAt ℝ f w
  · have h1 : (fun v => -1 / f v) = fun v => -(f v)⁻¹ := by
      funext v; rw [neg_div, one_div]
    rw [h1, deriv.fun_neg, deriv_fun_inv'' hd hf]
    field_simp
  · have h0 : deriv f w = 0 := deriv_zero_of_not_differentiableAt hd
    have hd' : ¬ DifferentiableAt ℝ (fun v => -1 / f v) w := by
      intro h
      apply hd
      have hne : (-1 / f w) ≠ 0 := by
        rw [neg_div]; exact neg_ne_zero.mpr (one_div_ne_zero hf)
      have := (differentiableAt_const (-1 : ℝ)).fun_div h hne
      have heq : (fun v => -1 / (-1 / f v)) = f := by
        funext v
        by_cases hv : f v = 0
        · simp [hv]
        · field_simp
      rwa [heq] at this
    rw [deriv_zero_of_not_differentiableAt hd', h0]
    simp

end MonotoneMVJump.Compare.T8Aux

open MonotoneMVJump.Compare

theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Market Ω) (hM : M.Standing)
    (hP1 : PropOneConditions M) (G : ℝ → ℝ → ℝ) (hG : IsGSolution M G)
    (t : ℝ≥0) (ht : t < M.T) (z : ℝ) (Z : ℝ≥0 → Ω → ℝ) (hZ : M.IsFactor t z Z)
    (hA1 : Assumption1 M G t Z) (θ : ℝ) (hθ : 0 < θ) (x : ℝ) (R : ℝ≥0 → Ω → ℝ)
    (hR : IsRProcess M G t Z R) (hER : ∫ ω, R M.T ω ∂M.P ≠ 1)
    (hVar : 0 < variance (R M.T) M.P) :
    ∀ (X : ℝ≥0 → Ω → ℝ) (s : ℝ≥0), t ≤ s → s ≤ M.T → ∀ ω,
      mmvStrategyX M G x (1 / (2 * θ)) z t Z X s ω
        = mvStrategy39 M G (Dstar M.P θ x R M.T) Z X s ω := by
  intro X s _ _ ω
  have : IsProbabilityMeasure M.P := hM.prob
  obtain ⟨F, hF⟩ := hG
  have hGne : ∀ w v, G w v ≠ 0 := fun w v => by
    rw [hF.hopf_cole]; exact neg_ne_zero.mpr (Real.exp_pos _).ne'
  obtain ⟨h1, h2⟩ := moments_RT M hM hP1 G ⟨F, hF⟩ t ht z Z hZ R hR
  -- `R_T` is square integrable
  have hmeas : AEStronglyMeasurable (R M.T) M.P := by
    have hadapt := hR.1
    exact ((hadapt M.T).mono (M.filt.le M.T)).aestronglyMeasurable
  have hH : Hf G z t ≠ 0 := by
    unfold Hf; rw [neg_div]; exact neg_ne_zero.mpr (one_div_ne_zero (hGne _ _))
  have hint2 : Integrable (fun ω => R M.T ω ^ 2) M.P := by
    by_contra hc
    rw [integral_undef hc] at h2
    exact hH h2.symm
  have hL2 : MemLp (R M.T) 2 M.P := (memLp_two_iff_integrable_sq hmeas).mpr hint2
  have hvar : variance (R M.T) M.P = Hf G z t - Hf G z t ^ 2 := by
    rw [variance_eq_sub hL2]
    have e2 : M.P[R M.T ^ 2] = ∫ ω, R M.T ω ^ 2 ∂M.P := rfl
    have e1 : M.P[R M.T] = ∫ ω, R M.T ω ∂M.P := rfl
    rw [e2, e1, h1, h2]
  -- `D* = x − G(z,t)/θ`
  have hD : Dstar M.P θ x R M.T = x - G z t / θ := by
    unfold Dstar
    rw [hvar, h1]
    have hH1 : 1 - Hf G z t ≠ 0 := by
      intro h; apply hER; rw [h1]; linarith
    have hq : (1 - Hf G z t) / (Hf G z t - Hf G z t ^ 2) = 1 / Hf G z t := by
      rw [show Hf G z t - Hf G z t ^ 2 = Hf G z t * (1 - Hf G z t) by ring]
      field_simp
    have hGz := hGne z t
    have hq2 : 1 / Hf G z t = -G z t := by
      unfold Hf; field_simp
    rw [hq, hq2]; ring
  -- the brackets coincide
  have hbr : dz (Hf G) (Z s ω) s / Hf G (Z s ω) s = -(dz G (Z s ω) s / G (Z s ω) s) := by
    unfold dz Hf
    exact T8Aux.deriv_neg_inv_div (fun w => G w s) (Z s ω) (hGne _ _)
  unfold mmvStrategyX mvStrategy39
  rw [hD]
  have hb2 : M.σ (Z s ω) * M.b (Z s ω) * M.ρW * dz (Hf G) (Z s ω) ↑s / Hf G (Z s ω) ↑s
      = -(M.σ (Z s ω) * M.b (Z s ω) * M.ρW * dz G (Z s ω) ↑s / G (Z s ω) ↑s) := by
    rw [mul_div_assoc, hbr, mul_div_assoc]; ring
  rw [hb2]
  field_simp
  ring
