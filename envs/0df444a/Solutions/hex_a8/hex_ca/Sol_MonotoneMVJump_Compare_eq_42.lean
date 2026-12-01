-- Prove2me | solution 1 for MonotoneMVJump.Compare.eq_42
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T02:37:35.482499+00:00
-- url     : https://prove2.me/submissions/68800526-d6f1-45a4-8bc0-d3db01aa9f71

import Mathlib
import Definitions.hex_0a.hex_e6.Def_MonotoneMVJump_Compare_PDE

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MonotoneMVJump.Compare.PDEAux

variable {Ω : Type*} [MeasurableSpace Ω] {M : Market Ω} {G F : ℝ → ℝ → ℝ}

lemma G_eq (hF : IsHopfColeSolution M G F) : G = fun w v => -Real.exp (F w v) := by
  funext w v; exact hF.hopf_cole w v

lemma Hf_eq (hF : IsHopfColeSolution M G F) : Hf G = fun w v => Real.exp (-F w v) := by
  funext w v; unfold Hf; rw [hF.hopf_cole, Real.exp_neg]; field_simp

lemma dt_G (hF : IsHopfColeSolution M G F) (z s : ℝ) (hs : s ∈ Set.Ioo 0 (M.T : ℝ)) :
    dt G z s = -Real.exp (F z s) * dt F z s := by
  unfold dt; rw [G_eq hF]
  have h : HasDerivAt (fun v => -Real.exp (F z v))
      (-(Real.exp (F z s) * deriv (fun v => F z v) s)) s :=
    (hF.diff_t z s hs).hasDerivAt.exp.neg
  show deriv (fun v => -Real.exp (F z v)) s = _
  rw [h.deriv]; ring

lemma dt_H (hF : IsHopfColeSolution M G F) (z s : ℝ) (hs : s ∈ Set.Ioo 0 (M.T : ℝ)) :
    dt (Hf G) z s = -Real.exp (-F z s) * dt F z s := by
  unfold dt; rw [Hf_eq hF]
  have h : HasDerivAt (fun v => Real.exp (-F z v))
      (Real.exp (-F z s) * -deriv (fun v => F z v) s) s :=
    (hF.diff_t z s hs).hasDerivAt.neg.exp
  show deriv (fun v => Real.exp (-F z v)) s = _
  rw [h.deriv]; ring

lemma dz_G (hF : IsHopfColeSolution M G F) (w s : ℝ) (hs : s ∈ Set.Ico 0 (M.T : ℝ)) :
    dz G w s = -Real.exp (F w s) * dz F w s := by
  unfold dz; rw [G_eq hF]
  have h : HasDerivAt (fun w' => -Real.exp (F w' s))
      (-(Real.exp (F w s) * deriv (fun w' => F w' s) w)) w :=
    ((hF.diff_z s hs) w).hasDerivAt.exp.neg
  show deriv (fun w' => -Real.exp (F w' s)) w = _
  rw [h.deriv]; ring

lemma dz_H (hF : IsHopfColeSolution M G F) (w s : ℝ) (hs : s ∈ Set.Ico 0 (M.T : ℝ)) :
    dz (Hf G) w s = -Real.exp (-F w s) * dz F w s := by
  unfold dz; rw [Hf_eq hF]
  have h : HasDerivAt (fun w' => Real.exp (-F w' s))
      (Real.exp (-F w s) * -deriv (fun w' => F w' s) w) w :=
    ((hF.diff_z s hs) w).hasDerivAt.neg.exp
  show deriv (fun w' => Real.exp (-F w' s)) w = _
  rw [h.deriv]; ring

lemma dzz_G (hF : IsHopfColeSolution M G F) (w s : ℝ) (hs : s ∈ Set.Ico 0 (M.T : ℝ)) :
    dzz G w s = -Real.exp (F w s) * (dz F w s ^ 2 + dzz F w s) := by
  unfold dzz
  have hfun : (fun w' => dz G w' s) = fun w' => -Real.exp (F w' s) * dz F w' s := by
    funext w'; exact dz_G hF w' s hs
  rw [hfun]
  have h1 : HasDerivAt (fun w' => -Real.exp (F w' s))
      (-(Real.exp (F w s) * deriv (fun w' => F w' s) w)) w :=
    ((hF.diff_z s hs) w).hasDerivAt.exp.neg
  have h2 := ((hF.diff_zz s hs) w).hasDerivAt
  have h := h1.fun_mul h2
  rw [h.deriv]
  unfold dz; ring

lemma dzz_H (hF : IsHopfColeSolution M G F) (w s : ℝ) (hs : s ∈ Set.Ico 0 (M.T : ℝ)) :
    dzz (Hf G) w s = Real.exp (-F w s) * (dz F w s ^ 2 - dzz F w s) := by
  unfold dzz
  have hfun : (fun w' => dz (Hf G) w' s) = fun w' => -Real.exp (-F w' s) * dz F w' s := by
    funext w'; exact dz_H hF w' s hs
  rw [hfun]
  have h1 : HasDerivAt (fun w' => -Real.exp (-F w' s))
      (-(Real.exp (-F w s) * -deriv (fun w' => F w' s) w)) w :=
    ((hF.diff_z s hs) w).hasDerivAt.neg.exp.neg
  have h2 := ((hF.diff_zz s hs) w).hasDerivAt
  have h := h1.fun_mul h2
  rw [h.deriv]
  unfold dz; ring

/-- (20) rewritten for `F`. -/
lemma pde_F (hF : IsHopfColeSolution M G F) (z s : ℝ) (hs : s ∈ Set.Ioo 0 (M.T : ℝ)) :
    dt F z s + M.alpha z * dz F z s + 1 / 2 * M.b z ^ 2 * (dz F z s ^ 2 + dzz F z s)
      - M.beta z * M.b z ^ 2 * dz F z s ^ 2 + M.lam z = 0 := by
  have hs' : s ∈ Set.Ico 0 (M.T : ℝ) := ⟨hs.1.le, hs.2⟩
  have h := hF.pde z s hs
  rw [dt_G hF z s hs, dz_G hF z s hs', dzz_G hF z s hs', hF.hopf_cole] at h
  have he : Real.exp (F z s) ≠ 0 := (Real.exp_pos _).ne'
  have : -Real.exp (F z s) * (dt F z s + M.alpha z * dz F z s
      + 1 / 2 * M.b z ^ 2 * (dz F z s ^ 2 + dzz F z s)
      - M.beta z * M.b z ^ 2 * dz F z s ^ 2 + M.lam z) = 0 := by
    rw [← h]; field_simp; ring
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd (neg_eq_zero.mp h0) he
  · exact h0

end MonotoneMVJump.Compare.PDEAux

namespace MonotoneMVJump.Compare.PDEAux
variable {Ω : Type*} [MeasurableSpace Ω] {M : Market Ω} {G F : ℝ → ℝ → ℝ}

lemma dzG_div_G (hF : IsHopfColeSolution M G F) (w s : ℝ) (hs : s ∈ Set.Ico 0 (M.T : ℝ)) :
    dz G w s / G w s = dz F w s := by
  rw [dz_G hF w s hs, hF.hopf_cole]
  have : Real.exp (F w s) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

lemma dzH_div_H (hF : IsHopfColeSolution M G F) (w s : ℝ) (hs : s ∈ Set.Ico 0 (M.T : ℝ)) :
    dz (Hf G) w s / Hf G w s = -dz F w s := by
  rw [dz_H hF w s hs, Hf_eq hF]
  have : Real.exp (-F w s) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

end MonotoneMVJump.Compare.PDEAux

open MonotoneMVJump.Compare MonotoneMVJump.Compare.PDEAux

theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Market Ω) (hM : M.Standing)
    (G : ℝ → ℝ → ℝ) (hG : IsGSolution M G) :
    ∀ z : ℝ, ∀ s ∈ Set.Ioo 0 (M.T : ℝ),
      dt (Hf G) z s + dz (Hf G) z s * (M.a z + 2 * M.ρW * M.b z * zeta M G z s * M.σ z)
        + 1 / 2 * dzz (Hf G) z s * M.b z ^ 2
        + Hf G z s * (M.σ z ^ 2 * M.b z ^ 2 * M.ρW ^ 2 / M.Sig z
            * (dz (Hf G) z s ^ 2 / Hf G z s ^ 2) - M.lam z) = 0 := by
  obtain ⟨F, hF⟩ := hG
  intro z s hs
  have hs' : s ∈ Set.Ico 0 (M.T : ℝ) := ⟨hs.1.le, hs.2⟩
  have hp := pde_F hF z s hs
  have hS := (hM.Sig_pos z).ne'
  have hrho : M.ρbarW ^ 2 = 1 - M.ρW ^ 2 := by linarith [hM.rho]
  have hz : zeta M G z s = -(M.μ z - M.r - M.σ z * M.b z * M.ρW * dz F z s) / M.Sig z := by
    unfold zeta; rw [mul_div_assoc, dzG_div_G hF z s hs']
  have hq : dz (Hf G) z s ^ 2 / Hf G z s ^ 2 = dz F z s ^ 2 := by
    rw [← div_pow, dzH_div_H hF z s hs']; ring
  rw [hq, dt_H hF z s hs, dz_H hF z s hs', dzz_H hF z s hs', Hf_eq hF, hz]
  have hFt : dt F z s = -(M.alpha z * dz F z s + 1 / 2 * M.b z ^ 2 * (dz F z s ^ 2 + dzz F z s)
      - M.beta z * M.b z ^ 2 * dz F z s ^ 2 + M.lam z) := by linarith
  rw [hFt]
  simp only [Market.alpha, Market.beta, Market.lam]
  rw [hrho]
  have hS' : M.Sig z = M.σ z ^ 2 + M.m z := rfl
  field_simp
  rw [hS']
  ring
