-- Prove2me | solution 1 for MonotoneMVJump.Compare.moments_RT
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T02:54:37.642875+00:00
-- url     : https://prove2.me/submissions/bd77a629-91e1-40db-85b8-18af73590edd
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_0a.hex_e6.Def_MonotoneMVJump_Compare_PDE
import Theorems.hex_31.hex_45.Thm_MonotoneMVJump_Compare_lemma_3_first
import Theorems.hex_a1.hex_1c.Thm_MonotoneMVJump_Compare_lemma_3_second
import Theorems.hex_ba.hex_b7.Thm_MonotoneMVJump_Compare_eq_41
import Theorems.hex_a8.hex_ca.Thm_MonotoneMVJump_Compare_eq_42
import Theorems.hex_28.hex_78.Thm_MonotoneMVJump_Compare_zeta_quadratic_identity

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

lemma dzG_T (hF : IsHopfColeSolution M G F) (w : ℝ) : dz G w M.T = 0 := by
  unfold dz
  have : (fun w' => G w' M.T) = fun _ => -1 := by
    funext w'; exact hF.terminal w'
  rw [this, deriv_const]

/-- `|G_z/G| ≤ C` on `ℝ × [0, T]`. -/
lemma abs_dzG_div_G_le (hF : IsHopfColeSolution M G F) {CF : ℝ}
    (hCF : ∀ z, (∀ s ∈ Set.Icc 0 (M.T : ℝ), |F z s| ≤ CF) ∧
      (∀ s ∈ Set.Ico 0 (M.T : ℝ), |dz F z s| ≤ CF ∧ |dzz F z s| ≤ CF) ∧
      ∀ s ∈ Set.Ioo 0 (M.T : ℝ), |dt F z s| ≤ CF)
    (w s : ℝ) (hs : s ∈ Set.Icc 0 (M.T : ℝ)) : |dz G w s / G w s| ≤ CF := by
  have hCF0 : 0 ≤ CF := le_trans (abs_nonneg _) ((hCF w).1 0 ⟨le_rfl, M.T.2⟩)
  rcases eq_or_lt_of_le hs.2 with h | h
  · rw [h, dzG_T hF]; simpa using hCF0
  · rw [dzG_div_G hF w s ⟨hs.1, h⟩]; exact ((hCF w).2.1 s ⟨hs.1, h⟩).1

end MonotoneMVJump.Compare.PDEAux


lemma coef_bounds_aux (σ d e S m L Cl CF : ℝ) (hS : 0 < S) (hSdef : S = σ ^ 2 + m)
    (hm : 0 ≤ m) (hL : d ^ 2 = L * S) (hL0 : 0 ≤ L) (hLC : L ≤ Cl) (hCF : 0 ≤ CF)
    (he : |e| ≤ Cl * CF) :
    |(σ * e - d) / S * d| ≤ 3 * Cl ^ 2 * CF ^ 2 + 4 * Cl + 2 * Cl * CF + 1 ∧
    |(σ * e - d) / S * σ| ≤ 3 * Cl ^ 2 * CF ^ 2 + 4 * Cl + 2 * Cl * CF + 1 ∧
    ((σ * e - d) / S) ^ 2 * m ≤ 3 * Cl ^ 2 * CF ^ 2 + 4 * Cl + 2 * Cl * CF + 1 := by
  have hCl : 0 ≤ Cl := hL0.trans hLC
  have hB : 0 ≤ Cl * CF := mul_nonneg hCl hCF
  have hσS : σ ^ 2 ≤ S := by rw [hSdef]; linarith
  have hmS : m ≤ S := by rw [hSdef]; nlinarith [sq_nonneg σ]
  have he2 : e ^ 2 ≤ (Cl * CF) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) he 2
  set k := σ * e with hk
  have hk2 : k ^ 2 ≤ (Cl * CF) ^ 2 * S := by
    rw [hk, mul_pow]
    calc σ ^ 2 * e ^ 2 ≤ S * (Cl * CF) ^ 2 :=
          mul_le_mul hσS he2 (sq_nonneg _) hS.le
      _ = (Cl * CF) ^ 2 * S := by ring
  have hdd : d ^ 2 ≤ Cl * S := by rw [hL]; exact mul_le_mul_of_nonneg_right hLC hS.le
  have hx : 0 ≤ (Cl * CF) ^ 2 * S := by positivity
  have hy : 0 ≤ Cl * S := mul_nonneg hCl hS.le
  have hz : 0 ≤ Cl * CF * S := mul_nonneg hB hS.le
  have hBig : (3 * Cl ^ 2 * CF ^ 2 + 4 * Cl + 2 * Cl * CF + 1) * S
      = 3 * ((Cl * CF) ^ 2 * S) + 4 * (Cl * S) + 2 * (Cl * CF * S) + S := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, abs_div, abs_of_pos hS, div_le_iff₀ hS, hBig]
    have e1 : |(k - d) * d| ≤ (k ^ 2 + 3 * d ^ 2) / 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (k - d), sq_nonneg (k + d)]
    linarith
  · rw [div_mul_eq_mul_div, abs_div, abs_of_pos hS, div_le_iff₀ hS, hBig]
    have e0 : (k - d) * σ = σ ^ 2 * e - d * σ := by rw [hk]; ring
    rw [e0]
    have h1 : |σ ^ 2 * e| ≤ S * (Cl * CF) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul hσS he (abs_nonneg _) hS.le
    have h2 : |d * σ| ≤ (d ^ 2 + σ ^ 2) / 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (d - σ), sq_nonneg (d + σ)]
    have h3 := abs_sub (σ ^ 2 * e) (d * σ)
    nlinarith
  · rw [div_pow]
    have h1 : (k - d) ^ 2 / S ^ 2 * m ≤ (k - d) ^ 2 / S := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hS]
      have := mul_le_mul_of_nonneg_left hmS (sq_nonneg (k - d))
      nlinarith [sq_nonneg (k - d)]
    refine h1.trans ?_
    rw [div_le_iff₀ hS, hBig]
    have e : (k - d) ^ 2 ≤ 2 * k ^ 2 + 2 * d ^ 2 := by nlinarith [sq_nonneg (k + d)]
    linarith

open MonotoneMVJump.Compare MonotoneMVJump.Compare.PDEAux

theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Market Ω) (hM : M.Standing)
    (hP1 : PropOneConditions M) (G : ℝ → ℝ → ℝ) (hG : IsGSolution M G)
    (t : ℝ≥0) (ht : t < M.T) (z : ℝ) (Z : ℝ≥0 → Ω → ℝ) (hZ : M.IsFactor t z Z)
    (R : ℝ≥0 → Ω → ℝ) (hR : IsRProcess M G t Z R) :
    ∫ ω, R M.T ω ∂M.P = Hf G z t ∧ ∫ ω, R M.T ω ^ 2 ∂M.P = Hf G z t := by
  obtain ⟨F, hF⟩ := hG
  have hG : IsGSolution M G := ⟨F, hF⟩
  obtain ⟨CF, hCF⟩ := hF.bdd
  have hCF0 : 0 ≤ CF := le_trans (abs_nonneg _) ((hCF 0).1 0 ⟨le_rfl, M.T.2⟩)
  obtain ⟨Cl, hCl⟩ := hP1.bdd
  have hCl0 : 0 ≤ Cl := le_trans (abs_nonneg _) (hCl 0).1
  have hHeq := Hf_eq hF
  ------------------------------------------------------------------
  -- regularity of `H = e^{-F}`
  have hcontF := hF.cont
  have hH_cont : ContinuousOn (Function.uncurry (Hf G)) (Set.univ ×ˢ Set.Icc 0 (M.T : ℝ)) := by
    rw [hHeq]; exact hcontF.neg.rexp
  have hH_t : ∀ w, ∀ s ∈ Set.Ioo 0 (M.T : ℝ), DifferentiableAt ℝ (fun v => Hf G w v) s := by
    intro w s hs; rw [hHeq]; exact (hF.diff_t w s hs).neg.exp
  have hH_z : ∀ s ∈ Set.Ico 0 (M.T : ℝ), Differentiable ℝ (fun w => Hf G w s) := by
    intro s hs; rw [hHeq]; exact (hF.diff_z s hs).neg.exp
  have hH_zz : ∀ s ∈ Set.Ico 0 (M.T : ℝ), Differentiable ℝ (fun w => dz (Hf G) w s) := by
    intro s hs
    have : (fun w => dz (Hf G) w s) = fun w => -Real.exp (-F w s) * dz F w s := by
      funext w; exact dz_H hF w s hs
    rw [this]
    exact ((hF.diff_z s hs).neg.exp.neg).mul (hF.diff_zz s hs)
  have hH_ct : ContinuousOn (Function.uncurry (dt (Hf G))) (Set.univ ×ˢ Set.Ioo 0 (M.T : ℝ)) := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ => -Real.exp (-F q.1 q.2) * dt F q.1 q.2)
        (Set.univ ×ˢ Set.Ioo 0 (M.T : ℝ)) :=
      ((hcontF.mono (Set.prod_mono le_rfl Set.Ioo_subset_Icc_self)).neg.rexp.neg).mul hF.cont_t
    refine h1.congr ?_
    rintro ⟨w, s⟩ ⟨-, hs⟩
    exact dt_H hF w s hs
  have hH_cz : ContinuousOn (Function.uncurry (dz (Hf G))) (Set.univ ×ˢ Set.Ico 0 (M.T : ℝ)) := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ => -Real.exp (-F q.1 q.2) * dz F q.1 q.2)
        (Set.univ ×ˢ Set.Ico 0 (M.T : ℝ)) :=
      ((hcontF.mono (Set.prod_mono le_rfl Set.Ico_subset_Icc_self)).neg.rexp.neg).mul hF.cont_z
    refine h1.congr ?_
    rintro ⟨w, s⟩ ⟨-, hs⟩
    exact dz_H hF w s hs
  have hH_czz : ContinuousOn (Function.uncurry (dzz (Hf G)))
      (Set.univ ×ˢ Set.Ico 0 (M.T : ℝ)) := by
    have h1 : ContinuousOn
        (fun q : ℝ × ℝ => Real.exp (-F q.1 q.2) * (dz F q.1 q.2 ^ 2 - dzz F q.1 q.2))
        (Set.univ ×ˢ Set.Ico 0 (M.T : ℝ)) :=
      ((hcontF.mono (Set.prod_mono le_rfl Set.Ico_subset_Icc_self)).neg.rexp).mul
        ((hF.cont_z.pow 2).sub hF.cont_zz)
    refine h1.congr ?_
    rintro ⟨w, s⟩ ⟨-, hs⟩
    exact dzz_H hF w s hs
  have hexp_le : ∀ w, ∀ s ∈ Set.Icc 0 (M.T : ℝ), Real.exp (-F w s) ≤ Real.exp CF := by
    intro w s hs
    exact Real.exp_le_exp.mpr (le_trans (neg_le_abs _) ((hCF w).1 s hs))
  have hH_bdd : ∃ C : ℝ, ∀ w, (∀ s ∈ Set.Icc 0 (M.T : ℝ), |Hf G w s| ≤ C) ∧
      (∀ s ∈ Set.Ico 0 (M.T : ℝ), |dz (Hf G) w s| ≤ C ∧ |dzz (Hf G) w s| ≤ C) ∧
      ∀ s ∈ Set.Ioo 0 (M.T : ℝ), |dt (Hf G) w s| ≤ C := by
    refine ⟨Real.exp CF * (CF ^ 2 + CF + 1), fun w => ⟨?_, ?_, ?_⟩⟩
    · intro s hs
      rw [hHeq, abs_of_pos (Real.exp_pos _)]
      have := hexp_le w s hs
      have : 0 < Real.exp CF := Real.exp_pos _
      nlinarith [sq_nonneg CF]
    · intro s hs
      have hs' : s ∈ Set.Icc 0 (M.T : ℝ) := ⟨hs.1, hs.2.le⟩
      have he := hexp_le w s hs'
      have he0 := Real.exp_pos (-F w s)
      have hE0 : 0 < Real.exp CF := Real.exp_pos _
      have hz := ((hCF w).2.1 s hs).1
      have hzz := ((hCF w).2.1 s hs).2
      constructor
      · rw [dz_H hF w s hs, abs_mul, abs_neg, abs_of_pos he0]
        have : |dz F w s| ≤ CF ^ 2 + CF + 1 := by nlinarith [sq_nonneg CF]
        exact mul_le_mul he this (abs_nonneg _) hE0.le
      · rw [dzz_H hF w s hs, abs_mul, abs_of_pos he0]
        have h2 : |dz F w s ^ 2 - dzz F w s| ≤ CF ^ 2 + CF + 1 := by
          have : |dz F w s ^ 2| ≤ CF ^ 2 := by
            rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
          calc |dz F w s ^ 2 - dzz F w s| ≤ |dz F w s ^ 2| + |dzz F w s| := abs_sub _ _
            _ ≤ CF ^ 2 + CF + 1 := by linarith
        exact mul_le_mul he h2 (abs_nonneg _) hE0.le
    · intro s hs
      have hs' : s ∈ Set.Icc 0 (M.T : ℝ) := ⟨hs.1.le, hs.2.le⟩
      have he := hexp_le w s hs'
      have he0 := Real.exp_pos (-F w s)
      have hE0 : 0 < Real.exp CF := Real.exp_pos _
      have ht' := (hCF w).2.2 s hs
      rw [dt_H hF w s hs, abs_mul, abs_neg, abs_of_pos he0]
      have : |dt F w s| ≤ CF ^ 2 + CF + 1 := by nlinarith [sq_nonneg CF]
      exact mul_le_mul he this (abs_nonneg _) hE0.le
  ------------------------------------------------------------------
  -- the coefficients `c = ζ(μ − r)`, `σ₀ = ζσ`, `γ₀ = ζγ`
  set c : ℝ → ℝ → ℝ := fun w s => zeta M G w s * (M.μ w - M.r) with hc
  set σ₀ : ℝ → ℝ → ℝ := fun w s => zeta M G w s * M.σ w with hσ₀
  set γ₀ : ℝ → ℝ → ℝ → ℝ := fun w s p => zeta M G w s * M.γ w p with hγ₀
  -- measurability on `ℝ × [0, T]`
  have hGcont : Continuous fun q : Set.Icc (0 : ℝ) M.T × ℝ => G q.2 q.1 := by
    have h1 : Continuous fun q : Set.Icc (0 : ℝ) M.T × ℝ => -Real.exp (F q.2 q.1) :=
      (hcontF.comp_continuous (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
        (fun q => ⟨Set.mem_univ _, q.1.2⟩)).rexp.neg
    convert h1 using 2 with q
    exact hF.hopf_cole _ _
  have hdzG_meas : Measurable fun q : ℝ × Set.Icc (0 : ℝ) M.T => dz G q.1 q.2 := by
    have := measurable_deriv_with_param (f := fun (s : Set.Icc (0 : ℝ) M.T) (w : ℝ) => G w s)
      hGcont
    exact this.comp measurable_swap
  have hG_meas : Measurable fun q : ℝ × Set.Icc (0 : ℝ) M.T => G q.1 q.2 :=
    (hGcont.comp continuous_swap).measurable
  have hm_meas : Measurable M.m := (hP1.m_diff.continuous).measurable
  have hzeta_meas : Measurable fun q : ℝ × Set.Icc (0 : ℝ) M.T => zeta M G q.1 q.2 := by
    unfold zeta
    have hμ : Measurable fun q : ℝ × Set.Icc (0 : ℝ) M.T => M.μ q.1 :=
      hM.μ_cont.measurable.comp measurable_fst
    have hσ : Measurable fun q : ℝ × Set.Icc (0 : ℝ) M.T => M.σ q.1 :=
      hM.σ_cont.measurable.comp measurable_fst
    have hb : Measurable fun q : ℝ × Set.Icc (0 : ℝ) M.T => M.b q.1 :=
      hM.b_cont.measurable.comp measurable_fst
    have hm : Measurable fun q : ℝ × Set.Icc (0 : ℝ) M.T => M.m q.1 :=
      hm_meas.comp measurable_fst
    unfold Market.Sig
    exact ((hμ.sub_const _).sub (((hσ.mul hb).mul_const _).mul hdzG_meas |>.div hG_meas)).neg.div
      ((hσ.pow_const 2).add hm)
  have hc_meas : Measurable fun q : ℝ × Set.Icc (0 : ℝ) M.T => c q.1 q.2 :=
    hzeta_meas.mul ((hM.μ_cont.measurable.comp measurable_fst).sub_const _)
  have hσ₀_meas : Measurable fun q : ℝ × Set.Icc (0 : ℝ) M.T => σ₀ q.1 q.2 :=
    hzeta_meas.mul (hM.σ_cont.measurable.comp measurable_fst)
  have hγ₀_meas : Measurable fun q : (ℝ × Set.Icc (0 : ℝ) M.T) × ℝ => γ₀ q.1.1 q.1.2 q.2 :=
    (hzeta_meas.comp measurable_fst).mul
      (hM.γ_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  -- bounds on `ℝ × [0, T]`
  have hm_nonneg : ∀ w, 0 ≤ M.m w := fun w => integral_nonneg fun p => sq_nonneg _
  have hρ : M.ρW ^ 2 ≤ 1 := by nlinarith [hM.rho, sq_nonneg M.ρbarW]
  have hcoef : ∃ C : ℝ, ∀ w, ∀ s ∈ Set.Icc 0 (M.T : ℝ), |c w s| ≤ C ∧ |σ₀ w s| ≤ C ∧
      Integrable (fun p => γ₀ w s p ^ 2) M.ν ∧ ∫ p, γ₀ w s p ^ 2 ∂M.ν ≤ C := by
    refine ⟨3 * Cl ^ 2 * CF ^ 2 + 4 * Cl + 2 * Cl * CF + 1, fun w s hs => ?_⟩
    obtain ⟨q, hq⟩ : ∃ q, q = dz G w s / G w s := ⟨_, rfl⟩
    have hqb : |q| ≤ CF := hq ▸ abs_dzG_div_G_le hF hCF w s hs
    have hbb : |M.b w| ≤ Cl := (hCl w).2.1
    have hρ1 : |M.ρW| ≤ 1 := by
      rw [← abs_one, ← sq_le_sq]; simpa using hρ
    have he : |M.b w * M.ρW * q| ≤ Cl * CF := by
      rw [abs_mul, abs_mul]
      calc |M.b w| * |M.ρW| * |q| ≤ Cl * 1 * CF := by gcongr
        _ = Cl * CF := by ring
    have hz : zeta M G w s = (M.σ w * (M.b w * M.ρW * q) - (M.μ w - M.r)) / M.Sig w := by
      simp only [zeta, hq]; rw [mul_div_assoc]; ring
    have hS := hM.Sig_pos w
    have hlam : (M.μ w - M.r) ^ 2 = M.lam w * M.Sig w := by
      simp only [Market.lam]; field_simp
    have hb := coef_bounds_aux (M.σ w) (M.μ w - M.r) (M.b w * M.ρW * q) (M.Sig w) (M.m w)
      (M.lam w) Cl CF hS rfl (hm_nonneg w) hlam (hM.lam_pos w).le
      (le_trans (le_abs_self _) (hCl w).2.2.2) hCF0 he
    rw [← hz] at hb
    have hsq : (fun p => γ₀ w s p ^ 2) = fun p => zeta M G w s ^ 2 * M.γ w p ^ 2 := by
      funext p; simp only [γ₀]; ring
    refine ⟨hb.1, hb.2.1, ?_, ?_⟩
    · rw [hsq]; exact (hM.γ_sq w).const_mul _
    · rw [hsq, integral_const_mul]; exact hb.2.2
  ------------------------------------------------------------------
  -- the two backward equations
  have hpde1 : ∀ w, ∀ s ∈ Set.Ioo 0 (M.T : ℝ),
      dt (Hf G) w s + (M.a w + M.ρW * M.b w * σ₀ w s) * dz (Hf G) w s
        + 1 / 2 * M.b w ^ 2 * dzz (Hf G) w s + c w s * Hf G w s = 0 := by
    intro w s hs
    have := eq_41 M hM G hG w s hs
    simp only [c, σ₀]
    linear_combination this
  have hpde2 : ∀ w, ∀ s ∈ Set.Ioo 0 (M.T : ℝ),
      dt (Hf G) w s + (M.a w + 2 * M.ρW * M.b w * σ₀ w s) * dz (Hf G) w s
        + 1 / 2 * M.b w ^ 2 * dzz (Hf G) w s
        + (2 * c w s + σ₀ w s ^ 2 + ∫ p, γ₀ w s p ^ 2 ∂M.ν) * Hf G w s = 0 := by
    intro w s hs
    have e42 := eq_42 M hM G hG w s hs
    have zid := zeta_quadratic_identity M hM G hG w s
    have hint : ∫ p, γ₀ w s p ^ 2 ∂M.ν = zeta M G w s ^ 2 * M.m w := by
      simp only [γ₀]
      have : (fun p => (zeta M G w s * M.γ w p) ^ 2)
          = fun p => zeta M G w s ^ 2 * M.γ w p ^ 2 := by funext p; ring
      rw [this, integral_const_mul]; rfl
    rw [hint]
    simp only [c, σ₀]
    rw [div_pow] at zid
    linear_combination e42 + Hf G w s * zid
  ------------------------------------------------------------------
  -- `R` solves the linear SDE with coefficients `(c, σ₀, γ₀)`
  have hK : M.IsJumpIto t 1 (fun u ω => R u ω * c (Z u ω) u) (fun u ω => R u ω * σ₀ (Z u ω) u)
      (fun _ _ => 0) (fun u ω p => Function.leftLim (fun v => R v ω) u * γ₀ (Z u ω) u p) R := by
    have e1 : (fun u ω => R u ω * c (Z u ω) u)
        = fun (u : ℝ≥0) ω => R u ω * zeta M G (Z u ω) u * (M.μ (Z u ω) - M.r) := by
      funext u ω; simp only [c]; ring
    have e2 : (fun u ω => R u ω * σ₀ (Z u ω) u)
        = fun (u : ℝ≥0) ω => R u ω * zeta M G (Z u ω) u * M.σ (Z u ω) := by
      funext u ω; simp only [σ₀]; ring
    have e3 : (fun u ω p => Function.leftLim (fun v => R v ω) u * γ₀ (Z u ω) u p)
        = fun (u : ℝ≥0) ω p =>
          Function.leftLim (fun v => R v ω) u * zeta M G (Z u ω) u * M.γ (Z u ω) p := by
      funext u ω p; simp only [γ₀]; ring
    rw [e1, e2, e3]
    exact hR
  have hHT : ∀ w, Hf G w M.T = 1 := fun w => by
    unfold Hf; rw [hF.terminal]; norm_num
  have h1 := lemma_3_first M hM hP1 t ht z Z hZ (Hf G) hH_cont hH_t hH_z hH_zz hH_ct hH_cz
    hH_czz hH_bdd c σ₀ γ₀ hc_meas hσ₀_meas hγ₀_meas hcoef hpde1 R hK
  have h2 := lemma_3_second M hM hP1 t ht z Z hZ (Hf G) hH_cont hH_t hH_z hH_zz hH_ct hH_cz
    hH_czz hH_bdd c σ₀ γ₀ hc_meas hσ₀_meas hγ₀_meas hcoef hpde2 R hK
  simp only [hHT, one_mul] at h1 h2
  exact ⟨h1, h2⟩
