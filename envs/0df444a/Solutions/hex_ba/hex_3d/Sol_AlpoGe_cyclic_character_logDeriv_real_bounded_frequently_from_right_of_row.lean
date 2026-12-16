-- Prove2me | solution 1 for AlpoGe.cyclic_character_logDeriv_real_bounded_frequently_from_right_of_row
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T11:34:56.298643+00:00
-- url     : https://prove2.me/submissions/c1dbae3e-059e-462d-ab35-4cd2c16b6bba

import Definitions.hex_78.hex_7c.Def_AlpoGeB008
import Theorems.hex_e3.hex_76.Thm_OAI_NumberTheory_GRH_generalized_riemann_hypothesis

namespace BridgeErhAlpoGeLog

open scoped Classical
open Filter Topology

/-- The Generalized Riemann Hypothesis rules out zeros of a primitive Dirichlet `L`-function in the
half-plane `Re s > 1/2`: the trivial zeros are integers `≤ 0`. -/
theorem LFunction_ne_zero_of_isPrimitive {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ.IsPrimitive) {s : ℂ} (hs : 1 / 2 < s.re) : χ.LFunction s ≠ 0 := by
  intro h0
  have hnt : s ∉ Int.cast '' OAI.NumberTheory.GRH.trivialZeros χ := by
    rintro ⟨n, hn, rfl⟩
    have hle : n ≤ 0 := by
      unfold OAI.NumberTheory.GRH.trivialZeros at hn
      split_ifs at hn with h1 h2
      · obtain ⟨k, rfl⟩ := hn; omega
      · obtain ⟨k, rfl⟩ := hn; omega
      · obtain ⟨k, rfl⟩ := hn; omega
    have : ((n : ℂ)).re ≤ 0 := by simpa using (Int.cast_nonpos.mpr hle : (n : ℝ) ≤ 0)
    linarith
  have := OAI.NumberTheory.GRH.generalized_riemann_hypothesis N χ hχ s h0 hnt
  linarith

/-- Every Dirichlet `L`-function, primitive or not, is non-zero in the strip `1/2 < Re s < 1`:
it is the `L`-function of the primitive character times finitely many non-vanishing Euler
factors. -/
theorem LFunction_ne_zero {N : ℕ} [NeZero N] (η : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 / 2 < s.re) (hs1 : s.re < 1) : η.LFunction s ≠ 0 := by
  have hc : η.conductor ≠ 0 := η.conductor_ne_zero
  have : NeZero η.conductor := ⟨hc⟩
  have hsne : s ≠ 1 := by intro h; rw [h] at hs1; simp at hs1
  have heq := DirichletCharacter.LFunction_changeLevel η.conductor_dvd_level
    η.primitiveCharacter (s := s) (Or.inr hsne)
  rw [DirichletCharacter.changeLevel_primitiveCharacter] at heq
  rw [heq]
  refine mul_ne_zero (LFunction_ne_zero_of_isPrimitive _ η.primitiveCharacter_isPrimitive hs) ?_
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  intro h0
  have h1 : η.primitiveCharacter p * (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h0).symm
  have hnorm : ‖η.primitiveCharacter p * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    have hχ : ‖η.primitiveCharacter p‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    have hpos : (0 : ℝ) < p := by linarith
    have hcp : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
      rw [show ((p : ℂ)) = ((p : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      simp
    rw [hcp]
    have hlt : (p : ℝ) ^ (-s.re) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    calc ‖η.primitiveCharacter p‖ * (p : ℝ) ^ (-s.re) ≤ 1 * (p : ℝ) ^ (-s.re) := by
          gcongr
      _ < 1 := by simpa using hlt
  rw [h1] at hnorm
  simp at hnorm

/-- The product of the `L`-functions over the powers of `χ` is analytic and non-zero at every
point of the strip `1/2 < Re s < 1`. -/
theorem prod_analyticAt_and_ne_zero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 / 2 < s.re) (hs1 : s.re < 1) :
    AnalyticAt ℂ (fun w => ∏ η ∈ Finset.univ.filter (· ∈ Subgroup.zpowers χ),
        DirichletCharacter.LFunction η w) s ∧
      (∏ η ∈ Finset.univ.filter (· ∈ Subgroup.zpowers χ), DirichletCharacter.LFunction η s) ≠ 0 := by
  have hsne : s ≠ 1 := by intro h; rw [h] at hs1; simp at hs1
  constructor
  · have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
    have hdiff : DifferentiableOn ℂ (fun w => ∏ η ∈ Finset.univ.filter (· ∈ Subgroup.zpowers χ),
        DirichletCharacter.LFunction η w) ({1}ᶜ : Set ℂ) := by
      intro w hw
      apply DifferentiableAt.differentiableWithinAt
      have : ∀ η ∈ Finset.univ.filter (· ∈ Subgroup.zpowers χ),
          DifferentiableAt ℂ (fun w => DirichletCharacter.LFunction η w) w :=
        fun η _ => DirichletCharacter.differentiableAt_LFunction η w (Or.inl hw)
      have h := DifferentiableAt.finsetProd this
      rwa [Finset.prod_fn] at h
    exact hdiff.analyticAt (hopen.mem_nhds hsne)
  · rw [Finset.prod_ne_zero_iff]
    intro η _
    exact LFunction_ne_zero η hs hs1

/-- The logarithmic derivative of a function analytic and non-zero at `s` is continuous at `s`. -/
theorem continuousAt_logDeriv {f : ℂ → ℂ} {s : ℂ} (hf : AnalyticAt ℂ f s) (hs : f s ≠ 0) :
    ContinuousAt (logDeriv f) s := by
  have hd : ContinuousAt (deriv f) s := hf.deriv.continuousAt
  have hc : ContinuousAt f s := hf.continuousAt
  have : logDeriv f = fun z => deriv f z / f z := by
    funext z; exact logDeriv_apply f z
  rw [this]
  exact hd.div hc hs

end BridgeErhAlpoGeLog

open Filter Topology in
theorem solution
    (_H : UpperTheory.GalStar.Row0b fun h rc => UpperTheory.Zero.LLC.IsRecT h rc) :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
      ∀ s : ℂ, 1 / 2 < s.re → s.re ≤ (0.8749570698 : ℝ) →
        ∃ C : ℝ, ∃ᶠ x : ℝ in 𝓝[>] (0 : ℝ),
          (logDeriv (fun w => ∏ η ∈ Finset.univ.filter (· ∈ Subgroup.zpowers χ),
            DirichletCharacter.LFunction η w) (s + (x : ℂ))).re ≤ C := by
  intro N _ χ _ s hs hs'
  have hs1 : s.re < 1 := by linarith
  obtain ⟨han, hne⟩ := BridgeErhAlpoGeLog.prod_analyticAt_and_ne_zero χ hs hs1
  have hcont := BridgeErhAlpoGeLog.continuousAt_logDeriv han hne
  set g := logDeriv (fun w => ∏ η ∈ Finset.univ.filter (· ∈ Subgroup.zpowers χ),
      DirichletCharacter.LFunction η w)
  refine ⟨(g s).re + 1, ?_⟩
  have hshift : ContinuousAt (fun x : ℝ => (g (s + (x : ℂ))).re) 0 := by
    have h1 : ContinuousAt (fun x : ℝ => s + (x : ℂ)) 0 := by fun_prop
    have h2 : ContinuousAt g (s + ((0 : ℝ) : ℂ)) := by simpa using hcont
    exact Complex.continuous_re.continuousAt.comp
      (ContinuousAt.comp (x := (0 : ℝ)) (f := fun x : ℝ => s + (x : ℂ)) h2 h1)
  have hev : ∀ᶠ x : ℝ in 𝓝 0, (g (s + (x : ℂ))).re < (g s).re + 1 := by
    have := hshift.eventually (gt_mem_nhds (show (g (s + ((0 : ℝ) : ℂ))).re < (g s).re + 1 by
      simp))
    exact this
  exact ((hev.filter_mono nhdsWithin_le_nhds).mono fun x hx => hx.le).frequently
