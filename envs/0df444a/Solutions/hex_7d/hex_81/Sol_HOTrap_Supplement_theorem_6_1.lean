-- Prove2me | solution 1 for HOTrap.Supplement.theorem_6_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Huanjian Zhou
-- created : 2026-12-08T14:57:58.479107+00:00
-- url     : https://prove2.me/submissions/e621ef2d-80a7-441b-9be1-441dba8064f9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_4f.hex_d4.Def_HOTrap_HolderClass
import Definitions.hex_eb.hex_65.Def_HOTrap_Supplement_RandomFOAlg
import Definitions.hex_5c.hex_d1.Def_HOTrap_Supplement_effectiveCurvature
import Theorems.hex_46.hex_49.Thm_HOTrap_Supplement_delayed_information_chain

/-!
# Theorem 6.1 (randomized first-order lower bound): reduction to the delayed-information chain

Zhou–Sugiyama–Suzuki, *Finding Stationary Points under Higher-Order Smoothness: Trapping Algorithms
and First-Order Lower Bounds*, arXiv:2610.02791, Theorem 6.1 and its proof in Section 6.2.

The file proves Theorem 6.1 from one imported statement,
`HOTrap.Supplement.delayed_information_chain`, which packages Lemmas 6.10, 6.11 and 6.12: for a
lower spectral scale `μ`, a condition number `κ`, `N` phases and the delay `t = ⌊c₀ √κ⌋` there is
a distribution on smooth nonnegative functions with `Lip(∇f) ≤ κ μ + C_sm μ`,
`Lip(∇^p f) ≤ C_p μ^p / ε^(p-1)`, gap at most `C_gap N ε² / μ`, on which every deterministic
algorithm with at most `N t - 1` queries succeeds with probability at most `1/12`.

What is proved here is the part of the argument printed as "Proof of Theorem 6.1":

* **Calibration** (Eqs. (29)–(33)). With `μ = c_μ γ_p(ε)`, `κ = L₁ / (2 μ)`,
  `N = ⌊Δ μ / (C_gap ε²)⌋` and `t = ⌊c₀ √κ⌋`: the accuracy assumption gives `N ≥ 1`, the choice
  of `c_μ` gives `κ ≥ κ₀`, `t ≥ 1`, and the regularity constants are at most `L₁`, `L_p`, `Δ`
  (`calib`, `sq_le_gamma`).
* **Rate** (Eq. (53)). Both floors are at least half of their arguments, so
  `N t ≥ c Δ √(L₁ γ_p(ε)) ε⁻²` (last clause of `calib`).
* **Dimension.** With `v = (E₀ / ε)^{1/(2p)} ≥ 1`, `E₀` the largest admissible accuracy, one has
  `N ≲ v^{2p+2}`, `κ ≲ v^{2p-2}`, `N t ≲ v^{3p+1}`, `M ≲ v^{6p+2}`, hence
  `N M ≲ v^{8p+4} = (E₀ / ε)^{4 + 2/p}` (`phase_dim_le`, `dim_bound`).
* **Averaging over the seed** (end of the proof). The transcript of a randomized algorithm is
  jointly measurable in the seed and the instance, so Tonelli's theorem compares the two iterated
  integrals of the success event: one is at most `1/12`, the other at least `2/3`
  (`measurable_answers`, `not_canSolve`).
-/

namespace HOTrap.DelayedChain

open MeasureTheory HOTrap.Supplement

variable {d : ℕ}

/-- The deterministic algorithm obtained from a randomized one by fixing its seed. -/
def fixSeed {Ω : Type*} [MeasurableSpace Ω] (A : RandomFOAlg d Ω) (ω : Ω) :
    RandomFOAlg d Unit where
  budget := A.budget
  query j := fun q => A.query j (ω, q.2)
  output := fun q => A.output (ω, q.2)
  query_measurable j :=
    (A.query_measurable j).comp (measurable_const.prodMk measurable_snd)
  output_measurable := A.output_measurable.comp (measurable_const.prodMk measurable_snd)

theorem fixSeed_answers {Ω : Type*} [MeasurableSpace Ω] (A : RandomFOAlg d Ω) (ω : Ω)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) :
    (fixSeed A ω).answers f () n = A.answers f ω n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [RandomFOAlg.answers, RandomFOAlg.answers, ih]
    rfl

theorem fixSeed_run {Ω : Type*} [MeasurableSpace Ω] (A : RandomFOAlg d Ω) (ω : Ω)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    (fixSeed A ω).run f () = A.run f ω := by
  show A.output (ω, (fixSeed A ω).answers f () A.budget) = A.output (ω, A.answers f ω A.budget)
  rw [fixSeed_answers]

/-- The transcript is jointly measurable in the seed and the instance. -/
theorem measurable_answers {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    (A : RandomFOAlg d Ω) (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hval : Measurable fun q : Θ × EuclideanSpace ℝ (Fin d) => f q.1 q.2)
    (hgrad : Measurable fun q : Θ × EuclideanSpace ℝ (Fin d) => gradient (f q.1) q.2) (n : ℕ) :
    Measurable fun q : Ω × Θ => A.answers (f q.2) q.1 n := by
  induction n with
  | zero => exact measurable_pi_iff.mpr fun i => i.elim0
  | succ n ih =>
    have hx : Measurable fun q : Ω × Θ => A.query n (q.1, A.answers (f q.2) q.1 n) :=
      (A.query_measurable n).comp (measurable_fst.prodMk ih)
    refine measurable_pi_iff.mpr fun i => ?_
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have h : (fun q : Ω × Θ => A.answers (f q.2) q.1 (n + 1) (Fin.last n)) =
          fun q => (f q.2 (A.query n (q.1, A.answers (f q.2) q.1 n)),
            gradient (f q.2) (A.query n (q.1, A.answers (f q.2) q.1 n))) := by
        funext q
        simp only [RandomFOAlg.answers, Fin.lastCases_last]
      rw [h]
      exact (hval.comp (measurable_snd.prodMk hx)).prodMk
        (hgrad.comp (measurable_snd.prodMk hx))
    · have h : (fun q : Ω × Θ => A.answers (f q.2) q.1 (n + 1) j.castSucc) =
          fun q => A.answers (f q.2) q.1 n j := by
        funext q
        simp only [RandomFOAlg.answers, Fin.lastCases_castSucc]
      rw [h]
      exact (measurable_pi_apply j).comp ih

/-- The output is jointly measurable in the seed and the instance. -/
theorem measurable_run {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    (A : RandomFOAlg d Ω) (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hval : Measurable fun q : Θ × EuclideanSpace ℝ (Fin d) => f q.1 q.2)
    (hgrad : Measurable fun q : Θ × EuclideanSpace ℝ (Fin d) => gradient (f q.1) q.2) :
    Measurable fun q : Ω × Θ => A.run (f q.2) q.1 :=
  A.output_measurable.comp (measurable_fst.prodMk (measurable_answers A f hval hgrad A.budget))

/-- **Averaging over the seed.** If a probability distribution on a function class defeats every
deterministic algorithm with at most `T` queries, with success probability at most `1/12`, then
no randomized algorithm with budget `T` succeeds with probability `2/3` on every member. -/
theorem not_canSolve {F : Set (EuclideanSpace ℝ (Fin d) → ℝ)} {ε : ℝ} {T : ℕ}
    {Θ : Type} [MeasurableSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ) (hF : ∀ θ, f θ ∈ F)
    (hval : Measurable fun q : Θ × EuclideanSpace ℝ (Fin d) => f q.1 q.2)
    (hgrad : Measurable fun q : Θ × EuclideanSpace ℝ (Fin d) => gradient (f q.1) q.2)
    (hhard : ∀ A : RandomFOAlg d Unit, A.budget ≤ T →
      ν.real {θ | ‖gradient (f θ) (A.run (f θ) ())‖ ≤ ε} ≤ 1 / 12) :
    ¬ RandFOCanSolve d F ε T := by
  rintro ⟨Ω, mΩ, P, hP, A, hA, hsolve⟩
  have hrun := measurable_run A f hval hgrad
  have hG : MeasurableSet {q : Ω × Θ | ‖gradient (f q.2) (A.run (f q.2) q.1)‖ ≤ ε} := by
    have h1 : Measurable fun q : Ω × Θ => gradient (f q.2) (A.run (f q.2) q.1) :=
      hgrad.comp (measurable_snd.prodMk hrun)
    exact measurableSet_le h1.norm measurable_const
  have hupper : (P.prod ν) {q : Ω × Θ | ‖gradient (f q.2) (A.run (f q.2) q.1)‖ ≤ ε} ≤
      ENNReal.ofReal (1 / 12) := by
    rw [Measure.prod_apply hG]
    calc ∫⁻ ω, ν (Prod.mk ω ⁻¹' {q : Ω × Θ | ‖gradient (f q.2) (A.run (f q.2) q.1)‖ ≤ ε}) ∂P
        ≤ ∫⁻ _ω, ENNReal.ofReal (1 / 12) ∂P := by
          refine lintegral_mono fun ω => ?_
          have h := hhard (fixSeed A ω) hA
          have hset : Prod.mk ω ⁻¹' {q : Ω × Θ | ‖gradient (f q.2) (A.run (f q.2) q.1)‖ ≤ ε} =
              {θ | ‖gradient (f θ) ((fixSeed A ω).run (f θ) ())‖ ≤ ε} := by
            ext θ
            show ‖gradient (f θ) (A.run (f θ) ω)‖ ≤ ε ↔
              ‖gradient (f θ) ((fixSeed A ω).run (f θ) ())‖ ≤ ε
            rw [fixSeed_run]
          rw [hset, ← ofReal_measureReal (measure_ne_top ν _)]
          exact ENNReal.ofReal_le_ofReal h
      _ = ENNReal.ofReal (1 / 12) := by
          rw [lintegral_const, measure_univ, mul_one]
  have hlower : ENNReal.ofReal (2 / 3) ≤
      (P.prod ν) {q : Ω × Θ | ‖gradient (f q.2) (A.run (f q.2) q.1)‖ ≤ ε} := by
    rw [Measure.prod_apply_symm hG]
    calc ENNReal.ofReal (2 / 3) = ∫⁻ _θ, ENNReal.ofReal (2 / 3) ∂ν := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ θ, P ((fun ω => (ω, θ)) ⁻¹'
            {q : Ω × Θ | ‖gradient (f q.2) (A.run (f q.2) q.1)‖ ≤ ε}) ∂ν := by
          refine lintegral_mono fun θ => ?_
          obtain ⟨S, -, hPS, hsub⟩ := hsolve (f θ) (hF θ)
          calc ENNReal.ofReal (2 / 3) ≤ ENNReal.ofReal (P.real S) :=
                ENNReal.ofReal_le_ofReal hPS
            _ = P S := ofReal_measureReal (measure_ne_top P S)
            _ ≤ P ((fun ω => (ω, θ)) ⁻¹'
                {q : Ω × Θ | ‖gradient (f q.2) (A.run (f q.2) q.1)‖ ≤ ε}) :=
                measure_mono fun ω hω => hsub ω hω
  have h := hlower.trans hupper
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h
  norm_num at h

/-- A lower bound on the randomized complexity from the impossibility at every smaller budget. -/
theorem le_randFOComplexity {F : Set (EuclideanSpace ℝ (Fin d) → ℝ)} {ε : ℝ} {m : ℕ}
    (h : ∀ n : ℕ, RandFOCanSolve d F ε n → m ≤ n) :
    ((m : ℕ) : WithTop ℕ) ≤ randFOComplexity d F ε := by
  unfold randFOComplexity
  refine le_sInf ?_
  rintro T ⟨n, hn, rfl⟩
  exact_mod_cast h n hn

end HOTrap.DelayedChain

namespace HOTrap.DelayedChain

open HOTrap HOTrap.Supplement

theorem holderClass_mono {d p : ℕ} {β L L' : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : HolderClass p β L f) (hL : L ≤ L') : HolderClass p β L' f :=
  ⟨h.1, fun x y => (h.2 x y).trans
    (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (norm_nonneg _) _))⟩

theorem floor_half {x : ℝ} (hx : 2 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) ∧ 1 ≤ ⌊x⌋₊ := by
  have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  refine ⟨by linarith, Nat.le_floor ?_⟩
  norm_num
  linarith

/-! ### The effective curvature scale -/

theorem gamma_pos {p : ℕ} {L₁ Lp ε : ℝ} (hL₁ : 0 < L₁) (hLp : 0 < Lp) (hε : 0 < ε) :
    0 < effectiveCurvature p L₁ Lp ε := by
  unfold effectiveCurvature
  exact lt_min hL₁ (Real.rpow_pos_of_pos (by positivity) _)

theorem gamma_le_left (p : ℕ) (L₁ Lp ε : ℝ) : effectiveCurvature p L₁ Lp ε ≤ L₁ :=
  min_le_left _ _

theorem gamma_pow_le {p : ℕ} (hp : p ≠ 0) {L₁ Lp ε : ℝ} (hL₁ : 0 < L₁) (hLp : 0 < Lp)
    (hε : 0 < ε) : effectiveCurvature p L₁ Lp ε ^ p ≤ Lp * ε ^ (p - 1) := by
  have hX : 0 ≤ Lp * ε ^ (p - 1) := by positivity
  have h1 : effectiveCurvature p L₁ Lp ε ≤ (Lp * ε ^ (p - 1)) ^ ((p : ℝ)⁻¹) := by
    unfold effectiveCurvature
    rw [one_div]
    exact min_le_right _ _
  calc effectiveCurvature p L₁ Lp ε ^ p ≤ ((Lp * ε ^ (p - 1)) ^ ((p : ℝ)⁻¹)) ^ p :=
        pow_le_pow_left₀ (gamma_pos hL₁ hLp hε).le h1 p
    _ = Lp * ε ^ (p - 1) := Real.rpow_inv_natCast_pow hX hp

/-- The accuracy assumption gives a lower bound on the effective curvature. -/
theorem sq_le_gamma {p : ℕ} (hp : 2 ≤ p) {Δ L₁ Lp ε a s : ℝ} (hΔ : 0 < Δ) (hL₁ : 0 < L₁)
    (hLp : 0 < Lp) (hε : 0 < ε) (ha0 : 0 < a) (ha1 : a ≤ 1) (has : a ≤ s)
    (h : ε ≤ a * min (Real.sqrt (Δ * L₁))
      (Real.rpow Δ ((p : ℝ) / ((p : ℝ) + 1)) * Real.rpow Lp (1 / ((p : ℝ) + 1)))) :
    ε ^ 2 ≤ s * Δ * effectiveCurvature p L₁ Lp ε := by
  have hs : 0 < s := lt_of_lt_of_le ha0 has
  have hp0 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  unfold effectiveCurvature
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ s * Δ)]
  refine le_min ?_ ?_
  · have h1 : ε ≤ a * Real.sqrt (Δ * L₁) :=
      h.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) ha0.le)
    have h2 : ε ^ 2 ≤ (a * Real.sqrt (Δ * L₁)) ^ 2 := pow_le_pow_left₀ hε.le h1 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
    have h3 : a ^ 2 ≤ s := by nlinarith
    calc ε ^ 2 ≤ a ^ 2 * (Δ * L₁) := h2
      _ ≤ s * (Δ * L₁) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = s * Δ * L₁ := by ring
  · have h1 : ε ≤ a * (Δ ^ ((p : ℝ) / ((p : ℝ) + 1)) * Lp ^ (1 / ((p : ℝ) + 1))) :=
      h.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) ha0.le)
    have e1 : (Δ ^ ((p : ℝ) / ((p : ℝ) + 1))) ^ (p + 1) = Δ ^ p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hΔ.le]
      have : (p : ℝ) / ((p : ℝ) + 1) * ((p + 1 : ℕ) : ℝ) = (p : ℝ) := by
        push_cast
        field_simp
      rw [this, Real.rpow_natCast]
    have e2 : (Lp ^ (1 / ((p : ℝ) + 1))) ^ (p + 1) = Lp := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLp.le]
      have : 1 / ((p : ℝ) + 1) * ((p + 1 : ℕ) : ℝ) = 1 := by
        push_cast
        field_simp
      rw [this, Real.rpow_one]
    have h2 : ε ^ (p + 1) ≤ a ^ (p + 1) * (Δ ^ p * Lp) := by
      calc ε ^ (p + 1)
          ≤ (a * (Δ ^ ((p : ℝ) / ((p : ℝ) + 1)) * Lp ^ (1 / ((p : ℝ) + 1)))) ^ (p + 1) :=
            pow_le_pow_left₀ hε.le h1 _
        _ = a ^ (p + 1) * ((Δ ^ ((p : ℝ) / ((p : ℝ) + 1))) ^ (p + 1) *
              (Lp ^ (1 / ((p : ℝ) + 1))) ^ (p + 1)) := by ring
        _ = a ^ (p + 1) * (Δ ^ p * Lp) := by rw [e1, e2]
    have h3 : a ^ (p + 1) ≤ s ^ p := by
      calc a ^ (p + 1) = a ^ p * a := pow_succ a p
        _ ≤ a ^ p * 1 := mul_le_mul_of_nonneg_left ha1 (by positivity)
        _ = a ^ p := mul_one _
        _ ≤ s ^ p := pow_le_pow_left₀ ha0.le has p
    have hY : (ε ^ 2 / (s * Δ)) ^ p ≤ Lp * ε ^ (p - 1) := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      have e3 : (ε ^ 2) ^ p = ε ^ (p + 1) * ε ^ (p - 1) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      rw [e3]
      calc ε ^ (p + 1) * ε ^ (p - 1) ≤ (a ^ (p + 1) * (Δ ^ p * Lp)) * ε ^ (p - 1) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ ≤ (s ^ p * (Δ ^ p * Lp)) * ε ^ (p - 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (by positivity))
              (by positivity)
        _ = Lp * ε ^ (p - 1) * (s * Δ) ^ p := by ring
    have hYpos : 0 ≤ ε ^ 2 / (s * Δ) := by positivity
    have h4 : ε ^ 2 / (s * Δ) ≤ (Lp * ε ^ (p - 1)) ^ (1 / (p : ℝ)) := by
      calc ε ^ 2 / (s * Δ) = ((ε ^ 2 / (s * Δ)) ^ p) ^ ((p : ℝ)⁻¹) :=
            (Real.pow_rpow_inv_natCast hYpos (by omega)).symm
        _ ≤ (Lp * ε ^ (p - 1)) ^ ((p : ℝ)⁻¹) :=
            Real.rpow_le_rpow (by positivity) hY (by positivity)
        _ = (Lp * ε ^ (p - 1)) ^ (1 / (p : ℝ)) := by rw [one_div]
    calc ε ^ 2 = s * Δ * (ε ^ 2 / (s * Δ)) := by field_simp
      _ ≤ s * Δ * (Lp * ε ^ (p - 1)) ^ (1 / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)

/-! ### The constant `c_μ` -/

/-- The constant `c_{μ,p}` of Eq. (29). -/
noncomputable def cMu (Csm Cp κ₀ c₀ : ℝ) : ℝ :=
  min (1 / (2 * Csm)) (min (1 / Cp) (min (1 / (2 * κ₀)) (c₀ ^ 2 / 8)))

section cMu

variable {Csm Cp κ₀ c₀ : ℝ}

theorem cMu_pos (h1 : 0 < Csm) (h2 : 0 < Cp) (h3 : 0 < κ₀) (h4 : 0 < c₀) :
    0 < cMu Csm Cp κ₀ c₀ :=
  lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))

theorem Csm_mul_cMu (h1 : 0 < Csm) : Csm * cMu Csm Cp κ₀ c₀ ≤ 1 / 2 := by
  have h : cMu Csm Cp κ₀ c₀ ≤ 1 / (2 * Csm) := min_le_left _ _
  calc Csm * cMu Csm Cp κ₀ c₀ ≤ Csm * (1 / (2 * Csm)) := mul_le_mul_of_nonneg_left h h1.le
    _ = 1 / 2 := by field_simp

theorem Cp_mul_cMu (h2 : 0 < Cp) : Cp * cMu Csm Cp κ₀ c₀ ≤ 1 := by
  have h : cMu Csm Cp κ₀ c₀ ≤ 1 / Cp := (min_le_right _ _).trans (min_le_left _ _)
  calc Cp * cMu Csm Cp κ₀ c₀ ≤ Cp * (1 / Cp) := mul_le_mul_of_nonneg_left h h2.le
    _ = 1 := by field_simp

theorem cMu_mul_kappa (h3 : 0 < κ₀) : cMu Csm Cp κ₀ c₀ * (2 * κ₀) ≤ 1 := by
  have h : cMu Csm Cp κ₀ c₀ ≤ 1 / (2 * κ₀) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  calc cMu Csm Cp κ₀ c₀ * (2 * κ₀) ≤ 1 / (2 * κ₀) * (2 * κ₀) :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = 1 := by field_simp

theorem cMu_le_c0 : 8 * cMu Csm Cp κ₀ c₀ ≤ c₀ ^ 2 := by
  have h : cMu Csm Cp κ₀ c₀ ≤ c₀ ^ 2 / 8 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  linarith

theorem cMu_le_one (h3 : 4 ≤ κ₀) : cMu Csm Cp κ₀ c₀ ≤ 1 := by
  have h := cMu_mul_kappa (Csm := Csm) (Cp := Cp) (c₀ := c₀) (by linarith : 0 < κ₀)
  by_contra hc
  push Not at hc
  nlinarith

end cMu

/-! ### The calibrated scales -/

/-- The calibration of Eqs. (30)--(31): with `μ = c_μ γ_p(ε)`, `κ = L₁ / (2 μ)`,
`N = ⌊Δ μ / (C_gap ε²)⌋` and `t = ⌊c₀ √κ⌋`, the chain has at least one phase and one delay
step, its regularity constants are within the budgets `L₁`, `L_p`, `Δ`, and `N t` has the rate
of Eq. (53). -/
theorem calib {p : ℕ} (hp : 2 ≤ p) {Csm Cgap Cp c₀ κ₀ : ℝ} (hCsm : 0 < Csm) (hCgap : 0 < Cgap)
    (hCp : 0 < Cp) (hc₀ : 0 < c₀) (hκ₀ : 4 ≤ κ₀) {Δ L₁ Lp ε : ℝ} (hΔ : 0 < Δ) (hL₁ : 0 < L₁)
    (hLp : 0 < Lp) (hε : 0 < ε)
    (hsq : 2 * Cgap * ε ^ 2 ≤ cMu Csm Cp κ₀ c₀ * Δ * effectiveCurvature p L₁ Lp ε)
    {μ κ : ℝ} {N t : ℕ} (hμ : μ = cMu Csm Cp κ₀ c₀ * effectiveCurvature p L₁ Lp ε)
    (hκ : κ = L₁ / (2 * μ)) (hN : N = ⌊Δ * μ / (Cgap * ε ^ 2)⌋₊)
    (ht : t = ⌊c₀ * Real.sqrt κ⌋₊) :
    0 < μ ∧ κ₀ ≤ κ ∧ 1 ≤ N ∧ 1 ≤ t ∧ κ * μ + Csm * μ ≤ L₁ ∧
      Cp * μ ^ p / ε ^ (p - 1) ≤ Lp ∧ Cgap * (N : ℝ) * ε ^ 2 / μ ≤ Δ ∧
      c₀ * Real.sqrt (cMu Csm Cp κ₀ c₀) / (4 * Real.sqrt 2 * Cgap) * Δ *
        Real.sqrt (L₁ * effectiveCurvature p L₁ Lp ε) * (ε ^ 2)⁻¹ ≤ ((N * t : ℕ) : ℝ) := by
  obtain ⟨cμ, hcμ⟩ : ∃ cμ : ℝ, cμ = cMu Csm Cp κ₀ c₀ := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = effectiveCurvature p L₁ Lp ε := ⟨_, rfl⟩
  rw [← hcμ, ← hγ] at hsq hμ ⊢
  have hκ₀0 : 0 < κ₀ := by linarith
  have hcμ0 : 0 < cμ := by rw [hcμ]; exact cMu_pos hCsm hCp hκ₀0 hc₀
  have hγ0 : 0 < γ := by rw [hγ]; exact gamma_pos hL₁ hLp hε
  have hγL : γ ≤ L₁ := by rw [hγ]; exact gamma_le_left p L₁ Lp ε
  have hc1 : Csm * cμ ≤ 1 / 2 := by rw [hcμ]; exact Csm_mul_cMu hCsm
  have hc2 : Cp * cμ ≤ 1 := by rw [hcμ]; exact Cp_mul_cMu hCp
  have hc3 : cμ * (2 * κ₀) ≤ 1 := by rw [hcμ]; exact cMu_mul_kappa hκ₀0
  have hc4 : 8 * cμ ≤ c₀ ^ 2 := by rw [hcμ]; exact cMu_le_c0
  have hc5 : cμ ≤ 1 := by rw [hcμ]; exact cMu_le_one hκ₀
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  have hκ1 : 1 / (2 * cμ) ≤ κ := by
    rw [hκ, hμ, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hκκ0 : κ₀ ≤ κ := by
    refine le_trans ?_ hκ1
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hκ0 : 0 < κ := by linarith
  have hxt : 2 ≤ c₀ * Real.sqrt κ := by
    have h1 : 2 / c₀ ≤ Real.sqrt κ := by
      have h2 : (2 / c₀) ^ 2 ≤ κ := by
        refine le_trans ?_ hκ1
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      calc 2 / c₀ = Real.sqrt ((2 / c₀) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt κ := Real.sqrt_le_sqrt h2
    calc (2 : ℝ) = c₀ * (2 / c₀) := by field_simp
      _ ≤ c₀ * Real.sqrt κ := mul_le_mul_of_nonneg_left h1 hc₀.le
  have hxN : 2 ≤ Δ * μ / (Cgap * ε ^ 2) := by
    rw [le_div_iff₀ (by positivity), hμ]
    nlinarith
  have hNle : (N : ℝ) ≤ Δ * μ / (Cgap * ε ^ 2) := by
    rw [hN]
    exact Nat.floor_le (by positivity)
  have hNhalf : Δ * μ / (Cgap * ε ^ 2) / 2 ≤ (N : ℝ) := by
    rw [hN]
    exact (floor_half hxN).1
  have hthalf : c₀ * Real.sqrt κ / 2 ≤ (t : ℝ) := by
    rw [ht]
    exact (floor_half hxt).1
  have hN1 : 1 ≤ N := by rw [hN]; exact (floor_half hxN).2
  have ht1 : 1 ≤ t := by rw [ht]; exact (floor_half hxt).2
  refine ⟨hμ0, hκκ0, hN1, ht1, ?_, ?_, ?_, ?_⟩
  · have h1 : κ * μ = L₁ / 2 := by
      rw [hκ]
      field_simp
    have h2 : Csm * μ ≤ L₁ / 2 := by
      rw [hμ]
      calc Csm * (cμ * γ) = (Csm * cμ) * γ := by ring
        _ ≤ (1 / 2) * L₁ := mul_le_mul hc1 hγL hγ0.le (by norm_num)
        _ = L₁ / 2 := by ring
    linarith
  · rw [div_le_iff₀ (by positivity), hμ, mul_pow]
    have h1 : cμ ^ p ≤ cμ := pow_le_of_le_one hcμ0.le hc5 (by omega)
    have h2 : γ ^ p ≤ Lp * ε ^ (p - 1) := by
      rw [hγ]
      exact gamma_pow_le (by omega) hL₁ hLp hε
    calc Cp * (cμ ^ p * γ ^ p) ≤ Cp * (cμ * (Lp * ε ^ (p - 1))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h1 h2 (by positivity) hcμ0.le) hCp.le
      _ = (Cp * cμ) * (Lp * ε ^ (p - 1)) := by ring
      _ ≤ 1 * (Lp * ε ^ (p - 1)) := mul_le_mul_of_nonneg_right hc2 (by positivity)
      _ = Lp * ε ^ (p - 1) := one_mul _
  · rw [div_le_iff₀ hμ0]
    calc Cgap * (N : ℝ) * ε ^ 2 ≤ Cgap * (Δ * μ / (Cgap * ε ^ 2)) * ε ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNle hCgap.le) (by positivity)
      _ = Δ * μ := by field_simp
  · have hNt : ((N * t : ℕ) : ℝ) = (N : ℝ) * (t : ℝ) := by push_cast; ring
    have hprod : Δ * μ / (Cgap * ε ^ 2) / 2 * (c₀ * Real.sqrt κ / 2) ≤ (N : ℝ) * t :=
      mul_le_mul hNhalf hthalf (by positivity) (Nat.cast_nonneg _)
    have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
    have hsq1 : μ * Real.sqrt κ = Real.sqrt cμ * Real.sqrt (L₁ * γ) / Real.sqrt 2 := by
      have e2 : μ ^ 2 * κ = cμ * (L₁ * γ) / 2 := by
        rw [hκ, hμ]
        field_simp
      calc μ * Real.sqrt κ = Real.sqrt (μ ^ 2) * Real.sqrt κ := by rw [Real.sqrt_sq hμ0.le]
        _ = Real.sqrt (μ ^ 2 * κ) := (Real.sqrt_mul (sq_nonneg μ) κ).symm
        _ = Real.sqrt (cμ * (L₁ * γ) / 2) := by rw [e2]
        _ = Real.sqrt cμ * Real.sqrt (L₁ * γ) / Real.sqrt 2 := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_mul hcμ0.le]
    rw [hNt]
    refine le_trans (le_of_eq ?_) hprod
    have e3 : Δ * μ / (Cgap * ε ^ 2) / 2 * (c₀ * Real.sqrt κ / 2) =
        Δ * c₀ * (μ * Real.sqrt κ) / (4 * Cgap * ε ^ 2) := by
      field_simp
      ring
    rw [e3, hsq1]
    field_simp

end HOTrap.DelayedChain

namespace HOTrap.DelayedChain

open HOTrap HOTrap.Supplement

theorem log_le_two_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * Real.sqrt y := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy)
  rw [Real.log_sqrt hy.le] at h1
  linarith

/-- The total hard dimension `N M` in terms of a scale `v ≥ 1`: if `N ≤ K_N v^(2q+4)`,
`κ ≤ K_κ v^(2q)` and `t ≤ c₀ √κ`, then `N M ≤ K v^(8q+12)`. -/
theorem phase_dim_le {q : ℕ} {v KN Kκ c₀ Cdim κ : ℝ} {N t : ℕ} (hv : 1 ≤ v) (hKN : 0 ≤ KN)
    (hKκ : 0 ≤ Kκ) (hc₀ : 0 ≤ c₀) (hCdim : 0 ≤ Cdim) (hκ0 : 0 ≤ κ) (hN1 : 1 ≤ N) (ht1 : 1 ≤ t)
    (hN : (N : ℝ) ≤ KN * v ^ (2 * q + 4)) (hκ : κ ≤ Kκ * v ^ (2 * q))
    (ht : (t : ℝ) ≤ c₀ * Real.sqrt κ) :
    (N : ℝ) * (⌈Cdim * (((N * t : ℕ) : ℝ) ^ 2 + κ * (((N * t : ℕ) : ℝ) +
        Real.log (12 * (N : ℝ) * ((N * t : ℕ) : ℝ) * (((N * t : ℕ) : ℝ) + 2))))⌉₊ : ℝ) ≤
      KN * (Cdim * ((KN * c₀ * Real.sqrt Kκ) ^ 2 + Kκ * (KN * c₀ * Real.sqrt Kκ) +
        12 * Kκ * Real.sqrt KN * (KN * c₀ * Real.sqrt Kκ)) + 1) * v ^ (8 * q + 12) := by
  have hv0 : 0 ≤ v := by linarith
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = ((N * t : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨KT, hKT⟩ : ∃ KT : ℝ, KT = KN * c₀ * Real.sqrt Kκ := ⟨_, rfl⟩
  rw [← hTdef, ← hKT]
  have hKT0 : 0 ≤ KT := by rw [hKT]; positivity
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have htr : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have hTeq : T = (N : ℝ) * t := by rw [hTdef]; push_cast; ring
  have hT1 : 1 ≤ T := by rw [hTeq]; nlinarith
  have hT0 : 0 ≤ T := by linarith
  have hpow : ∀ {a b : ℕ}, a ≤ b → v ^ a ≤ v ^ b := fun h => pow_le_pow_right₀ hv h
  have hone : ∀ a : ℕ, 1 ≤ v ^ a := fun a => one_le_pow₀ hv
  have hsκ : Real.sqrt κ ≤ Real.sqrt Kκ * v ^ q := by
    calc Real.sqrt κ ≤ Real.sqrt (Kκ * v ^ (2 * q)) := Real.sqrt_le_sqrt hκ
      _ = Real.sqrt Kκ * v ^ q := by
          rw [Real.sqrt_mul hKκ, pow_mul', Real.sqrt_sq (pow_nonneg hv0 q)]
  have hsN : Real.sqrt N ≤ Real.sqrt KN * v ^ (q + 2) := by
    calc Real.sqrt N ≤ Real.sqrt (KN * v ^ (2 * q + 4)) := Real.sqrt_le_sqrt hN
      _ = Real.sqrt KN * v ^ (q + 2) := by
          rw [Real.sqrt_mul hKN, show 2 * q + 4 = (q + 2) * 2 by ring, pow_mul,
            Real.sqrt_sq (pow_nonneg hv0 _)]
  have hTle : T ≤ KT * v ^ (3 * q + 4) := by
    rw [hTeq]
    calc (N : ℝ) * t ≤ (KN * v ^ (2 * q + 4)) * (c₀ * (Real.sqrt Kκ * v ^ q)) :=
          mul_le_mul hN (ht.trans (mul_le_mul_of_nonneg_left hsκ hc₀)) (Nat.cast_nonneg _)
            (by positivity)
      _ = KT * v ^ (3 * q + 4) := by rw [hKT]; ring
  have h1 : T ^ 2 ≤ KT ^ 2 * v ^ (6 * q + 8) := by
    calc T ^ 2 ≤ (KT * v ^ (3 * q + 4)) ^ 2 := pow_le_pow_left₀ hT0 hTle 2
      _ = KT ^ 2 * v ^ (6 * q + 8) := by ring
  have h2 : κ * T ≤ Kκ * KT * v ^ (6 * q + 8) := by
    calc κ * T ≤ (Kκ * v ^ (2 * q)) * (KT * v ^ (3 * q + 4)) :=
          mul_le_mul hκ hTle hT0 (by positivity)
      _ = Kκ * KT * v ^ (5 * q + 4) := by ring
      _ ≤ Kκ * KT * v ^ (6 * q + 8) :=
          mul_le_mul_of_nonneg_left (hpow (by omega)) (by positivity)
  have harg : 0 < 12 * (N : ℝ) * T * (T + 2) := by positivity
  have harg1 : 1 ≤ 12 * (N : ℝ) * T * (T + 2) := by nlinarith
  have hlog : Real.log (12 * (N : ℝ) * T * (T + 2)) ≤ 12 * (Real.sqrt N * T) := by
    have hle : 12 * (N : ℝ) * T * (T + 2) ≤ (N : ℝ) * (6 * T) ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hT0)
        (by linarith : (0 : ℝ) ≤ T - 1)]
    calc Real.log (12 * (N : ℝ) * T * (T + 2))
        ≤ 2 * Real.sqrt (12 * (N : ℝ) * T * (T + 2)) := log_le_two_sqrt harg
      _ ≤ 2 * Real.sqrt ((N : ℝ) * (6 * T) ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (by norm_num)
      _ = 12 * (Real.sqrt N * T) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq (by linarith)]
          ring
  have hlog0 : 0 ≤ Real.log (12 * (N : ℝ) * T * (T + 2)) := Real.log_nonneg harg1
  have h3 : κ * Real.log (12 * (N : ℝ) * T * (T + 2)) ≤
      12 * Kκ * Real.sqrt KN * KT * v ^ (6 * q + 8) := by
    have h31 : Real.sqrt N * T ≤ (Real.sqrt KN * v ^ (q + 2)) * (KT * v ^ (3 * q + 4)) :=
      mul_le_mul hsN hTle hT0 (by positivity)
    calc κ * Real.log (12 * (N : ℝ) * T * (T + 2))
        ≤ (Kκ * v ^ (2 * q)) *
            (12 * ((Real.sqrt KN * v ^ (q + 2)) * (KT * v ^ (3 * q + 4)))) :=
          mul_le_mul hκ (hlog.trans (mul_le_mul_of_nonneg_left h31 (by norm_num))) hlog0
            (by positivity)
      _ = 12 * Kκ * Real.sqrt KN * KT * v ^ (6 * q + 6) := by ring
      _ ≤ 12 * Kκ * Real.sqrt KN * KT * v ^ (6 * q + 8) :=
          mul_le_mul_of_nonneg_left (hpow (by omega)) (by positivity)
  have hinner0 : 0 ≤ T ^ 2 + κ * (T + Real.log (12 * (N : ℝ) * T * (T + 2))) := by positivity
  have hinner : T ^ 2 + κ * (T + Real.log (12 * (N : ℝ) * T * (T + 2))) ≤
      (KT ^ 2 + Kκ * KT + 12 * Kκ * Real.sqrt KN * KT) * v ^ (6 * q + 8) := by
    calc T ^ 2 + κ * (T + Real.log (12 * (N : ℝ) * T * (T + 2)))
        = T ^ 2 + κ * T + κ * Real.log (12 * (N : ℝ) * T * (T + 2)) := by ring
      _ ≤ KT ^ 2 * v ^ (6 * q + 8) + Kκ * KT * v ^ (6 * q + 8) +
            12 * Kκ * Real.sqrt KN * KT * v ^ (6 * q + 8) := add_le_add (add_le_add h1 h2) h3
      _ = (KT ^ 2 + Kκ * KT + 12 * Kκ * Real.sqrt KN * KT) * v ^ (6 * q + 8) := by ring
  have hceil : (⌈Cdim * (T ^ 2 + κ * (T + Real.log (12 * (N : ℝ) * T * (T + 2))))⌉₊ : ℝ) ≤
      (Cdim * (KT ^ 2 + Kκ * KT + 12 * Kκ * Real.sqrt KN * KT) + 1) * v ^ (6 * q + 8) := by
    have hc := (Nat.ceil_lt_add_one (mul_nonneg hCdim hinner0)).le
    have h4 := mul_le_mul_of_nonneg_left hinner hCdim
    have h5 := hone (6 * q + 8)
    calc (⌈Cdim * (T ^ 2 + κ * (T + Real.log (12 * (N : ℝ) * T * (T + 2))))⌉₊ : ℝ)
        ≤ Cdim * (T ^ 2 + κ * (T + Real.log (12 * (N : ℝ) * T * (T + 2)))) + 1 := hc
      _ ≤ Cdim * ((KT ^ 2 + Kκ * KT + 12 * Kκ * Real.sqrt KN * KT) * v ^ (6 * q + 8)) +
            v ^ (6 * q + 8) := add_le_add h4 h5
      _ = (Cdim * (KT ^ 2 + Kκ * KT + 12 * Kκ * Real.sqrt KN * KT) + 1) * v ^ (6 * q + 8) := by
          ring
  calc (N : ℝ) * (⌈Cdim * (T ^ 2 + κ * (T + Real.log (12 * (N : ℝ) * T * (T + 2))))⌉₊ : ℝ)
      ≤ (KN * v ^ (2 * q + 4)) *
          ((Cdim * (KT ^ 2 + Kκ * KT + 12 * Kκ * Real.sqrt KN * KT) + 1) * v ^ (6 * q + 8)) :=
        mul_le_mul hN hceil (Nat.cast_nonneg _) (by positivity)
    _ = KN * (Cdim * (KT ^ 2 + Kκ * KT + 12 * Kκ * Real.sqrt KN * KT) + 1) *
          v ^ (8 * q + 12) := by ring

/-- The scale `v = (E₀ / ε)^{1/(2p)}`, `p = q + 1`. -/
theorem scale_facts (q : ℕ) {E₀ ε : ℝ} (hE₀ : 0 < E₀) (hε : 0 < ε) (hεE : ε ≤ E₀) :
    ∃ v : ℝ, 1 ≤ v ∧ v ^ (2 * (q + 1)) = E₀ / ε ∧
      v ^ (8 * q + 12) =
        E₀ ^ (4 + 2 / ((q + 1 : ℕ) : ℝ)) * ε ^ (-(4 + 2 / ((q + 1 : ℕ) : ℝ))) := by
  have hratio : 1 ≤ E₀ / ε := by
    rw [le_div_iff₀ hε]
    linarith
  have hratio0 : 0 ≤ E₀ / ε := by positivity
  refine ⟨(E₀ / ε) ^ ((2 * ((q + 1 : ℕ) : ℝ))⁻¹), Real.one_le_rpow hratio (by positivity), ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hratio0]
    have : (2 * ((q + 1 : ℕ) : ℝ))⁻¹ * ((2 * (q + 1) : ℕ) : ℝ) = 1 := by
      push_cast
      field_simp
    rw [this, Real.rpow_one]
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hratio0]
    have : (2 * ((q + 1 : ℕ) : ℝ))⁻¹ * ((8 * q + 12 : ℕ) : ℝ) = 4 + 2 / ((q + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp
      ring
    rw [this, Real.div_rpow hE₀.le hε.le, Real.rpow_neg hε.le, div_eq_mul_inv]

/-- The higher-order branch of the effective curvature in terms of the scale `v`. -/
theorem gamma_branch (q : ℕ) {Lp E₀ ε v : ℝ} (hLp : 0 < Lp) (hE₀ : 0 < E₀) (hv : 0 < v)
    (hεeq : ε = E₀ / v ^ (2 * (q + 1))) :
    (Lp * ε ^ q) ^ (((q + 1 : ℕ) : ℝ)⁻¹) =
      (Lp * E₀ ^ q) ^ (((q + 1 : ℕ) : ℝ)⁻¹) / v ^ (2 * q) := by
  have hG₀pow : ((Lp * E₀ ^ q) ^ (((q + 1 : ℕ) : ℝ)⁻¹)) ^ (q + 1) = Lp * E₀ ^ q :=
    Real.rpow_inv_natCast_pow (by positivity) (by omega)
  have hG₀pos : 0 < (Lp * E₀ ^ q) ^ (((q + 1 : ℕ) : ℝ)⁻¹) :=
    Real.rpow_pos_of_pos (by positivity) _
  have h1 : ((Lp * E₀ ^ q) ^ (((q + 1 : ℕ) : ℝ)⁻¹) / v ^ (2 * q)) ^ (q + 1) = Lp * ε ^ q := by
    rw [div_pow, hG₀pow, hεeq, div_pow]
    field_simp
    ring
  rw [← h1]
  exact Real.pow_rpow_inv_natCast (by positivity) (by omega)

/-- The condition number in terms of the scale. -/
theorem kappa_le {L₁ G₀ cμ w γ μ κ : ℝ} (hL₁ : 0 < L₁) (hG₀ : 0 < G₀) (hcμ : 0 < cμ)
    (hw : 1 ≤ w) (hγ : γ = min L₁ (G₀ / w)) (hμ : μ = cμ * γ) (hκ : κ = L₁ / (2 * μ)) :
    κ ≤ (1 + L₁ / G₀) / (2 * cμ) * w := by
  have hw0 : 0 < w := by linarith
  have hg : 0 < G₀ / w := by positivity
  have hγ0 : 0 < γ := by rw [hγ]; exact lt_min hL₁ hg
  have hr : (0 : ℝ) ≤ L₁ / G₀ := by positivity
  rw [hκ, hμ, div_le_iff₀ (by positivity)]
  have e : (1 + L₁ / G₀) / (2 * cμ) * w * (2 * (cμ * γ)) = (1 + L₁ / G₀) * w * γ := by
    field_simp
  rw [e, hγ]
  rcases min_cases L₁ (G₀ / w) with ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [h1]
    have h2 : (1 : ℝ) ≤ (1 + L₁ / G₀) * w := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (1 + L₁ / G₀) * w := mul_le_mul (by linarith) hw (by norm_num) (by linarith)
    calc L₁ = 1 * L₁ := (one_mul _).symm
      _ ≤ (1 + L₁ / G₀) * w * L₁ := mul_le_mul_of_nonneg_right h2 hL₁.le
  · rw [h1]
    have e2 : (1 + L₁ / G₀) * w * (G₀ / w) = G₀ + L₁ := by
      field_simp
    rw [e2]
    linarith

/-- The number of phases in terms of the scale. -/
theorem phases_le {q : ℕ} {Δ cμ Cgap G₀ E₀ ε L₁ γ μ v : ℝ} {N : ℕ} (hΔ : 0 < Δ) (hcμ : 0 < cμ)
    (hCgap : 0 < Cgap) (hE₀ : 0 < E₀) (hε : 0 < ε) (hv : 0 < v)
    (hεeq : ε = E₀ / v ^ (2 * (q + 1))) (hγ : γ = min L₁ (G₀ / v ^ (2 * q))) (hγ0 : 0 < γ)
    (hμ : μ = cμ * γ) (hN : N = ⌊Δ * μ / (Cgap * ε ^ 2)⌋₊) :
    (N : ℝ) ≤ Δ * cμ * G₀ / (Cgap * E₀ ^ 2) * v ^ (2 * q + 4) := by
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  have h1 : (N : ℝ) ≤ Δ * μ / (Cgap * ε ^ 2) := by
    rw [hN]
    exact Nat.floor_le (by positivity)
  have h2 : μ ≤ cμ * (G₀ / v ^ (2 * q)) := by
    rw [hμ, hγ]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hcμ.le
  calc (N : ℝ) ≤ Δ * μ / (Cgap * ε ^ 2) := h1
    _ ≤ Δ * (cμ * (G₀ / v ^ (2 * q))) / (Cgap * ε ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hΔ.le) (by positivity)
    _ = Δ * cμ * G₀ / (Cgap * E₀ ^ 2) * v ^ (2 * q + 4) := by
        rw [hεeq]
        field_simp
        ring

/-- The hard dimension `d₀ = N M` of the calibrated chain is `O(ε^{-(4 + 2/p)})`, with a
constant depending on the problem parameters and on an upper bound `E₀` for the accuracy. -/
theorem dim_bound {p : ℕ} (hp : 2 ≤ p) {cμ Cgap c₀ Cdim : ℝ} (hcμ : 0 < cμ) (hCgap : 0 < Cgap)
    (hc₀ : 0 < c₀) (hCdim : 0 < Cdim) {Δ L₁ Lp E₀ : ℝ} (hΔ : 0 < Δ) (hL₁ : 0 < L₁)
    (hLp : 0 < Lp) (hE₀ : 0 < E₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ E₀ → ∀ (μ κ : ℝ) (N t : ℕ),
      μ = cμ * effectiveCurvature p L₁ Lp ε → κ = L₁ / (2 * μ) →
      N = ⌊Δ * μ / (Cgap * ε ^ 2)⌋₊ → t = ⌊c₀ * Real.sqrt κ⌋₊ → 1 ≤ N → 1 ≤ t →
      (N : ℝ) * (⌈Cdim * (((N * t : ℕ) : ℝ) ^ 2 + κ * (((N * t : ℕ) : ℝ) +
        Real.log (12 * (N : ℝ) * ((N * t : ℕ) : ℝ) * (((N * t : ℕ) : ℝ) + 2))))⌉₊ : ℝ) ≤
        C * ε ^ (-(4 + 2 / (p : ℝ))) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  obtain ⟨G₀, hG₀⟩ : ∃ G₀ : ℝ, G₀ = (Lp * E₀ ^ q) ^ (((q + 1 : ℕ) : ℝ)⁻¹) := ⟨_, rfl⟩
  have hG₀pos : 0 < G₀ := by rw [hG₀]; exact Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨KN, hKN⟩ : ∃ KN : ℝ, KN = Δ * cμ * G₀ / (Cgap * E₀ ^ 2) := ⟨_, rfl⟩
  obtain ⟨Kκ, hKκ⟩ : ∃ Kκ : ℝ, Kκ = (1 + L₁ / G₀) / (2 * cμ) := ⟨_, rfl⟩
  have hKN0 : 0 < KN := by rw [hKN]; positivity
  have hKκ0 : 0 < Kκ := by rw [hKκ]; positivity
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = KN * (Cdim * ((KN * c₀ * Real.sqrt Kκ) ^ 2 +
      Kκ * (KN * c₀ * Real.sqrt Kκ) + 12 * Kκ * Real.sqrt KN * (KN * c₀ * Real.sqrt Kκ)) + 1) :=
    ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  refine ⟨B * E₀ ^ (4 + 2 / ((q + 1 : ℕ) : ℝ)),
    mul_pos hB0 (Real.rpow_pos_of_pos hE₀ _), ?_⟩
  intro ε hε hεE μ κ N t hμ hκ hN ht hN1 ht1
  obtain ⟨v, hv1, hvpow, hvfinal⟩ := scale_facts q hE₀ hε hεE
  have hv0 : 0 < v := by linarith
  have hεeq : ε = E₀ / v ^ (2 * (q + 1)) := by
    rw [hvpow]
    field_simp
  have hγeq : effectiveCurvature (q + 1) L₁ Lp ε = min L₁ (G₀ / v ^ (2 * q)) := by
    unfold effectiveCurvature
    rw [Nat.add_sub_cancel, one_div, hG₀]
    exact congrArg (min L₁) (gamma_branch q hLp hE₀ hv0 hεeq)
  have hγ0 : 0 < effectiveCurvature (q + 1) L₁ Lp ε := gamma_pos hL₁ hLp hε
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hκle : κ ≤ Kκ * v ^ (2 * q) := by
    rw [hKκ]
    exact kappa_le hL₁ hG₀pos hcμ (one_le_pow₀ hv1) hγeq hμ hκ
  have hNle : (N : ℝ) ≤ KN * v ^ (2 * q + 4) := by
    rw [hKN]
    exact phases_le hΔ hcμ hCgap hE₀ hε hv0 hεeq hγeq hγ0 hμ hN
  have htle : (t : ℝ) ≤ c₀ * Real.sqrt κ := by
    rw [ht]
    exact Nat.floor_le (by positivity)
  have hmain := phase_dim_le (q := q) (Cdim := Cdim) hv1 hKN0.le hKκ0.le hc₀.le hCdim.le hκ0
    hN1 ht1 hNle hκle htle
  rw [← hB] at hmain
  refine hmain.trans (le_of_eq ?_)
  rw [hvfinal]
  ring

end HOTrap.DelayedChain

namespace HOTrap.DelayedChain

open MeasureTheory HOTrap HOTrap.Supplement

/-- A hard distribution for deterministic algorithms with fewer than `T` queries gives the lower
bound `⌈x⌉ ≤ T^rand` for every real `x ≤ T`. -/
theorem complexity_ge {d : ℕ} {F : Set (EuclideanSpace ℝ (Fin d) → ℝ)} {ε x : ℝ} {T : ℕ}
    (hxT : x ≤ (T : ℝ))
    (hpack : ∃ (Θ : Type) (_ : MeasurableSpace Θ) (ν : Measure Θ) (_ : IsProbabilityMeasure ν)
      (f : Θ → EuclideanSpace ℝ (Fin d) → ℝ),
      Measurable (fun q : Θ × EuclideanSpace ℝ (Fin d) => f q.1 q.2) ∧
      Measurable (fun q : Θ × EuclideanSpace ℝ (Fin d) => gradient (f q.1) q.2) ∧
      (∀ θ, f θ ∈ F) ∧
      ∀ A : RandomFOAlg d Unit, A.budget + 1 ≤ T →
        ν.real {θ | ‖gradient (f θ) (A.run (f θ) ())‖ ≤ ε} ≤ 1 / 12) :
    ((⌈x⌉₊ : ℕ) : WithTop ℕ) ≤ randFOComplexity d F ε := by
  obtain ⟨Θ, mΘ, ν, hν, f, hval, hgrad, hF, hhard⟩ := hpack
  refine le_randFOComplexity fun n hn => ?_
  by_contra hlt
  push Not at hlt
  have h1 : (n : ℝ) < x := Nat.lt_ceil.mp hlt
  have h2 : (n : ℝ) < (T : ℝ) := lt_of_lt_of_le h1 hxT
  have h3 : n < T := by exact_mod_cast h2
  exact not_canSolve ν f hF hval hgrad (fun A hA => hhard A (by omega)) hn

/-- Membership in the class `F_{1,p}(Δ, L₁, L_p)` from the regularity constants of the chain. -/
theorem mem_hardClass {d p : ℕ} {Δ L₁ Lp ε μ κ Csm Cp Cgap : ℝ} {N : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (h1 : κ * μ + Csm * μ ≤ L₁)
    (h2 : Cp * μ ^ p / ε ^ (p - 1) ≤ Lp) (h3 : Cgap * (N : ℝ) * ε ^ 2 / μ ≤ Δ)
    (hf1 : HolderClass 1 1 (κ * μ + Csm * μ) f)
    (hf2 : HolderClass p 1 (Cp * μ ^ p / ε ^ (p - 1)) f) (hf3 : ∀ x, 0 ≤ f x)
    (hf4 : ∀ y, f 0 - f y ≤ Cgap * (N : ℝ) * ε ^ 2 / μ) :
    f ∈ HardClass1p d p Δ L₁ Lp :=
  ⟨holderClass_mono hf1 h1, holderClass_mono hf2 h2, hf3, fun y => (hf4 y).trans h3⟩

end HOTrap.DelayedChain

open MeasureTheory HOTrap HOTrap.Supplement HOTrap.DelayedChain

theorem solution (p : ℕ) (hp : 2 ≤ p) :
    ∃ c : ℝ, 0 < c ∧ ∀ Δ L₁ Lp : ℝ, 0 < Δ → 0 < L₁ → 0 < Lp →
      ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ,
        0 < ε →
        ε ≤ c * min (Real.sqrt (Δ * L₁))
          (Real.rpow Δ ((p : ℝ) / ((p : ℝ) + 1)) *
            Real.rpow Lp (1 / ((p : ℝ) + 1))) →
        ∀ d : ℕ,
          C * Real.rpow ε (-(4 + 2 / (p : ℝ))) ≤ (d : ℝ) →
          ((⌈c * Δ * Real.sqrt (L₁ * effectiveCurvature p L₁ Lp ε) *
              Real.rpow ε (-2)⌉₊ : ℕ) : WithTop ℕ) ≤
            randFOComplexity d (HardClass1p d p Δ L₁ Lp) ε := by
  obtain ⟨Csm, Cgap, Cp, c₀, κ₀, Cdim, hCsm, hCgap, hCp, hc₀, hκ₀, hCdim, hpack⟩ :=
    HOTrap.Supplement.delayed_information_chain p hp
  have hκ₀0 : 0 < κ₀ := by linarith
  have hcμ0 : 0 < cMu Csm Cp κ₀ c₀ := cMu_pos hCsm hCp hκ₀0 hc₀
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = min 1 (cMu Csm Cp κ₀ c₀ / (2 * Cgap)) := ⟨_, rfl⟩
  obtain ⟨cR, hcR⟩ : ∃ cR : ℝ,
      cR = c₀ * Real.sqrt (cMu Csm Cp κ₀ c₀) / (4 * Real.sqrt 2 * Cgap) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; exact lt_min one_pos (by positivity)
  have ha1 : a ≤ 1 := by rw [ha]; exact min_le_left _ _
  have has : a ≤ cMu Csm Cp κ₀ c₀ / (2 * Cgap) := by rw [ha]; exact min_le_right _ _
  have hcR0 : 0 < cR := by rw [hcR]; positivity
  refine ⟨min a cR, lt_min ha0 hcR0, fun Δ L₁ Lp hΔ hL₁ hLp => ?_⟩
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : ℝ, E₀ = min a cR * min (Real.sqrt (Δ * L₁))
      (Real.rpow Δ ((p : ℝ) / ((p : ℝ) + 1)) * Real.rpow Lp (1 / ((p : ℝ) + 1))) := ⟨_, rfl⟩
  have hmin0 : 0 < min (Real.sqrt (Δ * L₁))
      (Real.rpow Δ ((p : ℝ) / ((p : ℝ) + 1)) * Real.rpow Lp (1 / ((p : ℝ) + 1))) :=
    lt_min (Real.sqrt_pos.mpr (mul_pos hΔ hL₁))
      (mul_pos (Real.rpow_pos_of_pos hΔ _) (Real.rpow_pos_of_pos hLp _))
  have hE₀0 : 0 < E₀ := by rw [hE₀]; exact mul_pos (lt_min ha0 hcR0) hmin0
  obtain ⟨C, hC, hdim⟩ := dim_bound (p := p) hp hcμ0 hCgap hc₀ hCdim hΔ hL₁ hLp hE₀0
    (cμ := cMu Csm Cp κ₀ c₀) (Cgap := Cgap) (c₀ := c₀) (Cdim := Cdim) (Δ := Δ) (L₁ := L₁)
    (Lp := Lp)
  refine ⟨C, hC, fun ε hε hacc d hd => ?_⟩
  have hacc' : ε ≤ E₀ := by rw [hE₀]; exact hacc
  have hsq : 2 * Cgap * ε ^ 2 ≤ cMu Csm Cp κ₀ c₀ * Δ * effectiveCurvature p L₁ Lp ε := by
    have h := sq_le_gamma hp hΔ hL₁ hLp hε ha0 ha1 has
      (hacc.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hmin0.le))
    have e : cMu Csm Cp κ₀ c₀ / (2 * Cgap) * Δ * effectiveCurvature p L₁ Lp ε =
        cMu Csm Cp κ₀ c₀ * Δ * effectiveCurvature p L₁ Lp ε / (2 * Cgap) := by ring
    rw [e, le_div_iff₀ (by positivity)] at h
    linarith
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = cMu Csm Cp κ₀ c₀ * effectiveCurvature p L₁ Lp ε := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = L₁ / (2 * μ) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌊Δ * μ / (Cgap * ε ^ 2)⌋₊ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = ⌊c₀ * Real.sqrt κ⌋₊ := ⟨_, rfl⟩
  obtain ⟨hμ0, hκκ0, hN1, ht1, hs1, hs2, hs3, hrate⟩ :=
    calib hp hCsm hCgap hCp hc₀ hκ₀ hΔ hL₁ hLp hε hsq hμ hκ hN ht
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈Cdim * (((N * t : ℕ) : ℝ) ^ 2 + κ * (((N * t : ℕ) : ℝ) +
      Real.log (12 * (N : ℝ) * ((N * t : ℕ) : ℝ) * (((N * t : ℕ) : ℝ) + 2))))⌉₊ := ⟨_, rfl⟩
  have hNM : N * M ≤ d := by
    have h := hdim ε hε hacc' μ κ N t hμ hκ hN ht hN1 ht1
    rw [← hM] at h
    have h2 : ((N * M : ℕ) : ℝ) ≤ (d : ℝ) := by
      push_cast
      exact h.trans hd
    exact_mod_cast h2
  have hMge : Cdim * (((N * t : ℕ) : ℝ) ^ 2 + κ * (((N * t : ℕ) : ℝ) +
      Real.log (12 * (N : ℝ) * ((N * t : ℕ) : ℝ) * (((N * t : ℕ) : ℝ) + 2)))) ≤ (M : ℝ) := by
    rw [hM]
    exact Nat.le_ceil _
  obtain ⟨Θ, mΘ, ν, hν, f, hval, hgrad, hprop, hhard⟩ :=
    hpack ε μ κ hε hμ0 hκκ0 N t M d hN1 ht ht1 hMge hNM
  refine complexity_ge (T := N * t) ?_ ⟨Θ, mΘ, ν, hν, f, hval, hgrad, fun θ =>
    mem_hardClass hs1 hs2 hs3 (hprop θ).2.2.1 (hprop θ).2.2.2.1 (hprop θ).2.2.2.2.1
      (hprop θ).2.2.2.2.2, hhard⟩
  have hrpow : Real.rpow ε (-2) = (ε ^ 2)⁻¹ := by
    show ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹
    rw [Real.rpow_neg hε.le]
    norm_num
  rw [hrpow]
  refine le_trans ?_ hrate
  rw [← hcR]
  have h5 : 0 ≤ Δ * Real.sqrt (L₁ * effectiveCurvature p L₁ Lp ε) * (ε ^ 2)⁻¹ := by positivity
  calc min a cR * Δ * Real.sqrt (L₁ * effectiveCurvature p L₁ Lp ε) * (ε ^ 2)⁻¹
      = min a cR * (Δ * Real.sqrt (L₁ * effectiveCurvature p L₁ Lp ε) * (ε ^ 2)⁻¹) := by ring
    _ ≤ cR * (Δ * Real.sqrt (L₁ * effectiveCurvature p L₁ Lp ε) * (ε ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) h5
    _ = cR * Δ * Real.sqrt (L₁ * effectiveCurvature p L₁ Lp ε) * (ε ^ 2)⁻¹ := by ring
