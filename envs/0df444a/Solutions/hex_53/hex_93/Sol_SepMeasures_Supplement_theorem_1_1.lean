-- Prove2me | solution 1 for SepMeasures.Supplement.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:39:47.212148+00:00
-- url     : https://prove2.me/submissions/854ac27b-3c65-422f-b247-d738c3f8455c

import Mathlib
import Definitions.hex_8d.hex_f5.Def_SepMeasures_CutValue
import Definitions.hex_0a.hex_75.Def_SepMeasures_Families
import Theorems.hex_57.hex_1e.Thm_SepMeasures_theorem_3_1

section
set_option autoImplicit false

open MeasureTheory

namespace SepMeasures.Dev.Common

variable {d : ℕ}

theorem measurableSet_pos (H : Hyp d) : MeasurableSet H.pos :=
  (isOpen_lt continuous_const (continuous_const.inner continuous_id)).measurableSet

theorem measurableSet_neg (H : Hyp d) : MeasurableSet H.neg :=
  (isOpen_lt (continuous_const.inner continuous_id) continuous_const).measurableSet

theorem measurableSet_Sep (H : Hyp d) : MeasurableSet (Sep H) :=
  ((measurableSet_pos H).prod (measurableSet_neg H)).union
    ((measurableSet_neg H).prod (measurableSet_pos H))

theorem cutVal_nonneg (N : Seminorm ℝ (E d)) (μ ν : Measure (E d)) (H : Hyp d) :
    0 ≤ cutVal N μ ν H := by
  unfold cutVal
  exact integral_nonneg fun p => apply_nonneg N _

theorem totalDist_nonneg (N : Seminorm ℝ (E d)) (μ ν : Measure (E d)) :
    0 ≤ totalDist N μ ν :=
  integral_nonneg fun p => apply_nonneg N _

theorem hyp_nonempty (hd : 1 ≤ d) : Nonempty (Hyp d) := by
  refine ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, ?_⟩⟩
  intro h
  have := congrArg (fun v : E d => v ⟨0, by omega⟩) h
  simp at this

end SepMeasures.Dev.Common
end

section
set_option autoImplicit false

open MeasureTheory

namespace SepMeasures.Dev.S11

open SepMeasures.Dev.Common

/-- The two-atom measure `p δ_a + q δ_b`. -/
noncomputable def two (p q : ℝ) (a b : E 1) : Measure (E 1) :=
  ENNReal.ofReal p • Measure.dirac a + ENNReal.ofReal q • Measure.dirac b

theorem two_prob (p q : ℝ) (a b : E 1) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p + q = 1) :
    IsProbabilityMeasure (two p q a b) := by
  refine ⟨?_⟩
  simp only [two, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp hq, h, ENNReal.ofReal_one]

theorem two_ffm (N : Seminorm ℝ (E 1)) (p q : ℝ) (a b : E 1) :
    FiniteFirstMoment N (two p q a b) := by
  unfold FiniteFirstMoment two
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
    lintegral_dirac]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩

theorem two_prod_integral (p q r s : ℝ) (a b c e : E 1) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (f : E 1 × E 1 → ℝ) :
    ∫ z, f z ∂((two p q a b).prod (two r s c e)) =
      p * r * f (a, c) + p * s * f (a, e) + q * r * f (b, c) + q * s * f (b, e) := by
  have key : (two p q a b).prod (two r s c e) =
      ENNReal.ofReal (p * r) • Measure.dirac (a, c) + ENNReal.ofReal (p * s) • Measure.dirac (a, e)
      + ENNReal.ofReal (q * r) • Measure.dirac (b, c)
      + ENNReal.ofReal (q * s) • Measure.dirac (b, e) := by
    unfold two
    rw [ENNReal.ofReal_mul hp, ENNReal.ofReal_mul hp, ENNReal.ofReal_mul hq, ENNReal.ofReal_mul hq]
    simp only [Measure.add_prod, Measure.prod_add, Measure.prod_smul_left,
      Measure.prod_smul_right, Measure.dirac_prod_dirac, smul_add, smul_smul]
    rw [mul_comm (ENNReal.ofReal r) (ENNReal.ofReal p), mul_comm (ENNReal.ofReal s) (ENNReal.ofReal p),
      mul_comm (ENNReal.ofReal r) (ENNReal.ofReal q), mul_comm (ENNReal.ofReal s) (ENNReal.ofReal q)]
    abel
  have hi : ∀ (w : ℝ) (z : E 1 × E 1),
      Integrable f (ENNReal.ofReal w • Measure.dirac z) := fun w z =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [key, integral_add_measure (((hi _ _).add_measure (hi _ _)).add_measure (hi _ _)) (hi _ _),
    integral_add_measure ((hi _ _).add_measure (hi _ _)) (hi _ _),
    integral_add_measure (hi _ _) (hi _ _)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (mul_nonneg hp hr), ENNReal.toReal_ofReal (mul_nonneg hp hs),
    ENNReal.toReal_ofReal (mul_nonneg hq hr), ENNReal.toReal_ofReal (mul_nonneg hq hs)]

/-- The weighted sum of the cut distances is at most `k + 2`. -/
theorem key_ineq (k γ τ : ℝ) (hk : 1 ≤ k) (hγ : γ * (2 * k) = 1) (i1 i2 i3 i4 : ℝ)
    (h1 : i1 = 0 ∨ (i1 = 1 ∧ τ < 1 - γ))
    (h2 : i2 = 0 ∨ (i2 = 1 ∧ 1 - γ < τ ∧ τ < 1 + γ))
    (h3 : i3 = 0 ∨ i3 = 1)
    (h4 : i4 = 0 ∨ (i4 = 1 ∧ 1 + γ < τ)) :
    k * (1 - γ) * i1 + k * k * (2 * γ) * i2 + 2 * i3 + k * (1 - γ) * i4 ≤ k + 2 := by
  have hγ0 : 0 < γ := by
    by_contra h
    push Not at h
    nlinarith
  have e1 : k * (1 - γ) = k - 1 / 2 := by linear_combination (-1/2 : ℝ) * hγ
  have e2 : k * k * (2 * γ) = k := by linear_combination k * hγ
  rw [e1, e2]
  have h3' : 2 * i3 ≤ 2 := by rcases h3 with h | h <;> rw [h] <;> norm_num
  rcases h1 with a | ⟨a, a'⟩ <;> rcases h2 with b | ⟨b, b', b''⟩ <;>
    rcases h4 with c | ⟨c, c'⟩ <;> rw [a, b, c] <;> first
    | linarith
    | (exfalso; linarith)

theorem E1_eq (e x : E 1) (he : e 0 = 1) : x = x 0 • e := by
  ext i
  have : i = 0 := Subsingleton.elim _ _
  subst this
  simp [he]

theorem upper (N : Seminorm ℝ (E 1)) (hN : ∀ x, N x = 0 → x = 0) (k : ℝ) (hk : 1 ≤ k) :
    cutRatio N (Pf 1 N) ≤ (k + 2) / (3 * k + 1) := by
  set e : E 1 := EuclideanSpace.single 0 1 with hedef
  have he : e 0 = 1 := by simp [hedef]
  have hene : e ≠ 0 := by
    intro h
    have := congrArg (fun v : E 1 => v 0) h
    simp [he] at this
  have hNe : 0 < N e := lt_of_le_of_ne (apply_nonneg N e) fun h => hene (hN e h.symm)
  set γ : ℝ := 1 / (2 * k) with hγdef
  have hγ : γ * (2 * k) = 1 := by
    rw [hγdef]; field_simp
  have hγ0 : 0 < γ := by rw [hγdef]; positivity
  have hγ1 : γ ≤ 1 / 2 := by
    rw [hγdef]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  set p : ℝ := k / (k + 1) with hp
  set q : ℝ := 1 / (k + 1) with hq
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hpq : p + q = 1 := by rw [hp, hq]; field_simp
  have hqp : q + p = 1 := by rw [add_comm]; exact hpq
  set μ := two p q ((1 - γ) • e) ((2 : ℝ) • e) with hμ
  set ν := two q p ((0 : ℝ) • e) ((1 + γ) • e) with hν
  haveI : IsProbabilityMeasure μ := two_prob _ _ _ _ hp0 hq0 hpq
  haveI : IsProbabilityMeasure ν := two_prob _ _ _ _ hq0 hp0 hqp
  have hμm : FiniteFirstMoment N μ := two_ffm N _ _ _ _
  have hνm : FiniteFirstMoment N ν := two_ffm N _ _ _ _
  have hmem : (μ, ν) ∈ Pf 1 N := ⟨inferInstance, inferInstance, hμm, hνm⟩
  have hdist : ∀ s t : ℝ, N (s • e - t • e) = |s - t| * N e := by
    intro s t
    rw [← sub_smul, map_smul_eq_mul, Real.norm_eq_abs]
  have a1 : |(1 - γ) - 0| = 1 - γ := by rw [sub_zero, abs_of_nonneg (by linarith)]
  have a2 : |(1 - γ) - (1 + γ)| = 2 * γ := by rw [abs_of_nonpos (by linarith)]; ring
  have a3 : |(2 : ℝ) - 0| = 2 := by norm_num
  have a4 : |(2 : ℝ) - (1 + γ)| = 1 - γ := by rw [abs_of_nonneg (by linarith)]; ring
  have hL : totalDist N μ ν = N e * (3 * k + 1) / (k + 1) ^ 2 := by
    unfold totalDist
    rw [hμ, hν, two_prod_integral _ _ _ _ _ _ _ _ hp0 hq0 hq0 hp0]
    simp only [hdist, a1, a2, a3, a4]
    have e1 : k * (1 - γ) = k - 1 / 2 := by linear_combination (-1/2 : ℝ) * hγ
    have e2 : k * k * (2 * γ) = k := by linear_combination k * hγ
    rw [hp, hq]
    field_simp
    linear_combination (k - 1) * hγ
  have hLpos : 0 < totalDist N μ ν := by
    rw [hL]; apply div_pos (mul_pos hNe (by linarith)); positivity
  have hC : ∀ H : Hyp 1, cutVal N μ ν H ≤ N e * (k + 2) / (k + 1) ^ 2 := by
    intro H
    set s : ℝ := inner ℝ H.u e with hs
    have hs0 : s ≠ 0 := by
      intro h
      apply H.hu
      have h1 := E1_eq e H.u he
      have h2 : inner ℝ H.u H.u = (0 : ℝ) := by
        nth_rewrite 2 [h1]
        rw [inner_smul_right, ← hs, h, mul_zero]
      exact inner_self_eq_zero.mp h2
    set τ : ℝ := H.c / s with hτ
    have hcτ : H.c = τ * s := by rw [hτ]; field_simp
    have hsep : ∀ a b : ℝ, (a • e, b • e) ∈ Sep H → (a < τ ∧ τ < b) ∨ (b < τ ∧ τ < a) := by
      intro a b h
      change (H.c < inner ℝ H.u (a • e) ∧ inner ℝ H.u (b • e) < H.c) ∨
        (inner ℝ H.u (a • e) < H.c ∧ H.c < inner ℝ H.u (b • e)) at h
      simp only [inner_smul_right, ← hs] at h
      rw [hcτ] at h
      rcases lt_or_gt_of_ne hs0 with hneg | hpos
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          exact ⟨by nlinarith, by nlinarith⟩
        · right
          exact ⟨by nlinarith, by nlinarith⟩
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · right
          exact ⟨lt_of_mul_lt_mul_right h2 hpos.le, lt_of_mul_lt_mul_right h1 hpos.le⟩
        · left
          exact ⟨lt_of_mul_lt_mul_right h1 hpos.le, lt_of_mul_lt_mul_right h2 hpos.le⟩
    set f : E 1 × E 1 → ℝ := fun z => N (z.1 - z.2) with hf
    have hcut : cutVal N μ ν H = ∫ z, (Sep H).indicator f z ∂(μ.prod ν) := by
      unfold cutVal
      rw [integral_indicator (measurableSet_Sep H)]
    set ι : ℝ → ℝ → ℝ := fun a b => (Sep H).indicator (fun _ => (1:ℝ)) (a • e, b • e) with hι
    have hind : ∀ a b : ℝ, (Sep H).indicator f (a • e, b • e) = |a - b| * N e * ι a b := by
      intro a b
      by_cases h : (a • e, b • e) ∈ Sep H
      · simp only [hι, Set.indicator_of_mem h, hf, hdist, mul_one]
      · simp only [hι, Set.indicator_of_notMem h, mul_zero]
    have hι01 : ∀ a b : ℝ, ι a b = 0 ∨ (ι a b = 1 ∧ ((a < τ ∧ τ < b) ∨ (b < τ ∧ τ < a))) := by
      intro a b
      by_cases h : (a • e, b • e) ∈ Sep H
      · right
        exact ⟨by simp only [hι, Set.indicator_of_mem h], hsep a b h⟩
      · left; simp only [hι, Set.indicator_of_notMem h]
    have h1 : ι (1 - γ) 0 = 0 ∨ (ι (1 - γ) 0 = 1 ∧ τ < 1 - γ) := by
      rcases hι01 (1 - γ) 0 with h | ⟨h, h' | h'⟩
      · exact Or.inl h
      · exact absurd (h'.1.trans h'.2) (by linarith)
      · exact Or.inr ⟨h, h'.2⟩
    have h2 : ι (1 - γ) (1 + γ) = 0 ∨
        (ι (1 - γ) (1 + γ) = 1 ∧ 1 - γ < τ ∧ τ < 1 + γ) := by
      rcases hι01 (1 - γ) (1 + γ) with h | ⟨h, h' | h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, h'⟩
      · exact absurd (h'.1.trans h'.2) (by linarith)
    have h3 : ι 2 0 = 0 ∨ ι 2 0 = 1 := (hι01 2 0).imp id And.left
    have h4 : ι 2 (1 + γ) = 0 ∨ (ι 2 (1 + γ) = 1 ∧ 1 + γ < τ) := by
      rcases hι01 2 (1 + γ) with h | ⟨h, h' | h'⟩
      · exact Or.inl h
      · exact absurd (h'.1.trans h'.2) (by linarith)
      · exact Or.inr ⟨h, h'.1⟩
    have hk' := key_ineq k γ τ hk hγ _ _ _ _ h1 h2 h3 h4
    have hval : cutVal N μ ν H = N e / (k + 1) ^ 2 *
        (k * (1 - γ) * ι (1 - γ) 0 + k * k * (2 * γ) * ι (1 - γ) (1 + γ) + 2 * ι 2 0
          + k * (1 - γ) * ι 2 (1 + γ)) := by
      rw [hcut, hμ, hν, two_prod_integral _ _ _ _ _ _ _ _ hp0 hq0 hq0 hp0]
      simp only [hind, a1, a2, a3, a4]
      rw [hp, hq]
      field_simp
    rw [hval]
    calc _ ≤ N e / (k + 1) ^ 2 * (k + 2) :=
          mul_le_mul_of_nonneg_left hk' (by positivity)
      _ = N e * (k + 2) / (k + 1) ^ 2 := by ring
  unfold cutRatio
  haveI := hyp_nonempty (d := 1) le_rfl
  refine le_trans (ciInf_le ⟨0, ?_⟩ (⟨(μ, ν), hmem, hLpos⟩ :
    {z : Measure (E 1) × Measure (E 1) // z ∈ Pf 1 N ∧ 0 < totalDist N z.1 z.2})) ?_
  · rintro _ ⟨r, rfl⟩
    exact Real.iSup_nonneg fun H => div_nonneg (cutVal_nonneg _ _ _ _) (totalDist_nonneg _ _ _)
  · refine ciSup_le fun H => ?_
    change cutVal N μ ν H / totalDist N μ ν ≤ _
    rw [div_le_iff₀ hLpos]
    refine (hC H).trans (le_of_eq ?_)
    rw [hL]
    have : (3 * k + 1) ≠ 0 := by positivity
    field_simp

end SepMeasures.Dev.S11

namespace SepMeasures

namespace Supplement

theorem chk_theorem_1_1 (N : Seminorm ℝ (E 1)) (hN : ∀ x, N x = 0 → x = 0) :
    cutRatio N (Pf 1 N) = 1 / 3 := by
  refine le_antisymm ?_ (theorem_3_1 N hN)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set k : ℝ := max 1 (1 / ε) with hk
  have hk1 : 1 ≤ k := le_max_left _ _
  have hkε : 1 ≤ ε * k := by
    have h : 1 / ε ≤ k := le_max_right _ _
    rw [div_le_iff₀ hε] at h
    linarith
  refine (Dev.S11.upper N hN k hk1).trans ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end Supplement

end SepMeasures
end

theorem solution : type_of% @SepMeasures.Supplement.chk_theorem_1_1 := @SepMeasures.Supplement.chk_theorem_1_1
