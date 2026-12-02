-- Prove2me | solution 1 for DynPrincipalAgent.HJB.example_7_6_standing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:46:41.613149+00:00
-- url     : https://prove2.me/submissions/7cc18610-0670-4a64-b07c-ce89de1fd8ac

import Mathlib
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model

open MeasureTheory Set Real

namespace DynPrincipalAgent.HJB
namespace Ex76

theorem paths (C₀ : ℝ) (hC : 0 < C₀) (n : ℝ) (hn : 1 ≤ n) :
    let x0 := -2 * exp (-C₀)
    let η : ℝ → ℝ := fun t => if t < 1 / 2 then C₀ else C₀ - log 3
    let X : ℝ → ℝ := fun s => x0 - ∫ r in (0:ℝ)..s, -exp (-(η r))
    let R0 : ℝ → ℝ := fun t => if t < 1 / 2 then x0 + 3 * exp (-C₀) * t else -exp (-C₀) * (1 - t)
    let R1 : ℝ → ℝ := fun t => if t < 1 / 2 then x0 - n * t else 2 * (x0 - n / 2) * (1 - t)
    let Lbar : ℝ → ℝ := fun t => ∫ _r in t..(1:ℝ), -exp (-C₀)
    let ηt : ℝ := -log (n + 4 * exp (-C₀))
    (∀ t ∈ Icc (0:ℝ) 1, R1 t ≤ R0 t ∧ R0 t ≤ Lbar t ∧ Lbar t = -exp (-C₀) * (1 - t)) ∧
    (∀ s ∈ Ico (0:ℝ) (1 / 2), R0 s - exp (-C₀) < X s) ∧
    X (1 / 2) = R0 (1 / 2) - exp (-C₀) ∧ X 1 = 0 ∧
    (x0 - n / 2) - (∫ _r in (1 / 2 : ℝ)..1, -exp (-ηt)) = 0 ∧
    ∫ _r in (1 / 2 : ℝ)..1, (0 - ηt) = (1 / 2) * log (n + 4 * exp (-C₀)) := by
  intro x0 η X R0 R1 Lbar ηt
  have he : 0 < exp (-C₀) := exp_pos _
  have h3 : exp (-(C₀ - log 3)) = 3 * exp (-C₀) := by
    rw [show -(C₀ - log 3) = log 3 + -C₀ by ring, exp_add, exp_log (by norm_num)]
  -- integral of η on [0, s] for s ≤ 1/2
  have hI1 : ∀ s, 0 ≤ s → s ≤ 1 / 2 → ∫ r in (0:ℝ)..s, -exp (-(η r)) = -exp (-C₀) * s := by
    intro s h0 hs
    rw [intervalIntegral.integral_of_le h0, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (g := fun _ => -exp (-C₀)) fun r hr => ?_]
    · rw [setIntegral_const, Real.volume_real_Ioo_of_le h0, smul_eq_mul]; ring
    · simp only [η, if_pos (lt_of_lt_of_le hr.2 hs)]
  have hI2 : ∫ r in (1/2:ℝ)..1, -exp (-(η r)) = -(3 * exp (-C₀)) * (1 / 2) := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      setIntegral_congr_fun measurableSet_Ioc (g := fun _ => -(3 * exp (-C₀))) fun r hr => ?_]
    · rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num), smul_eq_mul]; ring
    · simp only [η, if_neg (not_lt.2 hr.1.le), h3]
  have hm : Measurable (fun r => -exp (-(η r))) := by
    have : Measurable η := Measurable.ite measurableSet_Iio measurable_const measurable_const
    exact (Real.measurable_exp.comp this.neg).neg
  have hII : ∀ a b : ℝ, IntervalIntegrable (fun r => -exp (-(η r))) volume a b := by
    intro a b
    rw [intervalIntegrable_iff]
    refine Measure.integrableOn_of_bounded (M := 3 * exp (-C₀)) (by simp)
      hm.aestronglyMeasurable (ae_of_all _ fun r => ?_)
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (exp_pos _)]
    by_cases hr : r < 1 / 2
    · simp only [η, if_pos hr]; linarith
    · simp only [η, if_neg hr, h3]; rfl
  have hpos : 0 < n + 4 * exp (-C₀) := by linarith
  have hηt : exp (-ηt) = n + 4 * exp (-C₀) := by
    simp only [ηt, neg_neg, exp_log hpos]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hL : Lbar t = -exp (-C₀) * (1 - t) := by
      simp only [Lbar, intervalIntegral.integral_const, smul_eq_mul]; ring
    refine ⟨?_, ?_, hL⟩
    · by_cases h : t < 1 / 2
      · simp only [R1, R0, if_pos h, x0]; nlinarith [ht.1]
      · simp only [R1, R0, if_neg h, x0]; nlinarith [ht.2]
    · rw [hL]
      by_cases h : t < 1 / 2
      · simp only [R0, if_pos h, x0]; nlinarith
      · simp only [R0, if_neg h]; rfl
  · intro s hs
    have hX : X s = x0 + exp (-C₀) * s := by
      simp only [X, hI1 s hs.1 hs.2.le]; ring
    rw [hX]
    simp only [R0, if_pos hs.2, x0]
    nlinarith [hs.2]
  · have hX : X (1 / 2) = x0 + exp (-C₀) * (1 / 2) := by
      simp only [X, hI1 (1/2) (by norm_num) le_rfl]; ring
    rw [hX]
    simp only [R0, lt_irrefl, if_false, x0]; ring
  · simp only [X]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hII 0 (1/2)) (hII (1/2) 1),
      hI1 (1/2) (by norm_num) le_rfl, hI2]
    simp only [x0]; ring
  · rw [intervalIntegral.integral_const, smul_eq_mul, hηt]
    simp only [x0]; ring
  · rw [intervalIntegral.integral_const, smul_eq_mul]
    simp only [ηt]; ring
end Ex76
end DynPrincipalAgent.HJB



open MeasureTheory Set Filter Topology Real
open scoped NNReal

namespace DynPrincipalAgent.HJB
namespace Q76b

/-- A continuous piecewise-affine function with a break at `1/2` is Lipschitz with constant
`|b| + |d|`. -/
lemma pl_lip {a b c d : ℝ} (hcont : a + b / 2 = c + d / 2) (s s' : ℝ) :
    |((if s < 1 / 2 then a + b * s else c + d * s) - (if s' < 1 / 2 then a + b * s' else c + d * s'))|
      ≤ (|b| + |d|) * |s - s'| := by
  have key : ∀ u v : ℝ, u < 1 / 2 → 1 / 2 ≤ v →
      |(a + b * u) - (c + d * v)| ≤ (|b| + |d|) * |u - v| := by
    intro u v hu hv
    have e : (a + b * u) - (c + d * v) = b * (u - 1 / 2) + d * (1 / 2 - v) := by linarith
    rw [e]
    have h1 : |u - 1 / 2| ≤ |u - v| := by
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
    have h2 : |1 / 2 - v| ≤ |u - v| := by
      rw [abs_of_nonpos (by linarith), abs_of_neg (by linarith)]; linarith
    calc |b * (u - 1 / 2) + d * (1 / 2 - v)| ≤ |b * (u - 1 / 2)| + |d * (1 / 2 - v)| := abs_add_le _ _
      _ = |b| * |u - 1 / 2| + |d| * |1 / 2 - v| := by rw [abs_mul, abs_mul]
      _ ≤ |b| * |u - v| + |d| * |u - v| := by gcongr
      _ = _ := by ring
  have hb := abs_nonneg b
  have hd := abs_nonneg d
  have hss := abs_nonneg (s - s')
  split_ifs with h1 h2 h2
  · have : (a + b * s) - (a + b * s') = b * (s - s') := by ring
    rw [this, abs_mul]; nlinarith
  · exact key s s' h1 (not_lt.1 h2)
  · have := key s' s h2 (not_lt.1 h1)
    rw [abs_sub_comm, abs_sub_comm s s']; exact this
  · have : (c + d * s) - (c + d * s') = d * (s - s') := by ring
    rw [this, abs_mul]; nlinarith

lemma hd_f (η : ℝ) : HasDerivAt (fun η : ℝ => -exp (-η)) (exp (-η)) η := by
  exact (((hasDerivAt_neg η).exp).neg).congr_deriv (by ring)

lemma hd_f2 (η : ℝ) : HasDerivAt (fun η : ℝ => exp (-η)) (-exp (-η)) η := by
  simpa using (hasDerivAt_neg η).exp

lemma hd_h {k : ℝ} (hk : k ≠ 0) (α : ℝ) : HasDerivAt (fun α : ℝ => α ^ 2 / (2 * k)) (α / k) α := by
  have h : HasDerivAt (fun α : ℝ => α ^ 2 / (2 * k)) ((2 * α) / (2 * k)) α := by
    simpa using (hasDerivAt_pow 2 α).div_const (2 * k)
  convert h using 1; field_simp

lemma hd_h2 (k α : ℝ) : HasDerivAt (fun α : ℝ => α / k) (1 / k) α := by
  exact (hasDerivAt_id' α).div_const k

lemma deriv_f : deriv (fun η : ℝ => -exp (-η)) = fun η => exp (-η) := by
  funext η; exact (hd_f η).deriv

lemma deriv_f2 : deriv (fun η : ℝ => exp (-η)) = fun η => -exp (-η) := by
  funext η; exact (hd_f2 η).deriv

lemma deriv_h {k : ℝ} (hk : k ≠ 0) : deriv (fun α : ℝ => α ^ 2 / (2 * k)) = fun α => α / k := by
  funext α; exact (hd_h hk α).deriv

lemma deriv_h2 (k : ℝ) : deriv (fun α : ℝ => α / k) = fun _ => 1 / k := by
  funext α; exact (hd_h2 k α).deriv

/-- Example 7.6 satisfies the standing assumptions (Assumptions 2.2 and 3.1). -/
theorem standing (C₀ : ℝ) (hC : 0 < C₀) (n : ℝ) (hn : 1 ≤ n) (θ₀ θ₁ : ℝ) (h0 : 0 < θ₀)
    (h1 : 0 < θ₁) :
    let x0 := -2 * exp (-C₀)
    let th : Bool → ℝ := fun b => if b then θ₁ else θ₀
    let R : Bool → ℝ → ℝ := fun b t =>
      if b then (if t < 1 / 2 then x0 - n * t else 2 * (x0 - n / 2) * (1 - t))
      else (if t < 1 / 2 then x0 + 3 * exp (-C₀) * t else -exp (-C₀) * (1 - t))
    ∃ Λ₀ Λ₁ K : ℝ, Model.Standing (Θ := Bool)
      { T := 1, C₀ := C₀, Λ₀ := Λ₀, Λ₁ := Λ₁, ρ := fun δ => K * δ,
        f := fun _ _ η => -exp (-η), h := fun b _ α => α ^ 2 / (2 * th b), R := R,
        c := fun _ _ => exp (-C₀), cP := fun _ => 0 } := by
  intro x0 th R
  set e := exp (-C₀) with he
  have he0 : 0 < e := exp_pos _
  have he1 : e < 1 := by rw [he]; simpa using Real.exp_lt_exp.2 (show -C₀ < 0 by linarith)
  have heC : e * exp C₀ = 1 := by rw [he, ← exp_add]; simp
  have hth : ∀ b, 0 < th b := fun b => by cases b <;> simp [th, h0, h1]
  set Λ := exp C₀ + θ₀ + 1 / θ₀ + θ₁ + 1 / θ₁ + n + 2 with hΛdef
  have hθ₀' : 0 < 1 / θ₀ := by positivity
  have hθ₁' : 0 < 1 / θ₁ := by positivity
  have hexpC : 0 < exp C₀ := exp_pos _
  have hΛ : 0 < Λ := by positivity
  have hΛ1 : 1 ≤ Λ := by rw [hΛdef]; linarith
  have hinvΛ : 1 / Λ ≤ e := by
    rw [div_le_iff₀ hΛ]
    have : exp C₀ ≤ Λ := by rw [hΛdef]; linarith
    nlinarith
  have hthΛ : ∀ b, th b ≤ Λ ∧ 1 / th b ≤ Λ := by
    intro b; cases b
    · simp only [th, Bool.false_eq_true, if_false]; constructor <;> (rw [hΛdef]; linarith)
    · simp only [th, if_true]; constructor <;> (rw [hΛdef]; linarith)
  set K := 2 * n + 4 with hK
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  -- Lipschitz bound of `R`
  have hRlip : ∀ b s s', |R b s - R b s'| ≤ K * |s - s'| := by
    intro b s s'
    cases b
    · have h := pl_lip (a := x0) (b := 3 * e) (c := -e) (d := e)
        (by simp only [x0]; rw [← he]; ring) s s'
      have e1 : ∀ t, (if t < 1 / 2 then x0 + 3 * e * t else -e * (1 - t)) =
          (if t < 1 / 2 then x0 + 3 * e * t else -e + e * t) := fun t => by
        split_ifs <;> ring
      simp only [R, Bool.false_eq_true, if_false]
      rw [← he, e1 s, e1 s']
      refine h.trans ?_
      rw [abs_of_pos (by positivity), abs_of_pos he0]
      gcongr; rw [hK]; linarith
    · have h := pl_lip (a := x0) (b := -n) (c := 2 * (x0 - n / 2)) (d := -(2 * (x0 - n / 2)))
        (by ring) s s'
      have e1 : ∀ t, (if t < 1 / 2 then x0 - n * t else 2 * (x0 - n / 2) * (1 - t)) =
          (if t < 1 / 2 then x0 + -n * t else 2 * (x0 - n / 2) + -(2 * (x0 - n / 2)) * t) :=
        fun t => by split_ifs <;> ring
      simp only [R, if_true]
      rw [e1 s, e1 s']
      refine h.trans ?_
      have hx0 : x0 = -2 * e := rfl
      rw [abs_neg, abs_neg, abs_of_pos (by linarith),
        abs_of_neg (by rw [hx0]; nlinarith)]
      gcongr
      rw [hK, hx0]; nlinarith
  -- bounds of `R`
  have hRlow : ∀ b, ∀ s ∈ Icc (0:ℝ) 1, -Λ ≤ R b s := by
    intro b s hs
    have hx0 : x0 = -2 * e := rfl
    have hΛn : n + 2 ≤ Λ := by rw [hΛdef]; linarith
    cases b
    · simp only [R, Bool.false_eq_true, if_false]
      rw [← he]
      split_ifs
      · rw [hx0]; nlinarith [hs.1]
      · nlinarith [hs.2]
    · simp only [R, if_true]
      split_ifs with hlt
      · rw [hx0]; nlinarith [hs.1]
      · rw [hx0]; nlinarith [hs.2, hs.1]
  have hpaths := Ex76.paths C₀ hC n hn
  simp only at hpaths
  obtain ⟨hp1, -⟩ := hpaths
  refine ⟨Λ, K, K, ?_⟩
  have hmod : IsModulus (fun δ => K * δ) := by
    refine ⟨fun a _ b _ hab => by nlinarith, ?_, fun δ hδ => by nlinarith⟩
    have : Tendsto (fun δ : ℝ => K * δ) (𝓝 0) (𝓝 (K * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hρ0 : ∀ δ : ℝ, 0 ≤ K * |δ| := fun δ => by positivity
  have h27 : Model.A27 (Θ := Bool)
      { T := 1, C₀ := C₀, Λ₀ := Λ, Λ₁ := K, ρ := fun δ => K * δ,
        f := fun _ _ η => -exp (-η), h := fun b _ α => α ^ 2 / (2 * th b), R := R,
        c := fun _ _ => exp (-C₀), cP := fun _ => 0 } := by
    refine ⟨fun b s hs => ⟨hRlow b s hs, ?_⟩, fun b => ?_, fun b s _ s' _ => hRlip b s s'⟩
    · have hs' : s ∈ Icc (0:ℝ) 1 := by simpa using hs
      obtain ⟨hR10, hR0L, hL⟩ := hp1 s hs'
      have hLbar : Model.Lbar (Θ := Bool)
          { T := 1, C₀ := C₀, Λ₀ := Λ, Λ₁ := K, ρ := fun δ => K * δ,
            f := fun _ _ η => -exp (-η), h := fun b _ α => α ^ 2 / (2 * th b), R := R,
            c := fun _ _ => exp (-C₀), cP := fun _ => 0 } b s = ∫ _r in s..(1:ℝ), -exp (-C₀) := by
        simp [Model.Lbar]
      rw [hLbar]
      cases b
      · exact hR0L
      · exact hR10.trans hR0L
    · cases b
      · simp [R]; norm_num
      · simp [R]; norm_num
  refine ⟨?_, ?_⟩
  · refine
      { T_pos := by simp
        C₀_pos := hC
        Λ₀_ge_one := hΛ1
        modulus := hmod
        f_diff := fun b s _ => ?_
        f_le := fun b s _ η hη => ?_
        f_deriv_ge := fun b s _ η hη => ?_
        f_deriv2_le := fun b s _ η hη => ?_
        f_C₀_ge := fun b s _ => ?_
        h_diff := fun b s _ => ?_
        h_nonneg := fun b s _ α => ?_
        h_zero := fun b s _ => ?_
        h_deriv2 := fun b s _ α => ?_
        f_unif := fun b s _ s' _ η _ => ?_
        h_unif := fun b s _ s' _ α => ?_
        dh_unif := fun b s _ s' _ α => ?_
        f_meas := ?_
        h_meas := ?_
        dh_meas := ?_ }
    · simp only
      rw [deriv_f]
      exact ⟨fun η => (hd_f η).differentiableAt, fun η => (hd_f2 η).differentiableAt⟩
    · simp only
      have : e ≤ exp (-η) := exp_le_exp.2 (by linarith)
      have : -1 / Λ = -(1 / Λ) := by ring
      linarith
    · simp only; rw [deriv_f]
      have : e ≤ exp (-η) := exp_le_exp.2 (by linarith)
      linarith
    · simp only; rw [deriv_f, deriv_f2]
      have : e ≤ exp (-η) := exp_le_exp.2 (by linarith)
      have : -1 / Λ = -(1 / Λ) := by ring
      linarith
    · simp only; rw [← he]; linarith
    · simp only
      rw [deriv_h (hth b).ne']
      exact ⟨fun α => (hd_h (hth b).ne' α).differentiableAt, fun α => (hd_h2 _ α).differentiableAt⟩
    · simp only; have := hth b; positivity
    · simp only; simp
    · simp only
      rw [deriv_h (hth b).ne', deriv_h2]
      obtain ⟨hA, hB⟩ := hthΛ b
      constructor
      · rw [div_le_div_iff₀ hΛ (hth b)]; linarith
      · exact hB
    · simp only [sub_self, abs_zero]; exact hρ0 _
    · simp only [sub_self, abs_zero]; exact hρ0 _
    · simp only [sub_self, abs_zero]; exact hρ0 _
    · simp only
      exact (continuous_exp.comp continuous_neg).neg.measurable.comp (measurable_snd.comp measurable_snd)
    · simp only
      have hthm : Measurable th := measurable_of_countable _
      exact ((measurable_snd.comp measurable_snd).pow_const 2).div
        (measurable_const.mul (hthm.comp measurable_fst))
    · simp only
      have hthm : Measurable th := measurable_of_countable _
      have : (fun p : Bool × ℝ × ℝ => deriv (fun α => α ^ 2 / (2 * th p.1)) p.2.2) =
          fun p => p.2.2 / th p.1 := by
        funext p; rw [deriv_h (hth p.1).ne']
      rw [this]
      exact (measurable_snd.comp measurable_snd).div (hthm.comp measurable_fst)
  · refine
      { a27 := h27
        c_ge := fun b t _ => by simp only; first | exact hinvΛ | (rw [← he]; exact hinvΛ)
        cP_nonneg := fun t _ => le_rfl
        c_unif := fun b t _ s _ => by simp only [sub_self, abs_zero]; exact hρ0 _
        cP_unif := fun t _ s _ => by simp only [sub_self, abs_zero]; exact hρ0 _
        c_bdd := fun b t _ => by
          simp only; rw [abs_of_pos (exp_pos _)]; linarith
        cP_bdd := fun t _ => by simp only [abs_zero]; linarith
        Λ₁_pos := by linarith
        Lund_lip := fun b t _ s _ => by
          simp only [Model.Lund]
          have := hRlip b t s
          simpa using this }

end Q76b
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution (C₀ : ℝ) (hC : 0 < C₀) (n : ℝ) (hn : 1 ≤ n) (θ₀ θ₁ : ℝ) (h0 : 0 < θ₀)
    (h1 : 0 < θ₁) :
    let x0 := -2 * exp (-C₀)
    let th : Bool → ℝ := fun b => if b then θ₁ else θ₀
    let R : Bool → ℝ → ℝ := fun b t =>
      if b then (if t < 1 / 2 then x0 - n * t else 2 * (x0 - n / 2) * (1 - t))
      else (if t < 1 / 2 then x0 + 3 * exp (-C₀) * t else -exp (-C₀) * (1 - t))
    ∃ Λ₀ Λ₁ K : ℝ, Model.Standing (Θ := Bool)
      { T := 1, C₀ := C₀, Λ₀ := Λ₀, Λ₁ := Λ₁, ρ := fun δ => K * δ,
        f := fun _ _ η => -exp (-η), h := fun b _ α => α ^ 2 / (2 * th b), R := R,
        c := fun _ _ => exp (-C₀), cP := fun _ => 0 } :=
  DynPrincipalAgent.HJB.Q76b.standing C₀ hC n hn θ₀ θ₁ h0 h1
