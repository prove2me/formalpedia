-- Prove2me | solution 1 for PeskirShiryaev.LocalTime.LT.ito_above_curve
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:54:44.127396+00:00
-- url     : https://prove2.me/submissions/79ebba2f-7491-4d48-9ca9-da996d2bf87f

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic
import Theorems.hex_19.hex_b4.Thm_PeskirShiryaev_LocalTime_LT_integrableOn_of_bound
import Theorems.hex_13.hex_79.Thm_PeskirShiryaev_LocalTime_LT_continuous_clockIntegral
import Theorems.hex_66.hex_c3.Thm_PeskirShiryaev_LocalTime_LT_tendsto_rs
import Theorems.hex_f3.hex_97.Thm_PeskirShiryaev_LocalTime_LT_exists_isStochInt_cont
import Theorems.hex_ca.hex_ad.Thm_PeskirShiryaev_LocalTime_LT_tendstoInMeasure_wsum
import Theorems.hex_8a.hex_8b.Thm_PeskirShiryaev_LocalTime_LT_taylor_sum_above

section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace PeskirShiryaev.LocalTime.LT

namespace CAux

lemma C_gp_zero (n : ℕ) (t : ℝ≥0) : gp n t 0 = 0 := by simp [gp]

lemma C_gp_gN (n : ℕ) (t : ℝ≥0) : gp n t (gN n t) = t := by
  unfold gp gN
  apply min_eq_right
  rw [le_div_iff₀ (pow_pos (by norm_num) n), mul_comm]
  exact Nat.le_ceil _

lemma C_gp_mono (n : ℕ) (t : ℝ≥0) {k l : ℕ} (h : k ≤ l) : gp n t k ≤ gp n t l := by
  unfold gp
  apply min_le_min_right
  gcongr

lemma C_gp_step (n : ℕ) (t : ℝ≥0) (k : ℕ) :
    |((gp n t (k + 1) : ℝ≥0) : ℝ) - (gp n t k : ℝ)| ≤ 1 / 2 ^ n := by
  unfold gp
  rw [NNReal.coe_min, NNReal.coe_min]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  simp only [sub_self, abs_zero]
  push_cast
  rw [show ((k : ℝ) + 1) / 2 ^ n - (k : ℝ) / 2 ^ n = 1 / 2 ^ n by ring]
  rw [abs_of_pos (by positivity)]
  exact max_le le_rfl (by positivity)

lemma C_incr_small {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) :
    ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k,
      |f (gp n t (k + 1)) - f (gp n t k)| ≤ ε := by
  intro ε hε
  have huc := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).uniformContinuousOn_of_continuous
    hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδf⟩ := huc ε hε
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨n₀, fun n hn k => ?_⟩
  have hgp : ∀ j, gp n t j ∈ Set.Icc (0 : ℝ≥0) t := fun j => ⟨bot_le, min_le_right _ _⟩
  have hd : dist (gp n t (k + 1)) (gp n t k) < δ := by
    rw [NNReal.dist_eq]
    refine (C_gp_step n t k).trans_lt ?_
    calc (1 : ℝ) / 2 ^ n = (1 / 2) ^ n := by rw [one_div_pow]
      _ ≤ (1 / 2) ^ n₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      _ < δ := hn₀
  have := hδf _ (hgp _) _ (hgp _) hd
  rw [Real.dist_eq] at this
  exact this.le

lemma C_bound {g : ℝ≥0 → ℝ} (hg : Continuous g) (t : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ≤ t, |g s| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨|C| + 1, by positivity, fun s hs => ?_⟩
  have := hC s ⟨bot_le, hs⟩
  rw [Real.norm_eq_abs] at this
  linarith [le_abs_self C]

lemma C_tel (u : ℝ≥0 → ℝ) (n : ℕ) (t : ℝ≥0) :
    ∑ k ∈ Finset.range (gN n t), (u (gp n t (k + 1)) - u (gp n t k)) = u t - u 0 := by
  rw [Finset.sum_range_sub (fun k => u (gp n t k)), C_gp_gN, C_gp_zero]

lemma C_sum_abs_mono {u : ℝ≥0 → ℝ} (hu : Monotone u) (n : ℕ) (t : ℝ≥0) :
    ∑ k ∈ Finset.range (gN n t), |u (gp n t (k + 1)) - u (gp n t k)| = u t - u 0 := by
  rw [← C_tel u n t]
  refine Finset.sum_congr rfl fun k _ => abs_of_nonneg ?_
  exact sub_nonneg.2 (hu (C_gp_mono n t (Nat.le_succ k)))

lemma C_abs_sub_le (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  have h1 := abs_add_le x (-y)
  rwa [abs_neg, ← sub_eq_add_neg] at h1

lemma C_cross {g b D1 D2 : ℝ≥0 → ℝ} (hg : Continuous g) (hb : Continuous b)
    (hm1 : Monotone D1) (hm2 : Monotone D2) (t : ℝ≥0) :
    Tendsto (fun n => ∑ k ∈ Finset.range (gN n t), g (gp n t k) *
      (((D1 (gp n t (k + 1)) - D2 (gp n t (k + 1))) - (D1 (gp n t k) - D2 (gp n t k))) *
        (b (gp n t (k + 1)) - b (gp n t k)))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C, hC, hCg⟩ := C_bound hg t
  set X := (D1 t - D1 0) + (D2 t - D2 0) with hX
  have hX0 : 0 ≤ X := by
    have h1 : D1 0 ≤ D1 t := hm1 (by positivity)
    have h2 : D2 0 ≤ D2 t := hm2 (by positivity)
    linarith
  set δ := ε / (C * (X + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨n₀, hn₀⟩ := C_incr_small hb t δ hδ0
  refine ⟨n₀, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  calc |∑ k ∈ Finset.range (gN n t), g (gp n t k) *
      (((D1 (gp n t (k + 1)) - D2 (gp n t (k + 1))) - (D1 (gp n t k) - D2 (gp n t k))) *
        (b (gp n t (k + 1)) - b (gp n t k)))|
      ≤ ∑ k ∈ Finset.range (gN n t), |g (gp n t k) *
      (((D1 (gp n t (k + 1)) - D2 (gp n t (k + 1))) - (D1 (gp n t k) - D2 (gp n t k))) *
        (b (gp n t (k + 1)) - b (gp n t k)))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (gN n t), C * δ * (|D1 (gp n t (k + 1)) - D1 (gp n t k)| +
          |D2 (gp n t (k + 1)) - D2 (gp n t k)|) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul, abs_mul]
        have h1 : |g (gp n t k)| ≤ C := hCg _ (min_le_right _ _)
        have h2 : |((D1 (gp n t (k + 1)) - D2 (gp n t (k + 1))) - (D1 (gp n t k) - D2 (gp n t k)))|
            ≤ |D1 (gp n t (k + 1)) - D1 (gp n t k)| + |D2 (gp n t (k + 1)) - D2 (gp n t k)| := by
          rw [show ((D1 (gp n t (k + 1)) - D2 (gp n t (k + 1))) - (D1 (gp n t k) - D2 (gp n t k)))
            = (D1 (gp n t (k + 1)) - D1 (gp n t k)) - (D2 (gp n t (k + 1)) - D2 (gp n t k)) by ring]
          exact C_abs_sub_le _ _
        have h3 := hn₀ n hn k
        have := mul_le_mul h1 (mul_le_mul h2 h3 (abs_nonneg _) (by positivity))
          (by positivity) hC.le
        calc _ ≤ C * ((|D1 (gp n t (k + 1)) - D1 (gp n t k)| +
              |D2 (gp n t (k + 1)) - D2 (gp n t k)|) * δ) := this
          _ = _ := by ring
    _ = C * δ * X := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, C_sum_abs_mono hm1, C_sum_abs_mono hm2]
    _ < ε := by
        have hCδ : C * δ = ε / (X + 1) := by
          rw [hδ]; field_simp
        rw [hCδ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

lemma C_path {c : ℝ≥0 → ℝ} {F Ft Fx Fxx : ℝ≥0 → ℝ → ℝ} (hc : RegularCurve c)
    (hF : C12Above c F Ft Fx Fxx) {z a : ℝ≥0 → ℝ} (hz : Continuous z)
    (hzc : ∀ t, c t ≤ z t)
    (f0 f1 f2 : StieltjesFunction ℝ) (hf0c : Continuous f0) (hf0 : ∀ s : ℝ≥0, f0 s = s)
    (hf1 : Continuous f1) (hf2 : Continuous f2)
    (hdec : ∀ s : ℝ≥0, z s = z 0 + a s + f1 s - f2 s)
    (t : ℝ≥0) {φ : ℕ → ℕ} (hφ : StrictMono φ) {j w w1 : ℝ}
    (hS : Tendsto (fun i => ∑ k ∈ Finset.range (gN (φ i) t),
        Fx (gp (φ i) t k) (z (gp (φ i) t k)) *
          (a (gp (φ i) t (k + 1)) - a (gp (φ i) t k))) atTop (𝓝 j))
    (hW : Tendsto (fun i => ∑ k ∈ Finset.range (gN (φ i) t),
        Fxx (gp (φ i) t k) (z (gp (φ i) t k)) *
          (a (gp (φ i) t (k + 1)) - a (gp (φ i) t k)) ^ 2) atTop (𝓝 w))
    (hW1 : Tendsto (fun i => ∑ k ∈ Finset.range (gN (φ i) t),
        (1 : ℝ) * (a (gp (φ i) t (k + 1)) - a (gp (φ i) t k)) ^ 2) atTop (𝓝 w1)) :
    F t (z t) = F 0 (z 0) + (∫ s in Set.Ioc 0 (t : ℝ), Ft s.toNNReal (z s.toNNReal) ∂f0.measure)
      + j + ((∫ s in Set.Ioc 0 (t : ℝ), Fx s.toNNReal (z s.toNNReal) ∂f1.measure) -
        (∫ s in Set.Ioc 0 (t : ℝ), Fx s.toNNReal (z s.toNNReal) ∂f2.measure)) +
      (1 / 2 : ℝ) * w := by
  have hFtc := hF.2.1
  have hFxc := hF.2.2.1
  have hFxxc := hF.2.2.2.1
  have hcomp : ∀ {G : ℝ≥0 → ℝ → ℝ}, Continuous (fun p : ℝ≥0 × ℝ => G p.1 p.2) →
      Continuous (fun s => G s (z s)) := fun hG => hG.comp (continuous_id.prodMk hz)
  have hf1' : Continuous (fun s : ℝ≥0 => f1 s) := hf1.comp NNReal.continuous_coe
  have hf2' : Continuous (fun s : ℝ≥0 => f2 s) := hf2.comp NNReal.continuous_coe
  have hae : a = fun s => z s - z 0 - f1 s + f2 s := by
    funext s; have := hdec s; linarith
  have hac : Continuous a := by
    rw [hae]; exact ((hz.sub continuous_const).sub hf1').add hf2'
  have hbc : Continuous (fun s => 2 * a s + (f1 s - f2 s)) :=
    (continuous_const.mul hac).add (hf1'.sub hf2')
  have hm1 : Monotone (fun s : ℝ≥0 => f1 s) := fun x y h => f1.mono (by exact_mod_cast h)
  have hm2 : Monotone (fun s : ℝ≥0 => f2 s) := fun x y h => f2.mono (by exact_mod_cast h)

  obtain ⟨A, eA⟩ : ∃ A : ℕ → ℝ, A = fun n => ∑ k ∈ Finset.range (gN n t),
      Ft (gp n t k) (z (gp n t k)) * (f0 (gp n t (k + 1)) - f0 (gp n t k)) := ⟨_, rfl⟩
  obtain ⟨B1, eB1⟩ : ∃ B : ℕ → ℝ, B = fun n => ∑ k ∈ Finset.range (gN n t),
      Fx (gp n t k) (z (gp n t k)) * (f1 (gp n t (k + 1)) - f1 (gp n t k)) := ⟨_, rfl⟩
  obtain ⟨B2, eB2⟩ : ∃ B : ℕ → ℝ, B = fun n => ∑ k ∈ Finset.range (gN n t),
      Fx (gp n t k) (z (gp n t k)) * (f2 (gp n t (k + 1)) - f2 (gp n t k)) := ⟨_, rfl⟩
  obtain ⟨S, eS⟩ : ∃ S : ℕ → ℝ, S = fun n => ∑ k ∈ Finset.range (gN n t),
      Fx (gp n t k) (z (gp n t k)) * (a (gp n t (k + 1)) - a (gp n t k)) := ⟨_, rfl⟩
  obtain ⟨W, eW⟩ : ∃ W : ℕ → ℝ, W = fun n => ∑ k ∈ Finset.range (gN n t),
      Fxx (gp n t k) (z (gp n t k)) * (a (gp n t (k + 1)) - a (gp n t k)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨W1, eW1⟩ : ∃ W : ℕ → ℝ, W = fun n => ∑ k ∈ Finset.range (gN n t),
      (1 : ℝ) * (a (gp n t (k + 1)) - a (gp n t k)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨X, eX⟩ : ∃ X : ℕ → ℝ, X = fun n => ∑ k ∈ Finset.range (gN n t),
      Fxx (gp n t k) (z (gp n t k)) *
      (((f1 (gp n t (k + 1)) - f2 (gp n t (k + 1))) - (f1 (gp n t k) - f2 (gp n t k))) *
        ((2 * a (gp n t (k + 1)) + (f1 (gp n t (k + 1)) - f2 (gp n t (k + 1)))) -
          (2 * a (gp n t k) + (f1 (gp n t k) - f2 (gp n t k))))) := ⟨_, rfl⟩
  obtain ⟨X1, eX1⟩ : ∃ X : ℕ → ℝ, X = fun n => ∑ k ∈ Finset.range (gN n t),
      (fun _ => (1 : ℝ)) (gp n t k) *
      (((f1 (gp n t (k + 1)) - f2 (gp n t (k + 1))) - (f1 (gp n t k) - f2 (gp n t k))) *
        ((2 * a (gp n t (k + 1)) + (f1 (gp n t (k + 1)) - f2 (gp n t (k + 1)))) -
          (2 * a (gp n t k) + (f1 (gp n t k) - f2 (gp n t k))))) := ⟨_, rfl⟩
  obtain ⟨Q, eQ⟩ : ∃ Q : ℕ → ℝ, Q = fun n => ∑ k ∈ Finset.range (gN n t),
      (z (gp n t (k + 1)) - z (gp n t k)) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Er, eEr⟩ : ∃ E : ℕ → ℝ, E = fun n => ∑ k ∈ Finset.range (gN n t),
      (F (gp n t (k + 1)) (z (gp n t (k + 1))) - F (gp n t k) (z (gp n t k))
        - Ft (gp n t k) (z (gp n t k)) * ((gp n t (k + 1) : ℝ) - gp n t k)
        - Fx (gp n t k) (z (gp n t k)) * (z (gp n t (k + 1)) - z (gp n t k))
        - (1 / 2 : ℝ) * Fxx (gp n t k) (z (gp n t k)) *
            (z (gp n t (k + 1)) - z (gp n t k)) ^ 2) := ⟨_, rfl⟩
  have hd : ∀ n k, z (gp n t (k + 1)) - z (gp n t k) =
      (a (gp n t (k + 1)) - a (gp n t k)) + (f1 (gp n t (k + 1)) - f1 (gp n t k)) -
        (f2 (gp n t (k + 1)) - f2 (gp n t k)) := by
    intro n k
    have h1 := hdec (gp n t (k + 1))
    have h0 := hdec (gp n t k)
    linarith

  have hid : ∀ n, F t (z t) - F 0 (z 0) =
      A n + S n + (B1 n - B2 n) + 1 / 2 * W n + 1 / 2 * X n + Er n := by
    intro n
    have htel := C_tel (fun s => F s (z s)) n t
    rw [← htel, eA, eS, eB1, eB2, eW, eX, eEr]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hf0, hf0, hd n k]
    ring
  have hQ : ∀ n, Q n = W1 n + X1 n := by
    intro n
    rw [eQ, eW1, eX1]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hd n k]
    ring

  have hAl : Tendsto (fun i => A (φ i)) atTop
      (𝓝 (∫ s in Set.Ioc 0 (t : ℝ), Ft s.toNNReal (z s.toNNReal) ∂f0.measure)) := by
    rw [eA]; exact (tendsto_rs f0 hf0c (hcomp hFtc) t).comp hφ.tendsto_atTop
  have hB1l : Tendsto (fun i => B1 (φ i)) atTop
      (𝓝 (∫ s in Set.Ioc 0 (t : ℝ), Fx s.toNNReal (z s.toNNReal) ∂f1.measure)) := by
    rw [eB1]; exact (tendsto_rs f1 hf1 (hcomp hFxc) t).comp hφ.tendsto_atTop
  have hB2l : Tendsto (fun i => B2 (φ i)) atTop
      (𝓝 (∫ s in Set.Ioc 0 (t : ℝ), Fx s.toNNReal (z s.toNNReal) ∂f2.measure)) := by
    rw [eB2]; exact (tendsto_rs f2 hf2 (hcomp hFxc) t).comp hφ.tendsto_atTop
  have hSl : Tendsto (fun i => S (φ i)) atTop (𝓝 j) := by rw [eS]; exact hS
  have hWl : Tendsto (fun i => W (φ i)) atTop (𝓝 w) := by rw [eW]; exact hW
  have hW1l : Tendsto (fun i => W1 (φ i)) atTop (𝓝 w1) := by rw [eW1]; exact hW1
  have hXl : Tendsto (fun i => X (φ i)) atTop (𝓝 0) := by
    rw [eX]
    exact (C_cross (hcomp hFxxc) hbc hm1 hm2 t).comp hφ.tendsto_atTop
  have hX1l : Tendsto (fun i => X1 (φ i)) atTop (𝓝 0) := by
    rw [eX1]
    exact (C_cross (g := fun _ => (1 : ℝ)) continuous_const hbc hm1 hm2 t).comp
      hφ.tendsto_atTop
  have hQl : Tendsto (fun i => Q (φ i)) atTop (𝓝 (w1 + 0)) := by
    simp only [hQ]; exact hW1l.add hX1l
  have hErl : Tendsto (fun i => Er (φ i)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hQev : ∀ᶠ i in atTop, Q (φ i) ≤ w1 + 1 :=
      hQl.eventually (ge_mem_nhds (by linarith))
    obtain ⟨i₁, hi₁⟩ := eventually_atTop.1 hQev
    set η := ε / (2 * (|w1| + 2)) with hη
    have hη0 : 0 < η := by positivity
    obtain ⟨n₀, hn₀⟩ := taylor_sum_above hc hF hz hzc t η hη0
    refine ⟨max i₁ n₀, fun i hi => ?_⟩
    have hφi : n₀ ≤ φ i := le_trans (le_trans (le_max_right _ _) hi) (hφ.id_le i)
    have h1 := hn₀ (φ i) hφi
    have h2 := hi₁ i (le_trans (le_max_left _ _) hi)
    rw [eQ] at h2
    rw [Real.dist_eq, sub_zero, eEr]
    simp only at h2 ⊢
    have h3 : η * (1 + ∑ k ∈ Finset.range (gN (φ i) t),
        (z (gp (φ i) t (k + 1)) - z (gp (φ i) t k)) ^ 2) ≤ η * (|w1| + 2) :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self w1]) hη0.le
    have h4 : η * (|w1| + 2) = ε / 2 := by rw [hη]; field_simp
    linarith
  have hlim : Tendsto (fun i => A (φ i) + S (φ i) + (B1 (φ i) - B2 (φ i)) + 1 / 2 * W (φ i) +
      1 / 2 * X (φ i) + Er (φ i)) atTop
      (𝓝 ((∫ s in Set.Ioc 0 (t : ℝ), Ft s.toNNReal (z s.toNNReal) ∂f0.measure) + j +
        ((∫ s in Set.Ioc 0 (t : ℝ), Fx s.toNNReal (z s.toNNReal) ∂f1.measure) -
          (∫ s in Set.Ioc 0 (t : ℝ), Fx s.toNNReal (z s.toNNReal) ∂f2.measure)) +
        1 / 2 * w + 1 / 2 * 0 + 0)) :=
    ((((hAl.add hSl).add (hB1l.sub hB2l)).add (hWl.const_mul _)).add
      (hXl.const_mul _)).add hErl
  have hconst : Tendsto (fun i => A (φ i) + S (φ i) + (B1 (φ i) - B2 (φ i)) +
      1 / 2 * W (φ i) + 1 / 2 * X (φ i) + Er (φ i)) atTop (𝓝 (F t (z t) - F 0 (z 0))) := by
    simp only [← hid]; exact tendsto_const_nhds
  have := tendsto_nhds_unique hconst hlim
  linarith

lemma C_denseRange_rat : DenseRange (fun q : ℚ => Real.toNNReal q) := by
  have hs : Function.Surjective Real.toNNReal := fun x => ⟨x, Real.toNNReal_coe⟩
  exact hs.denseRange.comp Rat.denseRange_cast continuous_real_toNNReal

noncomputable def C_rmax (h : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := sSup (h '' Set.Icc 0 t)

lemma C_rmax_bdd {h : ℝ≥0 → ℝ} (hh : Continuous h) (t : ℝ≥0) : BddAbove (h '' Set.Icc 0 t) :=
  (isCompact_Icc.image hh).bddAbove

lemma C_le_rmax {h : ℝ≥0 → ℝ} (hh : Continuous h) {s t : ℝ≥0} (hst : s ≤ t) :
    h s ≤ C_rmax h t :=
  le_csSup (C_rmax_bdd hh t) ⟨s, ⟨bot_le, hst⟩, rfl⟩

lemma C_rmax_mono {h : ℝ≥0 → ℝ} (hh : Continuous h) : Monotone (C_rmax h) := fun s t hst =>
  csSup_le_csSup (C_rmax_bdd hh t) ((Set.nonempty_Icc.2 (bot_le : (0 : ℝ≥0) ≤ s)).image h)
    (Set.image_mono (Set.Icc_subset_Icc_right hst))

lemma C_rmax_le_add {h : ℝ≥0 → ℝ} (hh : Continuous h) {s s' : ℝ≥0} {ε : ℝ} (hε : 0 ≤ ε)
    (hloc : ∀ x, s ≤ x → x ≤ s' → h x ≤ h s + ε) : C_rmax h s' ≤ C_rmax h s + ε := by
  apply csSup_le ((Set.nonempty_Icc.2 (bot_le : (0 : ℝ≥0) ≤ s')).image h)
  rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
  rcases le_total x s with hxs | hxs
  · have := C_le_rmax hh hxs; linarith
  · have h1 := hloc x hxs hx
    have h2 := C_le_rmax hh (le_refl s)
    linarith

lemma C_rmax_cont {h : ℝ≥0 → ℝ} (hh : Continuous h) : Continuous (C_rmax h) := by
  rw [Metric.continuous_iff]
  intro b ε hε
  have huc := (isCompact_Icc (a := (0 : ℝ≥0)) (b := b + 1)).uniformContinuousOn_of_continuous
    hh.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδh⟩ := huc (ε / 2) (by positivity)
  refine ⟨min δ 1, lt_min hδ one_pos, fun a hab => ?_⟩
  have key : ∀ s s' : ℝ≥0, s ≤ s' → dist s s' < min δ 1 → s' ≤ b + 1 →
      C_rmax h s' ≤ C_rmax h s + ε / 2 := by
    intro s s' hss hd hs'
    apply C_rmax_le_add hh (by positivity)
    intro x hsx hxs'
    have hxin : x ∈ Set.Icc 0 (b + 1) := ⟨bot_le, hxs'.trans hs'⟩
    have hsin : s ∈ Set.Icc 0 (b + 1) := ⟨bot_le, hss.trans hs'⟩
    have hdx : dist x s < δ := by
      rw [NNReal.dist_eq] at hd ⊢
      have e1 : (s : ℝ) ≤ x := by exact_mod_cast hsx
      have e2 : (x : ℝ) ≤ s' := by exact_mod_cast hxs'
      have e3 := (abs_lt.1 hd).1
      have e4 := min_le_left δ 1
      rw [abs_lt]; constructor <;> linarith
    have := hδh x hxin s hsin hdx
    rw [Real.dist_eq] at this
    linarith [le_abs_self (h x - h s)]
  rw [Real.dist_eq, abs_lt]
  rcases le_total a b with hab' | hab'
  · have h1 := key a b hab' hab (le_add_of_nonneg_right zero_le_one)
    have h2 := C_rmax_mono hh hab'
    constructor <;> linarith
  · have hab1 : a ≤ b + 1 := by
      have e := hab
      rw [NNReal.dist_eq] at e
      have e3 := (abs_lt.1 e).2
      have e4 := min_le_right δ 1
      have : (a : ℝ) ≤ (b : ℝ) + 1 := by linarith
      exact_mod_cast this
    have h1 := key b a hab' (by rwa [dist_comm]) hab1
    have h2 := C_rmax_mono hh hab'
    constructor <;> linarith

end CAux

open CAux

section CDI

variable {Ω : Type*} [MeasurableSpace Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
  {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}

theorem ito_above_curve_pf
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {Z N : ℝ≥0 → Ω → ℝ} {R U₁ U₂ : IncreasingClock Ω}
    (hZc : ∀ ω, Continuous (fun t => Z t ω)) (hZa : Adapted ℱ Z)
    (hNR : HasBracket P ℱ N R) (hU₁ : Adapted ℱ U₁.value) (hU₂ : Adapted ℱ U₂.value)
    (hdec : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω + N t ω + U₁.value t ω - U₂.value t ω)
    {F Ft Fx Fxx : ℝ≥0 → ℝ → ℝ}
    (hF : ∀ᵐ ω ∂P, ∃ c : ℝ≥0 → ℝ, RegularCurve c ∧ C12Above c F Ft Fx Fxx ∧
      ∀ t, c t ≤ Z t ω) :
    ∃ J : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous (fun t => J t ω)) ∧
      IsStochInt P ℱ N R (fun s ω => Fx s (Z s ω)) J ∧
      ∀ᵐ ω ∂P, ∀ t, F t (Z t ω) = F 0 (Z 0 ω) +
        clockIntegral (timeClock Ω) (fun s w => Ft s (Z s w)) t ω + J t ω +
        (clockIntegral U₁ (fun s w => Fx s (Z s w)) t ω -
          clockIntegral U₂ (fun s w => Fx s (Z s w)) t ω) +
        (1 / 2 : ℝ) * clockIntegral R (fun s w => Fxx s (Z s w)) t ω := by
  obtain ⟨ω₀, c₀, -, hF₀, -⟩ := hF.exists
  have hFc := hF₀.1
  have hFtc := hF₀.2.1
  have hFxc := hF₀.2.2.1
  have hFxxc := hF₀.2.2.2.1
  have hcomp : ∀ {G : ℝ≥0 → ℝ → ℝ}, Continuous (fun p : ℝ≥0 × ℝ => G p.1 p.2) →
      ∀ ω, Continuous (fun s => G s (Z s ω)) :=
    fun hG ω => hG.comp (continuous_id.prodMk (hZc ω))
  have hadap : ∀ {G : ℝ≥0 → ℝ → ℝ}, Continuous (fun p : ℝ≥0 × ℝ => G p.1 p.2) →
      Adapted ℱ (fun s ω => G s (Z s ω)) :=
    fun hG s => (hG.comp (Continuous.prodMk_right s)).measurable.comp (hZa s)
  obtain ⟨J, hJc, hJ, hJlim⟩ := exists_isStochInt_cont hcomplete hNR (hcomp hFxc) (hadap hFxc)
  refine ⟨J, hJc, hJ, ?_⟩
  have key : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, F t (Z t ω) = F 0 (Z 0 ω) +
        clockIntegral (timeClock Ω) (fun s w => Ft s (Z s w)) t ω + J t ω +
        (clockIntegral U₁ (fun s w => Fx s (Z s w)) t ω -
          clockIntegral U₂ (fun s w => Fx s (Z s w)) t ω) +
        (1 / 2 : ℝ) * clockIntegral R (fun s w => Fxx s (Z s w)) t ω := by
    intro t
    obtain ⟨φ1, hφ1, h1⟩ := (hJlim t).exists_seq_tendsto_ae
    obtain ⟨φ2, hφ2, h2⟩ := ((tendstoInMeasure_wsum hcomplete hNR (hcomp hFxxc) (hadap hFxxc)
      t).comp hφ1.tendsto_atTop).exists_seq_tendsto_ae
    obtain ⟨φ3, hφ3, h3⟩ := (((tendstoInMeasure_wsum hcomplete hNR (g := fun _ _ => (1 : ℝ))
      (fun _ => continuous_const) (fun _ => measurable_const) t).comp
        hφ1.tendsto_atTop).comp hφ2.tendsto_atTop).exists_seq_tendsto_ae
    filter_upwards [hdec, hF, h1, h2, h3] with ω hdω hFω h1ω h2ω h3ω
    obtain ⟨c, hc, hFc', hzc⟩ := hFω
    have hφ : StrictMono (φ1 ∘ φ2 ∘ φ3) := hφ1.comp (hφ2.comp hφ3)
    exact C_path (z := fun s => Z s ω) (a := fun s => N s ω) hc hFc' (hZc ω) hzc
      ((timeClock Ω).path ω) (U₁.path ω) (U₂.path ω) ((timeClock Ω).continuous ω)
      (fun s => max_eq_left s.2) (U₁.continuous ω) (U₂.continuous ω) (fun s => hdω s) t hφ
      (h1ω.comp (hφ2.comp hφ3).tendsto_atTop) (h2ω.comp hφ3.tendsto_atTop) h3ω
  have hall := ae_all_iff.2 fun q : ℚ => key (Real.toNNReal q)
  filter_upwards [hall] with ω hω
  have hci : ∀ (K : IncreasingClock Ω) {G : ℝ≥0 → ℝ → ℝ},
      Continuous (fun p : ℝ≥0 × ℝ => G p.1 p.2) →
      Continuous (fun t => clockIntegral K (fun s w => G s (Z s w)) t ω) := by
    intro K G hG
    exact continuous_clockIntegral (fun t => integrableOn_of_bound (K := K)
      (H := fun s w => G s (Z s w)) (B := fun s w => |G s (Z s w)|)
      ((hcomp hG ω).comp continuous_real_toNNReal).measurable
      (continuous_abs.comp (hcomp hG ω)) (fun s => le_rfl) t)
  have hL : Continuous (fun t => F t (Z t ω)) := hcomp hFc ω
  have hR : Continuous (fun t => F 0 (Z 0 ω) +
        clockIntegral (timeClock Ω) (fun s w => Ft s (Z s w)) t ω + J t ω +
        (clockIntegral U₁ (fun s w => Fx s (Z s w)) t ω -
          clockIntegral U₂ (fun s w => Fx s (Z s w)) t ω) +
        (1 / 2 : ℝ) * clockIntegral R (fun s w => Fxx s (Z s w)) t ω) :=
    (((continuous_const.add (hci _ hFtc)).add (hJc ω)).add
      ((hci _ hFxc).sub (hci _ hFxc))).add (continuous_const.mul (hci _ hFxxc))
  have heq := C_denseRange_rat.equalizer hL hR (funext fun q => hω q)
  exact fun t => congrFun heq t

theorem ito_time_indep_pf
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {Z N : ℝ≥0 → Ω → ℝ} {R U₁ U₂ : IncreasingClock Ω}
    (hZc : ∀ ω, Continuous (fun t => Z t ω)) (hZa : Adapted ℱ Z)
    (hNR : HasBracket P ℱ N R) (hU₁ : Adapted ℱ U₁.value) (hU₂ : Adapted ℱ U₂.value)
    (hdec : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω + N t ω + U₁.value t ω - U₂.value t ω)
    {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hf'' : Continuous f'') :
    ∃ J : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous (fun t => J t ω)) ∧
      IsStochInt P ℱ N R (fun s ω => f' (Z s ω)) J ∧
      ∀ᵐ ω ∂P, ∀ t, f (Z t ω) = f (Z 0 ω) + J t ω +
        (clockIntegral U₁ (fun s w => f' (Z s w)) t ω -
          clockIntegral U₂ (fun s w => f' (Z s w)) t ω) +
        (1 / 2 : ℝ) * clockIntegral R (fun s w => f'' (Z s w)) t ω := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hf'c : Continuous f' := continuous_iff_continuousAt.2 fun x => (hf' x).continuousAt
  have hC : ∀ c : ℝ≥0 → ℝ, C12Above c (fun _ x => f x) (fun _ _ => 0) (fun _ x => f' x)
      (fun _ x => f'' x) := fun c =>
    ⟨hfc.comp continuous_snd, continuous_const, hf'c.comp continuous_snd,
      hf''.comp continuous_snd, fun _ _ _ => hasDerivWithinAt_const _ _ _,
      fun _ x _ => hf x, fun _ x _ => hf' x⟩
  have hreg : ∀ ω, ∃ c : ℝ≥0 → ℝ, RegularCurve c ∧ ∀ t, c t ≤ Z t ω := by
    intro ω
    have hh : Continuous (fun s => -Z s ω) := (hZc ω).neg
    refine ⟨fun t => -C_rmax (fun s => -Z s ω) t, ⟨(C_rmax_cont hh).neg, fun T => ?_⟩,
      fun t => ?_⟩
    · have hm := C_rmax_mono hh
      have hbv : BoundedVariationOn (C_rmax (fun s => -Z s ω)) (Set.Icc 0 T) :=
        (hm.monotoneOn _).boundedVariationOn
          (C := |C_rmax (fun s => -Z s ω) 0| + |C_rmax (fun s => -Z s ω) T|)
          (fun x hx => by
            have h1 := hm hx.1
            have h2 := hm hx.2
            rw [abs_le]
            constructor
            · linarith [neg_abs_le (C_rmax (fun s => -Z s ω) 0),
                abs_nonneg (C_rmax (fun s => -Z s ω) T)]
            · linarith [le_abs_self (C_rmax (fun s => -Z s ω) T),
                abs_nonneg (C_rmax (fun s => -Z s ω) 0)])
      exact LipschitzWith.id.neg.comp_boundedVariationOn hbv
    · have := C_le_rmax hh (le_refl t)
      show -C_rmax (fun s => -Z s ω) t ≤ Z t ω
      linarith
  obtain ⟨J, hJc, hJ, hJeq⟩ := ito_above_curve_pf (F := fun _ x => f x) (Ft := fun _ _ => 0)
    (Fx := fun _ x => f' x) (Fxx := fun _ x => f'' x) hcomplete hZc hZa hNR hU₁ hU₂ hdec
    (Filter.Eventually.of_forall fun ω => by
      obtain ⟨c, hc, hcz⟩ := hreg ω
      exact ⟨c, hc, hC c, hcz⟩)
  refine ⟨J, hJc, hJ, ?_⟩
  have h0 : ∀ t ω, clockIntegral (timeClock Ω) (fun _ _ => (0 : ℝ)) t ω = 0 := by
    intro t ω; simp [clockIntegral]
  filter_upwards [hJeq] with ω hω t
  have := hω t
  simp only [h0, add_zero] at this
  exact this

end CDI

end PeskirShiryaev.LocalTime.LT

end

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    (hcomplete : ∀ N : Set Ω, MeasurableSet N → P N = 0 → MeasurableSet[ℱ 0] N)
    {Z N : ℝ≥0 → Ω → ℝ} {R U₁ U₂ : IncreasingClock Ω}
    (hZc : ∀ ω, Continuous (fun t => Z t ω)) (hZa : Adapted ℱ Z)
    (hNR : HasBracket P ℱ N R) (hU₁ : Adapted ℱ U₁.value) (hU₂ : Adapted ℱ U₂.value)
    (hdec : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z 0 ω + N t ω + U₁.value t ω - U₂.value t ω)
    {F Ft Fx Fxx : ℝ≥0 → ℝ → ℝ}
    (hF : ∀ᵐ ω ∂P, ∃ c : ℝ≥0 → ℝ, RegularCurve c ∧ C12Above c F Ft Fx Fxx ∧
      ∀ t, c t ≤ Z t ω) :
    ∃ J : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous (fun t => J t ω)) ∧
      IsStochInt P ℱ N R (fun s ω => Fx s (Z s ω)) J ∧
      ∀ᵐ ω ∂P, ∀ t, F t (Z t ω) = F 0 (Z 0 ω) +
        clockIntegral (timeClock Ω) (fun s w => Ft s (Z s w)) t ω + J t ω +
        (clockIntegral U₁ (fun s w => Fx s (Z s w)) t ω -
          clockIntegral U₂ (fun s w => Fx s (Z s w)) t ω) +
        (1 / 2 : ℝ) * clockIntegral R (fun s w => Fxx s (Z s w)) t ω :=
  PeskirShiryaev.LocalTime.LT.ito_above_curve_pf hcomplete hZc hZa hNR hU₁ hU₂ hdec hF
