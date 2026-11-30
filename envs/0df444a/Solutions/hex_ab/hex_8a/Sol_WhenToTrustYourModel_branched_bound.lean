-- Prove2me | solution 1 for WhenToTrustYourModel.branched_bound
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:03:37.838896+00:00
-- url     : https://prove2.me/submissions/a8d5cc54-6bf6-4a0f-a7b3-6c7fb51c2414

import Mathlib
import Definitions.hex_41.hex_38.Def_WhenToTrustYourModel_Basic

open Finset

namespace WhenToTrustYourModel

theorem _root_.solution {S A : Type*} [Fintype S] [Fintype A]
    (γ : ℝ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (r : S → A → ℝ) (rmax : ℝ) (hr : ∀ s a, |r s a| ≤ rmax)
    (ρ₀ : S → ℝ) (hρ₀ : IsDist ρ₀) (k : ℕ)
    (π πD : S → A → ℝ) (hπ : IsPolicy π) (hπD : IsPolicy πD)
    (P Phat : S → A → S → ℝ) (hP : IsDynamics P) (hPhat : IsDynamics Phat)
    (εm επ : ℝ)
    (hm : ∀ t, expectedTV (stateDist ρ₀ (fun _ => πD) (fun _ => P) t) πD P Phat ≤ εm)
    (hdiv : ∀ s, tvDist (πD s) (π s) ≤ επ) :
    branchedReturn γ r ρ₀ k π Phat πD P
        - 2 * rmax * (γ ^ (k + 1) * επ / (1 - γ) ^ 2 + (γ ^ k + 2) / (1 - γ) * επ
          + k / (1 - γ) * (εm + 2 * επ)) ≤
      policyReturn γ r ρ₀ π P := by
  classical
  have stateDist_isDist (ρ0 : S → ℝ) (hρ0 : IsDist ρ0) (π : ℕ → S → A → ℝ) (hπ : ∀ t, IsPolicy (π t))
      (P : ℕ → S → A → S → ℝ) (hP : ∀ t, IsDynamics (P t)) (t : ℕ) :
      IsDist (stateDist ρ0 π P t) := by
    induction t with
    | zero => exact hρ0
    | succ t ih =>
      refine ⟨fun s' => ?_, ?_⟩
      · change 0 ≤ ∑ s, stateDist ρ0 π P t s * ∑ a, π t s a * P t s a s'
        exact sum_nonneg fun s _ => mul_nonneg (ih.1 s)
          (sum_nonneg fun a _ => mul_nonneg ((hπ t s).1 a) ((hP t s a).1 s'))
      · change ∑ s', (∑ s, stateDist ρ0 π P t s * ∑ a, π t s a * P t s a s') = 1
        simp_rw [mul_sum]
        rw [sum_comm]
        calc ∑ s, ∑ s', ∑ a, stateDist ρ0 π P t s * (π t s a * P t s a s')
            = ∑ s, stateDist ρ0 π P t s * ∑ a, π t s a * ∑ s', P t s a s' := by
              refine sum_congr rfl fun s _ => ?_
              rw [sum_comm, mul_sum]
              refine sum_congr rfl fun a _ => ?_
              rw [mul_sum, mul_sum]
          _ = 1 := by
              simp_rw [fun s a => (hP t s a).2, mul_one, fun s => (hπ t s).2, mul_one]
              exact ih.2
  have l1_step (dA dB : S → ℝ) (hdA : ∀ s, 0 ≤ dA s) (π1 π2 : S → A → ℝ)
      (hπ1 : ∀ s a, 0 ≤ π1 s a) (hπ2 : IsPolicy π2) (P1 P2 : S → A → S → ℝ)
      (hP2 : IsDynamics P2) :
      ∑ s', |∑ s, dA s * ∑ a, π1 s a * P1 s a s' - ∑ s, dB s * ∑ a, π2 s a * P2 s a s'| ≤
        ∑ s, |dA s - dB s| + ∑ s, dA s * (∑ a, π1 s a * ∑ s', |P1 s a s' - P2 s a s'|) +
          ∑ s, dA s * ∑ a, |π1 s a - π2 s a| := by
    have hpt : ∀ s', |∑ s, dA s * ∑ a, π1 s a * P1 s a s' - ∑ s, dB s * ∑ a, π2 s a * P2 s a s'|
        ≤ ∑ s, ∑ a, (|dA s - dB s| * π2 s a * P2 s a s' +
            dA s * π1 s a * |P1 s a s' - P2 s a s'| + dA s * |π1 s a - π2 s a| * P2 s a s') := by
      intro s'
      have heq : ∑ s, dA s * ∑ a, π1 s a * P1 s a s' - ∑ s, dB s * ∑ a, π2 s a * P2 s a s' =
          ∑ s, ∑ a, ((dA s - dB s) * π2 s a * P2 s a s' +
            dA s * π1 s a * (P1 s a s' - P2 s a s') + dA s * (π1 s a - π2 s a) * P2 s a s') := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun s _ => ?_
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun a _ => by ring
      rw [heq]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
      have h1 := (hπ2 s).1 a
      have h2 := (hP2 s a).1 s'
      have h3 := hdA s
      have h4 := hπ1 s a
      refine (abs_add_le _ _).trans ?_
      refine add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_
      · rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
      · rw [abs_mul, abs_mul, abs_of_nonneg h3, abs_of_nonneg h4]
      · rw [abs_mul, abs_mul, abs_of_nonneg h3, abs_of_nonneg h2]
    refine (sum_le_sum fun s' _ => hpt s').trans (le_of_eq ?_)
    rw [← sum_add_distrib, ← sum_add_distrib, sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_comm]
    conv_rhs => rw [← mul_one |dA s - dB s|, ← (hπ2 s).2, mul_sum, mul_sum, mul_sum,
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, (hP2 s a).2]
    ring
  have jointRow (p₁ p₂ : S → ℝ) (hp₁ : IsDist p₁) (q₁ q₂ : S → A → ℝ) (hq₂ : IsPolicy q₂) : ∀ x, ∑ y, |p₁ x * q₁ x y - p₂ x * q₂ x y| ≤
        |p₁ x - p₂ x| + p₁ x * ∑ y, |q₁ x y - q₂ x y| := by
      intro x
      have h1 : ∀ y, |p₁ x * q₁ x y - p₂ x * q₂ x y| ≤
          |p₁ x - p₂ x| * q₂ x y + p₁ x * |q₁ x y - q₂ x y| := by
        intro y
        have e : p₁ x * q₁ x y - p₂ x * q₂ x y = (p₁ x - p₂ x) * q₂ x y + p₁ x * (q₁ x y - q₂ x y) := by ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg ((hq₂ x).1 y), abs_of_nonneg (hp₁.1 x)]
      refine (Finset.sum_le_sum (fun y _ => h1 y)).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (hq₂ x).2, mul_one]
  obtain ⟨s0, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := univ) (f := ρ₀)
    (by rw [hρ₀.2]; norm_num)
  have compare (p q : ℕ → S → A → ℝ) (P Q : ℕ → S → A → S → ℝ)
      (hp : ∀ t, IsPolicy (p t)) (hq : ∀ t, IsPolicy (q t))
      (hP : ∀ t, IsDynamics (P t)) (hQ : ∀ t, IsDynamics (Q t))
      (m e u : ℕ → ℝ)
      (hm : ∀ t, expectedTV (stateDist ρ₀ p P t) (p t) (P t) (Q t) ≤ m t)
      (he : ∀ t s, tvDist (p t s) (q t s) ≤ e t)
      (hu : 0 ≤ u 0) (hs : ∀ t, u t + m t + e t ≤ u (t+1))
      (v : ℕ → ℝ) (hv : ∀ t, u t + e t ≤ v t)
      (B : ℝ) (major : HasSum (fun t => γ^t * (2*rmax*v t)) B) :
      |discReturn γ r ρ₀ p P - discReturn γ r ρ₀ q Q| ≤ B := by
    let d := stateDist ρ₀ p P
    let f := stateDist ρ₀ q Q
    have hd := stateDist_isDist ρ₀ hρ₀ p hp P hP
    have hf := stateDist_isDist ρ₀ hρ₀ q hq Q hQ
    obtain ⟨a0, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := univ) (f := p 0 s0)
      (by rw [(hp 0 s0).2]; norm_num)
    have hr0 := (abs_nonneg _).trans (hr s0 a0)
    have pol (t) : ∑ s, d t s * ∑ a, |p t s a - q t s a| ≤ 2 * e t := by
      calc _ ≤ ∑ s, d t s * (2 * e t) := by
                 refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ ((hd t).1 s)
                 have := he t s
                 unfold tvDist at this
                 linarith
           _ = _ := by rw [← sum_mul, (hd t).2, one_mul]
    have mg (t : ℕ) : ∑ s, |d t s - f t s| ≤ 2 * u t := by
      induction t with
      | zero => simpa [d, f, stateDist, chainDist] using (show 0 ≤ 2*u 0 by linarith)
      | succ t ih =>
        apply (l1_step (d t) (f t) (hd t).1 (p t) (q t) (fun s => (hp t s).1)
          (hq t) (P t) (Q t) (hQ t)).trans
        have eqm : ∑ s, d t s * (∑ a, p t s a * ∑ x, |P t s a x - Q t s a x|) =
            2 * expectedTV (d t) (p t) (P t) (Q t) := by
          simp only [expectedTV, tvDist, mul_sum]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
        rw [eqm]
        have ht : expectedTV (d t) (p t) (P t) (Q t) ≤ m t := hm t
        linarith [pol t, hs t]
    have gap (t) : |expReward r ρ₀ p P t - expReward r ρ₀ q Q t| ≤ 2*rmax*(u t + e t) := by
      change |(∑ s, ∑ a, d t s * p t s a * r s a) - ∑ s, ∑ a, f t s * q t s a * r s a| ≤ _
      simp_rw [← sum_sub_distrib, ← sub_mul]
      apply (abs_sum_le_sum_abs _ _).trans
      calc _ ≤ ∑ s, (∑ a, |d t s * p t s a - f t s * q t s a|) * rmax := by
                  refine sum_le_sum fun s _ => (abs_sum_le_sum_abs _ _).trans ?_
                  rw [sum_mul]
                  exact sum_le_sum fun a _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hr s a) (abs_nonneg _)
           _ ≤ ∑ s, (|d t s - f t s| + d t s * ∑ a, |p t s a - q t s a|) * rmax :=
                  sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (jointRow _ _ (hd t) _ _ (hq t) s) hr0
           _ ≤ _ := by
                  rw [← sum_mul, sum_add_distrib]
                  have hb := mul_le_mul_of_nonneg_right (add_le_add (mg t) (pol t)) hr0
                  linarith
    have summ (v : ℕ → S → A → ℝ) (W : ℕ → S → A → S → ℝ)
        (hv : ∀ t, IsPolicy (v t)) (hW : ∀ t, IsDynamics (W t)) :
        Summable (fun t => γ^t * expReward r ρ₀ v W t) := by
      refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ₀.le hγ₁).mul_right rmax) fun t => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀.le t)]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hγ₀.le t)
      let b := stateDist ρ₀ v W t
      have hb : IsDist b := stateDist_isDist ρ₀ hρ₀ v hv W hW t
      change |∑ s, ∑ a, b s * v t s a * r s a| ≤ _
      apply (abs_sum_le_sum_abs _ _).trans
      calc _ ≤ ∑ s, ∑ a, b s * v t s a * rmax := by
                 refine sum_le_sum fun s _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
                 rw [abs_mul, abs_of_nonneg (mul_nonneg (hb.1 s) ((hv t s).1 a))]
                 exact mul_le_mul_of_nonneg_left (hr s a) (mul_nonneg (hb.1 s) ((hv t s).1 a))
           _ = _ := by simp_rw [← sum_mul, ← mul_sum, fun s => (hv t s).2, mul_one]; rw [hb.2, one_mul]
    have h₁ := summ p P hp hP
    have h₂ := summ q Q hq hQ
    unfold discReturn
    rw [← h₁.tsum_sub h₂, ← Real.norm_eq_abs, ← major.tsum_eq]
    apply (norm_tsum_le_tsum_norm (h₁.sub h₂).norm).trans
    apply Summable.tsum_le_tsum _ (h₁.sub h₂).norm major.summable
    intro t
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hγ₀.le t)]
    exact mul_le_mul_of_nonneg_left ((gap t).trans (mul_le_mul_of_nonneg_left (hv t) (by positivity))) (pow_nonneg hγ₀.le t)
  have gn : ‖γ‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hγ₀] using hγ₁
  have geo := hasSum_geometric_of_lt_one hγ₀.le hγ₁
  have moment := hasSum_coe_mul_geometric_of_norm_lt_one gn
  have branch (π₁pre π₂pre π₁post π₂post : S → A → ℝ)
    (hπ₁pre : IsPolicy π₁pre) (hπ₂pre : IsPolicy π₂pre)
    (hπ₁post : IsPolicy π₁post) (hπ₂post : IsPolicy π₂post)
    (P₁pre P₂pre P₁post P₂post : S → A → S → ℝ)
    (hP₁pre : IsDynamics P₁pre) (hP₂pre : IsDynamics P₂pre)
    (hP₁post : IsDynamics P₁post) (hP₂post : IsDynamics P₂post)
    (εmpre εmpost επpre επpost : ℝ)
    (hmpre : ∀ t, k ≤ t →
      expectedTV (stateDist ρ₀ (phase k π₁post π₁pre) (phase k P₁post P₁pre) t)
        π₁pre P₁pre P₂pre ≤ εmpre)
    (hmpost : ∀ t, t < k →
      expectedTV (stateDist ρ₀ (phase k π₁post π₁pre) (phase k P₁post P₁pre) t)
        π₁post P₁post P₂post ≤ εmpost)
    (hπpre : ∀ s, tvDist (π₁pre s) (π₂pre s) ≤ επpre)
    (hπpost : ∀ s, tvDist (π₁post s) (π₂post s) ≤ επpost) :
    |branchedReturn γ r ρ₀ k π₁post P₁post π₁pre P₁pre -
        branchedReturn γ r ρ₀ k π₂post P₂post π₂pre P₂pre| ≤
      2 * rmax * (γ ^ (k + 1) / (1 - γ) ^ 2 * (εmpre + επpre) + k / (1 - γ) * (εmpost + επpost)
        + γ ^ k / (1 - γ) * επpre + 1 / (1 - γ) * επpost) := by
    let C := εmpost + επpost
    let D := εmpre + επpre
    let U (t : ℕ) : ℝ := (min t k : ℕ)*C + ((t-k : ℕ) : ℝ)*D
    let V (t : ℕ) : ℝ := (k:ℝ)*C + επpost + (if t < k then 0 else ((t-k : ℕ):ℝ)*D + επpre)
    have ep0 : 0 ≤ επpost := by
      apply le_trans _ (hπpost s0)
      unfold tvDist
      positivity
    have cn (hk : 0 < k) : 0 ≤ C := by
      have hm := hmpost 0 hk
      have hz : 0 ≤ expectedTV ρ₀ π₁post P₁post P₂post := by
        unfold expectedTV tvDist
        exact sum_nonneg fun s _ => mul_nonneg (hρ₀.1 s) (sum_nonneg fun a _ =>
          mul_nonneg ((hπ₁post s).1 a) (by positivity))
      change expectedTV ρ₀ π₁post P₁post P₂post ≤ εmpost at hm
      exact add_nonneg (hz.trans hm) ep0
    apply compare (phase k π₁post π₁pre) (phase k π₂post π₂pre)
      (phase k P₁post P₁pre) (phase k P₂post P₂pre)
      (by intro t; unfold phase; split <;> assumption) (by intro t; unfold phase; split <;> assumption)
      (by intro t; unfold phase; split <;> assumption) (by intro t; unfold phase; split <;> assumption)
      (phase k εmpost εmpre) (phase k επpost επpre) U
      (by intro t; by_cases h : t < k
          · simpa [phase,h] using hmpost t h
          · simpa [phase,h] using hmpre t (by omega))
      (by intro t s; by_cases h : t < k <;> simp [phase, h, hπpost, hπpre])
      (by simp [U])
      (by
        intro t
        by_cases h : t < k
        · simp only [U, phase, h, if_true, if_false, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero, min_eq_left (by omega : t ≤ k), min_eq_left (by omega : t+1 ≤ k),
            Nat.sub_eq_zero_of_le (by omega : t ≤ k), Nat.sub_eq_zero_of_le (by omega : t+1 ≤ k), C]
          <;> linarith
        · have he : t+1-k = t-k+1 := by omega
          simp only [U, phase, h, if_true, if_false, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero, min_eq_right (by omega : k ≤ t), min_eq_right (by omega : k ≤ t+1), he, D]
          <;> linarith)
      V (by
        intro t
        by_cases h : t < k
        · simp only [U, V, phase, h, if_true, if_false, Nat.cast_zero, zero_mul, add_zero, add_le_add_iff_right, min_eq_left h.le, Nat.sub_eq_zero_of_le h.le]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.le) (cn (by omega))
        · simp only [U, V, phase, h, if_true, if_false, Nat.cast_zero, zero_mul, add_zero, add_le_add_iff_right, min_eq_right (by omega : k ≤ t)]
          <;> linarith)
    let tail (t : ℕ) : ℝ := if t < k then 0 else γ^t * (((t-k : ℕ):ℝ)*D + επpre)
    have shift : HasSum tail (γ^k * ((γ/(1-γ)^2)*D + (1-γ)⁻¹*επpre)) := by
      have h := ((moment.mul_right D).add (geo.mul_right επpre)).mul_left (γ^k)
      have h' : HasSum (fun n => tail (n+k)) (γ^k * ((γ/(1-γ)^2)*D + (1-γ)⁻¹*επpre)) := by
        apply h.congr_fun
        intro n
        simp [tail, pow_add] <;> ring
      have z := (hasSum_nat_add_iff k).mp h'
      simpa [show ∑ i ∈ range k, tail i = 0 from sum_eq_zero fun i hi => by simp [tail, mem_range.mp hi]] using z
    have h := ((geo.mul_right ((k:ℝ)*C + επpost)).add shift).mul_left (2*rmax)
    rw [show 2*rmax*(γ^(k+1)/(1-γ)^2*(εmpre+επpre) + k/(1-γ)*(εmpost+επpost) +
      γ^k/(1-γ)*επpre + 1/(1-γ)*επpost) =
      2*rmax*((1-γ)⁻¹*((k:ℝ)*C+επpost) + γ^k*((γ/(1-γ)^2)*D + (1-γ)⁻¹*επpre)) by
        dsimp [C,D]; rw [pow_succ]; ring]
    apply h.congr_fun
    intro t
    by_cases ht : t < k <;> simp [V, tail, ht] <;> ring
  have samePol (x : S → A → ℝ) : phase k x x = fun _ => x := by funext t; simp [phase]
  have sameDyn (x : S → A → S → ℝ) : phase k x x = fun _ => x := by funext t; simp [phase]
  have sameM (d : S → ℝ) (p : S → A → ℝ) (Q : S → A → S → ℝ) :
      expectedTV d p Q Q = 0 := by simp [expectedTV,tvDist]
  have sameP (p : S → A → ℝ) (s : S) : tvDist (p s) (p s) = 0 := by simp [tvDist]
  have rev (s : S) : tvDist (π s) (πD s) ≤ επ := by simpa only [tvDist, abs_sub_comm] using hdiv s
  have h₁ := branch π πD π πD hπ hπD hπ hπD P P P P hP hP hP hP
    0 0 επ επ (by intros; simp [sameM]) (by intros; simp [sameM]) rev rev
  have h₂ := branch πD πD πD π hπD hπD hπD hπ P P P Phat hP hP hP hPhat
    0 εm 0 επ (by intros; simp [sameM]) (by intro t ht; simpa only [samePol,sameDyn] using hm t)
    (by intro s; simp [sameP]) hdiv
  simp only [branchedReturn, samePol, sameDyn, zero_add, add_zero, mul_zero] at h₁ h₂
  unfold policyReturn branchedReturn
  have H := add_le_add (abs_le.mp h₁).1 (abs_le.mp h₂).1
  simp only [div_eq_mul_inv] at H ⊢
  linarith only [H]

end WhenToTrustYourModel
