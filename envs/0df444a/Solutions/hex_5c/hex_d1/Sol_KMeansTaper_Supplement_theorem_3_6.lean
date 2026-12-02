-- Prove2me | solution 1 for KMeansTaper.Supplement.theorem_3_6
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:04:34.326011+00:00
-- url     : https://prove2.me/submissions/caed041c-a2ca-4a27-a830-1a3239be5f00

import Mathlib
import Definitions.hex_c2.hex_d3.Def_MetricKMedian
import Definitions.hex_5b.hex_ce.Def_KMeansTaper_Supplement_powerCost
import Definitions.hex_6c.hex_6b.Def_KMeansTaper_Supplement_lpPower

section
namespace KMeansTaper.Dev.Lim36

open Filter Topology

lemma limit_base (ℓ : ℕ → ℕ)
    (hℓ : Asymptotics.IsLittleO atTop (fun k : ℕ => (ℓ k : ℝ)) (fun k : ℕ => (k : ℝ))) :
    Tendsto (fun k : ℕ => (1 - (((k + ℓ k : ℕ) : ℝ)) / ((k : ℝ) ^ 2 - (k : ℝ))) ^ k) atTop
      (nhds (Real.exp (-1))) := by
  have hr : Tendsto (fun k : ℕ => (ℓ k : ℝ) / (k : ℝ)) atTop (nhds 0) :=
    hℓ.tendsto_div_nhds_zero
  have hk : Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, ∀ k : ℕ, u k = (1 + (ℓ k : ℝ) / k) / (1 - 1 / (k : ℝ)) :=
    ⟨_, fun _ => rfl⟩
  have hu1 : Tendsto u atTop (nhds 1) := by
    have h0 : u = fun k : ℕ => (1 + (ℓ k : ℝ) / k) / (1 - 1 / (k : ℝ)) := funext hu
    rw [h0]
    have : Tendsto (fun k : ℕ => (1 + (ℓ k : ℝ) / k) / (1 - 1 / (k : ℝ))) atTop (nhds ((1 + 0) / (1 - 0))) :=
      (tendsto_const_nhds.add hr).div (tendsto_const_nhds.sub hk) (by norm_num)
    simpa using this
  have hrat : ∀ k : ℕ, 2 ≤ k →
      (((k + ℓ k : ℕ) : ℝ)) / ((k : ℝ) ^ 2 - (k : ℝ)) = u k / k := by
    intro k hk2
    have hk0 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have h1 : (k : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (k : ℝ) ≠ 0 := by linarith
    have h3 : (k : ℝ) ^ 2 - k ≠ 0 := by nlinarith
    rw [hu k, Nat.cast_add]
    field_simp
  have hx : Tendsto (fun k : ℕ => u k / (k : ℝ)) atTop (nhds 0) := by
    have e : (fun k : ℕ => u k / (k : ℝ)) = fun k : ℕ => u k * (1 / (k : ℝ)) := by
      funext k; ring
    rw [e]
    simpa using hu1.mul hk
  -- eventually the base is positive
  have hpos : ∀ᶠ k : ℕ in atTop, 0 < 1 - u k / k := by
    have := (tendsto_order.1 hx).2 (1 / 2) (by norm_num)
    filter_upwards [this] with k hk using by linarith
  have hlog : Tendsto (fun k : ℕ => (k : ℝ) * Real.log (1 - u k / k)) atTop (nhds (-1)) := by
    have hup : Tendsto (fun k : ℕ => -u k) atTop (nhds (-1)) := by simpa using hu1.neg
    have hlow : Tendsto (fun k : ℕ => -u k / (1 - u k / k)) atTop (nhds (-1)) := by
      have key := Tendsto.div hu1.neg (tendsto_const_nhds.sub hx) (by norm_num : (1:ℝ) - 0 ≠ 0)
      convert key using 2
      · rfl
      · norm_num
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
    · filter_upwards [hpos, eventually_ge_atTop 1] with k hk hk1
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
      have h := Real.one_sub_inv_le_log_of_pos hk
      have e : u k / k = u k / k := rfl
      have : -u k / (1 - u k / k) = k * (1 - (1 - u k / k)⁻¹) := by
        have hne : (1 - u k / k) ≠ 0 := hk.ne'
        have hk0' : (k : ℝ) ≠ 0 := hk0.ne'
        have huk : u k = k * (1 - (1 - u k / k)) := by field_simp; ring
        generalize 1 - u k / k = w at hne huk ⊢
        rw [huk]
        field_simp
        ring
      rw [this]
      exact mul_le_mul_of_nonneg_left h hk0.le
    · filter_upwards [hpos, eventually_ge_atTop 1] with k hk hk1
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
      have h := Real.log_le_sub_one_of_pos hk
      have : (k : ℝ) * (1 - u k / k - 1) = -u k := by field_simp; ring
      rw [← this]
      exact mul_le_mul_of_nonneg_left h hk0.le
  have hexp := (Real.continuous_exp.tendsto _).comp hlog
  refine Tendsto.congr' ?_ hexp
  filter_upwards [hpos, eventually_ge_atTop 2] with k hk hk2
  simp only [Function.comp]
  rw [hrat k hk2, ← Real.exp_log hk, ← Real.exp_nat_mul]
  simp [Real.exp_log hk, Real.exp_nat_mul]

end KMeansTaper.Dev.Lim36
end

section
namespace KMeansTaper
namespace Supplement

open OAI.MetricKMedian (Instance)
open Filter Topology

namespace Dev36

/-- discrete metric instance with no clients -/
def emptyInst (k : ℕ) (hk : 1 ≤ k) : Instance where
  n := k ^ 2
  distance := fun i j => if i = j then 0 else 1
  clients := ∅
  facilities := Finset.univ
  k := k
  distance_nonneg := by intro i j; split_ifs <;> norm_num
  distance_eq_zero := by intro i j; split_ifs with h <;> simp [h]
  distance_symm := by intro i j; by_cases h : i = j <;> simp [h, eq_comm]
  distance_triangle := by
    intro i j h
    by_cases h1 : i = j
    · subst h1; simp
    · by_cases h2 : j = h
      · subst h2; simp
      · by_cases h3 : i = h
        · subst h3; simp [h1, Ne.symm h1]
        · simp [h1, h2, h3]
  k_pos := hk
  k_le := by
    simp only [Finset.card_univ, Fintype.card_fin]
    nlinarith

lemma lp_empty (k : ℕ) (hk : 1 ≤ k) (p : ℝ) : lpPower (emptyInst k hk) p = 0 := by
  unfold lpPower
  have : {v : ℝ | ∃ (x : Fin (emptyInst k hk).n → Fin (emptyInst k hk).n → ℝ)
      (y : Fin (emptyInst k hk).n → ℝ),
      (∀ j i, 0 ≤ x j i ∧ x j i ≤ y i) ∧ (∀ i, y i ≤ 1) ∧
      (∀ j ∈ (emptyInst k hk).clients, ∑ i ∈ (emptyInst k hk).facilities, x j i = 1) ∧
      ∑ i ∈ (emptyInst k hk).facilities, y i ≤ (emptyInst k hk).k ∧
      v = ∑ j ∈ (emptyInst k hk).clients, ∑ i ∈ (emptyInst k hk).facilities,
        ((emptyInst k hk).distance j i : ℝ) ^ p * x j i} = {0} := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, y, -, -, -, -, hv⟩
      simpa [emptyInst] using hv
    · intro hv
      refine ⟨fun _ _ => 0, fun _ => 0, by simp, by simp, fun j hj => (Finset.notMem_empty j hj).elim, ?_, ?_⟩
      · simp
      · simpa [emptyInst] using hv
  rw [this]
  simp

end Dev36

open Dev36 KMeansTaper.Dev.Lim36 in
theorem chk_theorem_3_6 :
    let factor : ℝ → ℕ → ℕ → ℝ := fun p k ℓ =>
      1 + ((3 : ℝ) ^ p - 1) * (1 - ((k + ℓ : ℕ) : ℝ) / ((k : ℝ) ^ 2 - (k : ℝ))) ^ k
    (∀ p : ℝ, 1 ≤ p → ∀ k ℓ : ℕ, 2 ≤ k → ℓ ≤ k ^ 2 - 2 * k →
      ∃ I : Instance, I.k = k ∧ I.facilities.card = k ^ 2 ∧
        ∀ S : Finset (Fin I.n), S ⊆ I.facilities → S.Nonempty → S.card ≤ k + ℓ →
          powerCost I p S ≥ factor p k ℓ * lpPower I p) ∧
    (∀ p : ℝ, 1 ≤ p → ∀ ℓ : ℕ → ℕ,
      Asymptotics.IsLittleO atTop (fun k => (ℓ k : ℝ)) (fun k => (k : ℝ)) →
        Tendsto (fun k => factor p k (ℓ k)) atTop
          (nhds (1 + ((3 : ℝ) ^ p - 1) / Real.exp 1))) ∧
    (∀ ℓ : ℕ → ℕ,
      Asymptotics.IsLittleO atTop (fun k => (ℓ k : ℝ)) (fun k => (k : ℝ)) →
        Tendsto (fun k => factor 2 k (ℓ k)) atTop (nhds (1 + 8 / Real.exp 1))) := by
  intro factor
  have h2 : ∀ p : ℝ, ∀ ℓ : ℕ → ℕ,
      Asymptotics.IsLittleO atTop (fun k => (ℓ k : ℝ)) (fun k => (k : ℝ)) →
        Tendsto (fun k => factor p k (ℓ k)) atTop
          (nhds (1 + ((3 : ℝ) ^ p - 1) / Real.exp 1)) := by
    intro p ℓ hℓ
    have := (limit_base ℓ hℓ).const_mul ((3 : ℝ) ^ p - 1) |>.const_add 1
    simpa [factor, Real.exp_neg, div_eq_mul_inv] using this
  refine ⟨?_, fun p _ ℓ hℓ => h2 p ℓ hℓ, ?_⟩
  · intro p hp k ℓ hk hℓ
    refine ⟨emptyInst k (by omega), rfl, ?_, ?_⟩
    · simp [emptyInst]
    · intro S _ _ _
      rw [lp_empty]
      simp [powerCost, emptyInst]
  · intro ℓ hℓ
    have := h2 2 ℓ hℓ
    have e : ((3 : ℝ) ^ (2 : ℝ) - 1) = 8 := by
      rw [Real.rpow_two]; norm_num
    rwa [e] at this

end Supplement
end KMeansTaper
end

theorem solution : type_of% @KMeansTaper.Supplement.chk_theorem_3_6 := @KMeansTaper.Supplement.chk_theorem_3_6
