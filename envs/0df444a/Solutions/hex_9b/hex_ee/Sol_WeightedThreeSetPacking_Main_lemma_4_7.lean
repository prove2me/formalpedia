-- Prove2me | solution 1 for WeightedThreeSetPacking.Main.lemma_4_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:49:08.317616+00:00
-- url     : https://prove2.me/submissions/ab968131-8cc6-4d4f-8cbe-d90b6632b6b6

import Definitions.hex_37.hex_82.Def_WeightedThreeSetPacking_Main_Analysis

open WeightedThreeSetPacking.Main
open scoped BigOperators

namespace L47Aux

/-- Majorant of the squared sum of coordinates in `[0,Q]` with total `x`. -/
noncomputable def F (Q x : ℝ) : ℝ := (⌊x / Q⌋₊ : ℝ) * Q ^ 2 + (x - (⌊x / Q⌋₊ : ℝ) * Q) ^ 2

lemma F_eq {Q : ℝ} (hQ : 0 < Q) (x : ℝ) (k : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hrQ : r < Q)
    (hx : x = k * Q + r) : F Q x = k * Q ^ 2 + r ^ 2 := by
  have hk : ⌊x / Q⌋₊ = k := by
    rw [Nat.floor_eq_iff (by rw [hx]; positivity)]
    constructor
    · rw [le_div_iff₀ hQ]; linarith
    · rw [div_lt_iff₀ hQ]; push_cast; linarith
  unfold F; rw [hk]; congr 1; rw [hx]; ring

lemma floor_repr {Q : ℝ} (hQ : 0 < Q) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ x - (⌊x / Q⌋₊ : ℝ) * Q ∧ x - (⌊x / Q⌋₊ : ℝ) * Q < Q := by
  have h1 : (⌊x / Q⌋₊ : ℝ) ≤ x / Q := Nat.floor_le (by positivity)
  have h2 : x / Q < (⌊x / Q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hQ] at h1
  rw [div_lt_iff₀ hQ] at h2
  constructor <;> nlinarith

lemma F_step {Q : ℝ} (hQ : 0 < Q) (x t : ℝ) (hx : 0 ≤ x) (ht0 : 0 ≤ t) (htQ : t ≤ Q) :
    F Q x + t ^ 2 ≤ F Q (x + t) := by
  obtain ⟨hr0, hrQ⟩ := floor_repr hQ x hx
  set k := ⌊x / Q⌋₊
  set r := x - (k : ℝ) * Q with hr
  have hxk : x = k * Q + r := by rw [hr]; ring
  rw [F_eq hQ x k r hr0 hrQ hxk]
  by_cases hrt : r + t < Q
  · rw [F_eq hQ (x + t) k (r + t) (by linarith) hrt (by rw [hxk]; ring)]
    nlinarith
  · push Not at hrt
    rw [F_eq hQ (x + t) (k + 1) (r + t - Q) (by linarith) (by linarith)
      (by rw [hxk]; push_cast; ring)]
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.2 hrQ.le) (sub_nonneg.2 htQ)]

lemma sq_sum_le_F {ι : Type} {Q : ℝ} (hQ : 0 < Q) (z : ι → ℝ) (s : Finset ι)
    (hz : ∀ i ∈ s, 0 ≤ z i ∧ z i ≤ Q) :
    ∑ i ∈ s, z i ^ 2 ≤ F Q (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [F]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have ih' := ih (fun i hi => hz i (Finset.mem_insert_of_mem hi))
    have hzj := hz j (Finset.mem_insert_self j s)
    have hs0 : 0 ≤ ∑ i ∈ s, z i :=
      Finset.sum_nonneg (fun i hi => (hz i (Finset.mem_insert_of_mem hi)).1)
    have := F_step hQ (∑ i ∈ s, z i) (z j) hs0 hzj.1 hzj.2
    rw [add_comm (z j)]
    linarith

/-- Lower bound: any capped vector with squared mass at least `h Q^2 + θ` has mass at least
`h Q + √θ`. -/
lemma lower_bound {ι : Type} [Fintype ι] {Q : ℝ} (hQ : 0 < Q) (z : ι → ℝ)
    (hz : ∀ i, 0 ≤ z i ∧ z i ≤ Q) (h : ℕ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθQ : θ < Q ^ 2)
    (hS : (h : ℝ) * Q ^ 2 + θ ≤ ∑ i, z i ^ 2) :
    (h : ℝ) * Q + Real.sqrt θ ≤ ∑ i, z i := by
  set s := ∑ i, z i with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg (fun i _ => (hz i).1)
  have hF := sq_sum_le_F hQ z Finset.univ (fun i _ => hz i)
  rw [← hs] at hF
  obtain ⟨hr0, hrQ⟩ := floor_repr hQ s hs0
  set k := ⌊s / Q⌋₊
  set r := s - (k : ℝ) * Q with hr
  have hsk : s = k * Q + r := by rw [hr]; ring
  rw [F_eq hQ s k r hr0 hrQ hsk] at hF
  have hsq : Real.sqrt θ < Q := by
    rw [Real.sqrt_lt' hQ]; exact hθQ
  have hsq0 : 0 ≤ Real.sqrt θ := Real.sqrt_nonneg θ
  by_contra hcon
  push Not at hcon
  rcases lt_trichotomy k h with hkh | hkh | hkh
  · have : (k : ℝ) + 1 ≤ h := by exact_mod_cast hkh
    nlinarith
  · subst hkh
    have hr_lt : r < Real.sqrt θ := by linarith
    have : r ^ 2 < θ := by
      have := Real.sq_sqrt hθ0
      nlinarith
    linarith
  · have : (h : ℝ) + 1 ≤ k := by exact_mod_cast hkh
    nlinarith

end L47Aux

open L47Aux in
theorem solution (m : ℕ) (S : ℝ) (hS : 0 ≤ S ∧ S ≤ 2*(m : ℝ)*q^2)
    (h : ℕ) (theta : ℝ) (hdecomp : S = (h : ℝ)*q^2 + theta)
    (htheta : 0 ≤ theta ∧ theta < q^2) :
    betaMinimum m S = (h : ℝ)*q + Real.sqrt theta ∧
    ∃ z : Fin (2*m) → ℝ, cappedFeasible m S z ∧
      (∑ i, z i) = betaMinimum m S := by
  have hq : 0 < q := by unfold q a; norm_num
  have hsq : Real.sqrt theta < q := by rw [Real.sqrt_lt' hq]; exact htheta.2
  have hsq0 : 0 ≤ Real.sqrt theta := Real.sqrt_nonneg _
  -- `h ≤ 2m`, and `θ = 0` if `h = 2m`
  have hh : (h : ℝ) ≤ 2 * m := by
    by_contra hc; push Not at hc
    have : (2 * (m : ℝ)) + 1 ≤ h := by
      have : 2 * m < h := by exact_mod_cast hc
      exact_mod_cast this
    nlinarith [hS.2, htheta.1]
  have hhN : h ≤ 2 * m := by exact_mod_cast hh
  have hθz : h = 2 * m → theta = 0 := by
    intro he
    have : (h : ℝ) = 2 * m := by exact_mod_cast he
    nlinarith [hS.2, htheta.1]
  -- the attaining vector
  let z : Fin (2*m) → ℝ := fun i =>
    (if i.val < h then q else 0) + (if i.val = h then Real.sqrt theta else 0)
  have hzb : ∀ i, 0 ≤ z i ∧ z i ≤ q := by
    intro i
    simp only [z]
    split_ifs with h1 h2 <;> first | omega | (constructor <;> linarith)
  have hzsq : ∀ i, z i ^ 2 =
      (if i.val < h then q ^ 2 else 0) + (if i.val = h then theta else 0) := by
    intro i
    simp only [z]
    split_ifs with h1 h2 <;> first | omega | simp [Real.sq_sqrt htheta.1]
  have hsum_lt : ∀ c : ℝ, (∑ i : Fin (2*m), (if i.val < h then c else 0)) = h * c := by
    intro c
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < h then c else 0), ← Finset.sum_filter]
    have : (Finset.range (2*m)).filter (fun i => i < h) = Finset.range h := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this]; simp
  have hsum_eq : ∀ c : ℝ, (∑ i : Fin (2*m), (if i.val = h then c else 0)) =
      if h < 2 * m then c else 0 := by
    intro c
    rw [Fin.sum_univ_eq_sum_range (fun i => if i = h then c else 0), Finset.sum_ite_eq']
    simp
  have hzsum : (∑ i, z i) = (h : ℝ) * q + Real.sqrt theta := by
    simp only [z]
    rw [Finset.sum_add_distrib, hsum_lt, hsum_eq]
    split_ifs with hl
    · rfl
    · have : h = 2 * m := by omega
      rw [hθz this, Real.sqrt_zero]
  have hzsq_sum : (∑ i, z i ^ 2) = (h : ℝ) * q ^ 2 + theta := by
    simp only [hzsq]
    rw [Finset.sum_add_distrib, hsum_lt, hsum_eq]
    split_ifs with hl
    · rfl
    · have : h = 2 * m := by omega
      rw [hθz this]
  have hfeas : cappedFeasible m S z := ⟨hzb, by rw [hzsq_sum, hdecomp]⟩
  have hleast : IsLeast {b | ∃ z : Fin (2*m) → ℝ, cappedFeasible m S z ∧ b = ∑ i, z i}
      ((h : ℝ) * q + Real.sqrt theta) := by
    refine ⟨⟨z, hfeas, hzsum.symm⟩, ?_⟩
    rintro b ⟨y, ⟨hy1, hy2⟩, rfl⟩
    exact lower_bound hq y hy1 h theta htheta.1 htheta.2 (by rw [← hdecomp]; exact hy2)
  have hbeta : betaMinimum m S = (h : ℝ) * q + Real.sqrt theta := hleast.csInf_eq
  exact ⟨hbeta, z, hfeas, by rw [hzsum, hbeta]⟩
