-- Prove2me | solution 1 for RAREPricing.Existence.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:18:37.665579+00:00
-- url     : https://prove2.me/submissions/855c2435-dc59-44ab-b90c-969d72c705bf

import Mathlib
import Definitions.hex_b1.hex_bc.Def_RAREPricing_Existence_Model
import Theorems.hex_90.hex_47.Thm_RAREPricing_Existence_lemma_11

section
namespace RAREPricing.Dev.Basic

open RAREPricing.Existence

variable {n m : ℕ}

theorem sum_update_apply (x : Fin n → Fin m → ℝ) (i : Fin n) (y : Fin m → ℝ) (k : Fin m) :
    ∑ l, Function.update x i y l k = ∑ l, x l k - x i k + y k := by
  have : ∀ l, Function.update x i y l k = x l k + (if l = i then y k - x i k else 0) := by
    intro l
    by_cases h : l = i
    · subst h; simp
    · simp [h, Function.update_of_ne h]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- Replacing one buyer's bundle by a strictly better affordable one contradicts demand. -/
theorem dem_no_improve (M : Market n m) (s : Setting) (p : Fin m → ℝ) (hp : 0 ≤ p)
    (x : Fin n → Fin m → ℝ) (hx : x ∈ Dem M s p) (i : Fin n) (y : Fin m → ℝ) (hy : y ∈ cube m)
    (hcost : ∑ k, p k * y k ≤ M.b i)
    (hstock : s = Setting.rivalrous → ∀ k, ∑ l, x l k - x i k + y k ≤ 1) :
    ¬ M.u i (x i) < M.u i y := by
  intro hlt
  cases s with
  | nonrivalrous =>
    have h := hx i
    exact absurd (h.2 y ⟨hy, hcost⟩) (not_le.2 hlt)
  | rivalrous =>
    have hs := hstock rfl
    obtain ⟨⟨hc, hst, hb⟩, hpo⟩ := hx
    apply hpo (Function.update x i y)
    · refine ⟨?_, ?_, ?_⟩
      · intro l
        by_cases h : l = i
        · subst h; simpa using hy
        · simpa [Function.update_of_ne h] using hc l
      · intro k
        rw [sum_update_apply]; exact hs k
      · intro l
        by_cases h : l = i
        · subst h; simpa using hcost
        · simpa [Function.update_of_ne h] using hb l
    · refine ⟨?_, i, ?_⟩
      · intro l
        by_cases h : l = i
        · subst h; simpa using hlt.le
        · simp [Function.update_of_ne h]
      · simpa using hlt

theorem dem_cube (M : Market n m) (s : Setting) (p : Fin m → ℝ) (x : Fin n → Fin m → ℝ)
    (hx : x ∈ Dem M s p) (i : Fin n) : x i ∈ cube m := by
  cases s with
  | rivalrous => exact hx.1.1 i
  | nonrivalrous => exact (hx i).1.1

theorem dem_budget (M : Market n m) (s : Setting) (p : Fin m → ℝ) (x : Fin n → Fin m → ℝ)
    (hx : x ∈ Dem M s p) (i : Fin n) : ∑ k, p k * x i k ≤ M.b i := by
  cases s with
  | rivalrous => exact hx.1.2.2 i
  | nonrivalrous => exact (hx i).1.2

theorem dem_stock (M : Market n m) (s : Setting) (p : Fin m → ℝ) (x : Fin n → Fin m → ℝ)
    (hx : x ∈ Dem M s p) (hs : s = Setting.rivalrous) (k : Fin m) : ∑ l, x l k ≤ 1 := by
  subst hs; exact hx.1.2.1 k

theorem one_le_nu (M : Market n m) (s : Setting) : 1 ≤ nu M s := by
  cases s with
  | rivalrous => simp [nu]
  | nonrivalrous =>
    simp only [nu]
    exact_mod_cast M.one_le_n

end RAREPricing.Dev.Basic
end

section
namespace RAREPricing.Existence

theorem chk_lemma_5 {n m : ℕ} (M : Market n m) (s : Setting) (j : Fin m) :
    ∃ ρj σj : ℝ, IsSecurityPair M s j ρj σj := by
  set i0 : Fin n := ⟨0, M.one_le_n⟩ with hi0
  have hcont : ContinuousOn (Function.uncurry (fun (_ : ℝ) => M.u i0))
      (Set.Icc (0 : ℝ) 1 ×ˢ cube m) :=
    (M.u_continuousOn i0).comp continuousOn_snd (fun q hq => hq.2)
  obtain ⟨δ, hδ, hδP⟩ := RAREPricing.Existence.lemma_11 (fun (_ : ℝ) => M.u i0) hcont
    (fun _ _ => M.u_strictMonoOn i0) j (1 / 4) ⟨by norm_num, by norm_num⟩
  have hb1 : 0 < M.b i0 := M.b_pos i0
  have hmin : 0 < min 1 δ := lt_min one_pos hδ
  set σ : ℝ := M.b i0 * min 1 δ with hσ
  have hσpos : 0 < σ := mul_pos hb1 hmin
  refine ⟨σ / 4, σ, by positivity, ?_, ?_⟩
  · have h1 := RAREPricing.Dev.Basic.one_le_nu M s
    have : σ / 4 / nu M s ≤ σ / 4 := div_le_self (by positivity) h1
    linarith
  intro r hr x hx
  set q : Fin m → ℝ := Function.update r j σ with hq
  have hq0 : 0 ≤ q := by
    intro k
    by_cases hk : k = j
    · subst hk; simp [hq]; exact hσpos.le
    · simp [hq, Function.update_of_ne hk]; exact hr k hk
  have hqj : q j = σ := by simp [hq]
  by_contra hcon
  have hrev : revenue q x j = σ * ∑ i, x i j := by
    unfold revenue; rw [hqj]
  have hsum : ∑ i, x i j < 1 / 4 := by
    by_contra h
    push_neg at h
    apply hcon
    rw [hrev]; nlinarith
  set lam : ℝ := min 1 δ / 4 with hlam
  have hlam0 : 0 < lam := by positivity
  have hlamδ : lam < δ := by
    have : min 1 δ ≤ δ := min_le_right _ _
    rw [hlam]; linarith
  have hlam1 : lam ≤ 1 / 4 := by
    have : min 1 δ ≤ 1 := min_le_left _ _
    rw [hlam]; linarith
  have hlamb : lam * M.b i0 = σ / 4 := by rw [hlam, hσ]; ring
  have hxc := RAREPricing.Dev.Basic.dem_cube M s q x hx i0
  have hxb := RAREPricing.Dev.Basic.dem_budget M s q x hx i0
  have hxij : x i0 j ≤ ∑ l, x l j :=
    Finset.single_le_sum (f := fun l => x l j) (fun l _ => (RAREPricing.Dev.Basic.dem_cube M s q x hx l).1 j)
      (Finset.mem_univ i0)
  set y : Fin m → ℝ := (1 - lam) • x i0 + (1 / 4 : ℝ) • (Pi.single j (1 : ℝ) : Fin m → ℝ) with hy
  have hyk : ∀ k, y k = (1 - lam) * x i0 k + if k = j then 1 / 4 else 0 := by
    intro k
    by_cases hk : k = j
    · subst hk; simp [hy]
    · simp [hy, hk]
  have hyc : y ∈ cube m := by
    refine ⟨fun k => ?_, fun k => ?_⟩
    · have h0 : 0 ≤ x i0 k := hxc.1 k
      show 0 ≤ y k
      rw [hyk]; split_ifs <;> nlinarith
    · have h1 : x i0 k ≤ 1 := hxc.2 k
      have h0 : 0 ≤ x i0 k := hxc.1 k
      show y k ≤ 1
      rw [hyk]; split_ifs with h
      · subst h; nlinarith
      · nlinarith
  have hcost : ∑ k, q k * y k ≤ M.b i0 := by
    have : ∑ k, q k * y k = (1 - lam) * ∑ k, q k * x i0 k + 1 / 4 * q j := by
      simp only [hyk, mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      · simp [mul_comm]
    rw [this, hqj]
    nlinarith
  have hxj : x i0 j ≤ 1 - 1 / 4 := by linarith
  have hnorm : ‖y - (x i0 + (1 / 4 : ℝ) • (Pi.single j (1 : ℝ) : Fin m → ℝ))‖ < δ := by
    have : y - (x i0 + (1 / 4 : ℝ) • (Pi.single j (1 : ℝ) : Fin m → ℝ)) = (-lam) • x i0 := by
      funext k; simp [hy]; ring
    rw [this, norm_smul]
    have hn : ‖x i0‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro k
      rw [Real.norm_eq_abs, abs_of_nonneg (hxc.1 k)]; exact hxc.2 k
    rw [norm_neg, Real.norm_eq_abs, abs_of_pos hlam0]
    nlinarith
  have hlt := hδP 0 ⟨le_rfl, zero_le_one⟩ (x i0) hxc y hyc hxj hnorm
  refine RAREPricing.Dev.Basic.dem_no_improve M s q hq0 x hx i0 y hyc hcost ?_ hlt
  intro hs k
  have hst := RAREPricing.Dev.Basic.dem_stock M s q x hx hs k
  have h0 : 0 ≤ x i0 k := hxc.1 k
  rw [hyk]
  split_ifs with hk
  · subst hk; nlinarith
  · nlinarith

end RAREPricing.Existence
end

theorem solution : type_of% @RAREPricing.Existence.chk_lemma_5 := @RAREPricing.Existence.chk_lemma_5
