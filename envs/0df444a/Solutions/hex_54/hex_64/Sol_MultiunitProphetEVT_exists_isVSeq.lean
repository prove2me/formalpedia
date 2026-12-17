-- Prove2me | solution 1 for MultiunitProphetEVT.exists_isVSeq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:50:57.202907+00:00
-- url     : https://prove2.me/submissions/487a910c-d1fe-4f3d-b08a-d81b6e9aed9e

import Mathlib
import Definitions.hex_e2.hex_a3.Def_MultiunitProphetEVT_VSeq

open MultiunitProphetEVT Set

/-- For `a ≥ 0` the equation `x^{1/γ} + a x^{1/γ-1} - 1 = 0` has exactly one positive root. -/
private lemma root_exists (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 1) (a : ℝ) (ha : 0 ≤ a) :
    ∃ x : ℝ, 0 < x ∧ ∀ y : ℝ, 0 < y → (y ^ (1 / γ) + a * y ^ (1 / γ - 1) - 1 = 0 ↔ y = x) := by
  obtain ⟨hγ0, hγ1⟩ := hγ
  set β := 1 / γ - 1 with hβ
  have hβpos : 0 < β := by
    rw [hβ, sub_pos, lt_div_iff₀ hγ0]; linarith
  set h : ℝ → ℝ := fun y => y ^ β * (y + a) with hh
  have hsplit : ∀ y : ℝ, 0 < y → y ^ (1 / γ) + a * y ^ (1 / γ - 1) - 1 = h y - 1 := by
    intro y hy
    have : y ^ (1 / γ) = y * y ^ β := by
      have e1 : y * y ^ β = y ^ (1 + β) := by
        rw [Real.rpow_add hy, Real.rpow_one]
      rw [e1, hβ]; congr 1; ring
    rw [this, hh]; simp only; ring
  have hmono : StrictMonoOn h (Ici 0) := by
    intro x hx y hy hxy
    simp only [mem_Ici] at hx hy
    simp only [hh]
    have h1 : x ^ β < y ^ β := Real.rpow_lt_rpow hx hxy hβpos
    have h2 : 0 ≤ x ^ β := Real.rpow_nonneg hx β
    have h3 : x + a < y + a := by linarith
    calc x ^ β * (x + a) ≤ x ^ β * (y + a) := by gcongr
      _ < y ^ β * (y + a) := by
          apply mul_lt_mul_of_pos_right h1; linarith
  have hcont : ContinuousOn h (Icc 0 1) := by
    apply ContinuousOn.mul
    · exact (Real.continuous_rpow_const hβpos.le).continuousOn
    · fun_prop
  have h0 : h 0 = 0 := by simp [hh, Real.zero_rpow hβpos.ne']
  have h1 : 1 ≤ h 1 := by simp [hh]; linarith
  obtain ⟨x, hx, hxv⟩ := intermediate_value_Icc (zero_le_one) hcont
    (show (1 : ℝ) ∈ Icc (h 0) (h 1) from ⟨by rw [h0]; norm_num, h1⟩)
  have hxpos : 0 < x := by
    rcases hx.1.lt_or_eq with h' | h'
    · exact h'
    · rw [← h', h0] at hxv; norm_num at hxv
  refine ⟨x, hxpos, fun y hy => ?_⟩
  rw [hsplit y hy, sub_eq_zero]
  constructor
  · intro hy1
    rw [← hxv] at hy1
    exact hmono.injOn (mem_Ici.mpr hy.le) (mem_Ici.mpr hxpos.le) hy1
  · rintro rfl; exact hxv

theorem solution (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 1) : ∃ v : ℕ → ℝ, IsVSeq γ v := by
  classical
  let r : ℝ → ℝ := fun a => if h : 0 ≤ a then (root_exists γ hγ a h).choose else 0
  have hr : ∀ a : ℝ, 0 ≤ a → 0 < r a ∧ ∀ y : ℝ, 0 < y →
      (y ^ (1 / γ) + a * y ^ (1 / γ - 1) - 1 = 0 ↔ y = r a) := by
    intro a ha
    simp only [r, dif_pos ha]
    exact (root_exists γ hγ a ha).choose_spec
  let v : ℕ → ℝ := fun k => Nat.rec (motive := fun _ => ℝ) 0
    (fun k vk => if k = 0 then 1 else vk + r vk) k
  have hv0 : v 0 = 0 := rfl
  have hv1 : v 1 = 1 := rfl
  have hvs : ∀ k : ℕ, 1 ≤ k → v (k + 1) = v k + r (v k) := by
    intro k hk
    show (if k = 0 then 1 else v k + r (v k)) = v k + r (v k)
    rw [if_neg (by omega)]
  have hpos : ∀ k : ℕ, 1 ≤ k → 1 ≤ v k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rw [hv1]
    | succ k hk ih =>
      rw [hvs k hk]
      linarith [(hr (v k) (by linarith)).1]
  refine ⟨v, hv1, fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hm : 1 ≤ m := by omega
  have hvm := hpos m hm
  obtain ⟨hrpos, hroot⟩ := hr (v m) (by linarith)
  rw [hvs m hm, add_sub_cancel_left]
  exact ⟨hrpos, hroot⟩
