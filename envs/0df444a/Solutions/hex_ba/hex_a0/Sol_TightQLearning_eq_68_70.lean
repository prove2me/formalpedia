-- Prove2me | solution 1 for TightQLearning.eq_68_70
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T04:03:46.755488+00:00
-- url     : https://prove2.me/submissions/79d59a6e-b33f-4443-bb82-c01f9426ccd5

import Mathlib
import Definitions.hex_34.hex_e8.Def_TightQLearning_weight
import Definitions.hex_c0.hex_08.Def_TightQLearning_RateBand

open TightQLearning

namespace TightQAux

theorem tele (η : ℕ → ℝ) (t : ℕ) : ∀ d τ : ℕ, τ + d = t + 1 → 1 ≤ τ →
    ∑ i ∈ Finset.Icc τ t, weight η t i = 1 - ∏ j ∈ Finset.Icc τ t, (1 - η j) := by
  intro d
  induction d with
  | zero =>
    intro τ h1 _
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, Finset.prod_empty, sub_self]
  | succ d ih =>
    intro τ h1 h2
    have hI : Finset.Icc τ t = insert τ (Finset.Icc (τ + 1) t) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : τ ∉ Finset.Icc (τ + 1) t := fun h => by
      have := (Finset.mem_Icc.mp h).1
      omega
    have hw : weight η t τ = η τ * ∏ j ∈ Finset.Icc (τ + 1) t, (1 - η j) := by
      unfold weight
      rw [if_neg (by omega)]
      by_cases hlt : τ < t
      · rw [if_pos hlt]
        have hE : Finset.Ioc τ t = Finset.Icc (τ + 1) t := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_Ioc]
          omega
        rw [hE]
      · have hEq : τ = t := by omega
        rw [if_neg hlt, if_pos hEq, Finset.Icc_eq_empty (by omega), Finset.prod_empty, mul_one,
          hEq]
    rw [hI, Finset.sum_insert hnot, Finset.prod_insert hnot, ih (τ + 1) (by omega) (by omega), hw]
    ring

theorem logpos (T : ℕ) (hT : 2 ≤ T) : 0 < Real.log (T : ℝ) := by
  have h : (2 : ℝ) ≤ T := by exact_mod_cast hT
  exact Real.log_pos (by linarith)

theorem band01 (c₁ c₂ γ : ℝ) (T : ℕ) (η : ℕ → ℝ) (hc1 : 0 < c₁) (hc2 : 0 < c₂) (hγ : γ < 1)
    (hT : 2 ≤ T) (hb : RateBand c₁ c₂ γ T η) (j : ℕ) (hj : j ≤ T) : 0 < η j ∧ η j ≤ 1 := by
  have hL := logpos T hT
  have hg : 0 < 1 - γ := by linarith
  have hTn : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hjn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  obtain ⟨h1, h2⟩ := hb j hj
  constructor
  · refine lt_of_lt_of_le ?_ h1
    positivity
  · refine le_trans h2 ?_
    rw [div_le_one (by positivity)]
    have : 0 ≤ c₂ * (1 - γ) * (j : ℝ) / Real.log T ^ 3 := by positivity
    linarith

theorem weight_le_prod (η : ℕ → ℝ) (t i : ℕ) (hi : i < t)
    (h01 : ∀ j, j ≤ t → 0 < η j ∧ η j ≤ 1) :
    weight η t i ≤ ∏ j ∈ Finset.Ioc i t, (1 - η j) := by
  unfold weight
  by_cases h0 : i = 0
  · subst h0
    rw [if_pos rfl]
    have hE : Finset.Icc 1 t = Finset.Ioc 0 t := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    rw [hE]
  · rw [if_neg h0, if_pos hi]
    have hP : 0 ≤ ∏ j ∈ Finset.Ioc i t, (1 - η j) :=
      Finset.prod_nonneg fun j hj => by
        have := (h01 j (Finset.mem_Ioc.mp hj).2).2
        linarith
    have := mul_le_mul_of_nonneg_right (h01 i hi.le).2 hP
    linarith

theorem weight_le_eta (η : ℕ → ℝ) (t i : ℕ) (h0 : i ≠ 0) (hit : i ≤ t)
    (h01 : ∀ j, j ≤ t → 0 < η j ∧ η j ≤ 1) : weight η t i ≤ η i := by
  unfold weight
  rw [if_neg h0]
  by_cases hi : i < t
  · rw [if_pos hi]
    have hP : ∏ j ∈ Finset.Ioc i t, (1 - η j) ≤ 1 :=
      Finset.prod_le_one (fun j hj => by
        have := (h01 j (Finset.mem_Ioc.mp hj).2).2
        linarith) (fun j hj => by
        have := (h01 j (Finset.mem_Ioc.mp hj).2).1
        linarith)
    have := mul_le_mul_of_nonneg_left hP (h01 i hit).1.le
    linarith
  · have hEq : i = t := by omega
    rw [if_neg hi, if_pos hEq, hEq]

theorem part3 (c₁ c₂ c₄ γ : ℝ) (T t i : ℕ) (η : ℕ → ℝ) (hc2 : 0 < c₂) (hc21 : c₂ ≤ c₁)
    (hc4 : 0 < c₄) (hc : c₁ * c₂ ≤ c₄ / 8) (hγ0 : 0 < γ) (hγ : γ < 1) (hT : 2 ≤ T)
    (hb : RateBand c₁ c₂ γ T η) (hx : 1 ≤ c₁ * (1 - γ) * (T : ℝ) / Real.log T ^ 3)
    (ht : (T : ℝ) / (c₂ * Real.log T) ≤ t) (htT : t ≤ T) (hit : i ≤ t)
    (hi : (i : ℝ) ≤ (1 - c₄ * (1 - γ) / Real.log T) * t) :
    weight η t i < 1 / (2 * (T : ℝ) ^ 2) := by
  have hc1 : 0 < c₁ := lt_of_lt_of_le hc2 hc21
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log (T : ℝ) := ⟨_, rfl⟩
  rw [← hLdef] at hx ht hi
  have hL : 0 < L := by rw [hLdef]; exact logpos T hT
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ, g = 1 - γ := ⟨_, rfl⟩
  rw [← hgdef] at hx hi
  have hg : 0 < g := by rw [hgdef]; linarith
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le (by positivity) ht
  have h01 : ∀ j, j ≤ t → 0 < η j ∧ η j ≤ 1 := fun j hj =>
    band01 c₁ c₂ γ T η hc1 hc2 hγ hT hb j (le_trans hj htT)
  have hD : c₄ * g / L * t ≤ (t : ℝ) - i := by
    have e : (1 - c₄ * g / L) * t = t - c₄ * g / L * t := by ring
    linarith
  have hDpos : 0 < c₄ * g / L * t := by positivity
  have hilt : i < t := by
    have : (i : ℝ) < t := by linarith
    exact_mod_cast this
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = c₁ * g * (T : ℝ) / L ^ 3 := ⟨_, rfl⟩
  rw [← hxdef] at hx
  have hx0 : 0 < x := by linarith
  have hxL : x * L ^ 3 = c₁ * g * T := by
    rw [hxdef]
    field_simp
  -- each factor is at most exp (-(1/(2x)))
  have hfac : ∀ j ∈ Finset.Ioc i t, 0 ≤ 1 - η j ∧ 1 - η j ≤ Real.exp (-(1 / (2 * x))) := by
    intro j hj
    have hjt := (Finset.mem_Ioc.mp hj).2
    have h1 := (hb j (le_trans hjt htT)).1
    rw [← hLdef, ← hgdef, ← hxdef] at h1
    have h2 : 1 / (2 * x) ≤ 1 / (1 + x) :=
      div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)
    refine ⟨by have := (h01 j hjt).2; linarith, ?_⟩
    have h3 := Real.add_one_le_exp (-(1 / (2 * x)))
    linarith
  have hprod : ∏ j ∈ Finset.Ioc i t, (1 - η j) ≤ Real.exp (-(1 / (2 * x))) ^ (t - i) := by
    have := Finset.prod_le_prod (s := Finset.Ioc i t) (f := fun j => 1 - η j)
      (g := fun _ => Real.exp (-(1 / (2 * x)))) (fun j hj => (hfac j hj).1)
      (fun j hj => (hfac j hj).2)
    rw [Finset.prod_const, Nat.card_Ioc] at this
    exact this
  have hcast : ((t - i : ℕ) : ℝ) = (t : ℝ) - i := Nat.cast_sub hit
  have hexp : Real.exp (-(1 / (2 * x))) ^ (t - i) = Real.exp (-(((t : ℝ) - i) / (2 * x))) := by
    rw [← Real.exp_nat_mul, hcast]
    congr 1
    ring
  have h1 : (T : ℝ) ≤ t * (c₂ * L) := by
    rw [div_le_iff₀ (by positivity)] at ht
    exact ht
  have h2 : c₄ * g * t ≤ ((t : ℝ) - i) * L := by
    have h := mul_le_mul_of_nonneg_right hD hL.le
    have e : c₄ * g / L * t * L = c₄ * g * t := by
      field_simp
    linarith
  have hkey : 4 * L ≤ ((t : ℝ) - i) / (2 * x) := by
    rw [le_div_iff₀ (by positivity)]
    have hA : 8 * c₁ * g * T ≤ 8 * c₁ * g * (t * (c₂ * L)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have hB : 8 * (c₁ * c₂) * (g * t * L) ≤ c₄ * (g * t * L) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hC : c₄ * g * t * L ≤ ((t : ℝ) - i) * L * L := mul_le_mul_of_nonneg_right h2 hL.le
    have hfin : 4 * L * (2 * x) * L ^ 2 ≤ ((t : ℝ) - i) * L ^ 2 := by
      have e : 4 * L * (2 * x) * L ^ 2 = 8 * (x * L ^ 3) := by ring
      rw [e, hxL]
      nlinarith
    exact le_of_mul_le_mul_right hfin (by positivity)
  have hT4 : Real.exp (-(4 * L)) = 1 / (T : ℝ) ^ 4 := by
    rw [Real.exp_neg, one_div]
    congr 1
    have : Real.exp (((4 : ℕ) : ℝ) * L) = Real.exp L ^ 4 := Real.exp_nat_mul L 4
    rw [hLdef, Real.exp_log hT0] at this
    rw [hLdef, ← this]
    norm_num
  calc weight η t i ≤ ∏ j ∈ Finset.Ioc i t, (1 - η j) := weight_le_prod η t i hilt h01
    _ ≤ Real.exp (-(((t : ℝ) - i) / (2 * x))) := by rw [← hexp]; exact hprod
    _ ≤ Real.exp (-(4 * L)) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / (T : ℝ) ^ 4 := hT4
    _ < 1 / (2 * (T : ℝ) ^ 2) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have hsq : 4 ≤ (T : ℝ) ^ 2 := by nlinarith
        have h5 := mul_le_mul_of_nonneg_right hsq (sq_nonneg (T : ℝ))
        have h6 : (0 : ℝ) < (T : ℝ) ^ 2 := by positivity
        nlinarith

theorem part4 (c₁ c₂ c₄ γ : ℝ) (T t i : ℕ) (η : ℕ → ℝ) (hc2 : 0 < c₂) (hc21 : c₂ ≤ c₁)
    (hc4 : 0 < c₄) (hγ0 : 0 < γ) (hγ : γ < 1) (hT : 2 ≤ T)
    (hb : RateBand c₁ c₂ γ T η)
    (ht : (T : ℝ) / (c₂ * Real.log T) ≤ t) (htT : t ≤ T) (hit : i ≤ t)
    (hi : (1 - c₄ * (1 - γ) / Real.log T) * t < (i : ℝ))
    (hhalf : 1 / 2 ≤ 1 - c₄ * (1 - γ) / Real.log T) :
    weight η t i ≤ 2 * Real.log T ^ 4 / ((1 - γ) * (T : ℝ)) := by
  have hc1 : 0 < c₁ := lt_of_lt_of_le hc2 hc21
  have hb2 := (hb i (le_trans hit htT)).2
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log (T : ℝ) := ⟨_, rfl⟩
  rw [← hLdef] at ht hi hhalf hb2 ⊢
  have hL : 0 < L := by rw [hLdef]; exact logpos T hT
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ, g = 1 - γ := ⟨_, rfl⟩
  rw [← hgdef] at hi hhalf hb2 ⊢
  have hg : 0 < g := by rw [hgdef]; linarith
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le (by positivity) ht
  have h01 : ∀ j, j ≤ t → 0 < η j ∧ η j ≤ 1 := fun j hj =>
    band01 c₁ c₂ γ T η hc1 hc2 hγ hT hb j (le_trans hj htT)
  have hti : (t : ℝ) / 2 < i := by
    have := mul_le_mul_of_nonneg_right hhalf ht0.le
    linarith
  have hi0 : (0 : ℝ) < i := by linarith
  have hi0' : i ≠ 0 := by
    intro h
    rw [h] at hi0
    simp at hi0
  have h1 : (T : ℝ) ≤ t * (c₂ * L) := by
    rw [div_le_iff₀ (by positivity)] at ht
    exact ht
  obtain ⟨y, hydef⟩ : ∃ y : ℝ, y = c₂ * g * (i : ℝ) / L ^ 3 := ⟨_, rfl⟩
  rw [← hydef] at hb2
  have hy0 : 0 < y := by rw [hydef]; positivity
  have hyL : y * L ^ 3 = c₂ * g * i := by
    rw [hydef]
    field_simp
  have h3 : 1 / (1 + y) ≤ 1 / y := div_le_div_of_nonneg_left zero_le_one hy0 (by linarith)
  have h4 : 1 / y ≤ 2 * L ^ 4 / (g * (T : ℝ)) := by
    rw [div_le_div_iff₀ hy0 (by positivity)]
    have e : 2 * L ^ 4 * y = 2 * L * (y * L ^ 3) := by ring
    rw [e, hyL, one_mul]
    have hA : g * (T : ℝ) ≤ g * (t * (c₂ * L)) := mul_le_mul_of_nonneg_left h1 hg.le
    have hB : g * c₂ * L * (t : ℝ) ≤ g * c₂ * L * (2 * i) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  calc weight η t i ≤ η i := weight_le_eta η t i hi0' hit h01
    _ ≤ 1 / (1 + y) := hb2
    _ ≤ 1 / y := h3
    _ ≤ 2 * L ^ 4 / (g * (T : ℝ)) := h4

end TightQAux

theorem solution :
    (∀ (η : ℕ → ℝ) (t : ℕ), 1 ≤ t → ∑ i ∈ Finset.range (t + 1), weight η t i = 1) ∧
    (∀ (η : ℕ → ℝ) (t τ : ℕ), 1 ≤ τ → τ ≤ t →
      ∑ i ∈ Finset.Icc τ t, weight η t i = 1 - ∏ j ∈ Finset.Icc τ t, (1 - η j)) ∧
    (∀ (c₁ c₂ c₄ γ : ℝ) (T t i : ℕ) (η : ℕ → ℝ), 0 < c₂ → c₂ ≤ c₁ → 0 < c₄ →
      c₁ * c₂ ≤ c₄ / 8 → 0 < γ → γ < 1 → 2 ≤ T → RateBand c₁ c₂ γ T η →
      1 ≤ c₁ * (1 - γ) * (T : ℝ) / Real.log T ^ 3 →
      (T : ℝ) / (c₂ * Real.log T) ≤ t → t ≤ T → i ≤ t →
      (i : ℝ) ≤ (1 - c₄ * (1 - γ) / Real.log T) * t →
      weight η t i < 1 / (2 * (T : ℝ) ^ 2)) ∧
    (∀ (c₁ c₂ c₄ γ : ℝ) (T t i : ℕ) (η : ℕ → ℝ), 0 < c₂ → c₂ ≤ c₁ → 0 < c₄ →
      0 < γ → γ < 1 → 2 ≤ T → RateBand c₁ c₂ γ T η →
      (T : ℝ) / (c₂ * Real.log T) ≤ t → t ≤ T → i ≤ t →
      (1 - c₄ * (1 - γ) / Real.log T) * t < (i : ℝ) →
      1 / 2 ≤ 1 - c₄ * (1 - γ) / Real.log T →
      weight η t i ≤ 2 * Real.log T ^ 4 / ((1 - γ) * (T : ℝ))) := by
  refine ⟨fun η t ht => ?_, fun η t τ hτ hτt => ?_, ?_, ?_⟩
  · have hR : Finset.range (t + 1) = insert 0 (Finset.Icc 1 t) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : (0 : ℕ) ∉ Finset.Icc 1 t := fun h => by
      have := (Finset.mem_Icc.mp h).1
      omega
    have hw0 : weight η t 0 = ∏ j ∈ Finset.Icc 1 t, (1 - η j) := by
      unfold weight
      rw [if_pos rfl]
    rw [hR, Finset.sum_insert hnot, TightQAux.tele η t t 1 (by omega) le_rfl, hw0]
    ring
  · exact TightQAux.tele η t (t + 1 - τ) τ (by omega) hτ
  · intro c₁ c₂ c₄ γ T t i η h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    exact TightQAux.part3 c₁ c₂ c₄ γ T t i η h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  · intro c₁ c₂ c₄ γ T t i η h1 h2 h3 h5 h6 h7 h8 h10 h11 h12 h13 h14
    exact TightQAux.part4 c₁ c₂ c₄ γ T t i η h1 h2 h3 h5 h6 h7 h8 h10 h11 h12 h13 h14
