-- Prove2me | solution 1 for FullHolant.Supplement.remark_F_5_3_exact_gadgets
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:16:34.713466+00:00
-- url     : https://prove2.me/submissions/d13716bb-7c72-4a19-9572-99c023082f61

import Mathlib

set_option autoImplicit false

open Finset

theorem solution {H V E : Type} [Fintype H] [Fintype V] [Fintype E] [DecidableEq H] [DecidableEq V]
    (vert : H → V) (lab : V → Bool)
    (hdeg : ∀ v, (univ.filter (fun h => vert h = v)).card = 4)
    (e₁ e₂ : E → H) (hinj : Function.Injective (Sum.elim e₁ e₂)) :
    (∀ x : H → Bool, (∀ e, x (e₂ e) = !x (e₁ e)) →
      (∀ v, (univ.filter (fun h => vert h = v ∧ x h = true)).card = if lab v then 3 else 1) →
      ∑ h ∈ univ.filter (fun h => h ∉ univ.image (Sum.elim e₁ e₂)),
          (2 * (if x h then (1 : ℤ) else 0) - 1) =
        2 * (((univ.filter (fun v => lab v = true)).card : ℤ) -
          (univ.filter (fun v => lab v = false)).card)) ∧
    (∀ x y : H → Bool, (∀ e, x (e₂ e) = !x (e₁ e)) →
      (∀ v, (univ.filter (fun h => vert h = v ∧ x h = true)).card = if lab v then 3 else 1) →
      (∀ e, y (e₂ e) = !y (e₁ e)) →
      (∀ v, (univ.filter (fun h => vert h = v ∧ y h = true)).card = if lab v then 3 else 1) →
      (∀ h ∉ univ.image (Sum.elim e₁ e₂), x h = false) →
      (∀ h ∉ univ.image (Sum.elim e₁ e₂), y h = true) →
      univ.filter (fun h => h ∉ univ.image (Sum.elim e₁ e₂)) = ∅) := by
  set R := univ.image (Sum.elim e₁ e₂) with hR
  have charge : ∀ x : H → Bool, (∀ e, x (e₂ e) = !x (e₁ e)) →
      (∀ v, (univ.filter (fun h => vert h = v ∧ x h = true)).card = if lab v then 3 else 1) →
      ∑ h ∈ univ.filter (fun h => h ∉ R), (2 * (if x h then (1 : ℤ) else 0) - 1) =
        2 * (((univ.filter (fun v => lab v = true)).card : ℤ) -
          (univ.filter (fun v => lab v = false)).card) := by
    intro x hedge hvert
    set f : H → ℤ := fun h => 2 * (if x h then (1 : ℤ) else 0) - 1 with hf
    -- total over all half-edges, vertex by vertex
    have htot : ∑ h, f h = 2 * (((univ.filter (fun v => lab v = true)).card : ℤ) -
        (univ.filter (fun v => lab v = false)).card) := by
      rw [← Finset.sum_fiberwise univ vert f]
      have hv : ∀ v, ∑ h ∈ univ.filter (fun h => vert h = v), f h = if lab v then 2 else -2 := by
        intro v
        have h1 : ∑ h ∈ univ.filter (fun h => vert h = v), f h =
            2 * ((univ.filter (fun h => vert h = v ∧ x h = true)).card : ℤ) -
              ((univ.filter (fun h => vert h = v)).card : ℤ) := by
          simp only [hf, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
            nsmul_eq_mul, mul_one]
          congr 2
          rw [Finset.sum_boole, Finset.filter_filter]
        rw [h1, hvert v, hdeg v]
        cases lab v <;> norm_num
      simp only [hv]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
      simp only [nsmul_eq_mul, Bool.not_eq_true]
      ring
    -- edge endpoints cancel
    have hedges : ∑ h ∈ univ.filter (fun h => h ∈ R), f h = 0 := by
      have : univ.filter (fun h => h ∈ R) = R := by ext h; simp
      rw [this, hR, Finset.sum_image (fun a _ b _ hab => hinj hab), Fintype.sum_sum_type]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro e _
      simp only [Sum.elim_inl, Sum.elim_inr, hf, hedge e]
      cases x (e₁ e) <;> norm_num
    have := Finset.sum_filter_add_sum_filter_not univ (fun h => h ∈ R) f
    rw [hedges, zero_add, htot] at this
    exact this
  refine ⟨charge, ?_⟩
  intro x y hx1 hx2 hy1 hy2 hx0 hy1'
  have cx := charge x hx1 hx2
  have cy := charge y hy1 hy2
  have ex : ∑ h ∈ univ.filter (fun h => h ∉ R), (2 * (if x h then (1 : ℤ) else 0) - 1) =
      -((univ.filter (fun h => h ∉ R)).card : ℤ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro h hh
    rw [hx0 h (Finset.mem_filter.mp hh).2]; norm_num
  have ey : ∑ h ∈ univ.filter (fun h => h ∉ R), (2 * (if y h then (1 : ℤ) else 0) - 1) =
      ((univ.filter (fun h => h ∉ R)).card : ℤ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro h hh
    rw [hy1' h (Finset.mem_filter.mp hh).2]; norm_num
  have : ((univ.filter (fun h => h ∉ R)).card : ℤ) = 0 := by linarith
  exact Finset.card_eq_zero.mp (by exact_mod_cast this)
