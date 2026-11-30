-- Prove2me | solution 1 for FoundationsML.MultiClass.svmstruct_slack_rescaling_linear_step_improvement
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:20:49.953843+00:00
-- url     : https://prove2.me/submissions/362320f6-9741-4eb4-a653-40a294e81b65

import Mathlib

open Finset

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : Type*} [Fintype I] [DecidableEq I]
    (n : ℕ) (hn : 0 < n) (C : ℝ) (hC : 0 < C) (own : I → Fin n) (v : I → E) (Δ : I → ℝ)
    (hΔ : ∀ r, 0 < Δ r) (α : I → ℝ) (hα0 : ∀ r, 0 ≤ α r)
    (hαC : ∀ i, ∑ r ∈ univ.filter (fun r => own r = i), α r / Δ r ≤ C / n)
    (r₀ : I) (hr₀ : α r₀ = 0) (ξ ε Δmax R : ℝ) (hξ : 0 ≤ ξ) (hε : 0 < ε)
    (hΔmax : ∀ r, own r = own r₀ → Δ r ≤ Δmax) (hR : ∀ r, own r = own r₀ → ‖v r‖ ≤ R)
    (hact : ∀ r, own r = own r₀ → 0 < α r → Δ r * (1 - inner ℝ (∑ q, α q • v q) (v r)) = ξ)
    (hviol : ξ + ε ≤ Δ r₀ * (1 - inner ℝ (∑ q, α q • v q) (v r₀))) :
    let Θ : (I → ℝ) → ℝ := fun a => ∑ r, a r - 1 / 2 * ‖∑ r, a r • v r‖ ^ 2
    ∃ α' : I → ℝ, (∀ r, 0 ≤ α' r) ∧
      (∀ i, ∑ r ∈ univ.filter (fun r => own r = i), α' r / Δ r ≤ C / n) ∧
      min (C * ε / (2 * n)) (ε ^ 2 / (8 * Δmax ^ 2 * R ^ 2)) ≤ Θ α' - Θ α := by
  intro Θ
  set i₀ := own r₀
  set w : E := ∑ q, α q • v q with hw
  have hD0 := hΔ r₀
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set c : ℝ := n / (C * Δ r₀) with hc
  have hcpos : 0 < c := div_pos hnR (mul_pos hC hD0)
  set F := univ.filter (fun r => own r = i₀) with hF
  have hr₀F : r₀ ∈ F := by simp [hF, i₀]
  -- the search direction
  set η : I → ℝ := fun r => (if r = r₀ then 1 else 0) - (if own r = i₀ then c * α r else 0) with hη
  set u : E := ∑ r, η r • v r with hu
  set a : ℝ := ∑ r, η r - inner ℝ w u with ha
  -- gain along the direction
  have hgain : ∀ β : ℝ, Θ (fun r => α r + β * η r) - Θ α = β * a - β ^ 2 / 2 * ‖u‖ ^ 2 := by
    intro β
    simp only [Θ]
    have e1 : ∑ r, (α r + β * η r) • v r = w + β • u := by
      simp only [add_smul, sum_add_distrib, hw, hu, smul_sum, mul_smul]
    rw [e1, sum_add_distrib, ← mul_sum, norm_add_sq_real, norm_smul, real_inner_smul_right,
      Real.norm_eq_abs, mul_pow, sq_abs, ha]
    ring
  -- sums over the instance
  have hsumF : ∀ f : I → ℝ, ∑ r, (if own r = i₀ then f r else 0) = ∑ r ∈ F, f r := by
    intro f; rw [hF, sum_filter]
  have hkey : ∑ r ∈ F, α r * (1 - inner ℝ w (v r)) = ξ * ∑ r ∈ F, α r / Δ r := by
    rw [mul_sum]
    refine sum_congr rfl fun r hr => ?_
    have hown : own r = i₀ := (mem_filter.1 hr).2
    rcases (hα0 r).eq_or_lt with h | h
    · rw [← h]; simp
    · have := hact r hown h
      have hΔr := hΔ r
      field_simp
      linarith
  have ha_val : a = (1 - inner ℝ w (v r₀)) - c * ∑ r ∈ F, α r * (1 - inner ℝ w (v r)) := by
    rw [ha, hu, inner_sum]
    simp only [real_inner_smul_right, hη, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul,
      sum_ite_eq', mem_univ, if_true]
    rw [hsumF, hsumF, mul_sum]
    have : ∀ r ∈ F, c * (α r * (1 - inner ℝ w (v r))) = c * α r - c * α r * inner ℝ w (v r) :=
      fun r _ => by ring
    rw [sum_congr rfl this, sum_sub_distrib]
    ring
  have hSF : ∑ r ∈ F, α r / Δ r ≤ C / n := hαC i₀
  have hSF0 : 0 ≤ ∑ r ∈ F, α r / Δ r := sum_nonneg fun r _ => div_nonneg (hα0 r) (hΔ r).le
  have ha_lb : ε / Δ r₀ ≤ a := by
    rw [ha_val, hkey]
    have h1 : (ξ + ε) / Δ r₀ ≤ 1 - inner ℝ w (v r₀) := by
      rw [div_le_iff₀ hD0]; linarith
    have h2 : c * (ξ * ∑ r ∈ F, α r / Δ r) ≤ ξ / Δ r₀ := by
      have : c * (ξ * (C / n)) = ξ / Δ r₀ := by rw [hc]; field_simp
      rw [← this]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSF hξ) hcpos.le
    have : (ξ + ε) / Δ r₀ = ξ / Δ r₀ + ε / Δ r₀ := add_div _ _ _
    linarith
  have hapos : 0 < a := lt_of_lt_of_le (div_pos hε hD0) ha_lb
  -- curvature bound
  have hR0 : 0 ≤ R := le_trans (norm_nonneg _) (hR r₀ rfl)
  have hDm : Δ r₀ ≤ Δmax := hΔmax r₀ rfl
  have hΔm0 : 0 < Δmax := lt_of_lt_of_le hD0 hDm
  have hsumα : ∑ r ∈ F, α r ≤ Δmax * (C / n) := by
    calc ∑ r ∈ F, α r ≤ ∑ r ∈ F, Δmax * (α r / Δ r) := by
          refine sum_le_sum fun r hr => ?_
          have hown : own r = i₀ := (mem_filter.1 hr).2
          have hΔr := hΔ r
          rw [mul_div_assoc', le_div_iff₀ hΔr]
          exact (mul_le_mul_of_nonneg_left (hΔmax r hown) (hα0 r)).trans_eq (mul_comm _ _)
      _ = Δmax * ∑ r ∈ F, α r / Δ r := by rw [mul_sum]
      _ ≤ Δmax * (C / n) := mul_le_mul_of_nonneg_left hSF hΔm0.le
  have hu_le : ‖u‖ ≤ 2 * R * Δmax / Δ r₀ := by
    have hηF : ∀ r, r ∉ F → η r = 0 := by
      intro r hr
      have hown : own r ≠ i₀ := fun h => hr (by simp [hF, h])
      have hne : r ≠ r₀ := fun h => hown (h ▸ rfl)
      simp [hη, hown, hne]
    have hu' : u = ∑ r ∈ F, η r • v r := by
      rw [hu]; exact (sum_subset (subset_univ F) fun r _ hr => by rw [hηF r hr, zero_smul]).symm
    have h1 : ‖u‖ ≤ ∑ r ∈ F, |η r| * R := by
      rw [hu']
      refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hR r (mem_filter.1 hr).2) (abs_nonneg _)
    have h2 : ∑ r ∈ F, |η r| ≤ 1 + c * ∑ r ∈ F, α r := by
      have : ∀ r ∈ F, |η r| ≤ (if r = r₀ then 1 else 0) + c * α r := by
        intro r hr
        have hown : own r = i₀ := (mem_filter.1 hr).2
        simp only [hη, hown, if_true]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (mul_nonneg hcpos.le (hα0 r))]
        gcongr
        split_ifs <;> simp
      refine (sum_le_sum this).trans (le_of_eq ?_)
      rw [sum_add_distrib, sum_ite_eq' F r₀, if_pos hr₀F, mul_sum]
    have h3 : c * ∑ r ∈ F, α r ≤ Δmax / Δ r₀ := by
      calc c * ∑ r ∈ F, α r ≤ c * (Δmax * (C / n)) := mul_le_mul_of_nonneg_left hsumα hcpos.le
        _ = Δmax / Δ r₀ := by rw [hc]; field_simp
    have h4 : 1 ≤ Δmax / Δ r₀ := by rw [le_div_iff₀ hD0]; linarith
    calc ‖u‖ ≤ ∑ r ∈ F, |η r| * R := h1
      _ = (∑ r ∈ F, |η r|) * R := by rw [sum_mul]
      _ ≤ (1 + Δmax / Δ r₀) * R := mul_le_mul_of_nonneg_right (h2.trans (by linarith)) hR0
      _ ≤ (2 * (Δmax / Δ r₀)) * R := mul_le_mul_of_nonneg_right (by linarith) hR0
      _ = 2 * R * Δmax / Δ r₀ := by ring
  set B : ℝ := 4 * R ^ 2 * Δmax ^ 2 / Δ r₀ ^ 2 with hB
  have huB : ‖u‖ ^ 2 ≤ B := by
    have := pow_le_pow_left₀ (norm_nonneg _) hu_le 2
    rw [hB]; refine this.trans (le_of_eq ?_); ring
  -- feasibility of any step 0 ≤ β ≤ D
  set D : ℝ := C * Δ r₀ / n with hDdef
  have hDpos : 0 < D := div_pos (mul_pos hC hD0) hnR
  have hcD : c * D = 1 := by rw [hc, hDdef]; field_simp
  have hfeas : ∀ β, 0 ≤ β → β ≤ D →
      (∀ r, 0 ≤ α r + β * η r) ∧
      (∀ i, ∑ r ∈ univ.filter (fun r => own r = i), (α r + β * η r) / Δ r ≤ C / n) := by
    intro β hβ0 hβD
    have hκ : β * c ≤ 1 := by
      calc β * c ≤ D * c := mul_le_mul_of_nonneg_right hβD hcpos.le
        _ = 1 := by rw [mul_comm, hcD]
    refine ⟨fun r => ?_, fun i => ?_⟩
    · simp only [hη]
      by_cases hr : r = r₀
      · subst hr; simp [hr₀, hβ0]
      · rw [if_neg hr]
        split_ifs with ho
        · have : α r + β * (0 - c * α r) = α r * (1 - β * c) := by ring
          rw [this]; exact mul_nonneg (hα0 r) (by linarith)
        · simp [hα0 r]
    · by_cases hi : i = i₀
      · subst hi
        have e : ∀ r ∈ univ.filter (fun r => own r = own r₀), (α r + β * η r) / Δ r =
            (1 - β * c) * (α r / Δ r) + (if r = r₀ then β / Δ r₀ else 0) := by
          intro r hr
          have hown : own r = i₀ := (mem_filter.1 hr).2
          simp only [hη, hown, if_true]
          by_cases h : r = r₀
          · subst h; simp [hr₀]
          · simp only [if_neg h]; ring
        rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, sum_ite_eq' _ r₀, if_pos hr₀F]
        have h1 : (1 - β * c) * ∑ r ∈ F, α r / Δ r ≤ (1 - β * c) * (C / n) :=
          mul_le_mul_of_nonneg_left hSF (by linarith)
        have h2 : (1 - β * c) * (C / n) + β / Δ r₀ = C / n := by rw [hc]; field_simp; ring
        linarith
      · have e : ∀ r ∈ univ.filter (fun r => own r = i), (α r + β * η r) / Δ r = α r / Δ r := by
          intro r hr
          have hown : own r = i := (mem_filter.1 hr).2
          have hne : r ≠ r₀ := fun h => hi (by rw [← hown, h])
          have hne' : own r ≠ i₀ := fun h => hi (hown ▸ h)
          simp [hη, hne, hne']
        rw [sum_congr rfl e]; exact hαC i
  -- choose the step
  have hT1 : C * ε / n ≤ D * a := by
    calc C * ε / n = D * (ε / Δ r₀) := by rw [hDdef]; field_simp
      _ ≤ D * a := mul_le_mul_of_nonneg_left ha_lb hDpos.le
  rcases (show (0 : ℝ) ≤ B by positivity).eq_or_lt with hB0 | hBpos
  · -- zero curvature: take the full step
    refine ⟨fun r => α r + D * η r, (hfeas D hDpos.le le_rfl).1, (hfeas D hDpos.le le_rfl).2, ?_⟩
    rw [hgain]
    have hu0 : ‖u‖ ^ 2 = 0 := le_antisymm (hB0 ▸ huB) (sq_nonneg _)
    rw [hu0]
    have : min (C * ε / (2 * n)) (ε ^ 2 / (8 * Δmax ^ 2 * R ^ 2)) ≤ C * ε / (2 * n) := min_le_left _ _
    have h2 : C * ε / (2 * n) ≤ C * ε / n := by
      rw [div_le_div_iff₀ (by positivity) hnR]; nlinarith [mul_pos hC hε]
    nlinarith
  · set β := min D (a / B) with hβ
    have hβ0 : 0 ≤ β := le_min hDpos.le (div_pos hapos hBpos).le
    refine ⟨fun r => α r + β * η r, (hfeas β hβ0 (min_le_left _ _)).1,
      (hfeas β hβ0 (min_le_left _ _)).2, ?_⟩
    rw [hgain]
    have hβB : β * B ≤ a := by
      calc β * B ≤ a / B * B := mul_le_mul_of_nonneg_right (min_le_right _ _) hBpos.le
        _ = a := by field_simp
    have hg1 : β * a / 2 ≤ β * a - β ^ 2 / 2 * ‖u‖ ^ 2 := by
      have : β ^ 2 / 2 * ‖u‖ ^ 2 ≤ β ^ 2 / 2 * B := by gcongr
      nlinarith [mul_le_mul_of_nonneg_left hβB hβ0]
    refine le_trans ?_ hg1
    rcases le_total D (a / B) with h | h
    · have : β = D := min_eq_left h
      rw [this]
      calc min (C * ε / (2 * n)) (ε ^ 2 / (8 * Δmax ^ 2 * R ^ 2)) ≤ C * ε / (2 * n) := min_le_left _ _
        _ = (C * ε / n) / 2 := by ring
        _ ≤ D * a / 2 := by linarith
    · have : β = a / B := min_eq_right h
      rw [this]
      have hRpos : 0 < R := by
        rcases hR0.eq_or_lt with h0 | h0
        · exfalso; rw [hB, ← h0] at hBpos; simp at hBpos
        · exact h0
      calc min (C * ε / (2 * n)) (ε ^ 2 / (8 * Δmax ^ 2 * R ^ 2))
          ≤ ε ^ 2 / (8 * Δmax ^ 2 * R ^ 2) := min_le_right _ _
        _ = (ε / Δ r₀) ^ 2 / B / 2 := by rw [hB]; field_simp; ring
        _ ≤ a ^ 2 / B / 2 := by
            gcongr
        _ = a / B * a / 2 := by ring
