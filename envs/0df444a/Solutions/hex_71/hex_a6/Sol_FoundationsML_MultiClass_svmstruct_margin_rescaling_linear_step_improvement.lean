-- Prove2me | solution 1 for FoundationsML.MultiClass.svmstruct_margin_rescaling_linear_step_improvement
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:26:23.746127+00:00
-- url     : https://prove2.me/submissions/f1447320-5802-4abf-ad69-f6836547c531

import Mathlib

open Finset

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : Type*} [Fintype I] [DecidableEq I]
    (n : ℕ) (hn : 0 < n) (C : ℝ) (hC : 0 < C) (own : I → Fin n) (v : I → E) (Δ : I → ℝ)
    (α : I → ℝ) (hα0 : ∀ r, 0 ≤ α r)
    (hαC : ∀ i, ∑ r ∈ univ.filter (fun r => own r = i), α r ≤ C / n)
    (r₀ : I) (hr₀ : α r₀ = 0) (ξ ε R : ℝ) (hξ : 0 ≤ ξ) (hε : 0 < ε)
    (hR : ∀ r, own r = own r₀ → ‖v r‖ ≤ R)
    (hact : ∀ r, own r = own r₀ → 0 < α r → Δ r - inner ℝ (∑ q, α q • v q) (v r) = ξ)
    (hviol : ξ + ε ≤ Δ r₀ - inner ℝ (∑ q, α q • v q) (v r₀)) :
    let Θ : (I → ℝ) → ℝ := fun a => ∑ r, Δ r * a r - 1 / 2 * ‖∑ r, a r • v r‖ ^ 2
    ∃ α' : I → ℝ, (∀ r, 0 ≤ α' r) ∧
      (∀ i, ∑ r ∈ univ.filter (fun r => own r = i), α' r ≤ C / n) ∧
      min (C * ε / (2 * n)) (ε ^ 2 / (8 * R ^ 2)) ≤ Θ α' - Θ α := by
  intro Θ
  set i₀ := own r₀
  set w : E := ∑ q, α q • v q with hw
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set c : ℝ := n / C with hc
  have hcpos : 0 < c := div_pos hnR hC
  set F := univ.filter (fun r => own r = i₀) with hF
  have hr₀F : r₀ ∈ F := by simp [hF, i₀]
  set η : I → ℝ := fun r => (if r = r₀ then 1 else 0) - (if own r = i₀ then c * α r else 0) with hη
  set u : E := ∑ r, η r • v r with hu
  set a : ℝ := ∑ r, Δ r * η r - inner ℝ w u with ha
  have hgain : ∀ β : ℝ, Θ (fun r => α r + β * η r) - Θ α = β * a - β ^ 2 / 2 * ‖u‖ ^ 2 := by
    intro β
    simp only [Θ]
    have e1 : ∑ r, (α r + β * η r) • v r = w + β • u := by
      simp only [add_smul, sum_add_distrib, hw, hu, smul_sum, mul_smul]
    have e2 : ∑ r, Δ r * (α r + β * η r) = ∑ r, Δ r * α r + β * ∑ r, Δ r * η r := by
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun r _ => by ring
    rw [e1, e2, norm_add_sq_real, norm_smul, real_inner_smul_right,
      Real.norm_eq_abs, mul_pow, sq_abs, ha]
    ring
  have hsumF : ∀ f : I → ℝ, ∑ r, (if own r = i₀ then f r else 0) = ∑ r ∈ F, f r := by
    intro f; rw [hF, sum_filter]
  have hkey : ∑ r ∈ F, α r * (Δ r - inner ℝ w (v r)) = ξ * ∑ r ∈ F, α r := by
    rw [mul_sum]
    refine sum_congr rfl fun r hr => ?_
    have hown : own r = i₀ := (mem_filter.1 hr).2
    rcases (hα0 r).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [hact r hown h]; ring
  have ha_val : a = (Δ r₀ - inner ℝ w (v r₀)) - c * ∑ r ∈ F, α r * (Δ r - inner ℝ w (v r)) := by
    have hrhs : c * ∑ r ∈ F, α r * (Δ r - inner ℝ w (v r)) =
        ∑ r ∈ F, Δ r * (c * α r) - ∑ r ∈ F, c * α r * inner ℝ w (v r) := by
      rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun r _ => by ring
    rw [hrhs, ha, hu, inner_sum]
    simp only [real_inner_smul_right, hη, mul_sub, sub_mul, sum_sub_distrib, mul_ite, ite_mul,
      mul_one, one_mul, mul_zero, zero_mul, sum_ite_eq', mem_univ, if_true]
    rw [hsumF, hsumF]
    ring
  have hSF : ∑ r ∈ F, α r ≤ C / n := hαC i₀
  have hSF0 : 0 ≤ ∑ r ∈ F, α r := sum_nonneg fun r _ => hα0 r
  have ha_lb : ε ≤ a := by
    rw [ha_val, hkey]
    have h2 : c * (ξ * ∑ r ∈ F, α r) ≤ ξ := by
      calc c * (ξ * ∑ r ∈ F, α r) ≤ c * (ξ * (C / n)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSF hξ) hcpos.le
        _ = ξ := by rw [hc]; field_simp
    linarith
  have hapos : 0 < a := lt_of_lt_of_le hε ha_lb
  have hR0 : 0 ≤ R := le_trans (norm_nonneg _) (hR r₀ rfl)
  have hu_le : ‖u‖ ≤ 2 * R := by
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
    have h3 : c * ∑ r ∈ F, α r ≤ 1 := by
      calc c * ∑ r ∈ F, α r ≤ c * (C / n) := mul_le_mul_of_nonneg_left hSF hcpos.le
        _ = 1 := by rw [hc]; field_simp
    calc ‖u‖ ≤ ∑ r ∈ F, |η r| * R := h1
      _ = (∑ r ∈ F, |η r|) * R := by rw [sum_mul]
      _ ≤ 2 * R := by nlinarith
  set B : ℝ := 4 * R ^ 2 with hB
  have huB : ‖u‖ ^ 2 ≤ B := by
    have := pow_le_pow_left₀ (norm_nonneg _) hu_le 2
    rw [hB]; refine this.trans (le_of_eq ?_); ring
  set D : ℝ := C / n with hDdef
  have hDpos : 0 < D := div_pos hC hnR
  have hcD : c * D = 1 := by rw [hc, hDdef]; field_simp
  have hfeas : ∀ β, 0 ≤ β → β ≤ D →
      (∀ r, 0 ≤ α r + β * η r) ∧
      (∀ i, ∑ r ∈ univ.filter (fun r => own r = i), (α r + β * η r) ≤ C / n) := by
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
        have e : ∀ r ∈ univ.filter (fun r => own r = i₀), (α r + β * η r) =
            (1 - β * c) * α r + (if r = r₀ then β else 0) := by
          intro r hr
          have hown : own r = i₀ := (mem_filter.1 hr).2
          simp only [hη, hown, if_true]
          by_cases h : r = r₀
          · subst h; simp [hr₀]
          · simp only [if_neg h]; ring
        rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, sum_ite_eq' _ r₀, if_pos hr₀F]
        have h1 : (1 - β * c) * ∑ r ∈ F, α r ≤ (1 - β * c) * (C / n) :=
          mul_le_mul_of_nonneg_left hSF (by linarith)
        have h2 : (1 - β * c) * (C / n) + β = C / n := by rw [hc]; field_simp; ring
        linarith
      · have e : ∀ r ∈ univ.filter (fun r => own r = i), (α r + β * η r) = α r := by
          intro r hr
          have hown : own r = i := (mem_filter.1 hr).2
          have hne : r ≠ r₀ := fun h => hi (by rw [← hown, h])
          have hne' : own r ≠ i₀ := fun h => hi (hown ▸ h)
          simp [hη, hne, hne']
        rw [sum_congr rfl e]; exact hαC i
  have hT1 : C * ε / n ≤ D * a := by
    calc C * ε / n = D * ε := by rw [hDdef]; ring
      _ ≤ D * a := mul_le_mul_of_nonneg_left ha_lb hDpos.le
  rcases (show (0 : ℝ) ≤ B by positivity).eq_or_lt with hB0 | hBpos
  · refine ⟨fun r => α r + D * η r, (hfeas D hDpos.le le_rfl).1, (hfeas D hDpos.le le_rfl).2, ?_⟩
    rw [hgain]
    have hu0 : ‖u‖ ^ 2 = 0 := le_antisymm (hB0 ▸ huB) (sq_nonneg _)
    rw [hu0]
    have : min (C * ε / (2 * n)) (ε ^ 2 / (8 * R ^ 2)) ≤ C * ε / (2 * n) := min_le_left _ _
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
      calc min (C * ε / (2 * n)) (ε ^ 2 / (8 * R ^ 2)) ≤ C * ε / (2 * n) := min_le_left _ _
        _ = (C * ε / n) / 2 := by ring
        _ ≤ D * a / 2 := by linarith
    · have : β = a / B := min_eq_right h
      rw [this]
      calc min (C * ε / (2 * n)) (ε ^ 2 / (8 * R ^ 2))
          ≤ ε ^ 2 / (8 * R ^ 2) := min_le_right _ _
        _ = ε ^ 2 / B / 2 := by rw [hB]; field_simp; ring
        _ ≤ a ^ 2 / B / 2 := by gcongr
        _ = a / B * a / 2 := by ring
