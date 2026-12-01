-- Prove2me | solution 1 for BOLDSelect.Balance.normal_optimal_total_balance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T03:40:43.783813+00:00
-- url     : https://prove2.me/submissions/7618e530-7020-4082-adf7-71856d01701a

import Mathlib

open Finset Filter Topology

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (μ s α : Fin M → ℝ) (xstar : Fin M)
    (hs : ∀ x, 0 < s x) (hμ : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hα : ∀ x, 0 < α x) (hα1 : ∑ x, α x = 1) (x0 : Fin M) (hx0 : x0 ≠ xstar)
    (hopt : ∀ β : Fin M → ℝ, (∀ x, 0 < β x) → ∑ x, β x = 1 → ∃ y, y ≠ xstar ∧ ∀ x, x ≠ xstar →
      (μ y - μ xstar) ^ 2 / (2 * (s xstar / β xstar + s y / β y)) ≤
      (μ x - μ xstar) ^ 2 / (2 * (s xstar / α xstar + s x / α x))) :
    α xstar ^ 2 / s xstar = ∑ x ∈ univ.erase xstar, α x ^ 2 / s x := by
  set S := univ.erase xstar with hS
  have hx0S : x0 ∈ S := mem_erase.2 ⟨hx0, mem_univ _⟩
  set T := ∑ x ∈ S, α x ^ 2 / s x with hT
  have hTpos : 0 < T := sum_pos (fun x _ => by have := hα x; have := hs x; positivity) ⟨x0, hx0S⟩
  have ha := hα xstar
  have hss := hs xstar
  by_contra hne
  -- direction of the perturbation
  obtain ⟨σ, hσ1, hσ⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      σ * (s xstar / α xstar ^ 2 - 1 / T) < 0 := by
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have : 1 / T < s xstar / α xstar ^ 2 := by
        rw [div_lt_div_iff₀ hTpos (by positivity)]
        rw [div_lt_iff₀ hss] at h; linarith
      linarith
    · refine ⟨1, Or.inl rfl, ?_⟩
      have : s xstar / α xstar ^ 2 < 1 / T := by
        rw [div_lt_div_iff₀ (by positivity) hTpos]
        rw [lt_div_iff₀ hss] at h; linarith
      linarith
  obtain ⟨c, hc⟩ : ∃ c : Fin M → ℝ, ∀ w, c w = α w ^ 2 / s w / T := ⟨_, fun _ => rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ → Fin M → ℝ, ∀ ε w,
      β ε w = if w = xstar then α xstar - σ * ε else α w + σ * ε * c w := ⟨_, fun _ _ => rfl⟩
  have hβsum : ∀ ε, ∑ w, β ε w = 1 := fun ε => by
    rw [← add_sum_erase univ _ (mem_univ xstar)]
    have h1 : ∀ w ∈ S, β ε w = α w + σ * ε * c w := fun w hw => by
      rw [hβ, if_neg (ne_of_mem_erase hw)]
    rw [sum_congr rfl h1, sum_add_distrib, ← mul_sum, hβ, if_pos rfl]
    have h2 : ∑ w ∈ S, c w = 1 := by
      simp only [hc]; rw [← sum_div, div_self hTpos.ne']
    rw [h2]
    have := add_sum_erase univ α (mem_univ xstar)
    rw [hα1] at this
    linarith
  -- eventually all entries are positive
  have hpos_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ w, 0 < β ε w := by
    rw [eventually_all]; intro w
    have hcont : ContinuousAt (fun ε => β ε w) 0 := by
      have : (fun ε => β ε w) = fun ε => if w = xstar then α xstar - σ * ε else α w + σ * ε * c w := by
        funext ε; rw [hβ]
      rw [this]; split_ifs <;> fun_prop
    have h0 : 0 < β 0 w := by rw [hβ]; split_ifs <;> simp [hα]
    exact hcont.eventually (lt_mem_nhds h0)
  -- eventually the bracket has the sign of `σ (s*/α*² - 1/Σ)`
  have hg_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ S,
      σ * (s xstar / (α xstar * (α xstar - σ * ε)) - α x / (T * (α x + σ * ε * c x))) < 0 := by
    have : ∀ x ∈ S, ∀ᶠ ε in 𝓝 (0 : ℝ),
        σ * (s xstar / (α xstar * (α xstar - σ * ε)) - α x / (T * (α x + σ * ε * c x))) < 0 := by
      intro x hx
      have hax := hα x
      have hcont : ContinuousAt (fun ε : ℝ =>
          σ * (s xstar / (α xstar * (α xstar - σ * ε)) - α x / (T * (α x + σ * ε * c x)))) 0 := by
        have h1 : α xstar * (α xstar - σ * 0) ≠ 0 := by simp; exact ha.ne'
        have h2 : T * (α x + σ * 0 * c x) ≠ 0 := by simp; exact ⟨hTpos.ne', hax.ne'⟩
        fun_prop (disch := assumption)
      have h0 : σ * (s xstar / (α xstar * (α xstar - σ * 0)) - α x / (T * (α x + σ * 0 * c x))) < 0 := by
        have e : s xstar / (α xstar * (α xstar - σ * 0)) - α x / (T * (α x + σ * 0 * c x)) =
            s xstar / α xstar ^ 2 - 1 / T := by
          simp only [mul_zero, zero_mul, sub_zero, add_zero]
          have := hax.ne'; have := hTpos.ne'; have := ha.ne'
          field_simp
        rw [e]; exact hσ
      exact hcont.eventually (gt_mem_nhds h0)
    exact (eventually_all_finset S).2 this
  obtain ⟨ε, ⟨hεpos_all, hεg⟩, hε0⟩ :=
    ((hpos_ev.and hg_ev).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hε : 0 < ε := hε0
  obtain ⟨y, hy, hyle⟩ := hopt (β ε) hεpos_all (hβsum ε)
  have hyS : y ∈ S := mem_erase.2 ⟨hy, mem_univ y⟩
  have hle := hyle y hy
  -- but `Γ_y` strictly increased
  have hbx : β ε xstar = α xstar - σ * ε := by rw [hβ, if_pos rfl]
  have hby : β ε y = α y + σ * ε * c y := by rw [hβ, if_neg hy]
  have hbxpos := hεpos_all xstar
  have hbypos := hεpos_all y
  rw [hbx] at hbxpos; rw [hby] at hbypos
  have hay := hα y
  have hsy := hs y
  have hD : (s xstar / (α xstar - σ * ε) + s y / (α y + σ * ε * c y)) -
      (s xstar / α xstar + s y / α y) =
      ε * (σ * (s xstar / (α xstar * (α xstar - σ * ε)) - α y / (T * (α y + σ * ε * c y)))) := by
    rw [hc y]
    have h1 := hbxpos.ne'; have h2 := hbypos.ne'; rw [hc y] at h2
    have h3 := hTpos.ne'; have h4 := hay.ne'; have h5 := hsy.ne'; have h6 := ha.ne'
    have h7 : s y * T + σ * ε * α y ≠ 0 := by
      have e : s y * T + σ * ε * α y = (α y + σ * ε * (α y ^ 2 / s y / T)) * (s y * T / α y) := by
        field_simp
      rw [e]
      have : 0 < α y + σ * ε * (α y ^ 2 / s y / T) := by rw [← hc y]; exact hbypos
      have : 0 < s y * T / α y := by positivity
      positivity
    field_simp
    ring
  have hneg : ε * (σ * (s xstar / (α xstar * (α xstar - σ * ε)) - α y / (T * (α y + σ * ε * c y)))) < 0 :=
    mul_neg_of_pos_of_neg hε (hεg y hyS)
  have hdpos : 0 < (μ y - μ xstar) ^ 2 := by have := hμ y hy; nlinarith
  have hlt : (μ y - μ xstar) ^ 2 / (2 * (s xstar / α xstar + s y / α y)) <
      (μ y - μ xstar) ^ 2 / (2 * (s xstar / β ε xstar + s y / β ε y)) := by
    rw [hbx, hby]
    apply div_lt_div_of_pos_left hdpos (by positivity)
    linarith
  linarith


