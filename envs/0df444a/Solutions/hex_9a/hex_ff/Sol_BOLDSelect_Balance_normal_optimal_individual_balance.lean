-- Prove2me | solution 1 for BOLDSelect.Balance.normal_optimal_individual_balance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T03:36:18.791411+00:00
-- url     : https://prove2.me/submissions/3a846653-9dc6-44a8-b430-adb4532df0d9

import Mathlib

open Finset Filter Topology

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (μ s α : Fin M → ℝ) (xstar : Fin M)
    (hs : ∀ x, 0 < s x) (hμ : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hα : ∀ x, 0 < α x) (hα1 : ∑ x, α x = 1)
    (hopt : ∀ β : Fin M → ℝ, (∀ x, 0 < β x) → ∑ x, β x = 1 → ∃ y, y ≠ xstar ∧ ∀ x, x ≠ xstar →
      (μ y - μ xstar) ^ 2 / (2 * (s xstar / β xstar + s y / β y)) ≤
      (μ x - μ xstar) ^ 2 / (2 * (s xstar / α xstar + s x / α x))) :
    ∀ x y, x ≠ xstar → y ≠ xstar →
      (μ x - μ xstar) ^ 2 / (2 * (s xstar / α xstar + s x / α x)) =
      (μ y - μ xstar) ^ 2 / (2 * (s xstar / α xstar + s y / α y)) := by
  obtain ⟨G, hG⟩ : ∃ G : (Fin M → ℝ) → Fin M → ℝ, ∀ γ w,
      G γ w = (μ w - μ xstar) ^ 2 / (2 * (s xstar / γ xstar + s w / γ w)) := ⟨_, fun _ _ => rfl⟩
  simp only [← hG] at hopt ⊢
  have hd : ∀ w, w ≠ xstar → 0 < (μ w - μ xstar) ^ 2 := fun w hw => by
    have := hμ w hw; nlinarith
  -- strict monotonicity of `G` in the own allocation
  have hmono : ∀ γ γ' : Fin M → ℝ, ∀ w, w ≠ xstar → γ' xstar = γ xstar → 0 < γ xstar →
      0 < γ w → γ w < γ' w → G γ w < G γ' w := by
    intro γ γ' w hw h0 hx hw0 hlt
    rw [hG, hG, h0]
    have hsx := hs xstar; have hsw := hs w; have := hw0.trans hlt
    apply div_lt_div_of_pos_left (hd w hw) (by positivity)
    have : s w / γ' w < s w / γ w := div_lt_div_of_pos_left hsw hw0 hlt
    linarith
  intro x y hx hy
  by_contra hne
  set S := univ.erase xstar with hS
  have hSne : S.Nonempty := ⟨x, mem_erase.2 ⟨hx, mem_univ x⟩⟩
  obtain ⟨y0, hy0S, hy0⟩ := exists_min_image S (G α) hSne
  set m := G α y0 with hm
  -- some `z` strictly above the minimum
  obtain ⟨z, hzS, hz⟩ : ∃ z ∈ S, m < G α z := by
    by_contra hall
    push Not at hall
    have h1 := le_antisymm (hall x (mem_erase.2 ⟨hx, mem_univ x⟩)) (hy0 x (mem_erase.2 ⟨hx, mem_univ x⟩))
    have h2 := le_antisymm (hall y (mem_erase.2 ⟨hy, mem_univ y⟩)) (hy0 y (mem_erase.2 ⟨hy, mem_univ y⟩))
    exact hne (h1.trans h2.symm)
  have hz' : z ≠ xstar := ne_of_mem_erase hzS
  set R := S.erase z with hR
  have hy0R : y0 ∈ R := mem_erase.2 ⟨fun h => by rw [h] at hm; rw [hm] at hz; exact lt_irrefl _ hz, hy0S⟩
  set k : ℝ := (R.card : ℝ) with hk
  have hk0 : 0 < k := by rw [hk]; exact_mod_cast card_pos.2 ⟨y0, hy0R⟩
  -- the perturbation
  obtain ⟨c, hc⟩ : ∃ c : Fin M → ℝ, ∀ w, c w = if w = z then -1 else if w = xstar then 0 else 1 / k :=
    ⟨_, fun _ => rfl⟩
  have hcsum : ∑ w, c w = 0 := by
    rw [← add_sum_erase univ c (mem_univ xstar), ← add_sum_erase S c hzS]
    have h1 : c xstar = 0 := by rw [hc]; simp [Ne.symm hz']
    have h2 : c z = -1 := by rw [hc]; simp
    have h3 : ∀ w ∈ R, c w = 1 / k := fun w hw => by
      have hwz : w ≠ z := ne_of_mem_erase hw
      have hwx : w ≠ xstar := ne_of_mem_erase (mem_of_mem_erase hw)
      rw [hc]; simp [hwz, hwx]
    rw [h1, h2, sum_congr rfl h3, sum_const, nsmul_eq_mul, ← hk]
    field_simp; ring
  obtain ⟨β, hβ⟩ : ∃ β : ℝ → Fin M → ℝ, ∀ ε w, β ε w = α w + ε * c w := ⟨_, fun _ _ => rfl⟩
  have hβx : ∀ ε, β ε xstar = α xstar := fun ε => by rw [hβ, hc]; simp [Ne.symm hz']
  have hβz : ∀ ε, β ε z = α z - ε := fun ε => by rw [hβ, hc]; simp; ring
  have hβsum : ∀ ε, ∑ w, β ε w = 1 := fun ε => by
    simp only [hβ]; rw [sum_add_distrib, ← mul_sum, hcsum, mul_zero, add_zero, hα1]
  -- `G (β ε) z` is close to `G α z` for small `ε`
  have hcont : ContinuousAt (fun ε => G (β ε) z) 0 := by
    have hfun : (fun ε => G (β ε) z) = fun ε =>
        (μ z - μ xstar) ^ 2 / (2 * (s xstar / α xstar + s z / (α z - ε))) := by
      funext ε; rw [hG, hβx, hβz]
    rw [hfun]
    have hαz := hα z
    have : (2 * (s xstar / α xstar + s z / (α z - 0))) ≠ 0 := by
      have := hs xstar; have := hs z; have := hα xstar; simp; positivity
    fun_prop (disch := first | assumption | (simp; exact (hα z).ne'))
  have hG0 : G (β 0) z = G α z := by
    congr 1; funext w; rw [hβ]; ring
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), m < G (β ε) z ∧ ε < α z := by
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), m < G (β ε) z :=
      hcont.eventually (lt_mem_nhds (by show m < G (β 0) z; rw [hG0]; exact hz))
    have h2 : ∀ᶠ ε in 𝓝 (0 : ℝ), ε < α z := gt_mem_nhds (hα z)
    exact (h1.and h2).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, ⟨hεG, hεα⟩, hεpos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hεpos' : 0 < ε := hεpos
  have hβpos : ∀ w, 0 < β ε w := fun w => by
    rw [hβ, hc]
    split_ifs with h1 h2
    · subst h1; linarith
    · simpa using hα w
    · have := hα w; positivity
  obtain ⟨y', hy'x, hy'le⟩ := hopt (β ε) hβpos (hβsum ε)
  have hle := hy'le y0 (ne_of_mem_erase hy0S)
  -- but every `G (β ε) y'` exceeds `m`
  by_cases hyz : y' = z
  · subst hyz; linarith
  · have hy'R : y' ∈ R := mem_erase.2 ⟨hyz, mem_erase.2 ⟨hy'x, mem_univ y'⟩⟩
    have hlt : G α y' < G (β ε) y' := by
      apply hmono α (β ε) y' hy'x (hβx ε) (hα _) (hα _)
      rw [hβ, hc, if_neg hyz, if_neg hy'x]
      have : 0 < ε * (1 / k) := mul_pos hεpos' (one_div_pos.2 hk0)
      linarith
    have := hy0 y' (mem_erase.2 ⟨hy'x, mem_univ y'⟩)
    linarith


