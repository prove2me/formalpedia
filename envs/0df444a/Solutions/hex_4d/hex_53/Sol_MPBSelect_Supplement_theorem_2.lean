-- Prove2me | solution 1 for MPBSelect.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:16:03.65586+00:00
-- url     : https://prove2.me/submissions/53b4c1a1-a908-4d87-b657-98093c13e64a

import Mathlib
import Definitions.hex_1e.hex_3e.Def_MPBSelect_feasibleSet
import Definitions.hex_ec.hex_74.Def_MPBSelect_Supplement_ExactRates

open MPBSelect
open MPBSelect.Supplement

/-- **Theorem 2 (balance-weight relaxation).**
Kim, Kim, Song, *Selection of the Most Probable Best*, arXiv:2207.07533v2, Theorem 2,
p.15, equation (17).

For every fixed feasible allocation, the exact false-selection rate is at least the minimum of
`W_i(θ_b) G̃_i(θ_b)` over `Ξ`, with the exact two branches and constants of (17). -/
theorem solution {k B : ℕ} (P : MPBSelect.Problem k B)
    (α : Fin k → Fin B → ℝ) (hα : α ∈ MPBSelect.feasibleSet k B) :
    weightedExactRate P α ≤ exactFSRate P α := by
      classical
      have hαnn : ∀ i b, 0 ≤ α i b := hα.2
      -- nonnegativity of inner rates
      have hG : ∀ i b, 0 ≤ exactInnerRate P α i b := by
        intro i b
        apply Real.sInf_nonneg
        rintro z ⟨x, -, rfl⟩
        unfold exactInnerIntegrand
        have h1 : ∀ l, 0 ≤ α l b / (2 * P.lam l b ^ 2) := fun l =>
          div_nonneg (hαnn l b) (by have := P.lam_pos l b; positivity)
        have h2 : 0 ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin k => l ≠ P.ib b ∧ P.y l b < P.y i b),
          α l b / (2 * P.lam l b ^ 2) * (max (x - P.y l b) 0) ^ 2 :=
          Finset.sum_nonneg fun l _ => mul_nonneg (h1 l) (sq_nonneg _)
        have h3 := mul_nonneg (h1 (P.ib b)) (sq_nonneg (x - P.y (P.ib b) b))
        have h4 := mul_nonneg (h1 i) (sq_nonneg (x - P.y i b))
        linarith
      set G := exactInnerRate P α with hGdef
      set m := weightedExactRate P α with hmdef
      have hm : ∀ x ∈ P.Xi, m ≤ P.W x.1 x.2 * G x.1 x.2 := by
        intro x hx
        rw [hmdef]
        exact Finset.inf'_le (fun x : Fin k × Fin B => P.W x.1 x.2 * exactInnerRate P α x.1 x.2) hx
      have hdpos : ∀ j, j ≠ P.istar → 0 < P.d j := fun j hj => by
        have := P.istar_spec j hj
        unfold MPBSelect.Problem.d; linarith
      have hminD : ∀ j, j ≠ P.istar → P.minD ≤ P.d j := fun j hj =>
        Finset.inf'_le _ (by simp [hj])
      have hminDpos : 0 < P.minD := by
        unfold MPBSelect.Problem.minD
        rw [Finset.lt_inf'_iff]
        intro j hj
        exact hdpos j (by simpa using hj)
      have key : ∀ (d A pp cc : ℝ), 0 < pp → 0 ≤ cc → A * cc ≤ d * pp →
          max (A / pp) 1 * cc ≤ max d cc := by
        intro d A pp cc hpp hcc h
        rw [max_mul_of_nonneg _ _ hcc]
        apply max_le_max _ (by simp)
        rw [div_mul_eq_mul_div, div_le_iff₀ hpp]; exact h
      have hne : ∃ j : Fin k, j ≠ P.istar := by
        have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr P.two_le_k
        exact exists_ne P.istar
      unfold exactFSRate
      apply le_csInf
      · obtain ⟨j, hj⟩ := hne
        exact ⟨_, j, hj, rfl⟩
      rintro z ⟨j, hj, rfl⟩
      unfold exactOuterRate
      apply le_csInf
      · refine ⟨_, fun _ => j, ?_, rfl⟩
        simp [badMappings, mappingGap, MPBSelect.prefProb, hj, P.p_sum]
      rintro z ⟨M, hM, rfl⟩
      have hgap : mappingGap P M j ≤ 0 := by simpa [badMappings] using hM
      set d := P.d j with hddef
      have hd : 0 < d := hdpos j hj
      -- rewrite the sum
      have himg : misspecified P M =
          (Finset.univ.filter fun b => M b ≠ P.ib b).image (fun b => (M b, b)) := by
        ext ⟨i, b⟩
        simp only [misspecified, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Prod.mk.injEq]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨b, by rw [h1]; exact h2, h1, rfl⟩
        · rintro ⟨b', h1, h2, rfl⟩; exact ⟨h2, h2 ▸ h1⟩
      rw [himg, Finset.sum_image (fun b1 _ b2 _ h => (Prod.mk.inj h).2), Finset.sum_filter]
      set f : Fin B → ℝ := fun b => if M b ≠ P.ib b then G (M b) b else 0 with hfdef
      set c : Fin B → ℝ := fun b =>
        (if P.ib b = P.istar ∧ M b ≠ P.istar then P.p b else 0) +
        (if M b = j ∧ P.ib b ≠ j then P.p b else 0) with hcdef
      have hf0 : ∀ b, 0 ≤ f b := fun b => by
        simp only [hfdef]; split_ifs
        · exact hG _ _
        · exact le_rfl
      have hc0 : ∀ b, 0 ≤ c b := fun b => by
        have := P.p_pos b
        simp only [hcdef]; split_ifs <;> linarith
      -- per-b claim
      have hper : ∀ b, 0 < c b → (M b, b) ∈ P.Xi ∧ M b ≠ P.ib b ∧
          P.W (M b) b * c b ≤ max d (c b) := by
        intro b hcb
        have hp := P.p_pos b
        by_cases h1 : P.ib b = P.istar ∧ M b ≠ P.istar
        · have hMib : M b ≠ P.ib b := by rw [h1.1]; exact h1.2
          refine ⟨by simp [MPBSelect.Problem.Xi, h1.2, hMib], hMib, ?_⟩
          have hW : P.W (M b) b = max (min P.minD (P.d (M b) / 2) / P.p b) 1 := by
            simp [MPBSelect.Problem.W, h1.1]
          rw [hW]
          apply key _ _ _ _ hp (hc0 b)
          by_cases h2 : M b = j
          · have : c b = P.p b + P.p b := by
              simp only [hcdef]
              rw [if_pos h1, if_pos ⟨h2, by rw [h1.1]; exact Ne.symm hj⟩]
            rw [this, h2]
            have := min_le_right P.minD (P.d j / 2)
            nlinarith
          · have : c b = P.p b := by
              simp only [hcdef, if_pos h1, h2, false_and, if_false]; ring
            rw [this]
            have := min_le_left P.minD (P.d (M b) / 2)
            have := hminD j hj
            nlinarith
        · have h2 : M b = j ∧ P.ib b ≠ j := by
            by_contra h2
            simp only [hcdef, if_neg h1, if_neg h2] at hcb
            linarith
          have hib : P.ib b ≠ P.istar := fun h => h1 ⟨h, by rw [h2.1]; exact hj⟩
          have hMib : M b ≠ P.ib b := by rw [h2.1]; exact Ne.symm h2.2
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h2.1]; exact hj, hMib⟩, hMib, ?_⟩
          have hW : P.W (M b) b = max (P.d (M b) / P.p b) 1 := by
            simp [MPBSelect.Problem.W, hib]
          rw [hW]
          apply key _ _ _ _ hp (hc0 b)
          have : c b = P.p b := by
            simp only [hcdef, if_neg h1, if_pos h2]; ring
          rw [this, h2.1]
      have hA : ∀ b, d ≤ c b → m ≤ f b := by
        intro b hb
        obtain ⟨hx, hMib, hWc⟩ := hper b (lt_of_lt_of_le hd hb)
        have hmx := hm _ hx
        simp only at hmx
        have hcpos : 0 < c b := lt_of_lt_of_le hd hb
        rw [max_eq_right hb] at hWc
        have hW1 : P.W (M b) b ≤ 1 := by nlinarith
        have hfb : f b = G (M b) b := by simp [hfdef, hMib]
        rw [hfb]
        have := hG (M b) b
        nlinarith
      have hB : ∀ b, c b < d → m * c b ≤ d * f b := by
        intro b hbd
        rcases (hc0 b).lt_or_eq with hcb | hcb
        · obtain ⟨hx, hMib, hWc⟩ := hper b hcb
          have hmx := hm _ hx
          simp only at hmx
          have hfb : f b = G (M b) b := by simp [hfdef, hMib]
          rw [hfb]
          have := hG (M b) b
          have hWd : P.W (M b) b * c b ≤ max d (c b) := hWc
          rw [max_eq_left hbd.le] at hWd
          nlinarith
        · rw [← hcb]; simp; exact mul_nonneg hd.le (hf0 b)
      -- total mass
      have hpt : ∀ b, ((if P.ib b = P.istar then P.p b else 0) - (if P.ib b = j then P.p b else 0)) -
          ((if M b = P.istar then P.p b else 0) - (if M b = j then P.p b else 0)) ≤ c b := by
        intro b
        have := P.p_pos b
        simp only [hcdef]
        split_ifs <;> first | linarith | grind
      have hsumc : d ≤ ∑ b, c b := by
        have h := Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => hpt b)
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at h
        have : mappingGap P M j = (∑ b, if M b = P.istar then P.p b else 0) -
            ∑ b, if M b = j then P.p b else 0 := rfl
        have h2 : d = (∑ b, if P.ib b = P.istar then P.p b else 0) -
            ∑ b, if P.ib b = j then P.p b else 0 := rfl
        linarith
      -- conclude
      show m ≤ ∑ b, f b
      by_cases hex : ∃ b, d ≤ c b
      · obtain ⟨b, hb⟩ := hex
        exact (hA b hb).trans (Finset.single_le_sum (fun b _ => hf0 b) (Finset.mem_univ b))
      · have hsf : 0 ≤ ∑ b, f b := Finset.sum_nonneg fun b _ => hf0 b
        have hmul : m * ∑ b, c b ≤ d * ∑ b, f b := by
          rw [Finset.mul_sum, Finset.mul_sum]
          push Not at hex
          exact Finset.sum_le_sum fun b _ => hB b (hex b)
        rcases le_or_gt m 0 with hm0 | hm0
        · linarith
        · by_contra hcon
          push Not at hcon
          nlinarith
