-- Prove2me | solution 1 for SurrogateOps.Supplement.theorem_22
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:40:53.05279+00:00
-- url     : https://prove2.me/submissions/9d3e4500-f747-4d7b-9883-919e2dfdb2e6

import Mathlib
import Definitions.hex_46.hex_5a.Def_SurrogateOps_FunAccAt
import Definitions.hex_82.hex_a5.Def_SurrogateOps_FunAccNear

namespace SurrogateOps.Supplement

/-- **Theorem 22 (Function accuracy at/near `x0`), for `Δ̄` chosen as in Lemma 21.** Chen, Hare,
Jarry-Bolduc, Error Analysis of Surrogate Models Constructed through Operations on Sub-models,
arXiv:2112.08411v1, Theorem 22, p.13 (with Lemma 21, p.13, and the standing assumptions of §4, p.12).
For `F = f₁/f₂`, `F̃_Δ = f̃_{1,Δ}/f̃_{2,Δ}`, `N^f_F = min{N^f_1, N^f_2}` and `N^f_2 > 0`: (a) some
`Δ₀ ∈ (0, Δ̄]` satisfies `Δ₀^{N^f_2} M_{1/f₂} κ^f_2 < 1`; (b) for every such `Δ₀`, with
`M̃ = M_{1/f₂}/(1 - Δ₀^{N^f_2} M_{1/f₂} κ^f_2)` and `K` the page's minimum with `Δ₀` for `Δ̄`, in case (i)
`|F(x0) - F̃_Δ(x0)| ≤ K Δ^{N^f_F}`, in case (ii) the same for every `x ∈ B_Δ(x0)`, for all
`Δ ∈ (0, Δ₀]`, and `{F̃_Δ}_{(0,Δ₀]}` provides order-`N^f_F` function accuracy of `F` at/near `x0`.

**Formalization Note.** The page's `Δ̄` is the "sufficiently small `Δ̄`" of Lemma 21: Lean names it
`Δ₀` and states the choice as (a); without it the bound is false (`MODERATION_NOTES.md`). `hne` is the
standing assumption of §4. `M` is `M_{1/f₂}(x0)` (bound of `|1/f₂|` on `B_Δ̄(x0)`), `Mf₁` is `M_{f₁}(x0)`
(bound of `|f₁|` on `B_Δ̄(x0)`), `Mft₁` is `M_{f̃₁}(x0)` (uniform bound of the models, at `x0` in case
(i), near `x0` in case (ii)); they are hypotheses rather than `sSup`s. -/
theorem theorem_22_p2o_stage3 {d : ℕ} (f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (fm₁ fm₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (x0 : EuclideanSpace ℝ (Fin d))
    (Δbar N₁ N₂ κ₁ κ₂ M Mf₁ Mft₁ NF : ℝ)
    (hΔbar : 0 < Δbar) (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hne : ∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ, f₂ x ≠ 0 ∧ fm₂ Δ x ≠ 0)
    (hM : ∀ x ∈ Metric.closedBall x0 Δbar, |1 / f₂ x| ≤ M)
    (hMf₁ : ∀ x ∈ Metric.closedBall x0 Δbar, |f₁ x| ≤ Mf₁)
    (hNF : NF = min N₁ N₂) (hN₂ : 0 < N₂) :
    (∃ Δ₀ ∈ Set.Ioc 0 Δbar, Δ₀ ^ N₂ * M * κ₂ < 1) ∧
    (FunAccAt f₁ fm₁ x0 Δbar N₁ κ₁ → FunAccAt f₂ fm₂ x0 Δbar N₂ κ₂ →
      (∀ Δ ∈ Set.Ioc 0 Δbar, |fm₁ Δ x0| ≤ Mft₁) →
      ∀ Δ₀ ∈ Set.Ioc 0 Δbar, Δ₀ ^ N₂ * M * κ₂ < 1 →
        (∀ Δ ∈ Set.Ioc 0 Δ₀,
          |f₁ x0 / f₂ x0 - fm₁ Δ x0 / fm₂ Δ x0| ≤
            min (M * κ₁ * Δ₀ ^ (N₁ - NF)
                  + M * (M / (1 - Δ₀ ^ N₂ * M * κ₂)) * Mft₁ * κ₂ * Δ₀ ^ (N₂ - NF))
                ((M / (1 - Δ₀ ^ N₂ * M * κ₂)) * κ₁ * Δ₀ ^ (N₁ - NF)
                  + M * (M / (1 - Δ₀ ^ N₂ * M * κ₂)) * Mf₁ * κ₂ * Δ₀ ^ (N₂ - NF))
              * Δ ^ NF) ∧
        ∃ κ, FunAccAt (fun x => f₁ x / f₂ x) (fun Δ x => fm₁ Δ x / fm₂ Δ x) x0 Δ₀ NF κ) ∧
    (FunAccNear f₁ fm₁ x0 Δbar N₁ κ₁ → FunAccNear f₂ fm₂ x0 Δbar N₂ κ₂ →
      (∀ Δ ∈ Set.Ioc 0 Δbar, ∀ x ∈ Metric.closedBall x0 Δ, |fm₁ Δ x| ≤ Mft₁) →
      ∀ Δ₀ ∈ Set.Ioc 0 Δbar, Δ₀ ^ N₂ * M * κ₂ < 1 →
        (∀ Δ ∈ Set.Ioc 0 Δ₀, ∀ x ∈ Metric.closedBall x0 Δ,
          |f₁ x / f₂ x - fm₁ Δ x / fm₂ Δ x| ≤
            min (M * κ₁ * Δ₀ ^ (N₁ - NF)
                  + M * (M / (1 - Δ₀ ^ N₂ * M * κ₂)) * Mft₁ * κ₂ * Δ₀ ^ (N₂ - NF))
                ((M / (1 - Δ₀ ^ N₂ * M * κ₂)) * κ₁ * Δ₀ ^ (N₁ - NF)
                  + M * (M / (1 - Δ₀ ^ N₂ * M * κ₂)) * Mf₁ * κ₂ * Δ₀ ^ (N₂ - NF))
              * Δ ^ NF) ∧
        ∃ κ, FunAccNear (fun x => f₁ x / f₂ x) (fun Δ x => fm₁ Δ x / fm₂ Δ x) x0 Δ₀ NF κ) := by
          subst hNF
          have key : ∀ (Δ₀ Δ a b a' b' : ℝ), 0 < Δ → Δ ≤ Δ₀ → Δ₀ ^ N₂ * M * κ₂ < 1 → 0 ≤ N₁ → 0 ≤ κ₁ →
              0 ≤ κ₂ → b ≠ 0 → b' ≠ 0 → |1 / b| ≤ M → |a - a'| ≤ κ₁ * Δ ^ N₁ →
              |b - b'| ≤ κ₂ * Δ ^ N₂ → |a| ≤ Mf₁ → |a'| ≤ Mft₁ →
              |a / b - a' / b'| ≤
                    min (M * κ₁ * Δ₀ ^ (N₁ - min N₁ N₂)
                          + M * (M / (1 - Δ₀ ^ N₂ * M * κ₂)) * Mft₁ * κ₂ * Δ₀ ^ (N₂ - min N₁ N₂))
                        ((M / (1 - Δ₀ ^ N₂ * M * κ₂)) * κ₁ * Δ₀ ^ (N₁ - min N₁ N₂)
                          + M * (M / (1 - Δ₀ ^ N₂ * M * κ₂)) * Mf₁ * κ₂ * Δ₀ ^ (N₂ - min N₁ N₂))
                      * Δ ^ min N₁ N₂ := by
            intro Δ₀ Δ a b a' b' hΔ hΔle hq hN₁ hκ₁ hκ₂ hb hb' hu h1 h2 ha ha'
            have hΔ₀ : 0 < Δ₀ := lt_of_lt_of_le hΔ hΔle
            have hN₂' : 0 ≤ N₂ := hN₂.le
            have hM0 : 0 ≤ M := (abs_nonneg _).trans hu
            have hMf : 0 ≤ Mf₁ := (abs_nonneg _).trans ha
            have hMft : 0 ≤ Mft₁ := (abs_nonneg _).trans ha'
            have hpow : ∀ N : ℝ, min N₁ N₂ ≤ N → Δ ^ N ≤ Δ₀ ^ (N - min N₁ N₂) * Δ ^ min N₁ N₂ := by
              intro N hN
              have : Δ ^ N = Δ ^ (N - min N₁ N₂) * Δ ^ min N₁ N₂ := by
                rw [← Real.rpow_add hΔ]; ring_nf
              rw [this]
              exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hΔ.le hΔle (by linarith))
                (Real.rpow_nonneg hΔ.le _)
            have e1 : |a - a'| ≤ κ₁ * Δ₀ ^ (N₁ - min N₁ N₂) * Δ ^ min N₁ N₂ := h1.trans
              (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hpow N₁ (min_le_left _ _)) hκ₁)
            have e2 : |b - b'| ≤ κ₂ * Δ₀ ^ (N₂ - min N₁ N₂) * Δ ^ min N₁ N₂ := h2.trans
              (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hpow N₂ (min_le_right _ _)) hκ₂)
            have e2' : |b - b'| ≤ κ₂ * Δ₀ ^ N₂ :=
              h2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hΔ.le hΔle hN₂') hκ₂)
            have hD : 0 ≤ Δ ^ min N₁ N₂ := Real.rpow_nonneg hΔ.le _
            have hP1 : 0 ≤ Δ₀ ^ (N₁ - min N₁ N₂) := Real.rpow_nonneg hΔ₀.le _
            have hP2 : 0 ≤ Δ₀ ^ (N₂ - min N₁ N₂) := Real.rpow_nonneg hΔ₀.le _
            have hq0 : 0 ≤ Δ₀ ^ N₂ * M * κ₂ :=
              mul_nonneg (mul_nonneg (Real.rpow_nonneg hΔ₀.le _) hM0) hκ₂
            set D := Δ ^ min N₁ N₂
            set P1 := Δ₀ ^ (N₁ - min N₁ N₂)
            set P2 := Δ₀ ^ (N₂ - min N₁ N₂)
            set q := Δ₀ ^ N₂ * M * κ₂ with hqdef
            set Mt := M / (1 - q) with hMtdef
            have huv : 1 / b - 1 / b' = (b' - b) * (1 / b) * (1 / b') := by field_simp
            have habs : |1 / b - 1 / b'| = |b - b'| * |1 / b| * |1 / b'| := by
              rw [huv, abs_mul, abs_mul, abs_sub_comm]
            have hv : |1 / b'| ≤ Mt := by
              rw [hMtdef, le_div_iff₀ (by linarith)]
              have h3 : |1 / b'| ≤ |1 / b| + |1 / b - 1 / b'| := by
                calc |1 / b'| = |1 / b - (1 / b - 1 / b')| := by ring_nf
                  _ ≤ |1 / b| + |1 / b - 1 / b'| := abs_sub _ _
              have h4 : |1 / b - 1 / b'| ≤ q * |1 / b'| := by
                rw [habs]
                calc |b - b'| * |1 / b| * |1 / b'| ≤ (κ₂ * Δ₀ ^ N₂) * M * |1 / b'| := by gcongr
                  _ = q * |1 / b'| := by rw [hqdef]; ring
              nlinarith
            have hMt : 0 ≤ Mt := div_nonneg hM0 (by linarith)
            have hsplit1 : a / b - a' / b' = (a - a') * (1 / b) + a' * (1 / b - 1 / b') := by
              field_simp; ring
            have hsplit2 : a / b - a' / b' = (a - a') * (1 / b') + a * (1 / b - 1 / b') := by
              field_simp; ring
            have huv2 : |1 / b - 1 / b'| ≤ (κ₂ * P2 * D) * M * Mt := by rw [habs]; gcongr
            rw [min_mul_of_nonneg _ _ hD]
            apply le_min
            · rw [hsplit1]
              calc |(a - a') * (1 / b) + a' * (1 / b - 1 / b')|
                    ≤ |a - a'| * |1 / b| + |a'| * |1 / b - 1 / b'| := by
                    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
                _ ≤ (κ₁ * P1 * D) * M + Mft₁ * ((κ₂ * P2 * D) * M * Mt) := by gcongr
                _ = (M * κ₁ * P1 + M * Mt * Mft₁ * κ₂ * P2) * D := by ring
            · rw [hsplit2]
              calc |(a - a') * (1 / b') + a * (1 / b - 1 / b')|
                    ≤ |a - a'| * |1 / b'| + |a| * |1 / b - 1 / b'| := by
                    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
                _ ≤ (κ₁ * P1 * D) * Mt + Mf₁ * ((κ₂ * P2 * D) * M * Mt) := by gcongr
                _ = (Mt * κ₁ * P1 + M * Mt * Mf₁ * κ₂ * P2) * D := by ring
          have partA : ∃ Δ₀ ∈ Set.Ioc 0 Δbar, Δ₀ ^ N₂ * M * κ₂ < 1 := by
            by_cases h : M * κ₂ ≤ 0
            · refine ⟨Δbar, ⟨hΔbar, le_rfl⟩, ?_⟩
              have := Real.rpow_nonneg hΔbar.le N₂
              rw [mul_assoc]
              nlinarith [mul_nonpos_of_nonneg_of_nonpos this h]
            · push_neg at h
              have hb0 : 0 < 1 / (2 * (M * κ₂)) := div_pos one_pos (by linarith)
              set t := (1 / (2 * (M * κ₂))) ^ (1 / N₂) with ht
              have htpos : 0 < t := Real.rpow_pos_of_pos hb0 _
              have hmin : 0 < min Δbar t := lt_min hΔbar htpos
              refine ⟨min Δbar t, ⟨hmin, min_le_left _ _⟩, ?_⟩
              have h1 : (min Δbar t) ^ N₂ ≤ t ^ N₂ :=
                Real.rpow_le_rpow hmin.le (min_le_right _ _) hN₂.le
              have h2 : t ^ N₂ = 1 / (2 * (M * κ₂)) := by
                rw [ht, ← Real.rpow_mul hb0.le, one_div_mul_cancel hN₂.ne', Real.rpow_one]
              rw [mul_assoc]
              calc (min Δbar t) ^ N₂ * (M * κ₂) ≤ t ^ N₂ * (M * κ₂) := mul_le_mul_of_nonneg_right h1 h.le
                _ = 1 / 2 := by rw [h2, div_mul_eq_mul_div, one_mul, mul_comm 2 _, div_mul_eq_div_div, div_self h.ne']
                _ < 1 := by norm_num
          have x0b : ∀ Δ, 0 < Δ → x0 ∈ Metric.closedBall x0 Δ := fun Δ h => Metric.mem_closedBall_self h.le
          refine ⟨partA, ?_, ?_⟩
          · intro h1 h2 hb Δ₀ hΔ₀ hq
            obtain ⟨hN₁, hκ₁, h1⟩ := h1
            obtain ⟨_, hκ₂, h2⟩ := h2
            have bound : ∀ Δ ∈ Set.Ioc 0 Δ₀,
                  |f₁ x0 / f₂ x0 - fm₁ Δ x0 / fm₂ Δ x0| ≤
                    min (M * κ₁ * Δ₀ ^ (N₁ - min N₁ N₂)
                          + M * (M / (1 - Δ₀ ^ N₂ * M * κ₂)) * Mft₁ * κ₂ * Δ₀ ^ (N₂ - min N₁ N₂))
                        ((M / (1 - Δ₀ ^ N₂ * M * κ₂)) * κ₁ * Δ₀ ^ (N₁ - min N₁ N₂)
                          + M * (M / (1 - Δ₀ ^ N₂ * M * κ₂)) * Mf₁ * κ₂ * Δ₀ ^ (N₂ - min N₁ N₂))
                      * Δ ^ min N₁ N₂ := by
              intro Δ hΔ
              have hΔ' : Δ ∈ Set.Ioc 0 Δbar := ⟨hΔ.1, hΔ.2.trans hΔ₀.2⟩
              exact key Δ₀ Δ _ _ _ _ hΔ.1 hΔ.2 hq hN₁ hκ₁ hκ₂ (hne Δ hΔ' x0 (x0b Δ hΔ.1)).1
                (hne Δ hΔ' x0 (x0b Δ hΔ.1)).2 (hM x0 (x0b Δbar hΔbar)) (h1 Δ hΔ') (h2 Δ hΔ')
                (hMf₁ x0 (x0b Δbar hΔbar)) (hb Δ hΔ')
            refine ⟨bound, _, le_min hN₁ hN₂.le, ?_, bound⟩
            have hb0 := bound Δ₀ ⟨hΔ₀.1, le_rfl⟩
            have hp := Real.rpow_pos_of_pos hΔ₀.1 (min N₁ N₂)
            by_contra hneg
            push_neg at hneg
            have := mul_neg_of_neg_of_pos hneg hp
            linarith [abs_nonneg (f₁ x0 / f₂ x0 - fm₁ Δ₀ x0 / fm₂ Δ₀ x0)]
          · intro h1 h2 hb Δ₀ hΔ₀ hq
            obtain ⟨hN₁, hκ₁, h1⟩ := h1
            obtain ⟨_, hκ₂, h2⟩ := h2
            have bound : ∀ Δ ∈ Set.Ioc 0 Δ₀, ∀ x ∈ Metric.closedBall x0 Δ,
                  |f₁ x / f₂ x - fm₁ Δ x / fm₂ Δ x| ≤
                    min (M * κ₁ * Δ₀ ^ (N₁ - min N₁ N₂)
                          + M * (M / (1 - Δ₀ ^ N₂ * M * κ₂)) * Mft₁ * κ₂ * Δ₀ ^ (N₂ - min N₁ N₂))
                        ((M / (1 - Δ₀ ^ N₂ * M * κ₂)) * κ₁ * Δ₀ ^ (N₁ - min N₁ N₂)
                          + M * (M / (1 - Δ₀ ^ N₂ * M * κ₂)) * Mf₁ * κ₂ * Δ₀ ^ (N₂ - min N₁ N₂))
                      * Δ ^ min N₁ N₂ := by
              intro Δ hΔ x hx
              have hΔ' : Δ ∈ Set.Ioc 0 Δbar := ⟨hΔ.1, hΔ.2.trans hΔ₀.2⟩
              have hxb : x ∈ Metric.closedBall x0 Δbar := Metric.closedBall_subset_closedBall hΔ'.2 hx
              exact key Δ₀ Δ _ _ _ _ hΔ.1 hΔ.2 hq hN₁ hκ₁ hκ₂ (hne Δ hΔ' x hx).1
                (hne Δ hΔ' x hx).2 (hM x hxb) (h1 Δ hΔ' x hx) (h2 Δ hΔ' x hx)
                (hMf₁ x hxb) (hb Δ hΔ' x hx)
            refine ⟨bound, _, le_min hN₁ hN₂.le, ?_, bound⟩
            have hb0 := bound Δ₀ ⟨hΔ₀.1, le_rfl⟩ x0 (x0b Δ₀ hΔ₀.1)
            have hp := Real.rpow_pos_of_pos hΔ₀.1 (min N₁ N₂)
            by_contra hneg
            push_neg at hneg
            have := mul_neg_of_neg_of_pos hneg hp
            linarith [abs_nonneg (f₁ x0 / f₂ x0 - fm₁ Δ₀ x0 / fm₂ Δ₀ x0)]

end SurrogateOps.Supplement

theorem solution : type_of% @SurrogateOps.Supplement.theorem_22_p2o_stage3 := @SurrogateOps.Supplement.theorem_22_p2o_stage3
