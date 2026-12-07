-- Prove2me | solution 1 for ComplementarySourcing.Supplement.theorem_a1
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T02:34:19.245899+00:00
-- url     : https://prove2.me/submissions/bc0061d4-5500-49f1-aefc-18eb71328902

import Mathlib
import Definitions.hex_99.hex_5c.Def_ComplementarySourcing_StackelbergGame_IsEquilibrium
import Definitions.hex_bb.hex_47.Def_ComplementarySourcing_Supplement_DiscreteM_game
import Definitions.hex_2c.hex_b3.Def_ComplementarySourcing_Supplement_DiscreteS_game
import Definitions.hex_28.hex_58.Def_ComplementarySourcing_Supplement_expectedManufacturerProfit

open ComplementarySourcing
open ComplementarySourcing.Supplement

/-- **Theorem A1** (general discrete market risk). Let `ϵ = ϵ_i` with probability `p_i`,
`i = 1, …, n`, with `ϵ₁ ≥ ϵ₂ ≥ ⋯ ≥ ϵ_n`, and `ϵ₀ = Σ_i p_i ϵ_i`. Suppose
`rµ ≥ 2ϵ₁ + max{(ϵ₀ − p₁ϵ₁)/p₁, ϵ₁²/(2ϵ_n)}`. Then `π^{M∗}_m > π^{S∗}_m`.
Wang, Yin, Chen, Webster, *Investment Efforts Under Complementary Sourcing*, SSRN 3592730
(PDF of March 1, 2022), §A1, p.A1 (PDF 29), and Theorem A1, p.A5 (PDF 33); proof p.A6 (PDF 34).

**Formalization Note.** The support has `n + 1 ≥ 1` points indexed by `Fin (n + 1)`: the page's
`ϵ₁` is `ε 0` and its `ϵ_n` is `ε (Fin.last n)`. The ordering is `Antitone ε`; `p_i > 0`, `Σ p_i = 1`.
`0 < ϵ_n` is the positive-support reading of the quotient `ϵ₁²/(2ϵ_n)`. The conclusion holds for
every equilibrium `(sM, xM, wM)` of Model (M) and `(sS, xS, wS)` of Model (S), for every `α ≥ 0`;
`π^{S∗}_m` is the manufacturer's expected profit as second mover. -/
theorem solution {n : ℕ} {μ α r ε₀ xM wM xS wS : ℝ} {ε p : Fin (n + 1) → ℝ}
    {sM sS : ℝ × ℝ → Fin (n + 1) → ℝ}
    (hμ : 0 < μ) (hα : 0 ≤ α) (hε : Antitone ε) (hεn : 0 < ε (Fin.last n))
    (hp : ∀ i, 0 < p i) (hp₁ : ∑ i, p i = 1) (hε₀ : ε₀ = ∑ i, p i * ε i)
    (hr : r * μ ≥ 2 * ε 0 + max ((ε₀ - p 0 * ε 0) / p 0) (ε 0 ^ 2 / (2 * ε (Fin.last n))))
    (hM : (Supplement.DiscreteM.game μ α r ε p).IsEquilibrium sM (xM, wM))
    (hS : (Supplement.DiscreteS.game μ α r ε p).IsEquilibrium sS (xS, wS)) :
    (Supplement.DiscreteM.game μ α r ε p).leaderPayoff (xM, wM) (sM (xM, wM)) >
      Supplement.expectedManufacturerProfit μ α r xS wS ε p (sS (xS, wS)) := by
        set_option maxHeartbeats 4000000 in
        obtain ⟨hMf, hMfeas, hMopt⟩ := hM
        obtain ⟨hSf, hSfeas, hSopt⟩ := hS
        set πM := (Supplement.DiscreteM.game μ α r ε p).leaderPayoff (xM, wM) (sM (xM, wM)) with hπM
        clear_value πM
        clear hπM
        set a := ε 0 with ha
        set b := ε (Fin.last n) with hb
        have hεle : ∀ i, ε i ≤ a := fun i => hε (Fin.zero_le i)
        have hεge : ∀ i, b ≤ ε i := fun i => hε (Fin.le_last i)
        have hb0 : 0 < b := hεn
        have ha0 : 0 < a := lt_of_lt_of_le hb0 (hεge 0)
        have hRa : r * μ ≥ 2 * a + a ^ 2 / (2 * b) :=
          le_trans (by linarith [le_max_right ((ε₀ - p 0 * ε 0) / p 0) (ε 0 ^ 2 / (2 * ε (Fin.last n)))]) hr
        have h2bR : 2 * b * (r * μ) ≥ 4 * a * b + a ^ 2 := by
          have : a ^ 2 / (2 * b) * (2 * b) = a ^ 2 := by field_simp
          nlinarith
        have hRpos : 0 < r * μ := by
          have : 0 ≤ a ^ 2 / (2 * b) := by positivity
          linarith
        have hr0 : 0 < r := by
          by_contra h; push_neg at h; nlinarith
        have hRa' : a ≤ r * μ := by
          have : 0 ≤ a ^ 2 / (2 * b) := by positivity
          linarith
        have hpsum_e : ∀ c : ℝ, ∑ i, p i * (c * ε i) = c * ε₀ := by
          intro c
          rw [hε₀, Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
        have he0lo : b ≤ ε₀ := by
          have : ∑ i, p i * b ≤ ∑ i, p i * ε i :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hεge i) (hp i).le)
          rw [← Finset.sum_mul, hp₁, one_mul] at this; rw [hε₀]; exact this
        have he0hi : ε₀ ≤ a := by
          have : ∑ i, p i * ε i ≤ ∑ i, p i * a :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hεle i) (hp i).le)
          rw [← Finset.sum_mul, hp₁, one_mul] at this; rw [hε₀]; exact this
        -- demand facts
        have hdem_le : ∀ xm xs i, demand μ α xm xs (ε i) ≤ μ * ε i := fun _ _ _ => by
          unfold demand; exact mul_le_mul_of_nonneg_left (min_le_right _ _) hμ.le
        have hdem_full : ∀ xm xs i, 0 ≤ xm → 0 ≤ xs → ε i ≤ xm + xs →
            demand μ α xm xs (ε i) = μ * ε i := by
          intro xm xs i h1 h2 h3; unfold demand; rw [min_eq_right]
          nlinarith [mul_nonneg (mul_nonneg hα h1) h2]
        set V := r * μ * ε₀ - a ^ 2 / 2 with hV
        set L := (r * μ - a) * (ε₀ + b) / 2 - b ^ 2 / 2 with hL
        have hB : 2 * max V L > r * μ * ε₀ := by
          by_cases hc : r * μ * ε₀ > a ^ 2
          · have := le_max_left V L; linarith
          · push_neg at hc
            have := le_max_right V L
            have h1 : ε₀ * (2 * b * (r * μ)) ≥ ε₀ * (4 * a * b + a ^ 2) :=
              mul_le_mul_of_nonneg_left h2bR (by linarith)
            have h2 : 4 * b * ε₀ + a * ε₀ ≤ 2 * a * b := by
              have : a * (4 * b * ε₀ + a * ε₀) ≤ a * (2 * a * b) := by nlinarith
              exact le_of_mul_le_mul_left this ha0
            have h3 : r * μ * b > a * ε₀ + a * b + b ^ 2 := by nlinarith
            nlinarith
        -- key per-state lemma
        have key : ∀ (i : Fin (n + 1)) (D : ℝ) (y : ℝ), a / μ * (μ * ε i) - 1 / 2 * (ε i - b) ^ 2 ≤
            a / μ * D - 1 / 2 * y ^ 2 → D ≥ μ * (ε i + b) / 2 := by
          intro i D y h
          have e1 : a / μ * (μ * ε i) = a * ε i := by field_simp
          have hq : (ε i - b) ^ 2 ≤ a * (ε i - b) := by
            have := hεge i; have := hεle i; nlinarith
          have h4 : a / μ * D ≥ a * (ε i + b) / 2 := by nlinarith
          have h5 : a / μ * D * μ = a * D := by field_simp
          have h6 : a * D ≥ a * (μ * (ε i + b) / 2) := by nlinarith
          exact le_of_mul_le_mul_left h6 ha0
        have sumkey : ∀ d : Fin (n + 1) → ℝ, (∀ i, d i ≥ μ * (ε i + b) / 2) →
            (r - a / μ) * ∑ i, p i * d i - 1 / 2 * b ^ 2 ≥ L := by
          intro d hd
          have hs : ∑ i, p i * d i ≥ ∑ i, p i * (μ * (ε i + b) / 2) :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hd i) (hp i).le)
          have hs2 : ∑ i, p i * (μ * (ε i + b) / 2) = μ / 2 * ε₀ + μ / 2 * b := by
            have : ∀ i, p i * (μ * (ε i + b) / 2) = μ / 2 * (p i * ε i) + μ / 2 * b * p i :=
              fun i => by ring
            simp_rw [this]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp₁, ← hε₀, mul_one]
          have hra : 0 ≤ r - a / μ := by
            rw [sub_nonneg, div_le_iff₀ hμ]; exact hRa'
          have h7 : (r - a / μ) * ∑ i, p i * d i ≥ (r - a / μ) * (μ / 2 * ε₀ + μ / 2 * b) := by
            rw [← hs2]; exact mul_le_mul_of_nonneg_left hs hra
          have h8 : (r - a / μ) * (μ / 2 * ε₀ + μ / 2 * b) = (r * μ - a) * (ε₀ + b) / 2 := by
            field_simp
          rw [hL]; linarith
        -- M lower bounds
        have hM1 : πM ≥ V := by
          have hfe : ((a, (0:ℝ)) : ℝ × ℝ) ∈ (Supplement.DiscreteM.game μ α r ε p).leaderFeasible :=
            ⟨ha0.le, le_refl _, hr0.le⟩
          have h := hMopt _ hfe
          have hf := hMf _ hfe
          dsimp only [Supplement.DiscreteM.game] at h hf
          have : ∑ i, p i * demand μ α a (sM (a, 0) i) (ε i) = ∑ i, p i * (μ * ε i) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            have hy : 0 ≤ sM (a, 0) i := (hf i (Set.mem_univ _)).1
            rw [hdem_full a (sM (a, 0) i) i ha0.le hy (by linarith [hεle i])]
          rw [this, hpsum_e] at h
          rw [hV]; linarith
        have hM2 : πM ≥ L := by
          have hfe : ((b, a / μ) : ℝ × ℝ) ∈ (Supplement.DiscreteM.game μ α r ε p).leaderFeasible :=
            ⟨hb0.le, by positivity, by rw [div_le_iff₀ hμ]; exact hRa'⟩
          have h := hMopt _ hfe
          have hf := hMf _ hfe
          dsimp only [Supplement.DiscreteM.game] at h hf
          have hd : ∀ i, demand μ α b (sM (b, a / μ) i) (ε i) ≥ μ * (ε i + b) / 2 := by
            intro i
            have hbr := (hf i (Set.mem_univ _)).2 (ε i - b) (by simp only [Set.mem_Ici]; linarith [hεge i])
            unfold supplierStageProfit at hbr
            rw [hdem_full b (ε i - b) i hb0.le (by linarith [hεge i]) (by linarith)] at hbr
            exact key i _ _ hbr
          have := sumkey _ hd
          have h' : (r - a / μ) * ∑ i, p i * demand μ α b (sM (b, a / μ) i) (ε i) - 1 / 2 * b ^ 2 ≤ πM := h
          linarith
        -- S lower bounds on supplier payoff
        set Ps := (Supplement.DiscreteS.game μ α r ε p).leaderPayoff (xS, wS) (sS (xS, wS)) with hPs
        -- S: manufacturer + supplier ≤ r μ ε₀
        have hsum : Supplement.expectedManufacturerProfit μ α r xS wS ε p (sS (xS, wS)) + Ps ≤
            r * μ * ε₀ := by
          rw [hPs]
          clear hPs
          dsimp only [Supplement.DiscreteS.game]
          unfold Supplement.expectedManufacturerProfit manufacturerStageProfit
          have h1 : ∑ i, p i * ((r - wS) * demand μ α (sS (xS, wS) i) xS (ε i) - 1 / 2 * sS (xS, wS) i ^ 2)
              ≤ ∑ i, p i * ((r - wS) * demand μ α (sS (xS, wS) i) xS (ε i)) :=
            Finset.sum_le_sum (by
              intro i _
              apply mul_le_mul_of_nonneg_left _ (hp i).le
              have := sq_nonneg (sS (xS, wS) i)
              linarith)
          have h2 : ∑ i, p i * ((r - wS) * demand μ α (sS (xS, wS) i) xS (ε i)) =
              (r - wS) * ∑ i, p i * demand μ α (sS (xS, wS) i) xS (ε i) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
          have h3 : ∑ i, p i * demand μ α (sS (xS, wS) i) xS (ε i) ≤ ∑ i, p i * (μ * ε i) :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hdem_le _ _ _) (hp i).le)
          rw [hpsum_e] at h3
          have h4 := mul_le_mul_of_nonneg_left h3 hr0.le
          have := sq_nonneg xS
          rw [h2] at h1
          linarith
        clear_value Ps
        clear hPs
        have hS1 : Ps ≥ V := by
          have hfe : ((a, r) : ℝ × ℝ) ∈ (Supplement.DiscreteS.game μ α r ε p).leaderFeasible :=
            ⟨ha0.le, hr0.le, le_refl _⟩
          have h := hSopt _ hfe
          have hf := hSf _ hfe
          dsimp only [Supplement.DiscreteS.game] at h hf
          have : ∑ i, p i * demand μ α (sS (a, r) i) a (ε i) = ∑ i, p i * (μ * ε i) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            have hy : 0 ≤ sS (a, r) i := (hf i (Set.mem_univ _)).1
            rw [hdem_full (sS (a, r) i) a i hy ha0.le (by linarith [hεle i])]
          rw [this, hpsum_e] at h
          rw [hV]; linarith
        have hS2 : Ps ≥ L := by
          have hfe : ((b, r - a / μ) : ℝ × ℝ) ∈ (Supplement.DiscreteS.game μ α r ε p).leaderFeasible :=
            ⟨hb0.le, by rw [sub_nonneg, div_le_iff₀ hμ]; exact hRa', by
              have : 0 ≤ a / μ := by positivity
              linarith⟩
          have h := hSopt _ hfe
          have hf := hSf _ hfe
          dsimp only [Supplement.DiscreteS.game] at h hf
          have hd : ∀ i, demand μ α (sS (b, r - a / μ) i) b (ε i) ≥ μ * (ε i + b) / 2 := by
            intro i
            have hbr := (hf i (Set.mem_univ _)).2 (ε i - b) (by simp only [Set.mem_Ici]; linarith [hεge i])
            unfold manufacturerStageProfit at hbr
            rw [hdem_full (ε i - b) b i (by linarith [hεge i]) hb0.le (by linarith), sub_sub_cancel] at hbr
            exact key i _ _ hbr
          have h'' : (r - a / μ) * ∑ i, p i * demand μ α (sS (b, r - a / μ) i) b (ε i) - 1 / 2 * b ^ 2 ≥ L :=
            sumkey (fun i => demand μ α (sS (b, r - a / μ) i) b (ε i)) hd
          have h' : (r - a / μ) * ∑ i, p i * demand μ α (sS (b, r - a / μ) i) b (ε i) - 1 / 2 * b ^ 2 ≤ Ps := h
          exact le_trans h'' h'
        have := le_max_left V L
        have := le_max_right V L
        have hmax1 : Ps ≥ max V L := max_le hS1 hS2
        have hmax2 : πM ≥ max V L := max_le hM1 hM2
        show πM > _
        linarith only [hsum, hmax1, hmax2, hB]
