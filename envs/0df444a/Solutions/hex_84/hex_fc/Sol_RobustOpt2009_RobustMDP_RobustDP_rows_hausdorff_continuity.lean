-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.rows_hausdorff_continuity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:44:03.023276+00:00
-- url     : https://prove2.me/submissions/1b048818-ec7e-418a-b4a3-f34efe47e554

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust
import Theorems.hex_9c.hex_eb.Thm_RobustOpt2009_RobustMDP_RobustDP_rows_perturbation
import Theorems.hex_cf.hex_a0.Thm_RobustOpt2009_RobustMDP_RobustDP_robustValue_bounds

open RobustOpt2009.RobustMDP

lemma RDPRHC.vbound {n m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model n m N) (C CT : ℝ) (hC0 : 0 ≤ C)
    (hc : ∀ t i a, |M.cost t i a| ≤ C) (hT : ∀ i, |M.terminal i| ≤ CT) :
    ∀ s j, |Robust.robustValue M s j| ≤ CT + N * C := by
  intro s j
  have hb := RobustDP.robustValue_bounds M (-C) C (-CT) CT
    (fun t i a => abs_le.mp (hc t i a)) (fun i => abs_le.mp (hT i)) s j
  have hle : ((N - s : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N s
  have h3 : ((N - s : ℕ) : ℝ) * C ≤ N * C := mul_le_mul_of_nonneg_right hle hC0
  rw [abs_le]; constructor <;> nlinarith [hb.1, hb.2]

theorem solution {n m N : ℕ} [Nonempty (Fin m)] (M M' : Robust.Model n m N)
    (hD : M'.toData = M.toData) (δ C CT : ℝ) (hC0 : 0 ≤ C)
    (h1 : ∀ t i a, ∀ q ∈ M'.rows t i a, ∃ p ∈ M.rows t i a, ∑ j, |q j - p j| ≤ δ)
    (h2 : ∀ t i a, ∀ p ∈ M.rows t i a, ∃ q ∈ M'.rows t i a, ∑ j, |p j - q j| ≤ δ)
    (hc : ∀ t i a, |M.cost t i a| ≤ C) (hT : ∀ i, |M.terminal i| ≤ CT) :
    ∀ (t : ℕ) (i : Fin n),
      |Robust.robustValue M' t i - Robust.robustValue M t i| ≤
        ((N - t : ℕ) : ℝ) * (δ * (CT + N * C)) := by
  have hc' : ∀ t i a, |M'.cost t i a| ≤ C := by
    intro t i a; rw [show M'.cost = M.cost from congrArg Robust.Data.cost hD]; exact hc t i a
  have hT' : ∀ i, |M'.terminal i| ≤ CT := by
    intro i; rw [show M'.terminal = M.terminal from congrArg Robust.Data.terminal hD]; exact hT i
  have up := (RobustDP.rows_perturbation M M' hD δ (CT + N * C) h1).1 (RDPRHC.vbound M C CT hC0 hc hT)
  have down := (RobustDP.rows_perturbation M' M hD.symm δ (CT + N * C) h2).1
    (RDPRHC.vbound M' C CT hC0 hc' hT')
  intro t i
  rw [abs_sub_le_iff]
  constructor
  · linarith [up t i]
  · linarith [down t i]
