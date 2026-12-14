-- Prove2me | solution 1 for OpenPitMIP.Extraction.eq_18_20
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:46:27.433575+00:00
-- url     : https://prove2.me/submissions/985b92d5-e373-4d6d-b4e6-c30b20976917

import Mathlib
import Definitions.hex_ac.hex_ad.Def_OpenPitMIP_Extraction_Setting

open OpenPitMIP.Extraction

/-!
# Displays (18)–(20): the precedence-constrained knapsack relaxation

For a feasible point `(x, y)` of the PCPSP-C that satisfies the mining capacity rows (8), the
cumulative variables `w_{c,t} = ∑_{t' ≤ t} x_{c,t'}` are nondecreasing in `t` (18), respect the
arcs (19), and satisfy the aggregated capacity knapsack (20).

* (18) holds because `x ≥ 0`: every cluster `c` contains a block `b`, and
  `x_{c,t} = ∑_d y_{b,d,t} ≥ 0` by (2) and (6).
* (19) is constraint (4).
* (20) is an exchange of the order of summation: `∑_c q_c w_{c,t} = ∑_b q_b w_{c(b),t}`, then (2)
  turns the right-hand side into `∑_{t' ≤ t} ∑_b ∑_d q_b y_{b,d,t'}`, the sum of the left-hand
  sides of the rows (8) of the periods `t' ≤ t`.
-/

namespace Eq1820Knapsack

variable {B D C : Type} [Fintype B] [Fintype D] [Fintype C] {T m : ℕ}

/-- `x ≥ 0`: a cluster `c` contains some block `b`, and `x_{c,t} = ∑_d y_{b,d,t}` by (2), a sum
of nonnegative numbers by (6). -/
private lemma x_nonneg (I : PCPSPC B D C T m) (hI : I.Standing)
    (x : C → Fin T → ℝ) (y : B → D → Fin T → ℝ)
    (h2 : ∀ b t, x (I.clu b) t = ∑ d, y b d t) (h6 : ∀ b d t, 0 ≤ y b d t)
    (c : C) (t : Fin T) : 0 ≤ x c t := by
  obtain ⟨b, rfl⟩ := hI.clu_surjective c
  rw [h2 b t]
  exact Finset.sum_nonneg (fun d _ => h6 b d t)

/-- Regrouping a sum over clusters by blocks: `∑_c q({c}) w_c = ∑_b q_b w_{c(b)}`. -/
private lemma sum_qSet_mul (I : PCPSPC B D C T m) (w : C → ℝ) :
    ∑ c, I.qSet {c} * w c = ∑ b, I.q b * w (I.clu b) := by
  -- `q({c}) w_c = ∑_{b ∈ c} q_b w_c`
  have h1 : ∀ c : C, I.qSet {c} * w c = ∑ b ∈ I.blocksOf {c}, I.q b * w c := by
    intro c
    unfold PCPSPC.qSet
    rw [Finset.sum_mul]
  -- the pairs `(c, b)` with `b ∈ c` are the pairs `(c(b), b)`
  have h2 : ∑ c, ∑ b ∈ I.blocksOf {c}, I.q b * w c
      = ∑ b, ∑ c ∈ ({I.clu b} : Finset C), I.q b * w c := by
    apply Finset.sum_comm'
    intro c b
    simp only [PCPSPC.blocksOf, Finset.mem_univ, Finset.mem_filter, Finset.mem_singleton,
      true_and, and_true]
    exact eq_comm
  calc ∑ c, I.qSet {c} * w c
      = ∑ c, ∑ b ∈ I.blocksOf {c}, I.q b * w c := Finset.sum_congr rfl (fun c _ => h1 c)
    _ = ∑ b, ∑ c ∈ ({I.clu b} : Finset C), I.q b * w c := h2
    _ = ∑ b, I.q b * w (I.clu b) :=
        Finset.sum_congr rfl (fun b _ => Finset.sum_singleton _ _)

end Eq1820Knapsack

/-- Displays (18)–(20), §5, p. 1432: monotonicity in time, the arc inequalities and the aggregated
capacity knapsack for the cumulative variables `w = cum x`. -/
theorem solution {B D C : Type} [Fintype B] [Fintype D] [Fintype C] {T m : ℕ}
    (I : PCPSPC B D C T m) (hI : I.Standing) (κ : OpenPitMIP.UltPit.Integrality)
    (x : C → Fin T → ℝ) (y : B → D → Fin T → ℝ)
    (hxy : I.Feasible κ x y) (hcap : I.MiningCap y) :
    (∀ (c : C) (t : Fin T) (h : t.val + 1 < T),
        PCPSPC.cum x c t ≤ PCPSPC.cum x c ⟨t.val + 1, h⟩) ∧
    (∀ c c' : C, I.arc c c' → ∀ t : Fin T, PCPSPC.cum x c t ≤ PCPSPC.cum x c' t) ∧
    (∀ t : Fin T, ∑ c, I.qSet {c} * PCPSPC.cum x c t ≤ ∑ t' ∈ Finset.Iic t, I.U t') := by
  -- constraints (2), (4) and (6) of feasibility; (3), (5) and integrality (7) are not needed
  obtain ⟨h2, -, h4, -, h6, -⟩ := hxy
  refine ⟨?_, h4, ?_⟩
  · -- (18): partial sums of a nonnegative sequence are nondecreasing
    intro c t h
    unfold PCPSPC.cum
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · apply Finset.Iic_subset_Iic.mpr
      exact Fin.le_def.mpr (Nat.le_succ t.val)
    · intro t' _ _
      exact Eq1820Knapsack.x_nonneg I hI x y h2 h6 c t'
  · -- (20): regroup by blocks, insert (2), exchange the sums, and add up the rows (8)
    intro t
    -- `q_b w_{c(b),t} = ∑_{t' ≤ t} ∑_d q_b y_{b,d,t'}`
    have hterm : ∀ b : B, I.q b * PCPSPC.cum x (I.clu b) t
        = ∑ t' ∈ Finset.Iic t, ∑ d, I.q b * y b d t' := by
      intro b
      unfold PCPSPC.cum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t' _ => ?_)
      rw [h2 b t', Finset.mul_sum]
    -- `∑_c q_c w_{c,t} = ∑_{t' ≤ t} ∑_b ∑_d q_b y_{b,d,t'}`
    have hsum : ∑ c, I.qSet {c} * PCPSPC.cum x c t
        = ∑ t' ∈ Finset.Iic t, ∑ b, ∑ d, I.q b * y b d t' := by
      rw [Eq1820Knapsack.sum_qSet_mul I (fun c => PCPSPC.cum x c t),
        Finset.sum_congr rfl (fun b _ => hterm b)]
      exact Finset.sum_comm
    rw [hsum]
    exact Finset.sum_le_sum (fun t' _ => hcap t')
