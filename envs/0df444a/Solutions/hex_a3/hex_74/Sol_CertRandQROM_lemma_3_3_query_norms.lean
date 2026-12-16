-- Prove2me | solution 1 for CertRandQROM.lemma_3_3_query_norms
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-16T03:05:26.414797+00:00
-- url     : https://prove2.me/submissions/f379bdda-d2b7-4707-bbc7-ed5b7ec78bcd

import Mathlib
import Definitions.hex_af.hex_3a.Def_CertRandQROM_queryNorm

open CertRandQROM
set_option autoImplicit false

namespace P2MHole01_80663d0e
/-- The phase oracle `O_h` is a norm-preserving map: it multiplies each coordinate by a unit
complex number (`±1`), leaving the `ℓ²`-norm of the state unchanged. -/
theorem phaseOracle_norm {U W : Type} [Fintype U] [Fintype W]
    (h : U → Bool) (x : EuclideanSpace ℂ (U × W)) :
    ‖phaseOracle h x‖ = ‖x‖ := by
  unfold phaseOracle
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr
  ext i
  simp
  split_ifs with hb
  · rw [norm_neg]
  · rfl

/-- The state of the algorithm is a unit vector at every query index `j`, not just for `j < Q`:
`‖state h j‖ = 1`. This follows by induction: `state h 0 = init` (a unit vector) and each step
applies a unitary (`unitary j`, norm-preserving) followed by the phase oracle (norm-preserving). -/
theorem state_norm_one {U W O : Type} [inst : Fintype U] [inst_1 : DecidableEq U]
    [inst_2 : Fintype W] [inst_3 : DecidableEq W] [inst_4 : Fintype O] {Q : ℕ}
    (A : QueryAlg U W O Q) (h : U → Bool) (j : ℕ) :
    ‖A.state h j‖ = 1 := by
  induction j with
  | zero =>
    simp [QueryAlg.state]
    exact A.init_norm
  | succ j ih =>
    simp [QueryAlg.state]
    split_ifs with hj'
    · rw [LinearIsometryEquiv.norm_map (A.unitary ⟨j, hj'⟩) (phaseOracle h (A.state h j)),
        phaseOracle_norm h (A.state h j), ih]
    · exact ih

theorem solution {U W O : Type} [inst : Fintype U] [inst_1 : DecidableEq U] [inst_2 : Fintype W]
  [inst_3 : DecidableEq W] [inst_4 : Fintype O] {Q : ℕ} (A : QueryAlg U W O Q) (h : U → Bool) (j : ℕ) (hj : j < Q) :
  ‖A.state h j‖ = (1 : ℝ) := by
  exact state_norm_one A h j
end P2MHole01_80663d0e

/-- The state after `j < Q` queries is a unit vector. -/
lemma state_unit {U W O : Type} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    [Fintype O] {Q : ℕ} (A : QueryAlg U W O Q) (h : U → Bool) (j : ℕ) (hj : j < Q) :
    ‖A.state h j‖ = 1 := by
  (first | exact P2MHole01_80663d0e.solution A h j hj | (apply P2MHole01_80663d0e.solution <;> assumption))

namespace P2MHole02_cafd7bec
theorem solution {U W O : Type} [inst : Fintype U] [inst_1 : DecidableEq U] [inst_2 : Fintype W]
  [inst_3 : DecidableEq W] [inst_4 : Fintype O] {Q : ℕ} (A : QueryAlg U W O Q) (h : U → Bool) (u : U) (α : ℝ)
  (hα : (0 : ℝ) < α) (hu : α ≤ totalQueryNorm A h u) (hQ : (0 : ℕ) < Q) :
  ∑ j ∈ Finset.range Q, queryNorm A h j u ^ (2 : ℕ) ≥ α ^ (2 : ℕ) / ↑Q := by
  set f : ℕ → ℝ := fun j => queryNorm A h j u
  have hsum : totalQueryNorm A h u = ∑ j ∈ Finset.range Q, f j := rfl
  rw [hsum] at hu
  have hcs : (∑ j ∈ Finset.range Q, f j * (1 : ℝ)) ^ 2 ≤
      (∑ j ∈ Finset.range Q, f j ^ 2) * (∑ j ∈ Finset.range Q, (1 : ℝ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.range Q) f (fun _ => (1 : ℝ))
  simp [mul_one] at hcs
  have hfnn : 0 ≤ ∑ j ∈ Finset.range Q, f j := le_trans (le_of_lt hα) hu
  have hsq : α ^ 2 ≤ (∑ j ∈ Finset.range Q, f j) ^ 2 := by
    rw [sq_le_sq, abs_of_pos hα, abs_of_nonneg hfnn]
    exact hu
  have hmul : (∑ j ∈ Finset.range Q, f j) ^ 2 ≤ (↑Q : ℝ) * ∑ j ∈ Finset.range Q, f j ^ 2 := by
    simpa [mul_comm] using hcs
  have hmul2 : α ^ 2 ≤ (↑Q : ℝ) * ∑ j ∈ Finset.range Q, f j ^ 2 := le_trans hsq hmul
  exact (div_le_iff₀' (Nat.cast_pos.mpr hQ)).mpr hmul2
end P2MHole02_cafd7bec

-- riskiest
/-- A heavily queried input carries at least `α²/Q` energy in the per-query norms. -/
lemma heavy_energy {U W O : Type} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    [Fintype O] {Q : ℕ} (A : QueryAlg U W O Q) (h : U → Bool) (u : U) (α : ℝ)
    (hα : 0 < α) (hu : α ≤ totalQueryNorm A h u) (hQ : 0 < Q) :
    ∑ j ∈ Finset.range Q, (queryNorm A h j u) ^ 2 ≥ α ^ 2 / (Q : ℝ) := by
  (first | exact P2MHole02_cafd7bec.solution A h u α hα hu hQ | (apply P2MHole02_cafd7bec.solution <;> assumption))

namespace P2MHole03_1c34b7f2
theorem solution {U W O : Type} [inst : Fintype U] [inst_1 : DecidableEq U] [inst_2 : Fintype W]
  [inst_3 : DecidableEq W] [inst_4 : Fintype O] {Q : ℕ} (A : QueryAlg U W O Q) (h : U → Bool)
  (hunit : ∀ j < Q, ∑ u : U, queryNorm A h j u ^ (2 : ℕ) = (1 : ℝ)) :
  ∑ u : U, ∑ j ∈ Finset.range Q, queryNorm A h j u ^ (2 : ℕ) = ↑Q := by
  have hsumU : ∑ u : U, ∑ j ∈ Finset.range Q, queryNorm A h j u ^ (2 : ℕ) =
      ∑ u ∈ (Finset.univ : Finset U), ∑ j ∈ Finset.range Q, queryNorm A h j u ^ (2 : ℕ) := by
    rfl
  rw [hsumU, Finset.sum_comm]
  have h1 : ∑ j ∈ Finset.range Q, ∑ u ∈ Finset.univ, queryNorm A h j u ^ (2 : ℕ) =
      ∑ j ∈ Finset.range Q, ∑ u : U, queryNorm A h j u ^ (2 : ℕ) := by
    rfl
  rw [h1, Finset.sum_congr rfl fun j hj => hunit j (Finset.mem_range.mp hj)]
  simp [Finset.sum_const, Finset.card_range]
end P2MHole03_1c34b7f2

/-- The total energy is spread across at most `Q` units, one per query. -/
lemma energy_total {U W O : Type} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    [Fintype O] {Q : ℕ} (A : QueryAlg U W O Q) (h : U → Bool)
    (hunit : ∀ j < Q, ∑ u, queryNorm A h j u ^ 2 = 1) :
    ∑ u : U, ∑ j ∈ Finset.range Q, (queryNorm A h j u) ^ 2 = (Q : ℝ) := by
  (first | exact P2MHole03_1c34b7f2.solution A h hunit | (apply P2MHole03_1c34b7f2.solution <;> assumption))

namespace P2MHole04_2e023fe5
theorem solution {U : Type} [inst : Fintype U] [inst_1 : DecidableEq U] {Q : ℕ} (s : Finset U) (α : ℝ)
  (e : U → ℝ) (hα : (0 : ℝ) < α) (hQ : (0 : ℕ) < Q) (hpoint : ∀ u ∈ s, e u ≥ α ^ (2 : ℕ) / ↑Q)
  (htot : ∑ u ∈ s, e u ≤ ↑Q) : ↑s.card ≤ ↑Q ^ (2 : ℕ) / α ^ (2 : ℕ) := by
  have hsum : ∑ u ∈ s, (α ^ (2 : ℕ) / ↑Q) ≤ ∑ u ∈ s, e u :=
    Finset.sum_le_sum fun u hu => hpoint u hu
  have hsum1 : ∑ u ∈ s, (α ^ (2 : ℕ) / ↑Q) ≤ (↑Q : ℝ) := le_trans hsum htot
  have hsum2 : ∑ u ∈ s, (α ^ (2 : ℕ) / ↑Q) = ↑s.card * (α ^ (2 : ℕ) / ↑Q) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum2] at hsum1
  have hQ0 : (↑Q : ℝ) ≠ 0 := by positivity
  have hprod : (↑s.card * (α ^ (2 : ℕ) / ↑Q)) * ↑Q = ↑s.card * α ^ (2 : ℕ) := by
    field_simp [hQ0]
  have hmul : (↑s.card * (α ^ (2 : ℕ) / ↑Q)) * ↑Q ≤ (↑Q : ℝ) * ↑Q :=
    mul_le_mul_of_nonneg_right hsum1 (by positivity)
  have hQ2 : (↑Q : ℝ) * ↑Q = (↑Q : ℝ) ^ (2 : ℕ) := by rw [pow_two]
  rw [hQ2] at hmul
  rw [hprod] at hmul
  rw [le_div_iff₀ (by positivity)]
  exact hmul
end P2MHole04_2e023fe5

/-- Markov counting: a set `s` whose points each carry energy `≥ α²/Q`, with total
    energy `≤ Q`, has `|s| ≤ Q²/α²`. -/
lemma heavy_count {U : Type} [Fintype U] [DecidableEq U] {Q : ℕ} (s : Finset U) (α : ℝ)
    (e : U → ℝ) (hα : 0 < α) (hQ : 0 < Q)
    (hpoint : ∀ u ∈ s, e u ≥ α ^ 2 / (Q : ℝ))
    (htot : ∑ u ∈ s, e u ≤ (Q : ℝ)) :
    (s.card : ℝ) ≤ (Q : ℝ) ^ 2 / α ^ 2 := by
  (first | exact P2MHole04_2e023fe5.solution s α e hα hQ hpoint htot | (apply P2MHole04_2e023fe5.solution <;> assumption))

/-- **Lemma 3.3** (Coladangelo et al., arXiv:2608.31112 (sha256 b75095a2…), p.15): for any
quantum query algorithm `A` making `Q` queries to an oracle `h`,

1. for every query (0-based `j < Q`, the paper's `j + 1 ∈ [Q]`),
   `Σ_{u} (w̃^{j+1}_u(h))² = 1`;
2. for every `α > 0`, at most `Q²/α²` inputs `u` have `w̃_u(h) ≥ α`.

**Formalization Note** The oracle's input set is any finite type `U` (the paper's
`[n] × Σ`); the query register is exactly `U` (no idle sector), which the equality in item 1
needs. -/
theorem solution {U W O : Type} [Fintype U] [DecidableEq U] [Fintype W]
    [DecidableEq W] [Fintype O] {Q : ℕ} (A : QueryAlg U W O Q) (h : U → Bool) :
    (∀ j < Q, ∑ u, queryNorm A h j u ^ 2 = 1) ∧
      ∀ α : ℝ, 0 < α →
        ((Finset.univ.filter fun u => α ≤ totalQueryNorm A h u).card : ℝ) ≤ (Q : ℝ) ^ 2 / α ^ 2 := by
  have hunit : ∀ j < Q, ∑ u, queryNorm A h j u ^ 2 = 1 := by
    intro j hj
    have hn : ∑ u : U, ∑ a : W, ‖A.state h j (u, a)‖ ^ 2 = 1 := by
      have hpar : ‖A.state h j‖ ^ 2 = ∑ p : U × W, ‖A.state h j p‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
      have hswap : ∑ p : U × W, ‖A.state h j p‖ ^ 2 = ∑ u : U, ∑ a : W, ‖A.state h j (u, a)‖ ^ 2 := by
        rw [Fintype.sum_prod_type (fun p : U × W => ‖A.state h j p‖ ^ 2)]
      calc
        ∑ u : U, ∑ a : W, ‖A.state h j (u, a)‖ ^ 2
          = ∑ p : U × W, ‖A.state h j p‖ ^ 2 := by rw [hswap]
        _ = ‖A.state h j‖ ^ 2 := by rw [hpar]
        _ = 1 := by rw [state_unit A h j hj]; norm_num
    have hsq : ∑ u : U, queryNorm A h j u ^ 2 = ∑ u : U, ∑ a : W, ‖A.state h j (u, a)‖ ^ 2 := by
      apply Fintype.sum_congr
      intro u
      rw [queryNorm, Real.sq_sqrt (by positivity)]
    rw [hsq, hn]
  constructor
  · exact hunit
  · intro α hα
    set F := (Finset.univ.filter (fun u => α ≤ totalQueryNorm A h u)) with hF
    by_cases hQ : Q = 0
    · have htot : ∀ u, totalQueryNorm A h u = 0 := by
        intro u
        simp [totalQueryNorm, hQ, Finset.range_zero, Finset.sum_empty]
      have hsub : F = ∅ := by
        ext u
        have hn : ¬ α ≤ totalQueryNorm A h u := by
          rw [htot u]
          linarith
        simp [hF, hn]
      rw [hsub, Finset.card_empty, hQ]
      norm_num
    · have hQpos : 0 < Q := Nat.pos_of_ne_zero hQ
      set g : U → ℝ := fun u => ∑ j ∈ Finset.range Q, (queryNorm A h j u) ^ 2 with hg
      have hpoint : ∀ u ∈ F, g u ≥ α ^ 2 / (Q : ℝ) := by
        intro u hu
        have huq : α ≤ totalQueryNorm A h u := (Finset.mem_filter.mp hu).2
        exact heavy_energy A h u α hα huq hQpos
      have hgn : ∀ u, 0 ≤ g u := by
        intro u
        exact Finset.sum_nonneg (fun j hj => sq_nonneg (queryNorm A h j u))
      have hsum_le : ∑ u ∈ F, g u ≤ (Q : ℝ) := by
        calc
          ∑ u ∈ F, g u ≤ ∑ u : U, g u := Finset.sum_le_univ_sum_of_nonneg hgn
          _ = ∑ u : U, ∑ j ∈ Finset.range Q, (queryNorm A h j u) ^ 2 := by simp [hg]
          _ = (Q : ℝ) := energy_total A h hunit
      exact heavy_count F α g hα hQpos hpoint hsum_le
