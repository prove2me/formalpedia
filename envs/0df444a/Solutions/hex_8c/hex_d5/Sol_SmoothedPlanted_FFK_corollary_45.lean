-- Prove2me | solution 1 for SmoothedPlanted.FFK.corollary_45
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-29T21:17:04.122907+00:00
-- url     : https://prove2.me/submissions/cd99649a-fcab-479a-84e9-bf8052f98ee5

import Definitions.hex_a3.hex_3d.Def_SmoothedPlanted_FFK_Dual

open scoped BigOperators
open MeasureTheory ProbabilityTheory

noncomputable section

open SmoothedPlanted.FFK

lemma psd_entry_sum {ι : Type} [Fintype ι] {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ ∑ x, ∑ y, A x y * B x y := by
  have h := (hA.hadamard hB).dotProduct_mulVec_nonneg (fun _ => 1)
  simpa [dotProduct, Matrix.mulVec, Matrix.hadamard] using h

lemma bound_one {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (Δ : ℝ)
    (α β μ : ℝ) (γ : Fin n → ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (hdual : dualFeasible G α β μ γ N) (M : Gram (Fin n)) (hM : thetaFeasible G k Δ M) :
    mass M ≤ α + β * (k : ℝ) * ((k : ℝ) - 1) + 2 * μ * Δ := by
  classical
  obtain ⟨hβ, hμ, _, hN, hD⟩ := hdual
  unfold thetaFeasible at hM
  obtain ⟨hMp, h00, h0v, hpos, hoff, hadj⟩ := hM
  have hsym : ∀ x y, M y x = M x y := fun x y => by
    have := hMp.1.apply x y; simpa using this
  have key := psd_entry_sum hD hMp
  rw [Fintype.sum_option] at key
  simp only [Fintype.sum_option, dualMatrix] at key
  rw [h00] at key
  have e1 : ∀ v, M (some v) none = M (some v) (some v) := fun v => by rw [hsym, h0v]
  simp only [h0v, e1] at key
  -- split the (v,w) sum
  have split : ∀ v w, ((if v = w then γ v else β) + μ * adjacency G v w - N v w) * M (some v) (some w)
      = (if v = w then γ v * M (some v) (some w) else 0) + β * (if v ≠ w then M (some v) (some w) else 0)
        + μ * (if G.Adj v w then M (some v) (some w) else 0) - N v w * M (some v) (some w) := by
    intro v w
    unfold adjacency
    by_cases h : v = w <;> by_cases h' : G.Adj v w <;> simp [h, h'] <;> ring
  simp only [split, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq, Finset.mem_univ, if_true] at key
  have hNM : 0 ≤ ∑ v, ∑ w, N v w * M (some v) (some w) :=
    Finset.sum_nonneg (fun v _ => Finset.sum_nonneg (fun w _ => mul_nonneg (hN v w) (hpos v w)))
  have hb : β * (∑ v, ∑ w, if v ≠ w then M (some v) (some w) else 0) ≤ β * ((k : ℝ) * ((k : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_left hoff hβ
  have hm : μ * (∑ v, ∑ w, if G.Adj v w then M (some v) (some w) else 0) ≤ μ * (2 * Δ) :=
    mul_le_mul_of_nonneg_left (by linarith) hμ
  unfold mass
  have hs1 : ∑ x, -(γ x + 1) / 2 * M (some x) (some x) =
      -(1/2) * ∑ x, γ x * M (some x) (some x) - (1/2) * ∑ x, M (some x) (some x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  have hb' : β * (∑ v, ∑ w, if v ≠ w then M (some v) (some w) else 0) ≤ β * (k : ℝ) * ((k : ℝ) - 1) := by
    rw [mul_assoc]; exact hb
  have hm' : μ * (∑ v, ∑ w, if G.Adj v w then M (some v) (some w) else 0) ≤ 2 * μ * Δ := by
    linarith
  rw [hs1] at key
  linarith [key, hNM, hb', hm']

theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (Δ : ℝ)
    (hΔ : 0 < Δ) (α β μ : ℝ) (γ : Fin n → ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (hdual : dualFeasible G α β μ γ N) :
    thetaPrime G k Δ ≤ α + β * (k : ℝ) * ((k : ℝ) - 1) + 2 * μ * Δ := by
  classical
  unfold thetaPrime
  apply csSup_le
  · refine ⟨mass (fun x y => if x = none ∧ y = none then (1:ℝ) else 0), _, ?_, rfl⟩
    unfold thetaFeasible
    refine ⟨?_, by simp, by simp, fun v w => by simp, ?_, by simp; exact hΔ.le⟩
    · have : (fun x y : Option (Fin n) => if x = none ∧ y = none then (1:ℝ) else 0) =
          Matrix.vecMulVec (fun x => if x = none then 1 else 0) (fun x => if x = none then 1 else 0) := by
        funext x y; by_cases hx : x = none <;> by_cases hy : y = none <;> simp [Matrix.vecMulVec_apply, hx, hy]
      rw [this]
      have h := Matrix.posSemidef_vecMulVec_self_star (fun x : Option (Fin n) => if x = none then (1:ℝ) else 0)
      simpa using h
    · simp only [reduceCtorEq, false_and, if_false, ite_self, Finset.sum_const_zero]
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp
      · have : (1:ℝ) ≤ k := by exact_mod_cast h
        nlinarith
  · rintro z ⟨M, hM, rfl⟩
    exact bound_one G k Δ α β μ γ N hdual M hM
