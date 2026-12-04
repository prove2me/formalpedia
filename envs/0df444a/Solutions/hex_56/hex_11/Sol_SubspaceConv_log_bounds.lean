-- Prove2me | solution 1 for SubspaceConv.log_bounds
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T20:37:30.162442+00:00
-- url     : https://prove2.me/submissions/075c7ce7-cfe7-4780-aaba-5ffd16d6d8ee

import Mathlib
import Definitions.hex_ea.hex_95.Def_SubspaceConv_Mq

/-- The graph map `x ↦ (x, A x)` into `F^(j+m)`. -/
def subspaceConvGraph {F : Type} [Field F] (j m : ℕ) (A : Matrix (Fin m) (Fin j) F) :
    (Fin j → F) →ₗ[F] (Fin (j + m) → F) where
  toFun x := Fin.append x (Matrix.mulVec A x)
  map_add' x y := by
    ext i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp [Matrix.mulVec_add]
  map_smul' c x := by
    ext i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp [Matrix.mulVec_smul]

lemma subspaceConvGraph_injective {F : Type} [Field F] (j m : ℕ) :
    Function.Injective (fun A : Matrix (Fin m) (Fin j) F =>
      LinearMap.range (subspaceConvGraph j m A)) := by
  intro A B hAB
  simp only at hAB
  ext r l
  have hmem : subspaceConvGraph j m A (Pi.single l 1) ∈ LinearMap.range (subspaceConvGraph j m B) :=
    hAB ▸ LinearMap.mem_range_self _ _
  obtain ⟨y, hy⟩ := hmem
  have hy1 : y = Pi.single l 1 := by
    funext a
    have := congrFun hy (Fin.castAdd m a)
    simpa [subspaceConvGraph] using this
  subst hy1
  have := congrFun hy (Fin.natAdd j r)
  simp [subspaceConvGraph, Matrix.mulVec_single] at this
  exact this.symm

lemma subspaceConv_pow_le_Mq (F : Type) [Field F] [Fintype F] (j m k : ℕ) (hj : j ≤ k) :
    Fintype.card F ^ (j * m) ≤ SubspaceConv.Mq F (j + m) k := by
  let f : Matrix (Fin m) (Fin j) F → SubspaceConv.SubLE F (j + m) k := fun A =>
    ⟨LinearMap.range (subspaceConvGraph j m A),
      (LinearMap.finrank_range_le _).trans (by simp [hj])⟩
  have hf : Function.Injective f := by
    intro A B h
    exact subspaceConvGraph_injective j m (congrArg Subtype.val h)
  have := Nat.card_le_card_of_injective f hf
  unfold SubspaceConv.Mq
  refine le_trans (le_of_eq ?_) this
  rw [Nat.card_eq_fintype_card]
  show _ = Fintype.card (Fin m → Fin j → F)
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]

lemma subspaceConv_log_ge (F : Type) [Field F] [Fintype F] (j m k : ℕ) (hj : j ≤ k) :
    ((j * m : ℕ) : ℝ) ≤ Real.logb (Fintype.card F) (SubspaceConv.Mq F (j + m) k) := by
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hle := subspaceConv_pow_le_Mq F j m k hj
  have hpos : (0 : ℝ) < SubspaceConv.Mq F (j + m) k := by
    have : 0 < Fintype.card F ^ (j * m) := pow_pos Fintype.card_pos _
    exact_mod_cast lt_of_lt_of_le this hle
  rw [Real.le_logb_iff_rpow_le hq hpos, Real.rpow_natCast]
  exact_mod_cast hle

theorem solution (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    (∀ n k : ℕ, 1 ≤ k → 2 * k ≤ n →
      ((k * (n - k) : ℕ) : ℝ) ≤ Real.logb (Fintype.card F) (SubspaceConv.Mq F n k) ∧
        n * k ≤ 2 * (k * (n - k))) ∧
    (∀ n k : ℕ, n < 2 * k → ((n ^ 2 / 4 : ℕ) : ℝ) ≤
      Real.logb (Fintype.card F) (SubspaceConv.Mq F n k)) ∧
    (∀ n k : ℕ, k ≤ n → n * k ≤ 4 * (n ^ 2 / 4) + 1) := by
  refine ⟨fun n k _ hk => ⟨?_, ?_⟩, fun n k hk => ?_, fun n k hk => ?_⟩
  · have h := subspaceConv_log_ge F k (n - k) k le_rfl
    rwa [show k + (n - k) = n by omega] at h
  · obtain ⟨d, rfl⟩ : ∃ d, n = 2 * k + d := ⟨n - 2 * k, by omega⟩
    rw [show 2 * k + d - k = k + d by omega]
    nlinarith
  · have h := subspaceConv_log_ge F (n / 2) (n - n / 2) k (by omega)
    rw [show n / 2 + (n - n / 2) = n by omega] at h
    convert h using 3
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [show (2 * m) ^ 2 = 4 * (m * m) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
      congr 1 <;> omega
    · rw [show (2 * m + 1) ^ 2 = 1 + 4 * (m * m + m) by ring, Nat.add_mul_div_left _ _ (by norm_num)]
      rw [show (2 * m + 1) / 2 = m by omega, show 2 * m + 1 - m = m + 1 by omega]
      ring
  · have h1 : n * k ≤ n ^ 2 := by nlinarith
    have h2 : n ^ 2 % 4 ≤ 1 := by
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · rw [show (2 * m) ^ 2 = 4 * (m * m) by ring]; omega
      · rw [show (2 * m + 1) ^ 2 = 4 * (m * m + m) + 1 by ring]; omega
    have h3 := Nat.div_add_mod (n ^ 2) 4
    omega
