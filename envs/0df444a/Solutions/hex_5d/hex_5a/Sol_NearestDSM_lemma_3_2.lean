-- Prove2me | solution 1 for NearestDSM.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-13T01:44:02.941654+00:00
-- url     : https://prove2.me/submissions/964e42e6-6363-4bb8-88dc-e8c06bc3c9d4

import Mathlib
import Definitions.hex_65.hex_cd.Def_NearestDSM_Xmat
import Definitions.hex_e0.hex_b9.Def_NearestDSM_equivClass

open Matrix NearestDSM

private theorem equivClass_iff_linear {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (yt y : Dual n) :
    y ∈ equivClass Xh yt ↔
      ∀ p : Fin (n + 1) × Fin (n + 1),
        (0 < Xmat Xh yt p.1 p.2 →
            ((Amat n)ᵀ *ᵥ WithLp.ofLp y) p = Xmat Xh yt p.1 p.2 - Xh p.1 p.2) ∧
          (Xmat Xh yt p.1 p.2 = 0 →
            ((Amat n)ᵀ *ᵥ WithLp.ofLp y) p ≤ Xmat Xh yt p.1 p.2 - Xh p.1 p.2) := by
  change Xmat Xh y = Xmat Xh yt ↔ _
  rw [← Matrix.ext_iff, Prod.forall]
  refine forall_congr' fun a => forall_congr' fun b => ?_
  change max (Xh a b + ((Amat n)ᵀ *ᵥ WithLp.ofLp y) (a, b)) 0 = Xmat Xh yt a b ↔ _
  have hnn : 0 ≤ Xmat Xh yt a b := le_max_right _ _
  constructor
  · intro h
    refine ⟨fun hpos => ?_, fun hz => ?_⟩
    · have hlt : 0 < max (Xh a b + ((Amat n)ᵀ *ᵥ WithLp.ofLp y) (a, b)) 0 := h.symm ▸ hpos
      have hpos' : 0 < Xh a b + ((Amat n)ᵀ *ᵥ WithLp.ofLp y) (a, b) := by
        by_contra hle
        rw [max_eq_right (not_lt.mp hle)] at hlt
        exact lt_irrefl 0 hlt
      rw [max_eq_left hpos'.le] at h
      linarith
    · rw [hz] at h ⊢
      have hle : Xh a b + ((Amat n)ᵀ *ᵥ WithLp.ofLp y) (a, b) ≤ 0 := by
        linarith [le_max_left (Xh a b + ((Amat n)ᵀ *ᵥ WithLp.ofLp y) (a, b)) 0]
      linarith
  · rintro ⟨heq, hle⟩
    rcases hnn.eq_or_lt with h0 | hpos
    · have hle' : Xh a b + ((Amat n)ᵀ *ᵥ WithLp.ofLp y) (a, b) ≤ 0 := by
        linarith [hle h0.symm]
      rw [max_eq_right hle', ← h0]
    · have heq' : Xh a b + ((Amat n)ᵀ *ᵥ WithLp.ofLp y) (a, b) = Xmat Xh yt a b := by
        linarith [heq hpos]
      rw [heq', max_eq_left hpos.le]

private theorem linear_iff_polar {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (yt y : Dual n) :
    (∀ p : Fin (n + 1) × Fin (n + 1),
        (0 < Xmat Xh yt p.1 p.2 →
            ((Amat n)ᵀ *ᵥ WithLp.ofLp y) p = Xmat Xh yt p.1 p.2 - Xh p.1 p.2) ∧
          (Xmat Xh yt p.1 p.2 = 0 →
            ((Amat n)ᵀ *ᵥ WithLp.ofLp y) p ≤ Xmat Xh yt p.1 p.2 - Xh p.1 p.2)) ↔
      ∀ w : Fin (n + 1) × Fin (n + 1) → ℝ, 0 ≤ w →
        0 ≤ (w - fun p => Xmat Xh yt p.1 p.2) ⬝ᵥ
          ((fun p => Xmat Xh yt p.1 p.2 - Xh p.1 p.2) - (Amat n)ᵀ *ᵥ WithLp.ofLp y) := by
  set x : Fin (n + 1) × Fin (n + 1) → ℝ := fun p => Xmat Xh yt p.1 p.2
  set v : Fin (n + 1) × Fin (n + 1) → ℝ :=
    (fun p => Xmat Xh yt p.1 p.2 - Xh p.1 p.2) - (Amat n)ᵀ *ᵥ WithLp.ofLp y
  have hx_nn : ∀ p, 0 ≤ x p := fun p => le_max_right _ _
  constructor
  · intro h w hw
    refine Finset.sum_nonneg fun p _ => ?_
    rcases (hx_nn p).eq_or_lt with h0 | hpos
    · have hv_nn : 0 ≤ v p := by
        have := (h p).2 h0.symm
        dsimp [v]
        linarith
      have hwx_nn : 0 ≤ (w - x) p := by
        change 0 ≤ w p - x p
        rw [← h0, sub_zero]
        exact hw p
      exact mul_nonneg hwx_nn hv_nn
    · have hv0 : v p = 0 := by
        have := (h p).1 hpos
        dsimp [v]
        linarith
      simp [hv0]
  · intro h
    have hv_nn : ∀ p, 0 ≤ v p := by
      intro p
      let w : Fin (n + 1) × Fin (n + 1) → ℝ := fun q => x q + if q = p then 1 else 0
      have hw : 0 ≤ w := fun q => by
        dsimp [w]
        split_ifs <;> linarith [hx_nn q]
      have hdot := h w hw
      have hsub : w - x = fun q => if q = p then (1 : ℝ) else 0 := by
        ext q
        simp [w]
      rw [hsub] at hdot
      simpa [dotProduct] using hdot
    have h0 := h 0 (fun _ => le_rfl)
    have hsum_le : ∑ q : Fin (n + 1) × Fin (n + 1), x q * v q ≤ 0 := by
      simp only [dotProduct, Pi.sub_apply, Pi.zero_apply, zero_sub, neg_mul,
        Finset.sum_neg_distrib] at h0
      linarith
    have hsum0 : ∑ q : Fin (n + 1) × Fin (n + 1), x q * v q = 0 :=
      le_antisymm hsum_le (Finset.sum_nonneg fun q _ => mul_nonneg (hx_nn q) (hv_nn q))
    have hmul0 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ =>
      mul_nonneg (hx_nn q) (hv_nn q)).mp hsum0
    intro p
    refine ⟨fun hpos => ?_, fun _ => ?_⟩
    · have hp0 : x p * v p = 0 := hmul0 p (Finset.mem_univ p)
      have hv0 : v p = 0 := (mul_eq_zero.mp hp0).resolve_left hpos.ne'
      dsimp [v] at hv0
      linarith
    · have := hv_nn p
      dsimp [v] at this
      linarith

theorem solution {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (yt y : Dual n) :
    List.TFAE
      [ y ∈ equivClass Xh yt,
        ∀ p : Fin (n + 1) × Fin (n + 1),
          (0 < Xmat Xh yt p.1 p.2 →
              ((Amat n)ᵀ *ᵥ WithLp.ofLp y) p = Xmat Xh yt p.1 p.2 - Xh p.1 p.2) ∧
            (Xmat Xh yt p.1 p.2 = 0 →
              ((Amat n)ᵀ *ᵥ WithLp.ofLp y) p ≤ Xmat Xh yt p.1 p.2 - Xh p.1 p.2),
        ∀ w : Fin (n + 1) × Fin (n + 1) → ℝ, 0 ≤ w →
          0 ≤ (w - fun p => Xmat Xh yt p.1 p.2) ⬝ᵥ
            ((fun p => Xmat Xh yt p.1 p.2 - Xh p.1 p.2) - (Amat n)ᵀ *ᵥ WithLp.ofLp y) ] := by
  tfae_have 1 ↔ 2 := equivClass_iff_linear Xh yt y
  tfae_have 2 ↔ 3 := linear_iff_polar Xh yt y
  tfae_finish
