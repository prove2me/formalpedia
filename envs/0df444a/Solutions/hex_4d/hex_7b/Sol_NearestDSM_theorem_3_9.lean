-- Prove2me | solution 1 for NearestDSM.theorem_3_9
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-15T21:41:47.271949+00:00
-- url     : https://prove2.me/submissions/b7991cbf-e5a3-4eda-97ea-edc92c2c48f8

import Mathlib
import Definitions.hex_e0.hex_b9.Def_NearestDSM_equivClass
import Definitions.hex_ff.hex_8b.Def_NearestDSM_blockShift
import Definitions.hex_5b.hex_ff.Def_NearestDSM_lastBlock
import Theorems.hex_5d.hex_5a.Thm_NearestDSM_lemma_3_2
import Theorems.hex_7f.hex_37.Thm_NearestDSM_lemma_3_7

open Classical Matrix NearestDSM

private def rowVal {n : ℕ} (d : Dual n) (a : Fin (n + 1)) : ℝ :=
  Fin.lastCases (0 : ℝ) (fun r => d (Sum.inr r)) a

private lemma Amat_transpose_mulVec_apply {n : ℕ} (y : Dual n) (a b : Fin (n + 1)) :
    ((Amat n)ᵀ *ᵥ WithLp.ofLp y) (a, b) = y (Sum.inl b) + rowVal y a := by
  simp only [mulVec, dotProduct, transpose_apply, Amat, Matrix.of_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]
  have hc : ∑ j : Fin (n + 1), (if b = j then (1 : ℝ) else 0) * y (Sum.inl j) = y (Sum.inl b) := by simp
  rw [hc]; congr 1; unfold rowVal
  refine Fin.lastCases ?_ (fun r => by simp [Fin.castSucc_inj]) a
  simp [fun r : Fin n => (Fin.castSucc_ne_last r).symm]

private lemma Amat_transpose_blockShift_sum {n : ℕ}
    (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (yt : Dual n)
    (lam : (bipGraph (Xmat Xh yt)).ConnectedComponent → ℝ)
    (hlast : lam (lastBlock Xh yt) = 0) (a b : Fin (n + 1)) :
    ((Amat n)ᵀ *ᵥ WithLp.ofLp (∑ κ, lam κ • blockShift Xh yt κ)) (a, b) =
      lam ((bipGraph (Xmat Xh yt)).connectedComponentMk (Sum.inl a)) -
        lam ((bipGraph (Xmat Xh yt)).connectedComponentMk (Sum.inr b)) := by
  rw [Amat_transpose_mulVec_apply]
  have hcol : (∑ κ, lam κ • blockShift Xh yt κ) (Sum.inl b) =
      -lam ((bipGraph (Xmat Xh yt)).connectedComponentMk (Sum.inr b)) := by
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ κ, lam κ * (blockShift Xh yt κ) (Sum.inl b) =
        if (bipGraph (Xmat Xh yt)).connectedComponentMk (Sum.inr b) = κ then -lam κ else 0 := fun κ => by
      unfold blockShift shiftVec; simp only [Sum.elim_inl, Set.mem_ofPred_eq]; split_ifs <;> ring
    simp_rw [hterm]
    rw [Finset.sum_ite_eq Finset.univ _, if_pos (Finset.mem_univ _)]
  have hrow : rowVal (∑ κ, lam κ • blockShift Xh yt κ) a =
      lam ((bipGraph (Xmat Xh yt)).connectedComponentMk (Sum.inl a)) := by
    unfold rowVal
    refine Fin.lastCases (by simp only [Fin.lastCases_last]; unfold lastBlock at hlast; exact hlast.symm)
      (fun r => ?_) a
    simp only [Fin.lastCases_castSucc, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ κ, lam κ * (blockShift Xh yt κ) (Sum.inr r) =
        if (bipGraph (Xmat Xh yt)).connectedComponentMk (Sum.inl (Fin.castSucc r)) = κ
        then lam κ else 0 := fun κ => by
      unfold blockShift shiftVec; simp only [Sum.elim_inr, Set.mem_ofPred_eq]; split_ifs <;> ring
    simp_rw [hterm]
    rw [Finset.sum_ite_eq Finset.univ _, if_pos (Finset.mem_univ _)]
  rw [hcol, hrow]; ring

theorem solution {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (yt : Dual n) :
    equivClass Xh yt =
        {y | ∃ lam : (bipGraph (Xmat Xh yt)).ConnectedComponent → ℝ, lam (lastBlock Xh yt) = 0 ∧
          y = yt + ∑ κ, lam κ • blockShift Xh yt κ ∧
          ∀ a b, (bipGraph (Xmat Xh yt)).connectedComponentMk (Sum.inl a) ≠
              (bipGraph (Xmat Xh yt)).connectedComponentMk (Sum.inr b) → Ymat Xh y a b ≤ 0} ∧
      ∃ (m : ℕ) (g : Fin m → Dual n) (h : Fin m → ℝ),
        equivClass Xh yt = {y | ∀ i, inner ℝ (g i) y ≤ h i} := by
  let G := bipGraph (Xmat Xh yt)
  constructor
  · ext y; simp only [Set.mem_ofPred_eq]; constructor
    · intro hy
      have hspan := lemma_3_7 Xh yt y hy
      rw [Submodule.mem_span_range_iff_exists_fun] at hspan
      obtain ⟨c, hc⟩ := hspan
      let lam : G.ConnectedComponent → ℝ := fun κ => if h : κ ≠ lastBlock Xh yt then -c ⟨κ, h⟩ else 0
      refine ⟨lam, by simp [lam], ?_, ?_⟩
      · have hsum_eq : ∑ κ, lam κ • blockShift Xh yt κ = -(yt - y) := by
          have h1 : ∑ κ : G.ConnectedComponent, lam κ • blockShift Xh yt κ =
              ∑ κ ∈ Finset.univ.filter (· ≠ lastBlock Xh yt), lam κ • blockShift Xh yt κ :=
            (Finset.sum_subset (Finset.filter_subset _ _) fun κ _ hκ => by
              have heq : κ = lastBlock Xh yt := by simpa using hκ
              simp [lam, heq]).symm
          rw [h1, ← hc, ← Finset.sum_neg_distrib, Finset.sum_subtype
            (Finset.univ.filter (· ≠ lastBlock Xh yt)) (p := (· ≠ lastBlock Xh yt))
            (fun _ => by simp) (fun κ => lam κ • blockShift Xh yt κ)]
          exact Finset.sum_congr rfl fun κ _ => by simp [lam, κ.2]
        rw [hsum_eq]; abel
      · intro a b hne
        have hX0 : Xmat Xh yt a b = 0 := by
          by_contra hnz
          have hadj : G.Adj (Sum.inl a) (Sum.inr b) := by
            dsimp only [G]; rw [bipGraph, SimpleGraph.fromRel_adj]
            exact ⟨by simp, Or.inl ⟨a, b, rfl, rfl, hnz⟩⟩
          exact hne (SimpleGraph.ConnectedComponent.sound hadj.reachable)
        have hXy0 : Xmat Xh y a b = 0 := (congrFun (congrFun hy a) b).trans hX0
        have := le_max_left (Ymat Xh y a b) 0; unfold Xmat at hXy0; linarith
    · rintro ⟨lam, hlast, rfl, hoff⟩
      change Xmat Xh (yt + ∑ κ, lam κ • blockShift Xh yt κ) = Xmat Xh yt
      ext a b
      have hY : Ymat Xh (yt + ∑ κ, lam κ • blockShift Xh yt κ) a b =
          Ymat Xh yt a b + lam (G.connectedComponentMk (Sum.inl a)) -
            lam (G.connectedComponentMk (Sum.inr b)) := by
        unfold Ymat
        have hlin : (Amat n)ᵀ *ᵥ WithLp.ofLp (yt + ∑ κ, lam κ • blockShift Xh yt κ) =
            (Amat n)ᵀ *ᵥ WithLp.ofLp yt + (Amat n)ᵀ *ᵥ WithLp.ofLp (∑ κ, lam κ • blockShift Xh yt κ) := by
          simpa using mulVec_add (Amat n)ᵀ (WithLp.ofLp yt) (WithLp.ofLp (∑ κ, lam κ • blockShift Xh yt κ))
        rw [hlin, Pi.add_apply, Amat_transpose_blockShift_sum Xh yt lam hlast a b]; ring
      by_cases hcomp : G.connectedComponentMk (Sum.inl a) = G.connectedComponentMk (Sum.inr b)
      · exact congrArg (max · 0) (by rw [hY, hcomp, add_sub_cancel_right])
      · have hX0 : Xmat Xh yt a b = 0 := by
          by_contra hnz
          have hadj : G.Adj (Sum.inl a) (Sum.inr b) := by
            dsimp only [G]; rw [bipGraph, SimpleGraph.fromRel_adj]
            exact ⟨by simp, Or.inl ⟨a, b, rfl, rfl, hnz⟩⟩
          exact hcomp (SimpleGraph.ConnectedComponent.sound hadj.reachable)
        exact (max_eq_right (hoff a b hcomp)).trans hX0.symm
  · let e : (Bool × (Fin (n + 1) × Fin (n + 1))) ≃
        Fin (Fintype.card (Bool × (Fin (n + 1) × Fin (n + 1)))) := Fintype.equivFin _
    let rowA : Fin (n + 1) × Fin (n + 1) → Dual n := fun p => WithLp.toLp 2 fun i => (Amat n) i p
    have hinner_A (p : Fin (n + 1) × Fin (n + 1)) (y : Dual n) :
        inner ℝ (rowA p) y = ((Amat n)ᵀ *ᵥ WithLp.ofLp y) p := by
      rw [PiLp.inner_apply]; simp [rowA, RCLike.inner_apply, mulVec, dotProduct, mul_comm]
    let g0 : Bool × (Fin (n + 1) × Fin (n + 1)) → Dual n := fun q =>
      if q.1 then rowA q.2 else if 0 < Xmat Xh yt q.2.1 q.2.2 then -(rowA q.2) else 0
    let h0 : Bool × (Fin (n + 1) × Fin (n + 1)) → ℝ := fun q =>
      if q.1 then Xmat Xh yt q.2.1 q.2.2 - Xh q.2.1 q.2.2
      else if 0 < Xmat Xh yt q.2.1 q.2.2 then -(Xmat Xh yt q.2.1 q.2.2 - Xh q.2.1 q.2.2) else 0
    refine ⟨Fintype.card (Bool × (Fin (n + 1) × Fin (n + 1))), fun i => g0 (e.symm i),
      fun i => h0 (e.symm i), ?_⟩
    ext y; simp only [Set.mem_ofPred_eq]
    have h32 := (lemma_3_2 Xh yt y).out 0 1
    rw [h32]; constructor
    · intro h i; rcases e.symm i with ⟨b, p⟩
      have hnn : 0 ≤ Xmat Xh yt p.1 p.2 := le_max_right _ _
      cases b
      · dsimp only [g0, h0]; simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs with hpos
        · rw [inner_neg_left, hinner_A, (h p).1 hpos]
        · simp
      · dsimp only [g0, h0]; simp only [↓reduceIte, hinner_A]
        rcases eq_or_lt_of_le hnn with hzero | hpos
        · exact (h p).2 hzero.symm
        · exact ((h p).1 hpos).le
    · intro h p
      have htrue := h (e (true, p)); have hfalse := h (e (false, p))
      simp only [Equiv.symm_apply_apply, g0, h0, ↓reduceIte, Bool.false_eq_true, hinner_A] at htrue hfalse
      refine ⟨fun hpos => ?_, fun _ => htrue⟩
      simp only [if_pos hpos, inner_neg_left, hinner_A] at hfalse; linarith
