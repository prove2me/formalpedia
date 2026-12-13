-- Prove2me | solution 1 for NearestDSM.lemma_3_7
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-13T02:21:23.620481+00:00
-- url     : https://prove2.me/submissions/07bdcda8-12c9-4a95-a45b-914baa565e1e

import Mathlib
import Definitions.hex_e0.hex_b9.Def_NearestDSM_equivClass
import Definitions.hex_ff.hex_8b.Def_NearestDSM_blockShift
import Definitions.hex_5b.hex_ff.Def_NearestDSM_lastBlock

namespace NearestDSMLem37

open Matrix NearestDSM

private def rowVal {n : ℕ} (d : Dual n) (a : Fin (n + 1)) : ℝ :=
  Fin.lastCases (0 : ℝ) (fun r => d (Sum.inr r)) a

private lemma Amat_transpose_mulVec_apply {n : ℕ} (y : Dual n) (a b : Fin (n + 1)) :
    ((Amat n)ᵀ *ᵥ WithLp.ofLp y) (a, b) = y (Sum.inl b) + rowVal y a := by
  simp only [mulVec, dotProduct, transpose_apply, Amat, Matrix.of_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]
  have hc : ∑ j : Fin (n + 1), (if b = j then (1 : ℝ) else 0) * y (Sum.inl j) = y (Sum.inl b) := by
    simp
  rw [hc]
  congr 1
  unfold rowVal
  refine Fin.lastCases ?_ ?_ a
  · simp [fun r : Fin n => (Fin.castSucc_ne_last r).symm]
  · intro r; simp [Fin.castSucc_inj]

private lemma pot_eq_of_reachable {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (yt y : Dual n) (hy : y ∈ equivClass Xh yt) :
    let d := yt - y
    let pot : Fin (n + 1) ⊕ Fin (n + 1) → ℝ :=
      Sum.elim (fun a => rowVal d a) (fun b => -d (Sum.inl b))
    ∀ u v, (bipGraph (Xmat Xh yt)).Reachable u v → pot u = pot v := by
  intro d pot u v hreach
  have hedge : ∀ u v, (bipGraph (Xmat Xh yt)).Adj u v → pot u = pot v := by
    intro u v hadj
    have hrel : (∃ a b, u = Sum.inl a ∧ v = Sum.inr b ∧ Xmat Xh yt a b ≠ 0) ∨
        (∃ a b, v = Sum.inl a ∧ u = Sum.inr b ∧ Xmat Xh yt a b ≠ 0) := by
      rw [bipGraph, SimpleGraph.fromRel_adj] at hadj
      exact hadj.2
    have hkey : ∀ a b, Xmat Xh yt a b ≠ 0 → rowVal d a = -d (Sum.inl b) := by
      intro a b hne
      have hpos : 0 < Xmat Xh yt a b := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hne)
      have hX : Xmat Xh y a b = Xmat Xh yt a b := congrFun (congrFun hy a) b
      have hYt : 0 < Ymat Xh yt a b := by unfold Xmat at hpos; simpa using hpos
      have hY : 0 < Ymat Xh y a b := by
        rw [← hX] at hpos; unfold Xmat at hpos; simpa using hpos
      have hYeq : Ymat Xh y a b = Ymat Xh yt a b := by
        unfold Xmat at hX; rw [max_eq_left hY.le, max_eq_left hYt.le] at hX; exact hX
      unfold Ymat at hYeq
      have hdiff : ((Amat n)ᵀ *ᵥ WithLp.ofLp d) (a, b) = 0 := by
        have hlin : (Amat n)ᵀ *ᵥ WithLp.ofLp (yt - y) =
            (Amat n)ᵀ *ᵥ WithLp.ofLp yt - (Amat n)ᵀ *ᵥ WithLp.ofLp y := by
          simpa using mulVec_sub (Amat n)ᵀ (WithLp.ofLp yt) (WithLp.ofLp y)
        dsimp only [d]; rw [hlin]; simp; linarith
      rw [Amat_transpose_mulVec_apply] at hdiff
      linarith
    rcases hrel with ⟨a, b, rfl, rfl, hne⟩ | ⟨a, b, rfl, rfl, hne⟩
    · exact hkey a b hne
    · exact (hkey a b hne).symm
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (hedge _ _ hadj).trans ih

theorem lemma_3_7_impl {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (yt y : Dual n)
    (hy : y ∈ equivClass Xh yt) :
    yt - y ∈ Submodule.span ℝ
      (Set.range fun κ : {κ : (bipGraph (Xmat Xh yt)).ConnectedComponent // κ ≠ lastBlock Xh yt} =>
        blockShift Xh yt κ.1) := by
  classical
  let G := bipGraph (Xmat Xh yt)
  let d := yt - y
  let pot : Fin (n + 1) ⊕ Fin (n + 1) → ℝ :=
    Sum.elim (fun a => rowVal d a) (fun b => -d (Sum.inl b))
  have hpot_const : ∀ u v, G.Reachable u v → pot u = pot v := pot_eq_of_reachable Xh yt y hy
  let lam : G.ConnectedComponent → ℝ := Quot.lift pot hpot_const
  have hlam_mk : ∀ u, lam (G.connectedComponentMk u) = pot u := fun _ => rfl
  have hlam_last : lam (lastBlock Xh yt) = 0 := by
    unfold lastBlock
    change lam (G.connectedComponentMk (Sum.inl (Fin.last n))) = 0
    rw [hlam_mk]
    simp [pot, rowVal]
  have hd_eq : d = ∑ κ : {κ : G.ConnectedComponent // κ ≠ lastBlock Xh yt},
      lam κ.1 • blockShift Xh yt κ.1 := by
    ext i
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rcases i with b | r
    · have hterm : ∀ κ : G.ConnectedComponent,
          lam κ * (blockShift Xh yt κ) (Sum.inl b) =
            if G.connectedComponentMk (Sum.inr b) = κ then -lam κ else 0 := fun κ => by
        unfold blockShift shiftVec
        simp only [Sum.elim_inl, Set.mem_ofPred_eq]
        split_ifs <;> ring
      have hsum_all : ∑ κ : {κ : G.ConnectedComponent // κ ≠ lastBlock Xh yt},
            lam κ.1 * (blockShift Xh yt κ.1) (Sum.inl b) =
          ∑ κ : G.ConnectedComponent,
            lam κ * (blockShift Xh yt κ) (Sum.inl b) := by
        rw [← Finset.sum_subtype (Finset.univ.filter (· ≠ lastBlock Xh yt))
          (fun _ => by simp) (fun κ => lam κ * (blockShift Xh yt κ) (Sum.inl b))]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun κ _ hκ => ?_
        have heq : κ = lastBlock Xh yt := by simpa using hκ
        rw [heq, hlam_last, zero_mul]
      rw [hsum_all]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq Finset.univ (G.connectedComponentMk (Sum.inr b)),
        if_pos (Finset.mem_univ _), hlam_mk]
      simp [pot]
    · have hterm : ∀ κ : G.ConnectedComponent,
          lam κ * (blockShift Xh yt κ) (Sum.inr r) =
            if G.connectedComponentMk (Sum.inl (Fin.castSucc r)) = κ then lam κ else 0 := fun κ => by
        unfold blockShift shiftVec
        simp only [Sum.elim_inr, Set.mem_ofPred_eq]
        split_ifs <;> ring
      have hsum_all : ∑ κ : {κ : G.ConnectedComponent // κ ≠ lastBlock Xh yt},
            lam κ.1 * (blockShift Xh yt κ.1) (Sum.inr r) =
          ∑ κ : G.ConnectedComponent,
            lam κ * (blockShift Xh yt κ) (Sum.inr r) := by
        rw [← Finset.sum_subtype (Finset.univ.filter (· ≠ lastBlock Xh yt))
          (fun _ => by simp) (fun κ => lam κ * (blockShift Xh yt κ) (Sum.inr r))]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun κ _ hκ => ?_
        have heq : κ = lastBlock Xh yt := by simpa using hκ
        rw [heq, hlam_last, zero_mul]
      rw [hsum_all]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq Finset.univ (G.connectedComponentMk (Sum.inl (Fin.castSucc r))),
        if_pos (Finset.mem_univ _), hlam_mk]
      simp [pot, rowVal]
  change d ∈ _
  rw [hd_eq]
  exact Submodule.sum_mem _ fun κ _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨κ, rfl⟩)

end NearestDSMLem37

open NearestDSM

theorem solution {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (yt y : Dual n)
    (hy : y ∈ equivClass Xh yt) :
    yt - y ∈ Submodule.span ℝ
      (Set.range fun κ : {κ : (bipGraph (Xmat Xh yt)).ConnectedComponent // κ ≠ lastBlock Xh yt} =>
        blockShift Xh yt κ.1) :=
  NearestDSMLem37.lemma_3_7_impl Xh yt y hy

