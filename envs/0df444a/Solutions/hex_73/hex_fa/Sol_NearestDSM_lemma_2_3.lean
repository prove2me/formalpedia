-- Prove2me | solution 1 for NearestDSM.lemma_2_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T20:34:30.762193+00:00
-- url     : https://prove2.me/submissions/646ad9ae-1749-4468-8a4b-bb52efdf259b

import Mathlib
import Definitions.hex_80.hex_8c.Def_NearestDSM_Vmat
import Definitions.hex_90.hex_34.Def_NearestDSM_IsConnectedMat

open Matrix

namespace NearestDSM.L23

/-- Row multiplier of row `a`, with `0` for the last row. -/
noncomputable def rho {n : ℕ} (y : Fin (n + 1) ⊕ Fin n → ℝ) (a : Fin (n + 1)) : ℝ :=
  ∑ r : Fin n, if a = Fin.castSucc r then y (Sum.inr r) else 0

lemma rho_last {n : ℕ} (y : Fin (n + 1) ⊕ Fin n → ℝ) : rho y (Fin.last n) = 0 := by
  unfold rho
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [if_neg (Fin.castSucc_ne_last r).symm]

lemma rho_castSucc {n : ℕ} (y : Fin (n + 1) ⊕ Fin n → ℝ) (r : Fin n) :
    rho y (Fin.castSucc r) = y (Sum.inr r) := by
  unfold rho
  rw [Finset.sum_eq_single r]
  · simp
  · intro s _ hs
    rw [if_neg]
    intro h
    exact hs (Fin.castSucc_injective _ h).symm
  · simp

lemma AT_mulVec {n : ℕ} (y : Fin (n + 1) ⊕ Fin n → ℝ) (p : Fin (n + 1) × Fin (n + 1)) :
    ((Amat n)ᵀ *ᵥ y) p = y (Sum.inl p.2) + rho y p.1 := by
  simp [mulVec, dotProduct, Amat, Fintype.sum_sum_type, rho, eq_comm]

lemma Vmat_mulVec {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (y : Fin (n + 1) ⊕ Fin n → ℝ) :
    Vmat M *ᵥ y = Amat n *ᵥ (fun p => M p.1 p.2 * ((Amat n)ᵀ *ᵥ y) p) := by
  unfold Vmat
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  congr 1
  funext p
  exact mulVec_diagonal _ _ p

lemma quad {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (y : Fin (n + 1) ⊕ Fin n → ℝ) :
    y ⬝ᵥ (Vmat M *ᵥ y) = ∑ p, M p.1 p.2 * (((Amat n)ᵀ *ᵥ y) p) ^ 2 := by
  rw [Vmat_mulVec, dotProduct_mulVec, ← mulVec_transpose, dotProduct]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

lemma bip_adj {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (a b : Fin (n + 1))
    (h : M a b ≠ 0) : (bipGraph M).Adj (Sum.inl a) (Sum.inr b) := by
  simp only [bipGraph, SimpleGraph.fromRel_adj]
  exact ⟨by simp, Or.inl ⟨a, b, rfl, rfl, h⟩⟩

lemma const_of_reach {V : Type*} {G : SimpleGraph V} (f : V → ℝ)
    (hf : ∀ u v, G.Adj u v → f u = f v) {u v : V} (h : G.Reachable u v) : f u = f v := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (hf _ _ hadj).trans ih

lemma adj_cases {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) {u v : Fin (n + 1) ⊕ Fin (n + 1)}
    (h : (bipGraph M).Adj u v) :
    ∃ a b, M a b ≠ 0 ∧ ((u = Sum.inl a ∧ v = Sum.inr b) ∨ (v = Sum.inl a ∧ u = Sum.inr b)) := by
  simp only [bipGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨a, b, hu, hv, hM⟩ | ⟨a, b, hv, hu, hM⟩
  · exact ⟨a, b, hM, Or.inl ⟨hu, hv⟩⟩
  · exact ⟨a, b, hM, Or.inr ⟨hv, hu⟩⟩

end NearestDSM.L23

open NearestDSM NearestDSM.L23 in
theorem solution {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hM : ∀ a b, 0 ≤ M a b) :
    (Vmat M).det ≠ 0 ↔ IsConnectedMat M := by
  constructor
  · intro hdet
    by_contra hc
    have hne : ∃ v, ¬ (bipGraph M).Reachable (Sum.inl (Fin.last n)) v := by
      by_contra hall
      push Not at hall
      exact hc ⟨fun u v => ((hall u).symm).trans (hall v)⟩
    obtain ⟨v, hv⟩ := hne
    classical
    let g : Fin (n + 1) ⊕ Fin (n + 1) → ℝ := fun x =>
      if (bipGraph M).Reachable (Sum.inl (Fin.last n)) x then 0 else 1
    let y : Fin (n + 1) ⊕ Fin n → ℝ :=
      Sum.elim (fun b => -g (Sum.inr b)) (fun r => g (Sum.inl (Fin.castSucc r)))
    have hrho : ∀ a, rho y a = g (Sum.inl a) := by
      intro a
      cases a using Fin.lastCases with
      | last => rw [rho_last]; simp [g]
      | cast r => rw [rho_castSucc]; simp [y]
    have hg : ∀ a b, M a b ≠ 0 → g (Sum.inl a) = g (Sum.inr b) := by
      intro a b h
      have hadj := bip_adj M a b h
      simp only [g]
      by_cases hr : (bipGraph M).Reachable (Sum.inl (Fin.last n)) (Sum.inl a)
      · rw [if_pos hr, if_pos (hr.trans hadj.reachable)]
      · rw [if_neg hr, if_neg (fun h' => hr (h'.trans hadj.reachable.symm))]
    have hker : Vmat M *ᵥ y = 0 := by
      rw [Vmat_mulVec]
      have : (fun p : Fin (n + 1) × Fin (n + 1) => M p.1 p.2 * ((Amat n)ᵀ *ᵥ y) p) = 0 := by
        funext p
        rw [AT_mulVec, hrho]
        by_cases h : M p.1 p.2 = 0
        · simp [h]
        · rw [hg _ _ h]; simp [y]
      rw [this, mulVec_zero]
    have hy : y ≠ 0 := by
      intro h0
      rcases v with a | b
      · cases a using Fin.lastCases with
        | last => exact hv (SimpleGraph.Reachable.refl _)
        | cast r =>
          have := congrFun h0 (Sum.inr r)
          simp [y, g, hv] at this
      · have := congrFun h0 (Sum.inl b)
        simp [y, g, hv] at this
    exact hdet ((Matrix.exists_mulVec_eq_zero_iff).mp ⟨y, hy, hker⟩)
  · intro hc hdet
    obtain ⟨y, hy, hker⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet
    have hq : ∑ p, M p.1 p.2 * (((Amat n)ᵀ *ᵥ y) p) ^ 2 = 0 := by
      rw [← quad, hker, dotProduct_zero]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun p _ => mul_nonneg (hM p.1 p.2) (sq_nonneg _))).mp hq
    have hw : ∀ a b, M a b ≠ 0 → y (Sum.inl b) + rho y a = 0 := by
      intro a b h
      have := hterm (a, b) (Finset.mem_univ _)
      rw [AT_mulVec] at this
      rcases mul_eq_zero.mp this with h1 | h1
      · exact absurd h1 h
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
    let f : Fin (n + 1) ⊕ Fin (n + 1) → ℝ := Sum.elim (rho y) (fun b => -y (Sum.inl b))
    have hf : ∀ u v, (bipGraph M).Adj u v → f u = f v := by
      intro u v h
      obtain ⟨a, b, hab, h' | h'⟩ := adj_cases M h
      · obtain ⟨rfl, rfl⟩ := h'
        simp only [f, Sum.elim_inl, Sum.elim_inr]; linarith [hw a b hab]
      · obtain ⟨rfl, rfl⟩ := h'
        simp only [f, Sum.elim_inl, Sum.elim_inr]; linarith [hw a b hab]
    have h0 : ∀ v, f v = 0 := fun v => by
      rw [← const_of_reach f hf (hc.preconnected (Sum.inl (Fin.last n)) v)]
      simp [f, rho_last]
    apply hy
    funext i
    rcases i with b | r
    · have := h0 (Sum.inr b); simp only [f, Sum.elim_inr] at this; simpa using this
    · have := h0 (Sum.inl (Fin.castSucc r)); simp only [f, Sum.elim_inl] at this
      rw [rho_castSucc] at this; simpa using this
