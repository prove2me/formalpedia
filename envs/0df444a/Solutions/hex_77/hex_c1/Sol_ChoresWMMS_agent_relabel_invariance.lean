-- Prove2me | solution 1 for ChoresWMMS.agent_relabel_invariance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:45:38.505184+00:00
-- url     : https://prove2.me/submissions/0d303473-fa9a-4a72-b05b-46dc0a7b1dfa

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open ChoresWMMS Finset

theorem solution {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : ChoresWMMS.Instance N M) (σ : N ≃ N) :
    (∀ i, WMMS (⟨fun j => I.w (σ j), fun j => I.v (σ j)⟩ : ChoresWMMS.Instance N M) i
        = WMMS I (σ i)) ∧
      ∀ (α : ℝ) (A : M → N),
        IsApproxWMMS (⟨fun j => I.w (σ j), fun j => I.v (σ j)⟩ : ChoresWMMS.Instance N M) α A ↔
          IsApproxWMMS I α (σ ∘ A) := by
  set I' : ChoresWMMS.Instance N M := ⟨fun j => I.w (σ j), fun j => I.v (σ j)⟩ with hI'
  have hb : ∀ (A : M → N) (j : N), bundle (σ ∘ A) (σ j) = bundle A j := by
    intro A j; unfold bundle; ext e; simp
  have hU : ∀ i (A : M → N), unfairness I' i A = unfairness I (σ i) (σ ∘ A) := by
    intro i A
    apply le_antisymm
    · apply Finset.sup'_le; intro j _
      have := Finset.le_sup' (fun k => I.cost (σ i) (bundle (σ ∘ A) k) / I.w k) (mem_univ (σ j))
      simp only [hb] at this
      exact this
    · apply Finset.sup'_le; intro k _
      have h := Finset.le_sup' (fun j => I'.cost i (bundle A j) / I'.w j) (mem_univ (σ.symm k))
      have hk : σ (σ.symm k) = k := σ.apply_symm_apply k
      have hbk : bundle (σ ∘ A) k = bundle A (σ.symm k) := by rw [← hb A (σ.symm k), hk]
      rw [hbk]
      unfold unfairness
      simp only [hI', Instance.cost, hk] at h ⊢
      exact h
  have hW : ∀ i, WMMS I' i = WMMS I (σ i) := by
    intro i
    unfold WMMS
    show I.w (σ i) * _ = I.w (σ i) * _
    congr 1
    apply le_antisymm
    · apply Finset.le_inf'; intro A _
      have h1 : σ ∘ (σ.symm ∘ A) = A := by funext e; simp
      calc (univ : Finset (M → N)).inf' univ_nonempty (fun A => unfairness I' i A)
          ≤ unfairness I' i (σ.symm ∘ A) := Finset.inf'_le _ (mem_univ _)
        _ = unfairness I (σ i) A := by rw [hU, h1]
    · apply Finset.le_inf'; intro A _
      rw [hU]; exact Finset.inf'_le _ (mem_univ _)
  refine ⟨hW, fun α A => ?_⟩
  constructor
  · intro h k
    have := h (σ.symm k)
    rw [hW, σ.apply_symm_apply] at this
    have hbk : bundle (σ ∘ A) k = bundle A (σ.symm k) := by
      rw [← hb A (σ.symm k), σ.apply_symm_apply]
    rw [hbk]
    simpa [hI', Instance.cost, σ.apply_symm_apply] using this
  · intro h i
    have := h (σ i)
    rw [hb] at this
    rw [hW]
    simpa [hI', Instance.cost] using this
