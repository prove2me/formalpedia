-- Prove2me | solution 1 for BipartiteQS.Classical.theorem_2_23
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:24:47.409138+00:00
-- url     : https://prove2.me/submissions/fd1f7401-39a1-41af-b2b3-63137d1c35fd

import Definitions.hex_3b.hex_cc.Def_BipartiteQS_Classical_HCoeff
set_option autoImplicit false
open BipartiteQS.Classical

namespace E39

theorem exists_string {β : Type} [Fintype β] [DecidableEq β] (F : β → ℕ) :
    ∃ z : Fin (∑ b, F b) → β, freq z = F := by
  have hc : Fintype.card (Σ b, Fin (F b)) = ∑ b, F b := by simp
  let e : (Σ b, Fin (F b)) ≃ Fin (∑ b, F b) := Fintype.equivFinOfCardEq hc
  refine ⟨fun i => (e.symm i).1, ?_⟩
  funext b
  unfold freq
  have : (Finset.univ.filter fun i : Fin (∑ b, F b) => (e.symm i).1 = b).card
      = (Finset.univ.filter fun s : (Σ b, Fin (F b)) => s.1 = b).card := by
    apply Finset.card_bij (fun i _ => e.symm i)
    · intro i hi; simpa using hi
    · intro i _ j _ h; exact e.symm.injective h
    · intro s hs; exact ⟨e s, by simpa using hs, by simp⟩
  rw [this]
  have : (Finset.univ.filter fun s : (Σ b, Fin (F b)) => s.1 = b).card = F b := by
    have h2 : (Finset.univ.filter fun s : (Σ b, Fin (F b)) => s.1 = b)
        = (Finset.univ : Finset (Fin (F b))).map ⟨fun a => ⟨b, a⟩, fun a a' h => by simpa using h⟩ := by
      ext ⟨c, a⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · rintro rfl; exact ⟨a, rfl⟩
      · rintro ⟨a', h⟩; exact (congrArg Sigma.fst h).symm
    rw [h2]; simp
  exact this

theorem rowMarg_freq {d k : ℕ} (z : Fin k → Fin d × Fin d) :
    rowMarginal (freq z) = freq (fun i => (z i).1) := by
  funext a
  unfold rowMarginal freq
  rw [Finset.card_eq_sum_card_fiberwise (f := fun i => (z i).2) (t := Finset.univ) (by simp)]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ext i
  simp [Prod.ext_iff]

theorem colMarg_freq {d k : ℕ} (z : Fin k → Fin d × Fin d) :
    colMarginal (freq z) = freq (fun i => (z i).2) := by
  funext a
  unfold colMarginal freq
  rw [Finset.card_eq_sum_card_fiberwise (f := fun i => (z i).1) (t := Finset.univ) (by simp)]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ext i
  simp [Prod.ext_iff, and_comm]

theorem hCoeff_ne_of {d : ℕ} (lam : Fin (d * d) → ℕ) (μ ν : Fin d → ℕ) (F : Fin d × Fin d → ℕ)
    (hF : IsRearrangement F lam) (h1 : rowMarginal F = μ) (h2 : colMarginal F = ν) :
    hCoeff lam μ ν ≠ 0 := by
  classical
  obtain ⟨z, hz⟩ := exists_string F
  have hk : ∑ i, μ i = ∑ b, F b := by
    rw [← h1]; unfold rowMarginal; rw [← Finset.sum_product']; 
    exact (Fintype.sum_prod_type' (fun a b => F (a, b)))  ▸ rfl
  unfold hCoeff
  rw [hk]
  apply Finset.card_ne_zero.mpr
  refine ⟨F, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_image]
  refine ⟨⟨fun i => ((z i).1, (z i).2), ?_, ?_⟩, hF⟩
  · unfold stringProduct
    simp only [Finset.mem_image, Finset.mem_product]
    refine ⟨(fun i => (z i).1, fun i => (z i).2), ⟨?_, ?_⟩, rfl⟩
    · simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← rowMarg_freq, hz, h1]
    · simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← colMarg_freq, hz, h2]
  · simpa using hz

theorem exists_of_hCoeff_ne {d : ℕ} (lam : Fin (d * d) → ℕ) (μ ν : Fin d → ℕ)
    (h : hCoeff lam μ ν ≠ 0) :
    ∃ F : Fin d × Fin d → ℕ, IsRearrangement F lam ∧ rowMarginal F = μ ∧ colMarginal F = ν := by
  classical
  unfold hCoeff at h
  obtain ⟨F, hF⟩ := Finset.card_ne_zero.mp h
  simp only [Finset.mem_filter, Finset.mem_image] at hF
  obtain ⟨⟨s, hs, rfl⟩, hr⟩ := hF
  unfold stringProduct at hs
  simp only [Finset.mem_image, Finset.mem_product] at hs
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hs
  simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  refine ⟨_, hr, ?_, ?_⟩
  · rw [rowMarg_freq]; exact hx
  · rw [colMarg_freq]; exact hy

theorem sum_rowMarg {d : ℕ} (F : Fin d × Fin d → ℕ) : ∑ i, rowMarginal F i = ∑ a, F a := by
  unfold rowMarginal
  rw [Fintype.sum_prod_type]

end E39

open BipartiteQS.Classical

theorem solution {d : ℕ} (μ ν μ' ν' : Fin d → ℕ) (lam lam' : Fin (d * d) → ℕ)
    (hμ : Antitone μ) (hν : Antitone ν) (hμ' : Antitone μ') (hν' : Antitone ν')
    (hlam : Antitone lam) (hlam' : Antitone lam')
    (f f' : Fin d × Fin d → ℕ)
    (hf : rowMarginal f = μ ∧ colMarginal f = ν)
    (hf' : rowMarginal f' = μ' ∧ colMarginal f' = ν')
    (σ : Fin d × Fin d ≃ Fin (d * d)) (hσ : ∀ a, f a = lam (σ a) ∧ f' a = lam' (σ a)) :
    hCoeff (lam + lam') (μ + μ') (ν + ν') ≠ 0 := by
  refine E39.hCoeff_ne_of _ _ _ (f + f') ⟨σ, fun a => ?_⟩ ?_ ?_
  · simp [(hσ a).1, (hσ a).2]
  · rw [← hf.1, ← hf'.1]; funext i; simp [rowMarginal, Finset.sum_add_distrib]
  · rw [← hf.2, ← hf'.2]; funext i; simp [colMarginal, Finset.sum_add_distrib]
