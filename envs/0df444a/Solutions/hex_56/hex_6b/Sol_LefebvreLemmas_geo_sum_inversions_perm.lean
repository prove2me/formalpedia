-- Prove2me | solution 1 for LefebvreLemmas.geo_sum_inversions_perm
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:50:35.480506+00:00
-- url     : https://prove2.me/submissions/16deb3a5-3372-43cf-9ad9-42e52ba16789

import Mathlib

set_option autoImplicit false

theorem solution (n : ℕ) :
    4 * ∑ σ : Equiv.Perm (Fin n),
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.2 < σ p.1)).card =
      n.factorial * (n * (n - 1)) := by
  set T := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2) with hT
  have hTcard : 2 * T.card = n * (n - 1) := by
    have h1 : T.card = ∑ j : Fin n, (j : ℕ) := by
      rw [hT, Finset.card_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← Finset.card_filter, Finset.filter_gt_eq_Iio, Fin.card_Iio]
    rw [h1, Fin.sum_univ_eq_sum_range (fun i => i) n, mul_comm, Finset.sum_range_id_mul_two]
  have hsplit : ∀ σ : Equiv.Perm (Fin n),
      (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.2 < σ p.1)).card +
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.1 < σ p.2)).card =
        T.card := by
    intro σ
    rw [← Finset.card_filter_add_card_filter_not (s := T) (fun p => σ p.2 < σ p.1),
      hT, Finset.filter_filter, Finset.filter_filter]
    congr 2
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, not_lt.2 h2.le⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, lt_of_le_of_ne (not_lt.1 h2) (fun h => ?_)⟩
      exact (ne_of_lt h1) (σ.injective h)
  have hrev : ∑ σ : Equiv.Perm (Fin n),
      (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.1 < σ p.2)).card =
      ∑ σ : Equiv.Perm (Fin n),
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.2 < σ p.1)).card := by
    rw [← Fintype.sum_equiv (Equiv.mulLeft (Fin.revPerm : Equiv.Perm (Fin n))) _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    congr 2
    ext p
    simp [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
  have hall := Finset.sum_congr rfl (fun σ (_ : σ ∈ Finset.univ) => hsplit σ)
  rw [Finset.sum_add_distrib, hrev, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, smul_eq_mul] at hall
  calc 4 * ∑ σ : Equiv.Perm (Fin n),
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.2 < σ p.1)).card
      = 2 * (n.factorial * T.card) := by rw [← hall]; ring
    _ = n.factorial * (n * (n - 1)) := by rw [← hTcard]; ring
