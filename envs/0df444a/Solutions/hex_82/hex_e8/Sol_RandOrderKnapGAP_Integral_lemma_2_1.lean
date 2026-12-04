-- Prove2me | solution 1 for RandOrderKnapGAP.Integral.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T21:39:25.33923+00:00
-- url     : https://prove2.me/submissions/f3236f16-6499-4127-9b98-b98ce8a89da2

import Mathlib
import Definitions.hex_67.hex_42.Def_RandOrderKnapGAP_Integral_RandomOrder

open RandOrderKnapGAP.Integral

namespace L21Aux

theorem prefixSet_mul {n : ℕ} (τ π : Equiv.Perm (Fin n)) (k : ℕ) :
    prefixSet (τ * π) k = (prefixSet π k).image τ := by
  unfold prefixSet
  rw [Finset.image_image]; rfl

theorem mem_prefixSet {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) (x : Fin n) :
    x ∈ prefixSet π k ↔ ∃ j : Fin n, j.val < k ∧ π j = x := by
  simp [prefixSet]

theorem card_lt (n m : ℕ) (h : m ≤ n) :
    (Finset.univ.filter (fun j : Fin n => j.val < m)).card = m := by
  rw [Fin.card_filter_val_lt]; omega

theorem image_eq_of_maps {n : ℕ} (τ : Equiv.Perm (Fin n)) (Q : Finset (Fin n))
    (h : ∀ x ∈ Q, τ x ∈ Q) : Q.image τ = Q := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact h x hx
  · rw [Finset.card_image_of_injective _ τ.injective]

theorem exists_perm {n : ℕ} (r : Fin n) (Q : Finset (Fin n)) (hQ : Q.card = r.val + 1)
    (i : Fin n) (hi : i ∈ Q) (f : Fin r.val → Fin n) (hf : Function.Injective f)
    (hfQ : ∀ j, f j ∈ Q.erase i) :
    ∃ σ : Equiv.Perm (Fin n), prefixSet σ (r.val + 1) = Q ∧ σ r = i ∧
      ∀ j : Fin r.val, σ ⟨j.val, lt_trans j.isLt r.isLt⟩ = f j := by
  classical
  let G : {x : Fin n // x.val < r.val + 1} → {x : Fin n // x ∈ Q} := fun x =>
    if h : x.val.val < r.val then ⟨f ⟨x.val.val, h⟩, Finset.mem_of_mem_erase (hfQ _)⟩
    else ⟨i, hi⟩
  have hG : Function.Injective G := by
    intro x y hxy
    simp only [G] at hxy
    split_ifs at hxy with h1 h2 h2
    · have := hf (Subtype.ext_iff.1 hxy)
      exact Subtype.ext (Fin.ext (by simpa using this))
    · exact absurd (Subtype.ext_iff.1 hxy) (Finset.ne_of_mem_erase (hfQ _))
    · exact absurd (Subtype.ext_iff.1 hxy).symm (Finset.ne_of_mem_erase (hfQ _))
    · apply Subtype.ext; apply Fin.ext; have := x.2; have := y.2; omega
  have hcard : Fintype.card {x : Fin n // x.val < r.val + 1}
      = Fintype.card {x : Fin n // x ∈ Q} := by
    rw [Fintype.card_subtype, Fintype.card_coe, hQ, card_lt n _ r.isLt]
  let e := Equiv.ofBijective G ((Fintype.bijective_iff_injective_and_card G).2 ⟨hG, hcard⟩)
  have he : ∀ x (hx : x.val < r.val + 1), e.extendSubtype x = (G ⟨x, hx⟩).val := by
    intro x hx
    rw [Equiv.extendSubtype_apply_of_mem e x hx]; rfl
  refine ⟨e.extendSubtype, ?_, ?_, ?_⟩
  · apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨j, hj, rfl⟩ := (mem_prefixSet _ _ _).1 hy
      rw [he j hj]; exact (G ⟨j, hj⟩).2
    · rw [hQ]; unfold prefixSet
      rw [Finset.card_image_of_injective _ (Equiv.injective _), card_lt n _ r.isLt]
  · rw [he r (Nat.lt_succ_self _)]
    simp [G]
  · intro j
    rw [he _ (by simp)]
    simp only [G, dif_pos j.isLt]

theorem card_V {n : ℕ} (r : ℕ) (S : Finset (Fin n)) (hS : S.card = r) :
    (Finset.univ.filter (fun g : Fin r → Fin n =>
      Function.Injective g ∧ ∀ j, g j ∈ S)).card = Nat.factorial r := by
  classical
  rw [← Fintype.card_subtype]
  have e : {g : Fin r → Fin n // Function.Injective g ∧ ∀ j, g j ∈ S} ≃ (Fin r ↪ S) :=
    { toFun := fun g => ⟨fun j => ⟨g.1 j, g.2.2 j⟩, fun a b hab => g.2.1 (by simpa using hab)⟩
      invFun := fun e => ⟨fun j => (e j).1, fun a b hab => e.injective (Subtype.ext hab),
        fun j => (e j).2⟩
      left_inv := fun g => rfl
      right_inv := fun e => rfl }
  rw [Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_coe, hS, Fintype.card_fin,
    Nat.descFactorial_self]

end L21Aux

open L21Aux in
theorem solution (n : ℕ) (r : Fin n) (Q : Finset (Fin n)) (hQ : Q.card = r.val + 1) :
    (∀ i ∈ Q,
      condProbPerm (fun π => π r = i) (fun π => prefixSet π (r.val + 1) = Q)
        = 1 / ((r.val + 1 : ℕ) : ℝ)) ∧
    (∀ i ∈ Q, ∀ f : Fin r.val → Fin n, Function.Injective f → (∀ j, f j ∈ Q.erase i) →
      condProbPerm
          (fun π => ∀ j : Fin r.val, π ⟨j.val, lt_trans j.isLt r.isLt⟩ = f j)
          (fun π => prefixSet π (r.val + 1) = Q ∧ π r = i)
        = 1 / (Nat.factorial r.val : ℝ)) := by
  classical
  -- every `i ∈ Q` has an ordering of `Q.erase i`
  have hord : ∀ i ∈ Q, ∃ f : Fin r.val → Fin n, Function.Injective f ∧
      ∀ j, f j ∈ Q.erase i := by
    intro i hi
    have hc : r.val = (Q.erase i).card := by rw [Finset.card_erase_of_mem hi, hQ]; rfl
    refine ⟨fun j => ((Q.erase i).equivFin.symm (j.cast hc)).1, ?_, fun j => ?_⟩
    · intro a b hab
      have := Subtype.ext hab
      simpa using this
    · exact ((Q.erase i).equivFin.symm (j.cast hc)).2
  let A : Fin n → Finset (Equiv.Perm (Fin n)) := fun i =>
    Finset.univ.filter (fun π => π r = i ∧ prefixSet π (r.val + 1) = Q)
  have hAle : ∀ i ∈ Q, ∀ i' ∈ Q, (A i).card ≤ (A i').card := by
    intro i hi i' hi'
    apply Finset.card_le_card_of_injOn (fun π => Equiv.swap i i' * π)
    · intro π hπ
      simp only [A, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hπ ⊢
      refine ⟨by simp [hπ.1], ?_⟩
      rw [prefixSet_mul, hπ.2]
      apply image_eq_of_maps
      intro x hx
      rw [Equiv.swap_apply_def]; split_ifs <;> assumption
    · intro a _ b _ h; exact mul_left_cancel h
  have hApos : ∀ i ∈ Q, 0 < (A i).card := by
    intro i hi
    obtain ⟨f, hf, hfQ⟩ := hord i hi
    obtain ⟨σ, h1, h2, -⟩ := exists_perm r Q hQ i hi f hf hfQ
    exact Finset.card_pos.2 ⟨σ, by simp [A, h1, h2]⟩
  have hFsum : ∀ i ∈ Q, (Finset.univ.filter
      (fun π : Equiv.Perm (Fin n) => prefixSet π (r.val + 1) = Q)).card
      = (r.val + 1) * (A i).card := by
    intro i hi
    rw [Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm (Fin n) => π r) (t := Q)]
    · rw [Finset.sum_congr rfl (g := fun _ => (A i).card), Finset.sum_const, hQ, smul_eq_mul]
      intro i' hi'
      rw [Finset.filter_filter]
      have : (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
          prefixSet π (r.val + 1) = Q ∧ π r = i')) = A i' := by
        ext π; simp [A, and_comm]
      rw [this]; exact le_antisymm (hAle _ hi' _ hi) (hAle _ hi _ hi')
    · intro π hπ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hπ
      rw [← hπ]; exact (mem_prefixSet _ _ _).2 ⟨r, Nat.lt_succ_self _, rfl⟩
  refine ⟨?_, ?_⟩
  · intro i hi
    have key : ((A i).card : ℝ) / ((Finset.univ.filter
        (fun π : Equiv.Perm (Fin n) => prefixSet π (r.val + 1) = Q)).card : ℝ)
        = 1 / ((r.val + 1 : ℕ) : ℝ) := by
      rw [hFsum i hi]
      have := hApos i hi
      push_cast
      field_simp
    unfold condProbPerm
    convert key
  · intro i hi f hf hfQ
    let V := Finset.univ.filter (fun g : Fin r.val → Fin n =>
      Function.Injective g ∧ ∀ j, g j ∈ Q.erase i)
    let B : (Fin r.val → Fin n) → Finset (Equiv.Perm (Fin n)) := fun g =>
      Finset.univ.filter (fun π => (∀ j : Fin r.val, π ⟨j.val, lt_trans j.isLt r.isLt⟩ = g j) ∧
        (prefixSet π (r.val + 1) = Q ∧ π r = i))
    have hfV : f ∈ V := by
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hf, hfQ⟩
    have hBle : ∀ g ∈ V, ∀ g' ∈ V, (B g).card ≤ (B g').card := by
      intro g hg g' hg'
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at hg hg'
      obtain ⟨σ, hσ1, hσ2, hσ3⟩ := exists_perm r Q hQ i hi g hg.1 hg.2
      obtain ⟨σ', hσ1', hσ2', hσ3'⟩ := exists_perm r Q hQ i hi g' hg'.1 hg'.2
      apply Finset.card_le_card_of_injOn (fun π => (σ' * σ⁻¹) * π)
      · intro π hπ
        simp only [B, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hπ ⊢
        obtain ⟨h1, h2, h3⟩ := hπ
        refine ⟨fun j => ?_, ?_, ?_⟩
        · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h1 j, ← hσ3 j,
            Equiv.Perm.inv_def, Equiv.symm_apply_apply, hσ3' j]
        · rw [prefixSet_mul, h2]
          apply image_eq_of_maps
          intro x hx
          rw [← hσ1, mem_prefixSet] at hx
          obtain ⟨j, hj, rfl⟩ := hx
          rw [← hσ1', mem_prefixSet]
          exact ⟨j, hj, by simp⟩
        · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h3, ← hσ2, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
            hσ2', hσ2]
      · intro a _ b _ h; exact mul_left_cancel h
    have hBpos : 0 < (B f).card := by
      obtain ⟨σ, h1, h2, h3⟩ := exists_perm r Q hQ i hi f hf hfQ
      exact Finset.card_pos.2 ⟨σ, by simp [B, h1, h2, h3]⟩
    have hcard : (Q.erase i).card = r.val := by rw [Finset.card_erase_of_mem hi, hQ]; rfl
    have hA : (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
        prefixSet π (r.val + 1) = Q ∧ π r = i)).card = Nat.factorial r.val * (B f).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm (Fin n) =>
        fun j : Fin r.val => π ⟨j.val, lt_trans j.isLt r.isLt⟩) (t := V)]
      · rw [Finset.sum_congr rfl (g := fun _ => (B f).card), Finset.sum_const,
          card_V r.val (Q.erase i) hcard, smul_eq_mul]
        intro g hg
        rw [Finset.filter_filter]
        have : (Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
            (prefixSet π (r.val + 1) = Q ∧ π r = i) ∧
              (fun j : Fin r.val => π ⟨j.val, lt_trans j.isLt r.isLt⟩) = g)) = B g := by
          ext π; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]; tauto
        rw [this]; exact le_antisymm (hBle g hg f hfV) (hBle f hfV g hg)
      · intro π hπ
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hπ
        obtain ⟨h1, h2⟩ := hπ
        simp only [V, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
        refine ⟨fun a b hab => ?_, fun j => Finset.mem_erase.2 ⟨?_, ?_⟩⟩
        · exact Fin.ext (by simpa using congrArg Fin.val (π.injective hab))
        · rw [← h2]; intro h
          have := congrArg Fin.val (π.injective h)
          simp at this; omega
        · rw [← h1, mem_prefixSet]; exact ⟨_, by simp, rfl⟩
    have key : ((B f).card : ℝ) / ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
        prefixSet π (r.val + 1) = Q ∧ π r = i)).card : ℝ) = 1 / (Nat.factorial r.val : ℝ) := by
      rw [hA]
      push_cast
      field_simp
    unfold condProbPerm
    convert key
