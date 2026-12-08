-- Prove2me | solution 1 for CollectiveDFS.casimir_eq_exchange
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T23:50:52.054479+00:00
-- url     : https://prove2.me/submissions/6d871d0d-194e-4d2a-9dc1-6ddc3f283cc0

import Mathlib
import Definitions.hex_91.hex_fa.Def_CollectiveDFS_exchange
import Definitions.hex_da.hex_e6.Def_CollectiveDFS_partialCasimir
import Theorems.hex_c0.hex_7f.Thm_CollectiveDFS_exchange_pauli

open QAlgorithms CollectiveDFS

private lemma pauli_mul_self (α : Fin 3) : pauli α * pauli α = 1 := by
  fin_cases α <;>
  · ext a b
    cases a <;> cases b <;>
      simp [pauli, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fintype.sum_bool]

private lemma onWire_mul_same {n : ℕ} (i : Fin n) (A B : Matrix Bool Bool ℂ) :
    onWire i A * onWire i B = onWire i (A * B) := by
  ext x y
  simp only [Matrix.mul_apply, onWire, Matrix.of_apply]
  by_cases hxy : ∀ k, k ≠ i → x k = y k
  · rw [if_pos hxy]
    have hsplit : ∀ z : Qubits n,
        (if ∀ k, k ≠ i → x k = z k then A (x i) (z i) else 0) *
          (if ∀ k, k ≠ i → z k = y k then B (z i) (y i) else 0) =
        if z = Function.update x i (z i) then A (x i) (z i) * B (z i) (y i) else 0 := by
      intro z
      have hiff : (∀ k, k ≠ i → x k = z k) ↔ z = Function.update x i (z i) := by
        constructor
        · intro h; ext k
          by_cases hk : k = i
          · subst hk; simp
          · simp [Function.update_of_ne hk, (h k hk).symm]
        · intro h k hk
          have := congrFun h k
          simpa [Function.update_of_ne hk] using this.symm
      by_cases hz : ∀ k, k ≠ i → x k = z k
      · have hzy : ∀ k, k ≠ i → z k = y k := fun k hk => (hz k hk).symm.trans (hxy k hk)
        rw [if_pos hz, if_pos hzy, if_pos (hiff.mp hz)]
      · rw [if_neg hz, zero_mul, if_neg (mt hiff.mpr hz)]
    simp_rw [hsplit]
    rw [Finset.sum_eq_add (Function.update x i false) (Function.update x i true)]
    · have hf : Function.update x i false = Function.update x i (Function.update x i false i) := by
        ext k; by_cases hk : k = i <;> simp [hk]
      have ht : Function.update x i true = Function.update x i (Function.update x i true i) := by
        ext k; by_cases hk : k = i <;> simp [hk]
      simp [Fintype.sum_bool, add_comm]
    · intro h
      have := congrFun h i
      simp at this
    · intro z _ ⟨hzf, hzt⟩
      have hne : z ≠ Function.update x i (z i) := by
        cases hzi : z i
        · simpa [hzi] using hzf
        · simpa [hzi] using hzt
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hxy]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : ∀ k, k ≠ i → x k = z k
    · have h2 : ¬ ∀ k, k ≠ i → z k = y k := fun h2 =>
        hxy (fun k hk => (h1 k hk).trans (h2 k hk))
      simp [h2]
    · simp [h1]

private lemma onWire_one {n : ℕ} (i : Fin n) :
    onWire i (1 : Matrix Bool Bool ℂ) = 1 := by
  ext x y
  simp only [onWire, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases hoff : ∀ k, k ≠ i → x k = y k
    · have hne : x i ≠ y i := by
        intro h; apply hxy; ext k
        by_cases hk : k = i
        · subst hk; exact h
        · exact hoff k hk
      simp [hxy, hoff, hne]
    · simp [hxy, hoff]

private lemma sum_pauli_same {n : ℕ} (i : Fin n) :
    ∑ α : Fin 3, onWire i (pauli α) * onWire i (pauli α) =
      (3 : ℂ) • (1 : Matrix (Qubits n) (Qubits n) ℂ) := by
  have hterm : ∀ α : Fin 3, onWire i (pauli α) * onWire i (pauli α) = 1 := fun α => by
    rw [onWire_mul_same, pauli_mul_self, onWire_one]
  rw [Fin.sum_univ_three]
  simp only [hterm]
  rw [show (3 : ℂ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]

private lemma sum_pauli_ne {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    ∑ α : Fin 3, onWire i (pauli α) * onWire j (pauli α) =
      (2 : ℂ) • exchange i j - 1 := by
  have h := exchange_pauli n i j hij
  have h2 := congrArg ((2 : ℂ) • ·) h
  simp only [smul_smul] at h2
  norm_num at h2
  rw [h2]
  abel

private lemma card_lt_fin (n k : ℕ) (hkn : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => (i : ℕ) < k)).card = k := by
  refine Finset.card_bij (fun (i : Fin n) _ => (i : ℕ)) ?_ ?_ ?_ |>.trans (Finset.card_range k)
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_range.mpr hi
  · intro a _ b _ hab; exact Fin.ext hab
  · intro m hm
    rw [Finset.mem_range] at hm
    exact ⟨⟨m, lt_of_lt_of_le hm hkn⟩, by simp [hm], rfl⟩

theorem solution (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    partialCasimir n k =
      ((k : ℂ) * (1 - (k : ℂ) / 4)) • (1 : Matrix (Qubits n) (Qubits n) ℂ) +
        (1 / 2 : ℂ) • ∑ q ∈ Finset.univ.filter
          (fun q : Fin n × Fin n => (q.1 : ℕ) < k ∧ (q.2 : ℕ) < k ∧ q.1 ≠ q.2),
          exchange q.1 q.2 := by
  set S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => (i : ℕ) < k)
  set P : Finset (Fin n × Fin n) := S ×ˢ S
  set D : Finset (Fin n × Fin n) := P.filter (fun q => q.1 = q.2)
  set O : Finset (Fin n × Fin n) := P.filter (fun q => q.1 ≠ q.2)
  have hO_eq : O = Finset.univ.filter
      (fun q : Fin n × Fin n => (q.1 : ℕ) < k ∧ (q.2 : ℕ) < k ∧ q.1 ≠ q.2) := by
    ext q; simp [O, P, S, and_assoc]
  have hScard : S.card = k := card_lt_fin n k hkn
  have hDcard : D.card = k := by
    have hbij : D.card = S.card := by
      refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
      · intro q hq; simp only [D, P, Finset.mem_filter, Finset.mem_product] at hq; exact hq.1.1
      · intro a ha b hb hab
        simp only [D, P, Finset.mem_filter, Finset.mem_product] at ha hb
        exact Prod.ext hab (ha.2.symm.trans (hab.trans hb.2))
      · intro i hi; exact ⟨(i, i), by simp [D, P, hi], rfl⟩
    rw [hbij, hScard]
  have hPcard : P.card = k * k := by simp [P, hScard]
  have hOcard : O.card + D.card = P.card := by
    have hdisj : Disjoint O D := by
      rw [Finset.disjoint_left]
      intro q hqO hqD
      exact (Finset.mem_filter.mp hqO).2 (Finset.mem_filter.mp hqD).2
    have hunion : O ∪ D = P := by
      ext q
      simp only [Finset.mem_union, O, D, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hcas : partialCasimir n k =
      (1 / 4 : ℂ) • ∑ q ∈ P, ∑ α : Fin 3, onWire q.1 (pauli α) * onWire q.2 (pauli α) := by
    unfold partialCasimir partialS
    have hsq : ∀ α : Fin 3,
        ((1 / 2 : ℂ) • ∑ i ∈ S, onWire i (pauli α)) ^ 2 =
        (1 / 4 : ℂ) • ∑ q ∈ P, onWire q.1 (pauli α) * onWire q.2 (pauli α) := by
      intro α
      rw [sq, smul_mul_smul_comm]
      have hquarter : (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 := by norm_num
      rw [hquarter]
      congr 1
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
    rw [Finset.sum_congr rfl fun α _ => hsq α]
    rw [← Finset.smul_sum, Finset.sum_comm]
  rw [hcas]
  have hsplit : (∑ q ∈ P, ∑ α : Fin 3, onWire q.1 (pauli α) * onWire q.2 (pauli α)) =
      (∑ q ∈ D, ∑ α : Fin 3, onWire q.1 (pauli α) * onWire q.2 (pauli α)) +
      (∑ q ∈ O, ∑ α : Fin 3, onWire q.1 (pauli α) * onWire q.2 (pauli α)) := by
    simpa [D, O] using (Finset.sum_filter_add_sum_filter_not P
      (fun q : Fin n × Fin n => q.1 = q.2)
      (fun q => ∑ α : Fin 3, onWire q.1 (pauli α) * onWire q.2 (pauli α))).symm
  rw [hsplit]
  have hDsum : (∑ q ∈ D, ∑ α : Fin 3, onWire q.1 (pauli α) * onWire q.2 (pauli α)) =
      ((3 * k : ℂ)) • (1 : Matrix (Qubits n) (Qubits n) ℂ) := by
    calc ∑ q ∈ D, ∑ α : Fin 3, onWire q.1 (pauli α) * onWire q.2 (pauli α)
        = ∑ q ∈ D, (3 : ℂ) • (1 : Matrix (Qubits n) (Qubits n) ℂ) := by
          refine Finset.sum_congr rfl fun q hq => ?_
          have heq : q.1 = q.2 := (Finset.mem_filter.mp hq).2
          rw [← heq, sum_pauli_same]
      _ = D.card • ((3 : ℂ) • (1 : Matrix (Qubits n) (Qubits n) ℂ)) := Finset.sum_const _
      _ = (3 * k : ℂ) • (1 : Matrix (Qubits n) (Qubits n) ℂ) := by
          rw [hDcard, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_comm]
  have hOsum : (∑ q ∈ O, ∑ α : Fin 3, onWire q.1 (pauli α) * onWire q.2 (pauli α)) =
      (2 : ℂ) • (∑ q ∈ O, exchange q.1 q.2) -
        (O.card : ℂ) • (1 : Matrix (Qubits n) (Qubits n) ℂ) := by
    calc ∑ q ∈ O, ∑ α : Fin 3, onWire q.1 (pauli α) * onWire q.2 (pauli α)
        = ∑ q ∈ O, ((2 : ℂ) • exchange q.1 q.2 - 1) := by
          refine Finset.sum_congr rfl fun q hq => ?_
          exact sum_pauli_ne q.1 q.2 (Finset.mem_filter.mp hq).2
      _ = (∑ q ∈ O, (2 : ℂ) • exchange q.1 q.2) - ∑ _q ∈ O, (1 : Matrix (Qubits n) (Qubits n) ℂ) :=
          Finset.sum_sub_distrib _ _
      _ = (2 : ℂ) • (∑ q ∈ O, exchange q.1 q.2) - (O.card : ℂ) • 1 := by
          rw [← Finset.smul_sum, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
  have hOcardC : (O.card : ℂ) = (k : ℂ) * (k : ℂ) - (k : ℂ) := by
    have hnat : (O.card : ℂ) + (D.card : ℂ) = (P.card : ℂ) := by exact_mod_cast hOcard
    rw [hDcard, hPcard, Nat.cast_mul] at hnat
    linear_combination hnat
  rw [hDsum, hOsum, hOcardC, ← hO_eq]
  rw [smul_add, smul_sub, smul_smul, smul_smul, smul_smul]
  have hc1 : (1 / 4 : ℂ) * 2 = 1 / 2 := by norm_num
  rw [hc1]
  have hc2 : ((1 / 4 : ℂ) * (3 * (k : ℂ))) • (1 : Matrix (Qubits n) (Qubits n) ℂ) -
      ((1 / 4 : ℂ) * ((k : ℂ) * (k : ℂ) - (k : ℂ))) • (1 : Matrix (Qubits n) (Qubits n) ℂ) =
      ((k : ℂ) * (1 - (k : ℂ) / 4)) • (1 : Matrix (Qubits n) (Qubits n) ℂ) := by
    rw [← sub_smul]
    congr 1
    ring
  rw [← hc2]
  abel
